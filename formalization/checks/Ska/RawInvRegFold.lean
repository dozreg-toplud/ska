import checks.Sweep
import checks.Ska.RawInvRegCheck
import lemmas.Ska.OptFold

/-!
# The fold-dead blocks of a raw straight, EXECUTED (tracks O8 and O10, 2026-12-06, TEST ONLY)

`ReadsIn` fails on 20 of the 1,076 raw straights of the registered corpus (`RawInvRegCheck.lean`,
clause 12): a block with no op passes, as a jump argument, a register nothing defines.  `+optimize`
returns on all 20 because `+alias` folds the test in front of the block and never walks it (track
O4, section 0, FINDING 3; track X10 on straight 591).  Here the static clause that redoes that fold
(O4 section 2, with X10's refinement) is the definition `Opt.FoldDead` (`lemmas/Ska/OptFold.lean`,
track O10; `foldDead`, `foldInfo` here), checked against an array twin (`twinRun`, track O8: the
same fold-dead blocks on all 1,076, both rules, raw and after the structural loop), and is executed on the 1,076 raw
straights and on the output of the model's structural loop (`Opt.structLoop`: `+remove-hops`,
`+remove-useless-branching`, `+remove-empty-middle` to a fixed point, the input of the first
`+alias`).

## The clause (the twin `twinRun`), rule for rule after the model of `+alias` (`Ska/OptAliasModel.lean`)

The definition differs from the twin in the ops only (`Fold.opF`: `%mov` copies the fact, `%lob`
gives `2`, `%imm` of `0` / `1` its fact) and walks the order of `+bb-topo` with the predecessors of
`+rev-cfg`; witness `witMov` below is why.

The blocks reachable from `0` are walked in a topological order of the raw graph (`topoOrder`).  A
FACT of a register is `0` (`has-imm` the atom `0`), `1` (`has-imm` the atom `1`) or `2` (`is-loob`,
no immediate); a register with no fact is absent.  At a block `o`:
* LIVE: `o = 0`, or some FEASIBLE edge enters `o`; the other blocks are not walked (`aliasBlock`,
  `pre = ~`);
* the start facts are the MEET of the end facts of the live predecessors with a feasible edge into
  `o` (`joinInfoA`: a register must have a fact on all; two different facts meet in `2`, as
  `join-reg` makes `is-loob` of two loobeans, `joinV`);
* with ONE such predecessor `q` whose test the fold did not decide, the side refines the test
  register (`aliasStart`): `%brn s`: first side `0`, second `1`, both sides `2`; `%brz s`: first
  side `0`, second side `1` only when `s` is `2` (`is-loob`);
* a parameter gets the join of the end facts, at the predecessors, of the arguments passed to it
  that are there (`+param-info` joins only the arguments that are there; `~` agrees with every
  fact: X10's refinement); none when an argument there has no fact or none is there;
* a register an op writes has no fact (the dump holds the `%imm` values as mugs: the twin knows no
  immediate an op makes, so it decides fewer tests than `+alias`);
* the end DECIDES a `%brn s` / `%brz s` whose `s` has the fact `0` (first side only) or `1` (second
  side only); a decided test keeps its facts (`+alias` folds it into a `%hop`, X10's fix); every other
  jump is feasible.
A reachable block that is not live is FOLD-DEAD.

The twin decides a test only where the model of `+alias` does, given that the twin's facts are
facts of the model at the same register (it knows fewer: no `%imm` value, no `%clq` / `%eqq`
fold, and it refines only at a predecessor the twin itself finds single, whereas the model's
`rev` may have lost more edges).  Two places where that is not checked here: (1) `+alias` renames
copies (`old`), so a fact of `s` is a fact of `old s` in the model, and two raw registers that
`old` merges share one fact there; (2) a parameter whose arguments are `~` on every edge the MODEL
keeps but a register on an edge only the twin keeps.  `strict` (a parameter gets a fact only when
every feasible edge passes a register) removes (2): the result below is the same with it.
-/

namespace Formalization
namespace SkaModel
namespace RawInvRegFold

open Nock Compiler Compiler.OptDec Opt Comp RawInvRegCheck

/-! ## Facts -/

/-- The facts of the registers: `0`, `1` (`has-imm`), `2` (`is-loob`, no immediate). -/
abbrev Facts := List (Nat × Nat)

def look (F : Facts) (r : Nat) : Option Nat := F.lookup r
def eraseF (F : Facts) (r : Nat) : Facts := F.filter (·.1 != r)
def setF (F : Facts) (r v : Nat) : Facts := (r, v) :: eraseF F r

/-- `joinRegE` on the two fields the fold reads. -/
def joinV (v w : Nat) : Nat := if v = w then v else 2

/-- `joinInfoA`: a fact on both sides. -/
def meet (A B : Facts) : Facts := A.filterMap fun (r, v) => (look B r).map fun w => (r, joinV v w)

/-- The test of an end is decided by the facts `E` at the end of its block. -/
def decided (E : Facts) : Termin → Bool
  | Termin.brn s _ _ | Termin.brz s _ _ => match look E s with
    | some 0 | some 1 => true
    | _ => false
  | _ => false

/-- The jumps of an end that the fold keeps (`aliasFin`, `aliasFold`). -/
def liveJmps (E : Facts) : Termin → List Jmp
  | Termin.brn s z o | Termin.brz s z o => match look E s with
    | some 0 => [z]
    | some 1 => [o]
    | _ => [z, o]
  | f => getJmps f

/-- The refinement at `o` after its one predecessor, whose end facts are `E` and end `f`
(`aliasStart`); `F` is `E` there. -/
def refine (o : Nat) (E : Facts) (f : Termin) (F : Facts) : Facts :=
  if decided E f then F else
  match f with
  | Termin.brn s z o' =>
    if z.there = o ∧ o'.there ≠ o then setF F s 0
    else if o'.there = o ∧ z.there ≠ o then setF F s 1
    else if z.there = o ∧ o'.there = o then setF F s 2
    else F
  | Termin.brz s z o' =>
    if z.there = o ∧ o'.there ≠ o then setF F s 0
    else if o'.there = o ∧ z.there ≠ o then (if look F s = some 2 then setF F s 1 else F)
    else F
  | _ => F

/-! ## The walk -/

/-- The state: the end facts of the live blocks walked, and the feasible edges into each block. -/
structure St where
  endF : Array (Option Facts)
  inc : Array (List (Nat × Jmp))

def endOf (st : St) (q : Nat) : Facts := (st.endF.getD q none).getD []

/-- The fact of the `k`-th parameter of a block entered by the edges `ins` (`+param-info`). -/
def parFact (strict : Bool) (st : St) (ins : List (Nat × Jmp)) (k : Nat) : Option Nat :=
  let args := ins.map fun (q, j) => (q, (j.args[k]?).join)
  let pres := args.filterMap fun (q, a) => a.map (q, ·)
  if pres.isEmpty || (strict && pres.length != args.length) then none else
  match pres.mapM (fun (q, u) => look (endOf st q) u) with
  | some (v :: vs) => some (vs.foldl joinV v)
  | _ => none

/-- One block of the walk. -/
def stepB (strict : Bool) (a : Blk) (st : St) (o : Nat) : St :=
  match getB a o with
  | none => st
  | some b =>
    let ins := st.inc.getD o []
    if o ≠ 0 ∧ ins.isEmpty then st else
    let preds := (ins.map (·.1)).eraseDups
    let F0 : Facts := match preds with
      | [] => []
      | q :: qs => qs.foldl (fun F q' => meet F (endOf st q')) (endOf st q)
    let F1 := match preds with
      | [q] => match getB a q with
        | some bq => refine o (endOf st q) bq.fin F0
        | none => F0
      | _ => F0
    let F2 := b.par.zipIdx.foldl (fun F (p, k) => match parFact strict st ins k with
      | some v => setF F p v
      | none => eraseF F p) F1
    let F3 := (b.body.filterMap aliasDst).foldl eraseF F2
    { endF := st.endF.setIfInBounds o (some F3),
      inc := (liveJmps F3 b.fin).foldl (fun inc j => inc.modify j.there ((o, j) :: ·)) st.inc }

/-- Kahn's order of the blocks reachable from `0`. -/
def topoGo (a : Blk) : Nat → List Nat → Array Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | _, [], _, acc => acc.reverse
  | fuel + 1, o :: todo, d, acc =>
    match getB a o with
    | none => topoGo a fuel todo d (o :: acc)
    | some b =>
      let r := (getJmps b.fin).foldl (fun (r : List Nat × Array Nat) j =>
        let k := r.2.getD j.there 0 - 1
        (if k = 0 then j.there :: r.1 else r.1, r.2.setIfInBounds j.there k)) (todo, d)
      topoGo a fuel r.1 r.2 (o :: acc)

def topoOrder (a : Blk) : List Nat :=
  let R := reach a
  let d := (blocks a).foldl (fun d (o, b) => if R.getD o false then
    (getJmps b.fin).foldl (fun d j => d.modify j.there (· + 1)) d else d) (Array.replicate a.size 0)
  topoGo a (a.size + 2) [0] d []

/-- **The fold** (the array twin of `Opt.foldRun`): the end facts of the live blocks and the
feasible edges. -/
def twinRun (strict : Bool) (a : Blk) : St :=
  (topoOrder a).foldl (stepB strict a) ⟨Array.replicate a.size none, Array.replicate a.size []⟩

/-! ## The clauses -/

def regOK (n D r : Nat) : Bool := D.testBit r || decide (r < n)

/-- The reads of a block: its ops and its end, all jump arguments included (`Opt.ReadAt`). -/
def readsOf (b : Blob) : List Nat := (b.body.flatMap aliasReads) ++ finRegs b.fin

/-- The definition `Opt.foldRun` (`lemmas/Ska/OptFold.lean`) on the blocks as a list map. -/
def defRun (strict : Bool) (l : List (Nat × Blob)) : List Nat × LM Fold.Facts :=
  (Opt.foldRun strict (⟨l⟩ : LM Blob)).getD ([], HoonMap.empty)

/-- The labels of the fold-dead blocks, by the definition `Opt.FoldDead` (`foldDeadList`), sorted. -/
def foldDead (strict : Bool) (l : List (Nat × Blob)) : List Nat :=
  (Opt.foldDeadList strict (⟨l⟩ : LM Blob)).mergeSort fun a b => decide (a ≤ b)

/-- The labels of the fold-dead blocks, by the twin. -/
def twinDead (strict : Bool) (l : List (Nat × Blob)) : List Nat :=
  let a := mkBlk l
  let R := reach a
  let st := twinRun strict a
  (blocks a).filterMap fun (o, _) => if R.getD o false && (st.endF.getD o none).isNone then some o else none

/-- What a fold-dead clause gives, per straight, by the DEFINITION: `(the order of `+bb-topo` is the
reachable blocks and the definition gives the twin's fold-dead blocks, reachable, live, ReadsIn at
the live blocks, ReadsIn at the live blocks with the arguments of feasible jumps only, the reachable
blocks with a bad read, of them the fold-dead ones)`. -/
def foldInfo (strict : Bool) (n : Nat) (l : List (Nat × Blob)) : Bool × Nat × Nat × Bool × Bool × Nat × Nat :=
  let a := mkBlk l
  let R := reach a
  let (topo, E) := defRun strict l
  let D := allDefsM a
  let live (o : Nat) : Bool := (HoonMap.get E o).isSome
  let rbs := (blocks a).filter fun (o, _) => R.getD o false
  let bad := rbs.filter fun (_, b) => !(readsOf b).all (regOK n D)
  let feasOK (o : Nat) (b : Blob) : Bool :=
    ((b.body.flatMap aliasReads) ++ finOwn b.fin ++
      (Fold.liveJmps (Fold.endOf E o) b.fin).flatMap fun j => j.args.filterMap id).all (regOK n D)
  (topo.length == rbs.length && topo.all (R.getD · false) && foldDead strict l == twinDead strict l,
    rbs.length, (rbs.filter fun (o, _) => live o).length,
    rbs.all (fun (o, b) => !live o || (readsOf b).all (regOK n D)),
    rbs.all (fun (o, b) => !live o || feasOK o b),
    bad.length, (bad.filter fun (o, _) => !live o).length)

/-! ## The structural loop of the model -/

/-- The blocks after the model's structural loop (the input of the first `+alias`). -/
def structOut (l : List (Nat × Blob)) : Option (List (Nat × Blob)) :=
  let bl : LM Blob := ⟨l⟩
  let fuel := l.length + 10
  (bbTopo fuel bl).bind fun t0 => (structLoop fuel fuel bl t0 (revCfg bl t0)).map fun r => OptRingCheck.norm r.2.2

/-- After the structural loop: `(it returns, every fold-dead block of the input is absent, not
reachable or fold-dead in the output, the clause of `foldInfo` on the output)`. -/
def structInfo (strict : Bool) (n : Nat) (l : List (Nat × Blob)) :
    Bool × Bool × (Bool × Nat × Nat × Bool × Bool × Nat × Nat) :=
  match structOut l with
  | none => (false, false, (false, 0, 0, false, false, 0, 0))
  | some l' =>
    let R' := reach (mkBlk l')
    let D' := foldDead strict l'
    (true, (foldDead strict l).all (fun o => !R'.getD o false || D'.contains o), foldInfo strict n l')

/-! ## Two witnesses: what the structural passes do to the fold -/

/-- **`+remove-useless-branching` makes a fold-dead block live under X10's rule** (two arguments,
`r50` nothing defines).  Blocks `1` and `2` are equal and `0` tests `r0` into them.  Before: `3`
has the two predecessors `1`, `2`; `5` (the second side of `3`'s test of `r1`) is live and passes
`r1`, refined to `1`, to the parameter `r2` of `6`, while `4` passes `~`; so `r2` is `1`, `6`'s test
is decided and `7` (which reads `r50`) is fold-dead.  After: `0` hops to `1` (`2` is not reachable),
`3` has the ONE predecessor `1`, whose test of `r1` refines it to `0` at `3`: `3`'s test is decided,
`5` is fold-dead, `r2` takes nothing from `4`'s `~`, and `7` is live. -/
def wit : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [], Termin.brn 1 ⟨[], 3⟩ ⟨[], 9⟩⟩),
    (2, ⟨[], [], Termin.brn 1 ⟨[], 3⟩ ⟨[], 9⟩⟩), (3, ⟨[], [], Termin.brn 1 ⟨[], 4⟩ ⟨[], 5⟩⟩),
    (4, ⟨[], [], Termin.hop ⟨[none], 6⟩⟩), (5, ⟨[], [], Termin.hop ⟨[some 1], 6⟩⟩),
    (6, ⟨[2], [], Termin.brn 2 ⟨[], 7⟩ ⟨[], 8⟩⟩), (7, ⟨[], [], Termin.don 50⟩), (8, ⟨[], [], Termin.don 0⟩),
    (9, ⟨[], [], Termin.don 1⟩)]

/-- **`+remove-hops` makes a fold-dead block live under the twin's rule for ops** (one argument).
`1` is the first side of `0`'s test of `r0` (refined to `0`) and passes `r0` to the parameter `r2`
of `3`, its only successor, so `r2` is `0` and `5` (which reads `r50`) is fold-dead.  `+remove-hops`
merges `3` into `1` with the op `%mov r0 r2`: the twin erases `r2` there and `5` is live; the
definition copies the fact (as `+alias` makes `r2` a copy of `r0`) and `5` stays fold-dead. -/
def witMov : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [], Termin.hop ⟨[some 0], 3⟩⟩),
    (2, ⟨[], [], Termin.don 0⟩), (3, ⟨[2], [], Termin.brn 2 ⟨[], 4⟩ ⟨[], 5⟩⟩), (4, ⟨[], [], Termin.don 2⟩),
    (5, ⟨[], [], Termin.don 50⟩)]

/-- **End to end** (`wit` with the bad block passing `r50` to the parameter of a join, `10`):
the invariant but `ReadsIn`, `ReadsIn` outside the one fold-dead block `7`, and the pill's
`+optimize` CRASHES (`tools/hoon/foldrub.hoon`, `%witrun`; the model's `optimizeF` too). -/
def witRun : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 1⟩ ⟨[], 2⟩⟩), (1, ⟨[], [], Termin.brn 1 ⟨[], 3⟩ ⟨[], 9⟩⟩),
    (2, ⟨[], [], Termin.brn 1 ⟨[], 3⟩ ⟨[], 9⟩⟩), (3, ⟨[], [], Termin.brn 1 ⟨[], 4⟩ ⟨[], 5⟩⟩),
    (4, ⟨[], [], Termin.hop ⟨[none], 6⟩⟩), (5, ⟨[], [], Termin.hop ⟨[some 1], 6⟩⟩),
    (6, ⟨[2], [], Termin.brn 2 ⟨[], 7⟩ ⟨[], 8⟩⟩), (7, ⟨[], [], Termin.hop ⟨[some 50], 10⟩⟩),
    (8, ⟨[], [], Termin.hop ⟨[some 0], 10⟩⟩), (9, ⟨[], [], Termin.don 1⟩), (10, ⟨[3], [], Termin.don 3⟩)]

/-- **The walk of `+alias` enters a fold-dead block under X10's rule** (one argument; no
structural pass changes it).  `r0` is `0` at `8`, which tests `r1` (the atom `5`) with `%clq`: the
fold does not decide a `%clq`, so both `1` (passes `r0`) and `2` (passes `~`) are live, the
parameter `r2` of `3` is `0`, `3`'s test is decided and `6` (which passes `r50` to the join `7`) is
fold-dead.  `+alias` knows `r1` is an atom, folds the `%clq` to `2`, `r2` takes nothing from the
`~`, `3`'s test stays and the walk enters `6`: `+optimize` CRASHES (`foldrub.hoon`, `%witwalk`). -/
def witWalk : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 8⟩ ⟨[], 9⟩⟩), (8, ⟨[], [Pole.imm (A 5) 1], Termin.clq 1 ⟨[], 1⟩ ⟨[], 2⟩⟩),
    (9, ⟨[], [], Termin.bom none⟩), (1, ⟨[], [], Termin.hop ⟨[some 0], 3⟩⟩), (2, ⟨[], [], Termin.hop ⟨[none], 3⟩⟩),
    (3, ⟨[2], [], Termin.brn 2 ⟨[], 5⟩ ⟨[], 6⟩⟩), (5, ⟨[], [], Termin.hop ⟨[some 0], 7⟩⟩),
    (6, ⟨[], [], Termin.hop ⟨[some 50], 7⟩⟩), (7, ⟨[3], [], Termin.don 3⟩)]

/-- The output of one pass on a list map, as a list. -/
def rubOut (l : List (Nat × Blob)) : Option (List (Nat × Blob)) :=
  (removeUselessBranching (⟨l⟩ : LM Blob)).map fun r => r.2.l

def hopsOut (l : List (Nat × Blob)) : Option (List (Nat × Blob)) :=
  let bl : LM Blob := ⟨l⟩
  (bbTopo (l.length + 1) bl).bind fun t => (removeHops (l.length + 1) bl (revCfg bl t) t).map fun r => r.2.l

/-! ## Track O12: the walk's own drop set on the output of the structural loop (`ReadsLoop`)

`Compiler.optTotal_of_inv` asks `ReadsIn` only at the blocks the walk of the first `+alias` KEEPS
(`Compiler.KeptBy`) on the output of the structural loop (`Compiler.ReadsLoop`).  Here that set is
computed by the model itself: the loop as `Opt.optimizeOnce` runs it (`structR`), then the walk of
`Opt.aliasBlock` over its order, a block kept when it is `0` or still has a predecessor when the walk
reaches it (`keptGo`).  The pick of the pill (`Ana.pickR FinMap`) is not executable; the walk is run
with two picks (the first and the last member) and gives the same drop set. -/

/-- The output `(topo, rev, blocks)` of the model's structural loop, as `optimizeOnce` runs it. -/
def structR (l : List (Nat × Blob)) : Option (List Nat × LM (List Nat) × LM Blob) :=
  let bl : LM Blob := ⟨l⟩
  let fuel := l.length + 10
  (bbTopo fuel bl).bind fun t0 => structLoop fuel fuel bl t0 (revCfg bl t0)

/-- The blocks the walk of the model's `+alias` keeps (`Compiler.KeptBy`: the walk of the blocks before
`o` returns and `o` is `0` or still has a predecessor), in the order walked, and whether the whole
walk returns (when a block stops it, that block is kept or not as its predecessors say, and no later
block is kept). -/
def keptGo (pick : List Nat → Nat) (n : Nat) (bl : LM Blob) : List Nat → AGen LM → List Nat → List Nat × Bool
  | [], _, acc => (acc.reverse, true)
  | o :: t, g, acc =>
    let acc' := if g.rev o = [] ∧ o ≠ 0 then acc else o :: acc
    match aliasBlock pick n bl g o with
    | some g' => keptGo pick n bl t g' acc'
    | none => (acc'.reverse, false)

/-- `ReadsLoop` on one straight: `(the walk returns, ReadsIn at the reachable kept blocks (`ReadsKept`),
the reachable blocks with a bad read, of them the ones the walk keeps, the reachable blocks the walk
drops, the fold-dead blocks of the loop's output by `FoldDead false`)`; all `false` / empty when the
structural loop does not return. -/
def keptInfo (pick : List Nat → Nat) (n : Nat) (l : List (Nat × Blob)) :
    Bool × Bool × List Nat × List Nat × List Nat × List Nat :=
  match structR l with
  | none => (false, false, [], [], [], [])
  | some r =>
    let l' := OptRingCheck.norm r.2.2
    let a := mkBlk l'
    let R := reach a
    let D := allDefsM a
    let (K, ret) := keptGo pick n r.2.2 r.1 (aliasInit r.2.1) []
    let rbs := (blocks a).filter fun (o, _) => R.getD o false
    let bad := (rbs.filter fun (_, b) => !(readsOf b).all (regOK n D)).map (·.1)
    (ret, rbs.all (fun (o, b) => !K.contains o || (readsOf b).all (regOK n D)), bad, bad.filter K.contains,
      (rbs.filter fun (o, _) => !K.contains o).map (·.1), foldDead false l')

end RawInvRegFold
end SkaModel
end Formalization

open Formalization SkaModel RawInvRegCheck RawInvRegFold

/-! ## The guards (about 60 s, most of it the structural loop on the 1,076)

**Result.**  On the raw straights: the fold walks every reachable block in a topological order; the
blocks it does not reach (FOLD-DEAD) are 55, in exactly the 20 straights where `ReadsIn` fails, and
they are exactly the blocks with a bad read; `ReadsIn` at the blocks that are not fold-dead holds on
all 1,076.  After the model's structural loop: it returns on all 1,076, every fold-dead block of the
input is gone or still fold-dead, and the same holds of the output (the 20 keep their bad blocks,
all fold-dead; `ReadsIn` outside the fold-dead blocks on all 1,076).  With `strict` (a parameter
gets a fact only when every feasible edge passes a register) 2 straights fail: 332 and 591 need the
fact a parameter takes from the arguments that are there (X10's straight 591, register `r772`). 
**Track O10.**  The guards evaluate the DEFINITION `Opt.FoldDead`; the first component of
`foldInfo` also asks that it gives the twin's fold-dead blocks (all 1,076, both rules, raw; X10's
rule after the structural loop).  Two witnesses at the end: `wit` (`+remove-useless-branching`
makes a fold-dead block live under X10's rule: the field `rub` of `FoldSound` is false at
`FoldDead false`) and `witMov` (`+remove-hops` does under the twin's rule for ops, not under the
definition's). -/

/-- The fold on one straight, the shape of `foldInfo`: `(order ok, reachable, live, ReadsIn at the
live blocks, the same with feasible jump arguments only, bad blocks, of them fold-dead)`. -/
def foldSum (strict : Bool) : List (Nat × Bool × Nat × Nat × Bool × Bool × Nat × Nat) :=
  data.map fun c => let r := foldInfo strict c.nargs c.blks; (c.idx, r)

-- the raw straights: the order covers the reachable blocks, `ReadsIn` outside the fold-dead blocks
-- (all reads, and with feasible jump arguments only) on all 1,076; the straights with a fold-dead
-- block and those with a bad read are the 20 of `RawInvRegCheck` (FINDING 2), every bad block is
-- fold-dead, and there are 55 fold-dead blocks
-- The three sweeps below on all 1,076 (`foldSum false`, `foldSum true`, `structInfo false` with `data`, 109 s)
-- are in `tools/sweeps/RawInvRegFold.lean` (track T5, 2026-12-07; last run: all same; the values: the counts
-- 1076 where here 72).  Kept here: `dataS`, every 20th straight and the 20 of `fails 12` (72).
def Formalization.SkaModel.RawInvRegFold.dataS : List Case :=
  (data.zipIdx.filter fun (c, i) => i % 20 == 0 || ((fails 12).map (·.idx)).contains c.idx).map (·.1)
#guard (let rs := dataS.map fun c => let r := foldInfo false c.nargs c.blks; (c.idx, r)
  ((rs.filter fun r => r.2.1).length, (rs.filter fun r => r.2.2.2.2.1).length,
   (rs.filter fun r => r.2.2.2.2.2.1).length,
   (rs.filter fun r => r.2.2.1 != r.2.2.2.1).map (·.1),
   (rs.filter fun r => r.2.2.2.2.2.2.1 != 0).map (·.1),
   (rs.filter fun r => r.2.2.2.2.2.2.1 != r.2.2.2.2.2.2.2).length,
   (rs.map fun r => r.2.2.1 - r.2.2.2.1).foldl (· + ·) 0)) ==
  (72, 72, 72, (fails 12).map (·.idx), (fails 12).map (·.idx), 0, 55)

-- the fold-dead blocks of the 20 (`(index, blocks, labels)`): the blocks with a bad read
#guard ((fails 12).map fun c => (c.idx, c.blks.length, foldDead false c.blks)) ==
  [(107, 195, [206, 220, 238]), (129, 195, [212, 226, 244]), (220, 195, [206, 220, 238]), (332, 88, [71, 86]),
    (340, 175, [174, 188, 198]), (362, 195, [212, 226, 244]), (381, 175, [174, 188, 198]),
    (387, 175, [174, 188, 198]), (531, 123, [96, 110, 120]), (591, 1124, [946, 1078, 1083]), (608, 22, [7]),
    (647, 123, [96, 110, 120]), (707, 195, [212, 226, 244]), (890, 22, [7]), (902, 195, [206, 220, 238]),
    (914, 123, [96, 110, 120]), (955, 123, [96, 110, 120]), (992, 123, [96, 110, 120]),
    (1017, 175, [174, 188, 198]), (1043, 175, [174, 188, 198])]
#guard (fails 12).all fun c => (readsBad c).map (·.1) |>.eraseDups |>.all (foldDead false c.blks).contains

-- `strict`: 332 and 591 need the fact of a parameter whose other arguments are `~`; the definition
-- gives the twin's fold-dead blocks on all 1,076 with this rule too
#guard (let rs := dataS.map fun c => let r := foldInfo true c.nargs c.blks; (c.idx, r)
  ((rs.filter fun r => !r.2.2.2.2.1).map (·.1), (rs.filter fun r => r.2.1).length)) == ([332, 591], 72)

-- AFTER THE MODEL'S STRUCTURAL LOOP: it returns, the fold-dead blocks of the input are gone or
-- fold-dead, the order covers the reachable blocks, `ReadsIn` outside the fold-dead blocks (both
-- forms) on all 1,076; the straights with a bad read or a fold-dead block are the same 20
#guard (let rs := dataS.map fun c => (c.idx, structInfo false c.nargs c.blks)
  ((rs.filter fun r => r.2.1).length, (rs.filter fun r => r.2.2.1).length, (rs.filter fun r => r.2.2.2.1).length,
   (rs.filter fun r => r.2.2.2.2.2.2.1).length, (rs.filter fun r => r.2.2.2.2.2.2.2.1).length,
   (rs.filter fun r => r.2.2.2.2.2.2.2.2.1 != 0).map (·.1),
   (rs.filter fun r => r.2.2.2.2.1 != r.2.2.2.2.2.1).map (·.1),
   (rs.filter fun r => r.2.2.2.2.2.2.2.2.1 != r.2.2.2.2.2.2.2.2.2).length)) ==
  (72, 72, 72, 72, 72, (fails 12).map (·.idx), (fails 12).map (·.idx), 0)

-- the same with `strict`: again 332 and 591
#guard (((fails 12).map fun c => (c.idx, structInfo true c.nargs c.blks)).filter fun r =>
  !(r.2.1 && r.2.2.1 && r.2.2.2.2.2.2.1)).map (·.1) == [332, 591]

-- O4's witnesses: `fold` has the fold-dead block 1 (the one with the undefined argument) and
-- `ReadsIn` outside it; `undef` has none and fails
#guard (foldDead false fold, (foldInfo false 1 fold).2.2.2.1, foldDead false undef, (foldInfo false 1 undef).2.2.2.1) ==
  ([1], true, [], false)

-- WITNESS `wit` (`+remove-useless-branching`, X10's rule): the invariant of `optTotal_of_inv` but
-- `ReadsIn` holds (clauses 0 to 11 of `RawInvRegCheck`), `7` is the one fold-dead block and `ReadsIn`
-- holds outside it; after the pass `5` is the one fold-dead block and `ReadsIn` FAILS outside it (at
-- `7`).  So the field `rub` of `FoldSound` is FALSE at `FoldDead false`.  With `strict` the input has
-- no fold-dead block (`r2` takes nothing, `4` passes `~`), so `ReadsIn` fails outside it already.
#guard (clauses 2 wit, foldDead false wit, (foldInfo false 2 wit).2.2.2.1, (rubOut wit).map (foldDead false),
    (rubOut wit).map fun l => (foldInfo false 2 l).2.2.2.1, foldDead true wit, (foldInfo true 2 wit).2.2.2.1) ==
  ((List.replicate 12 true) ++ [false], [7], true, some [5], some false, [], false)

-- WITNESS `witMov` (`+remove-hops`, the twin's rule for ops): both rules, before the pass `5` is the
-- one fold-dead block (definition and twin) and `ReadsIn` holds outside it; after the merge the twin
-- has no fold-dead block, the definition still `5`, and `ReadsIn` holds outside it
#guard ([false, true].map fun s => (foldDead s witMov, twinDead s witMov, (foldInfo s 1 witMov).2.2.2.1,
    (hopsOut witMov).map fun l => (twinDead s l, foldDead s l, (foldInfo s 1 l).2.2.2.1)),
    clauses 1 witMov) ==
  ([([5], [5], true, some ([], [5], true)), ([5], [5], true, some ([], [5], true))],
    (List.replicate 12 true) ++ [false])

-- END TO END, `witRun`: the invariant but `ReadsIn` (clauses 0 to 11), `ReadsIn` outside the one
-- fold-dead block `7` (definition and twin), after the structural loop `5` is fold-dead and `ReadsIn`
-- fails outside it, and the model's `+optimize` (`optimizeF`) does NOT return; so no set of blocks
-- that `FoldSound` holds of can contain `7` here, and `FoldSound _ _ _ (FoldDead false)` is false
#guard (clauses 2 witRun, foldDead false witRun, twinDead false witRun, (foldInfo false 2 witRun).2.2.2.1,
    (structOut witRun).map fun l => (foldDead false l, (foldInfo false 2 l).2.2.2.1),
    (OptRingCheck.run 2 witRun).isSome) ==
  ((List.replicate 12 true) ++ [false], [7], [7], true, some ([5], false), false)

-- `witWalk`: the invariant but `ReadsIn`, `ReadsIn` outside the one fold-dead block `6` (definition
-- and twin), the structural loop changes nothing, and `+optimize` does NOT return: the walk of
-- `+alias` enters `6`, so the field `walk` of `FoldSound` is false at `FoldDead false` too
#guard (clauses 1 witWalk, foldDead false witWalk, twinDead false witWalk, (foldInfo false 1 witWalk).2.2.2.1,
    (structOut witWalk).map fun l => (l.length, foldDead false l), (OptRingCheck.run 1 witWalk).isSome) ==
  ((List.replicate 12 true) ++ [false], [6], [6], true, some (9, [6]), false)

/-! ## Track O12: `ReadsLoop`, executed (the walk's own drop set after the structural loop)

`ReadsLoop` asks `ReadsIn` at the blocks the walk of the first `+alias` keeps on the output of the
structural loop.  On the 1,056 straights with no bad read after the loop (the guard "AFTER THE MODEL'S
STRUCTURAL LOOP" above: the straights with a bad read there are the 20 of `fails 12`) it holds
whatever the walk keeps.  On the 20 the walk is run here (the model's `aliasBlock`, picks: first
member, and last member for the drop set): 591 (1,124 blocks) is left out, the interpreted walk takes
more than ten minutes on it (track O12's scratch run). -/

/-- The 19 straights with a bad read after the loop, 591 left out. -/
def kept19 : List Nat := [107, 129, 220, 332, 340, 362, 381, 387, 531, 608, 647, 707, 890, 902, 914, 955, 992, 1017, 1043]

-- ON THE 19: the walk returns, `ReadsKept` holds, no bad block is kept, the walk drops EXACTLY the
-- bad blocks, which are exactly the fold-dead blocks of the loop's output (O10's `FoldDead false`),
-- and the last member as the pick drops the same blocks
#guard (((fails 12).map (·.idx)).filter (· != 591)) == kept19
#guard (let rs := (data.filter fun c => kept19.contains c.idx).map fun c =>
    (keptInfo (fun l => l.headD 0) c.nargs c.blks, (keptInfo (fun l => l.getLastD 0) c.nargs c.blks).2.2.2.2.1)
  (rs.length, rs.all fun (k, d') => k.1 && k.2.1 && k.2.2.2.1.isEmpty && k.2.2.1 == k.2.2.2.2.1 &&
    k.2.2.2.2.1 == k.2.2.2.2.2 && d' == k.2.2.2.2.1)) == (19, true)

-- O10's witnesses: on `witRun` and `witWalk` (the model's `+optimize` does not return) the walk KEEPS
-- the bad block and stops there, so `ReadsLoop` is false on both (`optTotal_of_inv` asks nothing
-- false); on `witWalk` it drops `1` where the fold drops `6`.  `wit` (bad block a `%don`, `+optimize`
-- returns): the walk returns and keeps the bad block `7` too (`ReadsLoop` is sufficient, not necessary)
#guard [witRun, witWalk, wit].map (fun l => keptInfo (fun l => l.headD 0) (if l == witWalk then 1 else 2) l) ==
  [(false, false, [7], [7], [5], [5]), (false, false, [6], [6], [1], [6]), (true, false, [7], [7], [5], [5])]

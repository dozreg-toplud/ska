import checks.Ska.RawInvRegCheck

/-!
# The fold-dead blocks of a raw straight, EXECUTED (track O8, 2026-12-06, TEST ONLY)

`ReadsIn` fails on 20 of the 1,076 raw straights of the registered corpus (`RawInvRegCheck.lean`,
clause 12): a block with no op passes, as a jump argument, a register nothing defines.  `+optimize`
returns on all 20 because `+alias` folds the test in front of the block and never walks it (track
O4, section 0, FINDING 3; track X10 on straight 591).  Here the static clause that redoes that fold
(O4 section 2, with X10's refinement) is a Bool twin, `foldRun`, and is executed on the 1,076 raw
straights and on the output of the model's structural loop (`Opt.structLoop`: `+remove-hops`,
`+remove-useless-branching`, `+remove-empty-middle` to a fixed point, the input of the first
`+alias`).

## The clause (`foldRun`), rule for rule after the model of `+alias` (`Ska/OptAliasModel.lean`)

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

/-- **The fold**: the end facts of the live blocks and the feasible edges. -/
def foldRun (strict : Bool) (a : Blk) : St :=
  (topoOrder a).foldl (stepB strict a) ⟨Array.replicate a.size none, Array.replicate a.size []⟩

/-! ## The clauses -/

def regOK (n D r : Nat) : Bool := D.testBit r || decide (r < n)

/-- The reads of a block: its ops and its end, all jump arguments included (`Opt.ReadAt`). -/
def readsOf (b : Blob) : List Nat := (b.body.flatMap aliasReads) ++ finRegs b.fin

/-- What a fold-dead clause gives, per straight: `(order ok, reachable, live, ReadsIn at the live
blocks, ReadsIn at the live blocks with the arguments of feasible jumps only, the reachable blocks
with a bad read, of them the fold-dead ones)`. -/
def foldInfo (strict : Bool) (n : Nat) (l : List (Nat × Blob)) : Bool × Nat × Nat × Bool × Bool × Nat × Nat :=
  let a := mkBlk l
  let R := reach a
  let st := foldRun strict a
  let D := allDefsM a
  let live (o : Nat) : Bool := (st.endF.getD o none).isSome
  let rbs := (blocks a).filter fun (o, _) => R.getD o false
  let bad := rbs.filter fun (_, b) => !(readsOf b).all (regOK n D)
  let feasOK (o : Nat) (b : Blob) : Bool :=
    ((b.body.flatMap aliasReads) ++ finOwn b.fin ++
      (liveJmps (endOf st o) b.fin).flatMap fun j => j.args.filterMap id).all (regOK n D)
  ((topoOrder a).length == rbs.length, rbs.length, (rbs.filter fun (o, _) => live o).length,
    rbs.all (fun (o, b) => !live o || (readsOf b).all (regOK n D)),
    rbs.all (fun (o, b) => !live o || feasOK o b),
    bad.length, (bad.filter fun (o, _) => !live o).length)

/-- The labels of the fold-dead blocks. -/
def foldDead (strict : Bool) (l : List (Nat × Blob)) : List Nat :=
  let a := mkBlk l
  let R := reach a
  let st := foldRun strict a
  (blocks a).filterMap fun (o, _) => if R.getD o false && (st.endF.getD o none).isNone then some o else none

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
    let a' := mkBlk l'
    let R' := reach a'
    let st' := foldRun strict a'
    (true, (foldDead strict l).all (fun o => !R'.getD o false || (st'.endF.getD o none).isNone),
      foldInfo strict n l')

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
fact a parameter takes from the arguments that are there (X10's straight 591, register `r772`). -/

/-- The fold on one straight, the shape of `foldInfo`: `(order ok, reachable, live, ReadsIn at the
live blocks, the same with feasible jump arguments only, bad blocks, of them fold-dead)`. -/
def foldSum (strict : Bool) : List (Nat × Bool × Nat × Nat × Bool × Bool × Nat × Nat) :=
  data.map fun c => let r := foldInfo strict c.nargs c.blks; (c.idx, r)

-- the raw straights: the order covers the reachable blocks, `ReadsIn` outside the fold-dead blocks
-- (all reads, and with feasible jump arguments only) on all 1,076; the straights with a fold-dead
-- block and those with a bad read are the 20 of `RawInvRegCheck` (FINDING 2), every bad block is
-- fold-dead, and there are 55 fold-dead blocks
#guard (let rs := foldSum false
  ((rs.filter fun r => r.2.1).length, (rs.filter fun r => r.2.2.2.2.1).length,
   (rs.filter fun r => r.2.2.2.2.2.1).length,
   (rs.filter fun r => r.2.2.1 != r.2.2.2.1).map (·.1),
   (rs.filter fun r => r.2.2.2.2.2.2.1 != 0).map (·.1),
   (rs.filter fun r => r.2.2.2.2.2.2.1 != r.2.2.2.2.2.2.2).length,
   (rs.map fun r => r.2.2.1 - r.2.2.2.1).foldl (· + ·) 0)) ==
  (1076, 1076, 1076, (fails 12).map (·.idx), (fails 12).map (·.idx), 0, 55)

-- the fold-dead blocks of the 20 (`(index, blocks, labels)`): the blocks with a bad read
#guard ((fails 12).map fun c => (c.idx, c.blks.length, foldDead false c.blks)) ==
  [(107, 195, [206, 220, 238]), (129, 195, [212, 226, 244]), (220, 195, [206, 220, 238]), (332, 88, [71, 86]),
    (340, 175, [174, 188, 198]), (362, 195, [212, 226, 244]), (381, 175, [174, 188, 198]),
    (387, 175, [174, 188, 198]), (531, 123, [96, 110, 120]), (591, 1124, [946, 1078, 1083]), (608, 22, [7]),
    (647, 123, [96, 110, 120]), (707, 195, [212, 226, 244]), (890, 22, [7]), (902, 195, [206, 220, 238]),
    (914, 123, [96, 110, 120]), (955, 123, [96, 110, 120]), (992, 123, [96, 110, 120]),
    (1017, 175, [174, 188, 198]), (1043, 175, [174, 188, 198])]
#guard (fails 12).all fun c => (readsBad c).map (·.1) |>.eraseDups |>.all (foldDead false c.blks).contains

-- `strict`: 332 and 591 need the fact of a parameter whose other arguments are `~`
#guard ((foldSum true).filter fun r => !r.2.2.2.2.1).map (·.1) == [332, 591]

-- AFTER THE MODEL'S STRUCTURAL LOOP: it returns, the fold-dead blocks of the input are gone or
-- fold-dead, the order covers the reachable blocks, `ReadsIn` outside the fold-dead blocks (both
-- forms) on all 1,076; the straights with a bad read or a fold-dead block are the same 20
#guard (let rs := data.map fun c => (c.idx, structInfo false c.nargs c.blks)
  ((rs.filter fun r => r.2.1).length, (rs.filter fun r => r.2.2.1).length, (rs.filter fun r => r.2.2.2.1).length,
   (rs.filter fun r => r.2.2.2.2.2.2.1).length, (rs.filter fun r => r.2.2.2.2.2.2.2.1).length,
   (rs.filter fun r => r.2.2.2.2.2.2.2.2.1 != 0).map (·.1),
   (rs.filter fun r => r.2.2.2.2.1 != r.2.2.2.2.2.1).map (·.1),
   (rs.filter fun r => r.2.2.2.2.2.2.2.2.1 != r.2.2.2.2.2.2.2.2.2).length)) ==
  (1076, 1076, 1076, 1076, 1076, (fails 12).map (·.idx), (fails 12).map (·.idx), 0)

-- the same with `strict`: again 332 and 591
#guard (((fails 12).map fun c => (c.idx, structInfo true c.nargs c.blks)).filter fun r =>
  !(r.2.1 && r.2.2.1 && r.2.2.2.2.2.2.1)).map (·.1) == [332, 591]

-- O4's witnesses: `fold` has the fold-dead block 1 (the one with the undefined argument) and
-- `ReadsIn` outside it; `undef` has none and fails
#guard (foldDead false fold, (foldInfo false 1 fold).2.2.2.1, foldDead false undef, (foldInfo false 1 undef).2.2.2.1) ==
  ([1], true, [], false)

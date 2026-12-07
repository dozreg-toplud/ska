import checks.Ska.RawInvRegGated
import checks.Ska.OptGatedWitness
import checks.Ska.TotInvGenCheck
import checks.Sweep

/-! # How `+alias` drops the blocks that use a register defined nowhere (track X17, TEST ONLY)

On the 1,076 raw straights of the registered corpus 55 reachable blocks in 20 straights read a register
that nothing defines (`RawInvRegCheck`, clause 12; all fold-dead, `RawInvRegFold`).  Each is a KID of
`+fork` (`desk/lib/nock-compilation.hoon` 6075: `o-0-kid` / `o-1-kid`, written by `+fork-need` 6019-6021,
`(emir o-0 ~ ~ %hop args-0 barg)`, which passes the fresh need registers of one side): that side of the
Nock 6 is a crash (`[0 0]` compiles by `+bomb`, 3915 and 6601-6606, to a `%bom` with `*need-lazy`, so
nothing meets the kid's need), and the kid is entered only through the `%brz p` that `+fork` put in
front of it (6131, 6132, 6158), `p` a `+proxy` (5122) of the conditional, after `+to-straight`'s
`unproxy` (6927) the conditional itself or the parameter `+sect` (5784) made for it at an outer join.

**The author's rule** (confirmed 2026-12-06, corrected by the coordinator for nested forks): every read of
a register that may be `~` (a move or a branch test) sits behind a test of the conditional (or its
proxy / join copy) that made it `~`, on the side where it is defined; a tested register is always a
proxy of a fork conditional, never a data proxy (`+kern` 5115); if that proxy may itself be `~`, the
test is itself guarded by the outer test.  Executed here as `forkGate`, over dominance (`q` lies
BEHIND the side `r = v` of a test: some block `L` dominating `q` has the one predecessor `X`, whose
`%brn r` (either side) or `%brz r` (first side) has `L` on its side `v`: the sides where `+alias`
refines, 8443-8466):
* `gatedTest` at every read (`muReads`: the end's test, a `%mov`, another op) of a register `t` that may
  be `~` (`muOf`): `t` is a parameter of a join `J` dominating the read, and the read lies behind the
  side `c = 1 - w` of a test of ONE register `c` at a block `J` dominates, while every `~` edge into `J`
  at `t` leaves a block behind the side `c = w` of a test of `c` (the outer guard of a nested copy is
  the same clause at that copy's own test);
* `condLike` at every tested may-`~` register: a fork conditional (a `%brn` tests it, 4230) or a join
  copy of one;
* `kidGate` (the rule for a register defined nowhere, whose "side where it is defined" is the crashed
  side): every reachable block `B` that reads a register defined nowhere has one predecessor `q`, which
  tests `s` (`%brn` / `%brz`) with `B` on one side only, the side `s = 1 - v`, and either DIRECT: `q`
  lies behind the side `s = v` of a test of `s`, or COPY: `s` is a parameter of a join `J` that
  dominates `q`, every edge into `J` that passes a register `u` there leaves a block behind the side
  `u = v` of a test of `u`, and the test at `q` is gated as in `gatedTest` (when some edge passes `~`).

**Result.**  Raw (immediates put back, `unmug`): `forkGate` holds on all 1,076: 55 blocks read a
register defined nowhere (50 DIRECT in 18 straights, 5 COPY in 332 and 591); 446 tests (all `%brz`)
and 399 moves and other ops read a may-`~` register, all gated; every tested one is a conditional or
its copy.  After the model's structural loop (the input of the first `+alias`): `kidGate` holds on all
1,076 (the same 55 blocks and verdicts), but 295 reads in 6 straights (154, 165, 470, 549, 727, 954;
none has a register defined nowhere) are no longer gated in this form: the loop bypasses empty blocks,
so a join gets its edges straight from the tests (470: the join 385 had one value and one `~` edge,
after the loop five and two).  At the 483 compiles (`TotInvGenCheck.strOf`): `forkGate` holds; two
blocks read a register defined nowhere (set `mean`, records 29 and 35), both DIRECT; 15 moves of a
may-`~` register (set `soft`), all gated.  `forkGate` is FALSE on `witTwo` and `witMix` (O20), raw and
after the loop: their test of the parameter is not gated (and their bad block fails `kidGate`).

Why `kidGate` makes the walk of `+alias` drop `B` (aim 3): DIRECT: the refinement at `L` (8443-8466,
`has-imm`) survives the meets down to `q` (`join-reg` 8876 keeps an equal `has-imm`; in a DAG every
block between `L` and `q` and each of its predecessors is dominated by `L`), so `q`'s test is folded
(8752-8790) and `B` loses its only edge.  COPY: if the walk keeps a value edge into `J`, `+param-info`
(8894) joins the kept arguments, all `v`, the `~` skipped, so `s = v` at `J` and at `q`; if it keeps
none, the kept edges into `J` are `~` edges, all with `c = w`, so `c = w` at `J` and at the guard's
test, which is folded to side `w`, and `q` is not reached.

The coordinator's candidates (2026-12-06): (A) no test of a reachable block reads a may-`~` register
(`testsMu`): FALSE on 11 raw straights (the tests above, which `gatedTest` gates); (B) (B1) every join
parameter is passed `~` on at most one incoming edge (`sigPars`): FALSE on 549 and 954 (5 parameters
with two `~` edges; one guard still covers both, `gatedTest` holds there), and (B2)
every block that reads a register defined nowhere has one predecessor whose test the fold
(`Opt.foldRun false`) decides against it (`b2`, with the fact): true on all.  (A) is false on both
witnesses; (B) is false on `witTwo` (B1) and TRUE on `witMix`.
-/

namespace Formalization
namespace SkaModel
namespace KidGateCheck

open Nock Compiler Compiler.OptDec Opt Comp RawInvRegCheck RawInvRegFold

/-- The predecessors of each block among the reachable blocks, without repeats. -/
def predsA (a : Blk) (R : Array Bool) : Array (List Nat) :=
  (blocks a).foldl (fun pr (q, b) => if R.getD q false then
    (getJmps b.fin).foldl (fun pr j => pr.modify j.there fun l => if l.contains q then l else q :: l) pr
   else pr) (Array.replicate a.size [])

/-- The dominators of each reachable block, as a bit mask, in a topological order (the straights are
acyclic: `RawInvRegCheck.acyclicB`). -/
def domsA (a : Blk) (pr : Array (List Nat)) (order : List Nat) : Array Nat :=
  order.foldl (fun d o =>
    let ps := (pr.getD o []).filter fun p => d.getD p 0 != 0
    let m := match ps with
      | [] => 0
      | p :: qs => qs.foldl (fun m q => m &&& d.getD q 0) (d.getD p 0)
    d.setIfInBounds o (m ||| (1 <<< o))) (Array.replicate a.size 0)

/-- The sides of a test with two different targets: `(register, side, value, +alias refines there)`;
`%brz`'s second side refines only a loobean (`+alias` 8462), so it is not counted as a refinement. -/
def sides : Termin → List (Nat × Nat × Nat × Bool)
  | Termin.brn s z o => if z.there = o.there then [] else [(s, z.there, 0, true), (s, o.there, 1, true)]
  | Termin.brz s z o => if z.there = o.there then [] else [(s, z.there, 0, true), (s, o.there, 1, false)]
  | _ => []

/-- `q` lies behind the side `r = v` of a test: some `L` dominating `q` has the one predecessor `X`,
whose test of `r` has `L` on its side `v`, a side where `+alias` refines. -/
def behind (a : Blk) (pr : Array (List Nat)) (d : Array Nat) (q r v : Nat) : Bool :=
  (List.range a.size).any fun L => (d.getD q 0).testBit L && match pr.getD L [] with
    | [X] => match getB a X with
      | some bX => (sides bX.fin).any fun (r', L', v', ref) => r' == r && L' == L && v' == v && ref
      | none => false
    | _ => false

/-- The edges into `J` at the parameter position `k`: `(source, the register passed or ~)`. -/
def insAt (a : Blk) (pr : Array (List Nat)) (J k : Nat) : List (Nat × Option Nat) :=
  (pr.getD J []).flatMap fun E => match getB a E with
    | some bE => (getJmps bE.fin).filterMap fun j => if j.there == J then some (E, (j.args[k]?).join) else none
    | none => []

/-- The GUARD at `q` of a join `J` whose `~` edges leave the blocks `sig`: `q` lies behind the side
`c = 1 - w` of a test of one register `c` at a block `X` that `J` dominates (`L`, the side, has the one
predecessor `X` and dominates `q`), while every block of `sig` lies behind the side `c = w` of a test
of `c`. -/
def guardOK (a : Blk) (pr : Array (List Nat)) (d : Array Nat) (q J : Nat) (sig : List Nat) : Bool :=
  (List.range a.size).any fun L => (d.getD q 0).testBit L && match pr.getD L [] with
    | [X] => (d.getD X 0).testBit J && match getB a X with
      | some bX => (sides bX.fin).any fun (c, L', u', _) => L' == L && sig.all fun E => behind a pr d E c (1 - u')
      | none => false
    | _ => false

/-- The edges into `J` at the position of its parameter `s`: `(edges passing a register, ~ edges)`. -/
def splitIns (a : Blk) (pr : Array (List Nat)) (J s : Nat) : Option (List (Nat × Nat) × List Nat) :=
  (getB a J).bind fun bJ => (bJ.par.findIdx? (· == s)).map fun k =>
    let ins := insAt a pr J k
    (ins.filterMap fun (E, u) => u.map (E, ·), ins.filterMap fun (E, u) => if u.isNone then some E else none)

/-- COPY at `q` (testing the parameter `s` of `J`, decided by `s = v`); `kidAt` asks `J ≠ 0` (the
entry has no edge in, track O25: `Opt.KidCopy`). -/
def copyOK (a : Blk) (pr : Array (List Nat)) (d : Array Nat) (q s v J : Nat) : Bool :=
  match splitIns a pr J s with
  | none => false
  | some (vals, sig) => vals.all (fun (E, u) => behind a pr d E u v) && (sig.isEmpty || guardOK a pr d q J sig)

/-- The verdict at a block `B` that reads a register defined nowhere: `0` fails, `1` DIRECT, `2` COPY. -/
def kidAt (a : Blk) (pr : Array (List Nat)) (d : Array Nat) (B : Nat) : Nat :=
  match pr.getD B [] with
  | [q] => match getB a q with
    | none => 0
    | some bq => match (sides bq.fin).filter (·.2.1 == B) with
      | [(s, _, dv, _)] =>
        let v := 1 - dv
        if behind a pr d q s v then 1
        else if (List.range a.size).any (fun J => J != 0 && (d.getD q 0).testBit J && copyOK a pr d q s v J) then 2
        else 0
      | _ => 0
  | _ => 0

/-- The reachable blocks that read a register defined nowhere (nor an argument below `n`). -/
def badBlocks (n : Nat) (a : Blk) (R : Array Bool) : List Nat :=
  let D := allDefsM a
  (blocks a).filterMap fun (o, b) => if R.getD o false && !(readsOf b).all (regOK n D) then some o else none

/-- **`KidGate`** on one straight: `(bad block, verdict)` for each block that reads a register defined
nowhere. -/
def kidGate (n : Nat) (l : List (Nat × Blob)) : List (Nat × Nat) :=
  let a := mkBlk l
  let R := reach a
  let bad := badBlocks n a R
  if bad.isEmpty then [] else
  let pr := predsA a R
  let d := domsA a pr (topoOrder a)
  bad.map fun B => (B, kidAt a pr d B)

def kidGateB (n : Nat) (l : List (Nat × Blob)) : Bool := (kidGate n l).all (·.2 != 0)

/-! ## The coordinator's candidates -/

/-- The registers an end tests. -/
def testRegs : Termin → List Nat
  | Termin.brn s _ _ | Termin.brz s _ _ | Termin.clq s _ _ | Termin.lti _ s _ _ => [s]
  | Termin.eqq l r _ _ => [l, r]
  | _ => []

/-- (A) the tests of reachable blocks that read a may-undefined register (`muOf`, O17):
`(block, register)`. -/
def testsMu (l : List (Nat × Blob)) : List (Nat × Nat) :=
  let M := (muOf (⟨l⟩ : LM Blob)).map (·.1)
  if M.isEmpty then [] else
  let a := mkBlk l
  let R := reach a
  (blocks a).flatMap fun (o, b) => if R.getD o false then ((testRegs b.fin).filter M.contains).map (o, ·) else []

/-- (B1) the join parameters with a `~` edge: `(block, position, ~ edges, incoming edges)`, over the
edges from reachable blocks. -/
def sigPars (l : List (Nat × Blob)) : List (Nat × Nat × Nat × Nat) :=
  let a := mkBlk l
  let R := reach a
  let pr := predsA a R
  (blocks a).flatMap fun (o, b) => if !R.getD o false then [] else
    b.par.zipIdx.filterMap fun (_, k) =>
      let ins := insAt a pr o k
      let t := (ins.filter (·.2.isNone)).length
      if t == 0 then none else some (o, k, t, ins.length)

/-- (B2) at a block `B` that reads a register defined nowhere: its one predecessor `q` is fold-live and
its test is decided against `B`: `some (q, s, v)`, the fact `s = v` the fold decides it with. -/
def foldDecided (E : LM Fold.Facts) (a : Blk) (pr : Array (List Nat)) (B : Nat) : Option (Nat × Nat × Nat) :=
  match pr.getD B [] with
  | [q] => match getB a q, HoonMap.get E q with
    | some bq, some F => match bq.fin with
      | Termin.brn s z o | Termin.brz s z o => match Fold.look F s with
        | some 0 => if o.there == B && z.there != B then some (q, s, 0) else none
        | some 1 => if z.there == B && o.there != B then some (q, s, 1) else none
        | _ => none
      | _ => none
    | _, _ => none
  | _ => none

def b2 (n : Nat) (l : List (Nat × Blob)) : List (Nat × Option (Nat × Nat × Nat)) :=
  let a := mkBlk l
  let R := reach a
  let bad := badBlocks n a R
  if bad.isEmpty then [] else
  let pr := predsA a R
  let E := (defRun false l).2
  bad.map fun B => (B, foldDecided E a pr B)

/-- (A') a test at `o` of a register `t` that may be `~`, GATED: `t` is a parameter of a join `J` that
dominates `o`, some edge into `J` passes `~` at `t`, and `o` has the GUARD of `J` (`guardOK`). -/
def gatedTest (a : Blk) (pr : Array (List Nat)) (d : Array Nat) (o t : Nat) : Bool :=
  (List.range a.size).any fun J => (d.getD o 0).testBit J && match splitIns a pr J t with
    | some (_, sig) => !sig.isEmpty && guardOK a pr d o J sig
    | none => false

/-- (A') the sites of (A) that are not GATED. -/
def testsUngated (l : List (Nat × Blob)) : List (Nat × Nat) :=
  let ts := testsMu l
  if ts.isEmpty then [] else
  let a := mkBlk l
  let R := reach a
  let pr := predsA a R
  let d := domsA a pr (topoOrder a)
  ts.filter fun (o, t) => !gatedTest a pr d o t

/-- The reads of a may-`~` register at reachable blocks: `(block, register, kind)`, kind `0` the end's
test, `1` a `%mov`, `2` another op (`Gate.realReads`); jump arguments are not reads here (`+sect` passes
an inner join copy on to the outer join unguarded, 5839). -/
def muReads (l : List (Nat × Blob)) : List (Nat × Nat × Nat) :=
  let M := (muOf (⟨l⟩ : LM Blob)).map (·.1)
  if M.isEmpty then [] else
  let a := mkBlk l
  let R := reach a
  (blocks a).flatMap fun (o, b) => if R.getD o false then
    ((testRegs b.fin).filter M.contains).map (o, ·, 0) ++
    ((b.body.filterMap fun p => match p with | Pole.mov s _ => some s | _ => none).filter M.contains).map (o, ·, 1) ++
    ((b.body.flatMap Gate.realReads).filter M.contains).map (o, ·, 2)
  else []

/-- `s` is a fork conditional (a reachable `%brn s`: the test of `r-cond`, 4230) or a join copy of one
(a parameter whose value edges all pass such registers), within `f` joins. -/
def condLike (a : Blk) (R : Array Bool) (pr : Array (List Nat)) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, s =>
    (blocks a).any (fun (o, b) => R.getD o false && match b.fin with | Termin.brn s' _ _ => s' == s | _ => false) ||
    (blocks a).any fun (J, _) => R.getD J false && match splitIns a pr J s with
      | some (vals, _) => !vals.isEmpty && vals.all fun (_, u) => condLike a R pr f u
      | none => false

/-- The reads of may-`~` registers on one straight: `[tests, moves and other ops, reads not gated
(`gatedTest`, every kind), tested registers that are not `condLike` within 12 joins]`. -/
def readSum (l : List (Nat × Blob)) : List Nat :=
  let rs := muReads l
  if rs.isEmpty then [0, 0, 0, 0] else
  let a := mkBlk l
  let R := reach a
  let pr := predsA a R
  let d := domsA a pr (topoOrder a)
  [(rs.filter (·.2.2 == 0)).length, (rs.filter (·.2.2 != 0)).length,
    (rs.filter fun (o, t, _) => !gatedTest a pr d o t).length,
    (rs.filter fun (_, t, k) => k == 0 && !condLike a R pr 12 t).length]

/-- **The candidate fact** (the author's corrected sentence): every read of a may-`~` register (a test, a
move, another op) is GATED, every tested may-`~` register is a fork conditional or its join copy, and
every block that reads a register defined nowhere passes `kidGate`. -/
def forkGate (n : Nat) (l : List (Nat × Blob)) : Bool :=
  kidGateB n l && match readSum l with
    | [_, _, 0, 0] => true
    | _ => false

/-- All of it on one straight: `[bad blocks, KidGate fails, DIRECT, COPY, (A) sites, (A') sites not
gated, (B1) parameters with two or more ~ edges, (B2) fails]`. -/
def summary (n : Nat) (l : List (Nat × Blob)) : List Nat :=
  let k := kidGate n l
  [k.length, (k.filter (·.2 == 0)).length, (k.filter (·.2 == 1)).length, (k.filter (·.2 == 2)).length,
    (testsMu l).length, (testsUngated l).length, ((sigPars l).filter (·.2.2.1 > 1)).length,
    ((b2 n l).filter (·.2.isNone)).length]

/-- Per column (of `k`): the sum, and the indices where it is not zero. -/
def tally (k : Nat) (rs : List (Nat × List Nat)) : Nat × List (Nat × List Nat) :=
  (rs.length, (List.range k).map fun i =>
    ((rs.map fun r => r.2.getD i 0).sum, (rs.filter fun r => r.2.getD i 0 != 0).map (·.1)))

/-- At the compiles of one set of `TotInvGenCheck` (the straight `finPes` returns, `strOf`): the
straights, and the summaries that are not all zero. -/
def compTally (f : Nat → List (Nat × Blob) → List Nat) (rs : List Formalization.SkaModel.SccLoop.HintRegData.RegRec)
    (env : Formalization.SkaModel.SccLoop.HintRegData.RegRec → SccLoop.RealData.DoneRec → SccLoop.RealCheck.Dec → CallEnv)
    (snd : Nomm → NeedOrd → Bool) : Nat × List (Nat × List Nat) :=
  let xs := (List.range rs.length).filterMap fun i =>
    (Raw.TotInvGenCheck.strOf rs env snd i).map fun (l, n) => (i, f n l)
  (xs.length, xs.filter fun r => r.2.any (· != 0))

/-! ## The slices the trimmed guards of the `Kid*` files keep (track O50g, README Gaps 36)

The full sweeps over the 1,076 raw straights live in `tools/sweeps/<Name>.lean` (one per guard file); the guard
files evaluate the same expressions on these slices. -/

/-- Every 20th raw straight (`Formalization.Sweep.stride`). -/
def data20 : List Case := Formalization.Sweep.stride 20 data

/-- The straights the values of this file's guards name (`l20`, the (A) and (B1) columns, the reads), but `954`
(3 s for `summary`, 42 s for the structural loop). -/
def gateNamed : List Nat := [96, 100, 107, 116, 129, 141, 154, 165, 220, 242, 268, 332, 340, 362, 381, 387, 397, 470,
  502, 531, 549, 550, 591, 608, 647, 698, 707, 727, 747, 867, 890, 902, 914, 955, 984, 992, 1017, 1043]

/-- Every 20th raw straight and the named ones (89). -/
def dataG : List Case := (data.zipIdx.filter fun (c, i) => i % 20 == 0 || gateNamed.contains c.idx).map (·.1)

/-- `dataG` without `549`, where the model's structural loop alone takes 6 s (88). -/
def dataGs : List Case := dataG.filter fun c => c.idx != 549

end KidGateCheck
end SkaModel
end Formalization

open Formalization SkaModel RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck

/-- The 20 straights with a block that reads a register defined nowhere, and the 18 of them where
every such block is DIRECT. -/
def l20 : List Nat := [107, 129, 220, 332, 340, 362, 381, 387, 531, 591, 608, 647, 707, 890, 902, 914, 955, 992, 1017, 1043]
def l18 : List Nat := [107, 129, 220, 340, 362, 381, 387, 531, 608, 647, 707, 890, 902, 914, 955, 992, 1017, 1043]

-- THE CHECK on the 1,076 raw straights (immediates put back).  Columns of `summary`: blocks that read
-- a register defined nowhere, `kidGate` fails, DIRECT, COPY, (A) tests of a may-`~` register,
-- `gatedTest` fails, (B1) parameters with two `~` edges, (B2) fails.  On all 1,076: `(1076, [(55, l20), (0, []),
-- (50, l18), (5, [332, 591]), (446, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727, 954]), (0, []), (5, [549, 954]),
-- (0, [])])` (this guard and the four below on all 1,076: the full sweeps `tools/sweeps/KidGateCheck.lean`, re-run
-- 2026-12-07: same); here the slice `dataG` (every 20th straight and the named ones, without `954`)
#guard tally 8 (KidGateCheck.dataG.map fun c => (c.idx, summary c.nargs (unmug c.blks))) ==
  (89, [(55, l20), (0, []), (50, l18), (5, [332, 591]), (138, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727]), (0, []), (4, [549]), (0, [])])

-- the blocks `kidGate` judges are the fold-dead blocks of `RawInvRegFold` (the data as it is)
#guard (fails 12).all fun c => (kidGate c.nargs c.blks).map (·.1) == foldDead false c.blks

-- after the model's structural loop (the input of the first `+alias`): `kidGate` on all 1,076, the
-- same 55 blocks and verdicts; `gatedTest` fails at 256 tests in 6 straights, none with a register
-- defined nowhere: `(1076, [(55, l20), (0, []), (50, l18), (5, [332, 591]), (378, [141, 154, 165, 268, 332, 470, 549,
-- 591, 698, 727, 954]), (256, [154, 165, 470, 549, 727, 954]), (50, [154, 165, 470, 549, 591, 727, 954]), (0, [])])`;
-- here the slice `dataGs` (`dataG` without `549`)
#guard tally 8 (dataGs.map fun c => (c.idx, match structOut (unmug c.blks) with
  | some l' => summary c.nargs l'
  | none => [1, 1, 1, 1, 1, 1, 1, 1])) ==
  (88, [(55, l20), (0, []), (50, l18), (5, [332, 591]), (62, [141, 154, 165, 268, 332, 470, 591, 698, 727]),
    (30, [154, 165, 470, 727]), (28, [154, 165, 470, 591, 727]), (0, [])])

-- O20's witnesses, raw and after the loop: `kidGate` fails at the bad block, (A) and `gatedTest` fail
-- at the test of the parameter; (B1) fails on `witTwo` only; (B2) holds on both
#guard ([(OptGatedWitness.witTwo, 2), (OptGatedWitness.witMix, 2)] : List (List (Nat × Blob) × Nat)).map
    (fun (l, n) => (kidGate n l, testsUngated l, summary n l, (structOut l).map (summary n))) ==
  [([(9, 0)], [(7, 6)], [1, 1, 0, 0, 1, 1, 1, 0], some [1, 1, 0, 0, 1, 1, 1, 0]),
   ([(7, 0)], [(5, 8)], [1, 1, 0, 0, 1, 1, 0, 0], some [1, 1, 0, 0, 1, 1, 0, 0])]

-- the 483 compiles (the straight `finPes` returns): all zero but two DIRECT blocks in the set `mean`
#guard compTally summary Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd == (257, [])
#guard compTally summary Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd == (171, [])
#guard compTally summary Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM == (55, [(29, [1, 0, 1, 0, 0, 0, 0, 0]), (35, [1, 0, 1, 0, 0, 0, 0, 0])])

-- THE READS of may-`~` registers (the corrected sentence), raw: 446 tests (all `%brz`, the fork's
-- test), 399 moves and other ops, ALL gated; every tested register is a fork conditional or its join
-- copy (within 12 joins): `(1076, [(446, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727, 954]), (399, [96, 100, 116,
-- 141, 154, 165, 242, 332, 397, 470, 502, 549, 550, 591, 727, 747, 867, 954, 984]), (0, []), (0, [])])`; here `dataG`
#guard tally 4 (KidGateCheck.dataG.map fun c => (c.idx, readSum (unmug c.blks))) ==
  (89, [(138, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727]), (75, [96, 100, 116, 141, 154, 165, 242, 332, 397, 470, 502, 549, 550, 591, 727, 747, 867, 984]), (0, []), (0, [])])

-- `forkGate` on all 1,076 raw straights (the full sweep); here `dataGs`
#guard (dataGs.filter fun c => !forkGate c.nargs (unmug c.blks)).isEmpty

-- after the structural loop: 295 reads not gated, in 6 straights with no register defined nowhere (on all 1,076:
-- `(1076, [(378, ..), (399, ..), (295, [154, 165, 470, 549, 727, 954]), (0, [])])`, the full sweep); here `dataGs`
#guard tally 4 (dataGs.map fun c => (c.idx, match structOut (unmug c.blks) with
  | some l' => readSum l'
  | none => [1, 1, 1, 1])) ==
  (88, [(62, [141, 154, 165, 268, 332, 470, 591, 698, 727]), (53, [96, 100, 116, 141, 154, 165, 242, 332, 397, 470, 502, 550, 591, 727, 747, 867, 984]), (48, [154, 165, 470, 727]), (0, [])])

-- the witnesses, raw and after the loop: the one read (the test of the parameter) is not gated
#guard ([OptGatedWitness.witTwo, OptGatedWitness.witMix] : List (List (Nat × Blob))).map
    (fun l => (readSum l, (structOut l).map readSum, forkGate 2 l)) ==
  [([1, 0, 1, 0], some [1, 0, 1, 0], false), ([1, 0, 1, 0], some [1, 0, 1, 0], false)]

-- the 483 compiles: 15 moves of a may-`~` register in 9 compiles of the set `soft`, all gated
#guard compTally (fun _ l => readSum l) Formalization.SkaModel.SccLoop.HintRegCheck.regs
    Formalization.SkaModel.SccLoop.HintRegCheck.envG Formalization.SkaModel.SccLoop.HintRegCheck.snd == (257, [])
#guard compTally (fun _ l => readSum l) Formalization.SkaModel.SccLoop.HintSoftCheck.regs
    Formalization.SkaModel.SccLoop.HintSoftCheck.envG Formalization.SkaModel.SccLoop.HintSoftCheck.snd ==
  (171, [(15, [0, 2, 0, 0]), (52, [0, 2, 0, 0]), (64, [0, 1, 0, 0]), (84, [0, 2, 0, 0]), (91, [0, 1, 0, 0]),
    (104, [0, 2, 0, 0]), (107, [0, 2, 0, 0]), (121, [0, 1, 0, 0]), (136, [0, 2, 0, 0])])
#guard compTally (fun _ l => readSum l) Formalization.SkaModel.SccLoop.HintSoftCheck.regsM
    Formalization.SkaModel.SccLoop.HintSoftCheck.envM Formalization.SkaModel.SccLoop.HintSoftCheck.sndM == (55, [])

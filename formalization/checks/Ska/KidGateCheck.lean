import checks.Ska.RawInvRegGated
import checks.Ska.OptGatedWitness
import checks.Ska.TotInvGenCheck

/-! # How `+alias` drops the blocks that use a register defined nowhere (track X17, TEST ONLY)

On the 1,076 raw straights of the registered corpus 55 reachable blocks in 20 straights read a register
that nothing defines (`RawInvRegCheck`, clause 12; all fold-dead, `RawInvRegFold`).  Each is a KID of
`+fork` (`desk/lib/nock-compilation.hoon` 6075: `o-0-kid` / `o-1-kid`, written by `+fork-need` 6019-6021,
`(emir o-0 ~ ~ %hop args-0 barg)`, which passes the fresh need registers of one side): that side of the
Nock 6 is a crash (`[0 0]` compiles by `+bomb`, 3915 and 6601-6606, to a `%bom` with `*need-lazy`, so
nothing meets the kid's need), and the kid is entered only through the `%brz p` that `+fork` put in
front of it (6131, 6132, 6158), `p` a `+proxy` (5122) of the conditional, after `+to-straight`'s
`unproxy` (6927) the conditional itself or the parameter `+sect` (5784) made for it at an outer join.

**The author's sentence** (confirmed 2026-12-06): "a register that may be `~` is read only behind a test
of the conditional that made it `~`, on the side where it is defined; the tested register is always the
conditional or its copy, never a register that may itself be `~`".  Executed here as `forkGate`, two
clauses over dominance (`q` lies BEHIND the side `r = v` of a test: some block `L` dominating `q` has
the one predecessor `X`, whose `%brn r` (either side) or `%brz r` (first side) has `L` on its side `v`,
the sides where `+alias` refines, 8443-8466):
* `gatedTest` (the sentence for registers that may be `~`; `testsUngated` lists the failures): every
  test of a reachable block that reads a register `t` that may be `~` (`muOf`) lies behind the side
  `c = 1 - w` of a test of ONE register `c` at a block that `t`'s join `J` dominates, while every `~`
  edge into `J` at `t` leaves a block that lies behind the side `c = w` of a test of `c`;
* `kidGate` (the sentence for a register defined nowhere, whose "side where it is defined" is the
  crashed side): every reachable block `B` that reads a register defined nowhere has one predecessor
  `q`, which tests `s` (`%brn` / `%brz`) with `B` on one side only, the side `s = 1 - v`, and either
  DIRECT: `q` lies behind the side `s = v` of a test of `s`, or COPY: `s` is a parameter of a join `J`
  that dominates `q`, every edge into `J` that passes a register `u` there leaves a block behind the
  side `u = v` of a test of `u`, and the test at `q` is gated as in `gatedTest` (when some edge passes
  `~`).

**Result.**  Raw (immediates put back, `unmug`): `kidGate` holds on all 1,076 (55 blocks, 50 DIRECT in
18 straights, 5 COPY in 332 and 591), `gatedTest` on all 1,076 (446 tests of a may-`~` register in 11
straights, all gated).  After the model's structural loop (the input of the first `+alias`): `kidGate`
on all 1,076 (the same 55 blocks and verdicts), `gatedTest` fails at 256 tests in 6 straights (154,
165, 470, 549, 727, 954; none has a register defined nowhere).  At the 483 compiles
(`TotInvGenCheck.strOf`): both hold; two blocks read a register defined nowhere (set `mean`, records 29
and 35), both DIRECT; no test reads a may-`~` register.  Both clauses are FALSE on `witTwo` and
`witMix` (O20), raw and after the loop.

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

/-- COPY at `q` (testing the parameter `s` of `J`, decided by `s = v`). -/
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
        else if (List.range a.size).any (fun J => (d.getD q 0).testBit J && copyOK a pr d q s v J) then 2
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

/-- **The candidate fact** (the author's sentence, both clauses). -/
def forkGate (n : Nat) (l : List (Nat × Blob)) : Bool := kidGateB n l && (testsUngated l).isEmpty

/-- All of it on one straight: `[bad blocks, KidGate fails, DIRECT, COPY, (A) sites, (A') sites not
gated, (B1) parameters with two or more ~ edges, (B2) fails]`. -/
def summary (n : Nat) (l : List (Nat × Blob)) : List Nat :=
  let k := kidGate n l
  [k.length, (k.filter (·.2 == 0)).length, (k.filter (·.2 == 1)).length, (k.filter (·.2 == 2)).length,
    (testsMu l).length, (testsUngated l).length, ((sigPars l).filter (·.2.2.1 > 1)).length,
    ((b2 n l).filter (·.2.isNone)).length]

/-- Per column of `summary`: the sum, and the indices where it is not zero. -/
def tally (rs : List (Nat × List Nat)) : Nat × List (Nat × List Nat) :=
  (rs.length, (List.range 8).map fun i =>
    ((rs.map fun r => r.2.getD i 0).sum, (rs.filter fun r => r.2.getD i 0 != 0).map (·.1)))

/-- At the compiles of one set of `TotInvGenCheck` (the straight `finPes` returns, `strOf`): the
straights, and the summaries that are not all zero. -/
def compTally (rs : List Formalization.SkaModel.SccLoop.HintRegData.RegRec)
    (env : Formalization.SkaModel.SccLoop.HintRegData.RegRec → SccLoop.RealData.DoneRec → SccLoop.RealCheck.Dec → CallEnv)
    (snd : Nomm → NeedOrd → Bool) : Nat × List (Nat × List Nat) :=
  let xs := (List.range rs.length).filterMap fun i =>
    (Raw.TotInvGenCheck.strOf rs env snd i).map fun (l, n) => (i, summary n l)
  (xs.length, xs.filter fun r => r.2.any (· != 0))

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
-- `gatedTest` fails, (B1) parameters with two `~` edges, (B2) fails
#guard tally (data.map fun c => (c.idx, summary c.nargs (unmug c.blks))) ==
  (1076, [(55, l20), (0, []), (50, l18), (5, [332, 591]), (446, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727, 954]), (0, []), (5, [549, 954]), (0, [])])

-- `forkGate` on all 1,076 raw straights
#guard (data.filter fun c => !forkGate c.nargs (unmug c.blks)).isEmpty

-- the blocks `kidGate` judges are the fold-dead blocks of `RawInvRegFold` (the data as it is)
#guard (fails 12).all fun c => (kidGate c.nargs c.blks).map (·.1) == foldDead false c.blks

-- after the model's structural loop (the input of the first `+alias`): `kidGate` on all 1,076, the
-- same 55 blocks and verdicts; `gatedTest` fails at 256 tests in 6 straights, none with a register
-- defined nowhere
#guard tally (data.map fun c => (c.idx, match structOut (unmug c.blks) with
  | some l' => summary c.nargs l'
  | none => [1, 1, 1, 1, 1, 1, 1, 1])) ==
  (1076, [(55, l20), (0, []), (50, l18), (5, [332, 591]), (378, [141, 154, 165, 268, 332, 470, 549, 591, 698, 727, 954]),
    (256, [154, 165, 470, 549, 727, 954]), (50, [154, 165, 470, 549, 591, 727, 954]), (0, [])])

-- O20's witnesses, raw and after the loop: `kidGate` fails at the bad block, (A) and `gatedTest` fail
-- at the test of the parameter; (B1) fails on `witTwo` only; (B2) holds on both
#guard ([(OptGatedWitness.witTwo, 2), (OptGatedWitness.witMix, 2)] : List (List (Nat × Blob) × Nat)).map
    (fun (l, n) => (kidGate n l, testsUngated l, summary n l, (structOut l).map (summary n))) ==
  [([(9, 0)], [(7, 6)], [1, 1, 0, 0, 1, 1, 1, 0], some [1, 1, 0, 0, 1, 1, 1, 0]),
   ([(7, 0)], [(5, 8)], [1, 1, 0, 0, 1, 1, 0, 0], some [1, 1, 0, 0, 1, 1, 0, 0])]

-- the 483 compiles (the straight `finPes` returns): all zero but two DIRECT blocks in the set `mean`
#guard compTally Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd == (257, [])
#guard compTally Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd == (171, [])
#guard compTally Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM == (55, [(29, [1, 0, 1, 0, 0, 0, 0, 0]), (35, [1, 0, 1, 0, 0, 0, 0, 0])])

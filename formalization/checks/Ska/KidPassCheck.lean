import checks.Ska.KidSrcCheck
import checks.Ska.OptGatedWitness

/-! # A pass invariant of the structural loop between X17's raw rule and `+alias` (track O31, TEST ONLY)

`Opt.KidGate` (`lemmas/Ska/OptKidGate.lean`, `KidSrcCheck`'s Bools): every reachable block that reads a
register defined nowhere is dominated by a DIRECT or COPY kid of some level, whose `Src` facts are
`Behind`, the copy through `%mov`, or the meet at a join.  Here those Bools after EVERY pass of every
round of the model's `structLoop` (`trace`: the raw blocks, then `+remove-hops`,
`+remove-useless-branching`, `+remove-empty-middle`, round after round).  Findings:

* **The meet only at joins whose edges carry arguments** (`argsIn`) holds after every pass on `witHop`,
  `witRub`, `witGuard`, `witOpen` and the 1,076 raw straights (7,628 block maps, 535 (bad block, map)
  pairs, level `1`), is false raw on `witMid`, but is NOT a pass invariant: **`witSkip`** (every `TotInv`
  clause; X17's rule false) holds raw and fails after the first `+remove-empty-middle`, and `+alias` then
  keeps its bad block.  `+remove-useless-branching` empties the join's own test (equal sides), the join's
  parameter is read nowhere, `+remove-empty-middle` bypasses the join and then its empty sources.
* **X17's rule is not enough** (`witTwoSig`, also run on the REAL compiler, `tools/hoon/kiddeep.hoon`):
  every `TotInv` clause and X17's `forkGate` hold raw (the twins `33`, `34` are COPY kids of the join
  `30`, whose parameter takes `~` on TWO edges `10`, `20`, behind `0 = 0` at two different tests); the
  loop merges the twins, empties and bypasses the join and the `~` sources, so the guard `31` takes its
  edges from the two tests; `+alias` meets them, keeps the kid, which passes `99` (defined nowhere), and
  the model's `+optimize` does not return (the pill's crashes).  With ONE `~` edge (`witOne`) `+alias`
  drops the kid and `+optimize` returns.  The five COPY kids of the corpus have one `~` edge (`copySig`).
* **The output form needs excluded edges** (`witOne`): after the loop the guard `31` has two
  predecessors, the test `0` (side `0 = 0`) and the test `12` whose edge `+alias` folds away (`12` knows
  `1 = 0`, the edge is on the side `1 = 1`); `+alias` refines at the one KEPT predecessor (R1), while
  every `KidGate` form (any meet) fails.
* **The candidate** (`levelsE mkOne 1`): `Src` and the kids read the predecessors through the edges of
  the level below that are not excluded (out of a block of a lower level, or on the side of a test
  whose register the source knows to be the other value, `exAt`), the meet only through ONE such edge,
  COPY with at most one `~` edge.  Kept by every pass on `witHop`, `witRub`, `witGuard`, `witOpen`,
  `witOne`; false raw on `witMid`, `witSkip`, `witTwoSig`.  NOT kept on the corpus: straight 591's COPY
  kid `1078` gets a second `~` edge from the first `+remove-empty-middle` on (`diag591`), so the bound
  must be on where the `~` sources' facts come from (one refinement), not on their number.
-/

namespace Formalization
namespace SkaModel
namespace KidPassCheck

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck

/-- The block maps after each pass of each round of `structLoop` (`Opt.structLoop`, the same steps;
a pass that fails ends the list with its name and `-none`). -/
def traceGo (fuel : Nat) : Nat → LM Blob → List Nat → LM (List Nat) → List (String × LM Blob) →
    List (String × LM Blob)
  | 0, _, _, _, acc => acc ++ [("fuel-none", HoonMap.empty)]
  | n + 1, bl, topo, rev, acc =>
    match removeHops fuel bl rev topo with
    | none => acc ++ [("hops-none", HoonMap.empty)]
    | some r1 => match removeUselessBranching r1.2 with
      | none => acc ++ [("rub-none", HoonMap.empty)]
      | some r2 => match removeEmptyMiddle fuel r2.2 with
        | none => acc ++ [("mid-none", HoonMap.empty)]
        | some r3 =>
          let acc := acc ++ [("hops", r1.2), ("rub", r2.2), ("mid", r3.2)]
          if !(r1.1 || r2.1 || r3.1) then acc else
          match bbTopo fuel r3.2 with
          | none => acc ++ [("topo-none", HoonMap.empty)]
          | some topo' => traceGo fuel n r3.2 topo' (revCfg r3.2 topo') acc

/-- The raw blocks and the blocks after every pass (fuel as `structOut`). -/
def trace (l : List (Nat × Blob)) : List (String × List (Nat × Blob)) :=
  let bl : LM Blob := ⟨l⟩
  let fuel := l.length + 10
  match bbTopo fuel bl with
  | none => [("topo-none", [])]
  | some t0 => (("raw", bl) :: traceGo fuel fuel bl t0 (revCfg bl t0) []).map fun (s, m) => (s, OptRingCheck.norm m)

/-- Per bad block: `(B, the first level ≤ kmax with a verdict, the verdict)` (`0, 0`: none). -/
def levels (mk : Ctx → Nat → Bool) (kmax n : Nat) (l : List (Nat × Blob)) : List (Nat × Nat × Nat) :=
  let c := mkCtx l
  let bad := badBlocks n c.a (reach c.a)
  if bad.isEmpty then [] else
  let go (B : Nat) : Nat × Nat := (List.range kmax).foldl (fun acc k =>
    if acc.2 != 0 then acc else
    let dk := deadArr mk c k
    (k + 1, ((c.dl.getD B []).map fun K => kidV mk c dk K B).foldl max 0)) (0, 0)
  bad.map fun B => let r := go B; (B, if r.2 == 0 then 0 else r.1, r.2)

def holds (mk : Ctx → Nat → Bool) (n : Nat) (l : List (Nat × Blob)) : Bool := (levels mk 3 n l).all (·.2.2 != 0)

/-- Per pass: `(pass, does the invariant hold, the highest level used)`. -/
def perPass (mk : Ctx → Nat → Bool) (n : Nat) (l : List (Nat × Blob)) : List (String × Bool × Nat) :=
  (trace l).map fun (s, l') => let r := levels mk 3 n l'
    (s, r.all (·.2.2 != 0), r.foldl (fun m x => max m x.2.1) 0)

-- the four witnesses with `TotInv` and X17's raw form: the invariant after every pass
#guard [(witHop, 1), (witRub, 2), (witGuard, 2), (witOpen, 2)].map (fun (l, n) => perPass argsIn n l) ==
  [[("raw", true, 1), ("hops", true, 1), ("rub", true, 1), ("mid", true, 1), ("hops", true, 1),
    ("rub", true, 1), ("mid", true, 1)],
   [("raw", true, 1), ("hops", true, 1), ("rub", true, 1), ("mid", true, 1), ("hops", true, 1),
    ("rub", true, 1), ("mid", true, 1), ("hops", true, 1), ("rub", true, 1), ("mid", true, 1)],
   [("raw", true, 1), ("hops", true, 1), ("rub", true, 1), ("mid", true, 1), ("hops", true, 1),
    ("rub", true, 1), ("mid", true, 1), ("hops", true, 1), ("rub", true, 1), ("mid", true, 1)],
   [("raw", true, 1), ("hops", true, 1), ("rub", true, 2), ("mid", true, 2), ("hops", true, 1 + 1),
    ("rub", true, 2), ("mid", true, 2)]]
-- `witOpen` needs the meet from `+remove-useless-branching` on (no meet: false there)
#guard (perPass (fun _ _ => false) 2 witOpen).map (·.2.1) == [true, true, false, false, false, false, false]
-- `witMid`: the invariant is FALSE raw (X17's form too); track O29's form holds raw and fails after
-- the first `+remove-empty-middle`
#guard (perPass argsIn 2 witMid).map (·.2.1) == List.replicate 7 false
#guard (perPass meetAny 2 witMid).map (·.2.1) == [true, true, true, false, false, false, false]
#guard kidGateB 2 witMid == false

/-- **`witSkip`**: a meet at the join `30` (edges with arguments, from `10` and `12`, each behind
`0 = 0` at its own test) whose own test has equal sides `60`, `61`. -/
def witSkip : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 1 1 2⟩), (1, ⟨[], [], brn 0 10 3⟩), (2, ⟨[], [], brn 0 12 4⟩),
   (3, ⟨[], [], Termin.don 0⟩), (4, ⟨[], [], Termin.don 0⟩),
   (10, ⟨[], [], hop [none] 30⟩), (12, ⟨[], [], hop [some 1] 30⟩),
   (30, ⟨[5], [], brz 0 60 61⟩), (60, ⟨[], [], hop [] 50⟩), (61, ⟨[], [], hop [] 50⟩),
   (50, ⟨[], [], brn 0 51 52⟩), (51, ⟨[], [], Termin.don 0⟩), (52, ⟨[], [], Termin.don 99⟩)]

/-- **`witOne`**: COPY twins `33`, `34` (they pass `99` to the join `50`, as `+fork`'s kids pass their
need registers) under the guard `31` of the join `30`, whose one `~` edge `10` lies behind `0 = 0`
and whose value edge `15` is dead; the join's own test of `1` has equal sides `60`, `61`. -/
def witOne : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 10 11⟩), (10, ⟨[], [], hop [none] 30⟩), (11, ⟨[], [], brn 1 12 13⟩),
   (12, ⟨[], [], brn 1 14 15⟩), (13, ⟨[], [], Termin.don 1⟩), (14, ⟨[], [], Termin.don 0⟩),
   (15, ⟨[], [], hop [some 1] 30⟩),
   (30, ⟨[5], [], brz 1 60 61⟩), (60, ⟨[], [], hop [] 31⟩), (61, ⟨[], [], hop [] 31⟩),
   (31, ⟨[], [], brn 0 40 32⟩), (40, ⟨[], [], hop [some 0] 50⟩), (32, ⟨[], [], brz 5 33 34⟩),
   (33, ⟨[], [], hop [some 99] 50⟩), (34, ⟨[], [], hop [some 99] 50⟩), (50, ⟨[8], [], Termin.don 8⟩)]

/-- **`witTwoSig`**: `witOne` with TWO `~` edges into the join (`10`, `20`, behind `0 = 0` at the two
tests `1`, `2` of `0`) and the dead value edge `16`. -/
def witTwoSig : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 1 1 2⟩), (1, ⟨[], [], brn 0 10 3⟩), (2, ⟨[], [], brn 0 20 4⟩),
   (3, ⟨[], [], brn 1 5 16⟩), (5, ⟨[], [], Termin.don 0⟩), (4, ⟨[], [], Termin.don 0⟩),
   (16, ⟨[], [], hop [some 1] 30⟩),
   (10, ⟨[], [], hop [none] 30⟩), (20, ⟨[], [], hop [none] 30⟩),
   (30, ⟨[7], [], brz 1 60 61⟩), (60, ⟨[], [], hop [] 31⟩), (61, ⟨[], [], hop [] 31⟩),
   (31, ⟨[], [], brn 0 40 32⟩), (40, ⟨[], [], hop [some 0] 50⟩), (32, ⟨[], [], brz 7 33 34⟩),
   (33, ⟨[], [], hop [some 99] 50⟩), (34, ⟨[], [], hop [some 99] 50⟩), (50, ⟨[8], [], Termin.don 8⟩)]

/-- `(the clauses, X17's forkGate, X17's kidGate, +alias drops after the loop, +optimize returns)`. -/
def witInfo (l : List (Nat × Blob)) : List Bool × Bool × List (Nat × Nat) × Bool × Bool :=
  (clauses 2 l, forkGate 2 l, kidGate 2 l, aliasReads 2 l, (OptRingCheck.run 2 l).isSome)

-- `witSkip`: X17's rule FALSE raw; the invariant holds raw (the meet at `30`, edges with arguments),
-- `+remove-useless-branching` empties the join, `+remove-empty-middle` bypasses it and the meet is lost:
-- `+alias` keeps the bad block.  `witOne`: X17's rule raw, `+alias` drops the bad block after the loop,
-- `+optimize` returns, but EVERY form fails after the loop.  `witTwoSig`: X17's rule raw, `+alias` keeps
-- the bad block and `+optimize` does NOT return (the pill's crashes too: `tools/hoon/kiddeep.hoon`)
#guard [witSkip, witOne, witTwoSig].map witInfo ==
  [(List.replicate 12 true ++ [false], false, [(52, 0)], false, true),
   (List.replicate 12 true ++ [false], true, [(33, 2), (34, 2)], true, true),
   (List.replicate 12 true ++ [false], true, [(33, 2), (34, 2)], false, false)]
#guard [witSkip, witOne, witTwoSig].map (fun l => ((perPass argsIn 2 l).map (·.2.1), (perPass meetAny 2 l).map (·.2.1))) ==
  [([true, true, true, false, false, false, false, false, false, false],
    [true, true, true, true, true, true, false, false, false, false]),
   ([true, true, true, false, false, false, false, false, false, false],
    [true, true, true, true, true, true, false, false, false, false]),
   ([true, true, true, false, false, false, false, false, false, false],
    [true, true, true, true, true, true, false, false, false, false])]
-- `witTwoSig` after the loop: the join `30`, its sides and the `~` sources are bypassed; the guard `31`
-- takes its edges from the tests `1` and `2` of `0`
#guard (trace witTwoSig).getLast?.map (fun p => p.2.map (·.1)) == some [0, 1, 2, 3, 4, 5, 31, 33, 40, 50]

/-! ## The form that every pass keeps on the witnesses: edges a source's own test excludes, the meet
through ONE live edge, at most one `~` edge at a COPY join -/

/-- The context with only the predecessors whose edge `ex` does not exclude (the edges `+alias` keeps). -/
def liveCtx (c : Ctx) (ex : Nat → Nat → Bool) : Ctx :=
  { c with pr := (List.range c.a.size).toArray.map fun Y => (c.pr.getD Y []).filter fun P => !ex P Y }

def noDead (c : Ctx) : Array Bool := Array.replicate c.a.size false

/-- The meet only through ONE live edge (in a `liveCtx`: one predecessor left). -/
def mkOne (c : Ctx) (J : Nat) : Bool := (c.pr.getD J []).length == 1

/-- **The excluded edges of level `k`**: out of a block dominated by a kid of level `k`, or on the side
of a test whose register its source knows to be the other value (under level `k - 1`; `+alias` folds
that test, R4). -/
def exAt (mk : Ctx → Nat → Bool) (sm : Nat) (c : Ctx) : Nat → (Nat → Nat → Bool)
  | 0 => fun _ _ => false
  | k + 1 =>
    let ck := liveCtx c (exAt mk sm c k)
    let dead : Array Bool := (List.range c.a.size).toArray.map fun G =>
      (c.dl.getD G []).any fun K => kidV mk ck (noDead c) K G sm != 0
    fun P Y => dead.getD P false || match getB c.a P with
      | some bP => match (sides bP.fin).filter (·.2.1 == Y) with
        | [(r, _, d, _)] => knowAt mk ck (noDead c) P r (1 - d)
        | _ => false
      | none => false

/-- Per bad block: `(B, the first level ≤ kmax with a verdict, the verdict)`; `Src` and the kids read the
predecessors through the edges of the level below (`R1` at the one KEPT predecessor). -/
def levelsE (mk : Ctx → Nat → Bool) (sm kmax n : Nat) (l : List (Nat × Blob)) : List (Nat × Nat × Nat) :=
  let c := mkCtx l
  let bad := badBlocks n c.a (reach c.a)
  if bad.isEmpty then [] else
  let go (B : Nat) : Nat × Nat := (List.range kmax).foldl (fun acc k =>
    if acc.2 != 0 then acc else
    let ck := liveCtx c (exAt mk sm c k)
    (k + 1, ((c.dl.getD B []).map fun K => kidV mk ck (noDead c) K B sm).foldl max 0)) (0, 0)
  bad.map fun B => let r := go B; (B, if r.2 == 0 then 0 else r.1, r.2)

/-- Per pass: `(does the form hold, the highest level used)`. -/
def perPassE (mk : Ctx → Nat → Bool) (sm n : Nat) (l : List (Nat × Blob)) : List (Bool × Nat) :=
  (trace l).map fun (_, l') => let r := levelsE mk sm 3 n l'
    (r.all (·.2.2 != 0), r.foldl (fun m x => max m x.2.1) 0)

def wits8 : List (List (Nat × Blob) × Nat) :=
  [(witHop, 1), (witRub, 2), (witGuard, 2), (witOpen, 2), (witMid, 2), (witSkip, 2), (witOne, 2), (witTwoSig, 2)]

-- **The candidate** (`mkOne`, one `~` edge): kept by every pass on `witHop`, `witRub`, `witGuard`,
-- `witOpen`, `witOne` (level 2 from `+remove-useless-branching` on), FALSE raw on `witMid`, `witSkip`
-- (X17's rule false) and `witTwoSig` (two `~` edges into the COPY join)
#guard wits8.map (fun (l, n) => perPassE mkOne 1 n l) ==
  [List.replicate 7 (true, 1), List.replicate 10 (true, 1), List.replicate 10 (true, 1),
   [(true, 1), (true, 1)] ++ List.replicate 5 (true, 2), List.replicate 7 (false, 0), List.replicate 10 (false, 0),
   [(true, 1), (true, 1)] ++ List.replicate 8 (true, 2), List.replicate 10 (false, 0)]
-- with every meet and any number of `~` edges, the three hold raw and fail later (`+alias` keeps them)
#guard [(witMid, 2), (witSkip, 2), (witTwoSig, 2)].map (fun (l, n) => (perPassE meetAny 9 n l).map (·.1)) ==
  [[true, true, true, false, false, false, false],
   [true, true, true, true, true, true, false, false, false, false],
   [true, true, true, true, true, true, false, false, false, false]]
/-- At each COPY kid of a raw straight (X17's `kidAt` verdict `2`): `(straight, kid, the numbers of `~`
edges into the joins that make it COPY)`. -/
def copySig : List (Nat × Nat × List Nat) :=
  data.foldl (fun acc cs =>
    let l := unmug cs.blks
    let a := mkBlk l
    let R := reach a
    let pr := predsA a R
    let d := domsA a pr (topoOrder a)
    acc ++ ((kidGate cs.nargs l).filter (·.2 == 2)).map fun (B, _) =>
      (cs.idx, B, match pr.getD B [] with
        | [q] => match getB a q with
          | some bq => match (sides bq.fin).filter (·.2.1 == B) with
            | [(s, _, dv, _)] => (List.range a.size).filterMap fun J =>
                if J != 0 && (d.getD q 0).testBit J && copyOK a pr d q s (1 - dv) J then
                  (splitIns a pr J s).map (·.2.length) else none
            | _ => []
          | none => []
        | _ => [])) []

-- the five COPY kids of the corpus have ONE `~` edge into their join
#guard copySig == [(332, 71, [1]), (332, 86, [1]), (591, 946, [1]), (591, 1078, [1]), (591, 1083, [1])]

/-- Straight 591's COPY kid `1078` in the maps `0` to `6`: `(map, the ~ sources of its join, the verdict
with at most one `~` edge, with any number)` (level 1, `argsIn`).  The first `+remove-empty-middle`
bypasses the empty `~` source `1117`, whose two hop predecessors then pass `~` themselves: the bound on
the NUMBER of `~` edges is not kept (the facts of `1139` and `1141` come from one dominating block, those
of `witTwoSig`'s two sources from two different tests). -/
def diag591 : List (Nat × List (List Nat) × Nat × Nat) :=
  match data.find? (·.idx == 591) with
  | none => []
  | some cs =>
    ((trace (unmug cs.blks)).zipIdx.filter fun (_, i) => i ≤ 6).map fun ((_, l), i) =>
      let c := mkCtx l
      let B := 1078
      let q := (c.pr.getD B []).headD 0
      let s := match getB c.a q with
        | some bq => (((sides bq.fin).filter (·.2.1 == B)).headD (0, 0, 0, false)).1
        | none => 0
      (i, (c.dl.getD q []).filterMap (fun J => (splitIns c.a c.pr J s).map (·.2)),
        ((c.dl.getD B []).map fun K => kidV argsIn c (noDead c) K B 1).foldl max 0,
        ((c.dl.getD B []).map fun K => kidV argsIn c (noDead c) K B).foldl max 0)

#guard diag591 == [(0, [[1117]], 2, 2), (1, [[1117]], 2, 2), (2, [[1117]], 2, 2), (3, [[1141, 1139]], 0, 2),
  (4, [[1141, 1139]], 0, 2), (5, [[1141, 1139]], 0, 2), (6, [[1141, 1139]], 0, 2)]

/-- Over the raw straights `xs` (all 1,076 by default): `(straights, block maps, (bad block, map) pairs, highest
level, failures (index, map))`. -/
def corpus (xs : List Case := data) : Nat × Nat × Nat × Nat × List (Nat × Nat) :=
  xs.foldl (fun (ns, nst, nb, ml, fs) c =>
    let tr := trace (unmug c.blks)
    let rs := tr.zipIdx.map fun ((_, l'), i) => (i, levels argsIn 3 c.nargs l')
    (ns + 1, nst + tr.length, nb + (rs.map fun r => r.2.length).foldl (· + ·) 0,
     rs.foldl (fun m r => r.2.foldl (fun m x => max m x.2.1) m) ml,
     fs ++ (rs.filterMap fun r => if r.2.all (·.2.2 != 0) then none else some (c.idx, r.1)))) (0, 0, 0, 0, [])

-- on all 1,076: `(1076, 7628, 535, 1, [])` (the full sweep: `tools/sweeps/KidPassCheck.lean`, re-run 2026-12-07:
-- same); here the slice `data20`
#guard KidPassCheck.corpus data20 == (54, 384, 60, 1, [])

end KidPassCheck
end SkaModel
end Formalization

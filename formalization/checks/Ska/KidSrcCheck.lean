import checks.Ska.KidLoopWitness

/-! # `KidGate` in the `Src` form, executed (track O29, TEST ONLY)

`Opt.Src bl dead q s v` (`lemmas/Ska/OptKidGate.lean`): `+alias` knows `s = v` at `q`: `Behind`, or a
copy `%mov u s` in a reachable block `D` dominating `q` with `Src D u v`, or the MEET at a join
`J ≠ 0` dominating `q` (every edge source of `J` that is not `dead` knows `s = v`, one at least);
`Opt.DeadN bl k`: dominated by a DIRECT or COPY kid whose `Src` facts skip the blocks of level
`k - 1`; `Opt.KidGate`: every bad block has some level.  Here as Bools, over the arrays of
`KidGateCheck` (`knowArr` is `Src` at every block for one `(s, v)`, in a topological order; `kidV` the
verdict at a kid, `1` DIRECT, `2` COPY; `levelV k` the best verdict at a bad block at level `k`).

* `witOpen` (the OPEN case of track O27: the two twins of a test are COPY kids with opposite `v`): the
  raw invariant holds (12 clauses), X17's `kidGate` holds raw; `+remove-useless-branching` and
  `+remove-empty-middle` give the bad block `33` the one predecessor `30`, the join's own test of the
  guard `0`, whose edges come from `10` (behind `0 = 0`) and `15` (a DIRECT kid itself); X17's, O27's
  and the `Src` form without the meet fail there, the meet at level `2` holds; `+alias` drops it.
* `witHop` needs the copy (`Src.mov`, level `1`); `witRub` and `witGuard` the dominated form.
* **`witMid`: the meet is NOT kept by `+remove-empty-middle`**, and the `Src` form of the raw map does
  not make `+alias` drop the bad block after the loop.  Raw: every clause of the invariant, X17's
  `kidGate` fails at the bad block `9` (its predecessor `7`, a join, tests `0`), the `Src` form holds
  at level `1` (the meet at `7`: its edges leave `3` and `5`, each behind `0 = 0`, empty `%hop ~`
  blocks).  The pass skips `3` and `5`: `7`'s edges now leave the tests `1` and `2` themselves; `+alias`
  refines only at a block with ONE kept predecessor (R1), so it knows nothing of `0` at `7`, keeps `9`,
  and `ReadsIn` fails after it.  So the weakened `KidGate` is a fact of the loop's OUTPUT (what `+alias`
  needs), not a raw hypothesis that each pass keeps: a raw hypothesis needs X17's form (no meet).
* The 1,076 raw straights and their outputs of the structural loop: level `1` holds at every one of
  the 55 bad blocks (it is weaker than X17's `kidGate`, which `KidGateCheck` runs there).
-/

namespace Formalization
namespace SkaModel
namespace KidSrcCheck

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness

/-- The context of one straight: blocks, predecessors, dominators (list per block), a topological order. -/
structure Ctx where
  a : Blk
  pr : Array (List Nat)
  dl : Array (List Nat)
  order : List Nat

def mkCtx (l : List (Nat × Blob)) : Ctx :=
  let a := mkBlk l
  let pr := predsA a (reach a)
  let order := topoOrder a
  let d := domsA a pr order
  ⟨a, pr, (List.range a.size).toArray.map fun q => (List.range a.size).filter fun L => (d.getD q 0).testBit L,
   order⟩

/-- `behind`, over the dominator lists. -/
def behindL (c : Ctx) (q r v : Nat) : Bool :=
  (c.dl.getD q []).any fun L => match c.pr.getD L [] with
    | [X] => match getB c.a X with
      | some bX => (sides bX.fin).any fun (r', L', v', ref) => r' == r && L' == L && v' == v && ref
      | none => false
    | _ => false

/-- The joins where `Src` admits a meet (track O31): every join (`meetAny`, the form of track O29), or
only those whose edges all carry arguments (`argsIn`, `Opt.ArgsIn`). -/
def meetAny (_ : Ctx) (_ : Nat) : Bool := true

def argsIn (c : Ctx) (J : Nat) : Bool :=
  (c.pr.getD J []).all fun E => match getB c.a E with
    | some bE => (getJmps bE.fin).all fun j => j.there != J || !j.args.isEmpty
    | none => true

/-- **`Src` at every block** for one `(s, v)`, given the `dead` blocks and the joins `mk` admits for a
meet (fuel: the chain of copies). -/
def knowArr (mk : Ctx → Nat → Bool) (c : Ctx) (dead : Array Bool) : Nat → Nat → Nat → Array Bool
  | 0, _, _ => Array.replicate c.a.size false
  | f + 1, s, v =>
    let movs := (blocks c.a).filterMap fun (D, b) =>
      (b.body.findSome? fun op => match op with
        | Pole.mov u s' => if s' == s then some u else none
        | _ => none).map fun u => (D, knowArr mk c dead f u v)
    c.order.foldl (fun k q =>
      let ds := c.dl.getD q []
      let b := behindL c q s v ||
        movs.any (fun (D, ar) => ds.contains D && ar.getD D false) ||
        ds.any (fun J => J != 0 && mk c J && let ps := c.pr.getD J []
          ps.any (fun E => k.getD E false) && ps.all (fun E => k.getD E false || dead.getD E false))
      k.setIfInBounds q b) (Array.replicate c.a.size false)

def knowAt (mk : Ctx → Nat → Bool) (c : Ctx) (dead : Array Bool) (q s v : Nat) : Bool :=
  (knowArr mk c dead (c.a.size + 1) s v).getD q false

/-- The guard at `G` of the `~` edges `sig` into `J`. -/
def guardV (mk : Ctx → Nat → Bool) (c : Ctx) (dead : Array Bool) (G J : Nat) (sig : List Nat) : Bool :=
  (c.dl.getD G []).any fun L => match c.pr.getD L [] with
    | [X] => (c.dl.getD X []).contains J && match getB c.a X with
      | some bX => (sides bX.fin).any fun (cr, L', u', _) => L' == L && sig.all fun E => knowAt mk c dead E cr (1 - u')
      | none => false
    | _ => false

/-- **The verdict at a kid `K`** (COPY guarded at `G`): `1` DIRECT, `2` COPY, `0` neither (COPY with at
most `sm` `~` edges into the join, track O31). -/
def kidV (mk : Ctx → Nat → Bool) (c : Ctx) (dead : Array Bool) (K G : Nat) (sm : Nat := 1000000) : Nat :=
  match c.pr.getD K [] with
  | [q] => match getB c.a q with
    | none => 0
    | some bq => match (sides bq.fin).filter (·.2.1 == K) with
      | [(s, _, dv, _)] =>
        let v := 1 - dv
        if knowAt mk c dead q s v then 1
        else if (c.dl.getD q []).any (fun J => J != 0 &&
            match splitIns c.a c.pr J s with
            | none => false
            | some (vals, sig) => sig.length ≤ sm && vals.all (fun (E, u) => knowAt mk c dead E u v) &&
                (sig.isEmpty || guardV mk c dead G J sig)) then 2
        else 0
      | _ => 0
  | _ => 0

/-- The blocks of level `k` (`DeadN`). -/
def deadArr (mk : Ctx → Nat → Bool) (c : Ctx) : Nat → Array Bool
  | 0 => Array.replicate c.a.size false
  | k + 1 => let dk := deadArr mk c k
    (List.range c.a.size).toArray.map fun G => (c.dl.getD G []).any fun K => kidV mk c dk K G != 0

/-- At level `k ≥ 1`: `(bad block, best verdict of a kid dominating it)`. -/
def levelV (k n : Nat) (l : List (Nat × Blob)) (mk : Ctx → Nat → Bool := meetAny) : List (Nat × Nat) :=
  let c := mkCtx l
  let bad := badBlocks n c.a (reach c.a)
  if bad.isEmpty then [] else
  let dk := deadArr mk c (k - 1)
  bad.map fun B => (B, ((c.dl.getD B []).map fun K => kidV mk c dk K B).foldl max 0)

/-- **The OPEN case**: the twins `33`, `34` of the test of the join parameter `5` at `32` are COPY kids
with opposite `v` (value edge `15`, behind `1 = 0` and `1 = 1`; `~` edge `10`, guard `32`, the side
`0 = 1` of the join's test). -/
def witOpen : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 10 11⟩), (10, ⟨[], [], hop [none] 30⟩), (11, ⟨[], [], brn 1 12 13⟩),
   (12, ⟨[], [], brn 1 14 15⟩), (13, ⟨[], [], Termin.don 1⟩), (14, ⟨[], [], Termin.don 0⟩),
   (15, ⟨[], [], hop [some 1] 30⟩),
   (30, ⟨[5], [], brn 0 31 32⟩), (31, ⟨[], [], Termin.don 0⟩), (32, ⟨[], [], brz 5 33 34⟩),
   (33, ⟨[], [], Termin.don 99⟩), (34, ⟨[], [], Termin.don 99⟩)]

def ws : List (List (Nat × Blob) × Nat) := wits ++ [(witOpen, 2)]

-- `witOpen`: the raw invariant, X17's `kidGate` raw (both twins COPY); after the loop the bad block
-- `33` has the one predecessor `30`; X17's and O27's forms fail there; `+alias` drops it
#guard clauses 2 witOpen == List.replicate 12 true ++ [false]
#guard kidGate 2 witOpen == [(33, 2), (34, 2)]
#guard (after witOpen).map (·.1) == [0, 10, 11, 12, 13, 14, 15, 30, 31, 33]
#guard (kidGate 2 (after witOpen), kidGateW 2 (after witOpen)) == ([(33, 0)], [(33, 0)])
#guard aliasReads 2 witOpen
-- the `Src` form, raw and after the loop: level 1 (no meet: its `dead` is empty) holds on the three
-- witnesses of O27 (`witHop` by the copy), fails on `witOpen` after the loop; level 2 holds on all
#guard ws.map (fun (l, n) => (levelV 1 n l, levelV 1 n (after l))) ==
  [([(6, 2)], [(6, 1)]), ([(5, 1), (6, 1)], [(9, 1)]), ([(35, 2), (36, 2)], [(34, 2)]),
   ([(33, 2), (34, 2)], [(33, 0)])]
#guard ws.map (fun (l, n) => levelV 2 n (after l)) == [[(6, 1)], [(9, 1)], [(34, 2)], [(33, 1)]]

/-- **`+remove-empty-middle` against the meet**: `7` joins two empty `%hop ~` blocks behind `0 = 0`. -/
def witMid : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 1 1 2⟩), (1, ⟨[], [], brn 0 3 4⟩), (2, ⟨[], [], brn 0 5 6⟩),
   (3, ⟨[], [], hop [] 7⟩), (5, ⟨[], [], hop [] 7⟩), (4, ⟨[], [], Termin.don 1⟩), (6, ⟨[], [], Termin.don 1⟩),
   (7, ⟨[], [], brn 0 8 9⟩), (8, ⟨[], [], Termin.don 0⟩), (9, ⟨[], [], Termin.don 99⟩)]

-- `witMid`: the raw invariant; X17's `kidGate` fails raw, the `Src` form holds raw (level 1, the meet);
-- the loop skips `3` and `5`; after it every level fails, and `+alias` keeps the bad block
#guard clauses 2 witMid == List.replicate 12 true ++ [false]
#guard (kidGate 2 witMid, levelV 1 2 witMid) == ([(9, 0)], [(9, 1)])
#guard (after witMid).map (·.1) == [0, 1, 2, 4, 6, 7, 8, 9]
#guard (levelV 1 2 (after witMid), levelV 3 2 (after witMid), aliasReads 2 witMid) == ([(9, 0)], [(9, 0)], false)

/-- Over the raw straights `xs` (all 1,076 by default) and their outputs of the structural loop: `(bad blocks,
the indices where level 1 fails at one)`. -/
def corpus (raw : Bool) (xs : List Case := data) : Nat × List Nat :=
  let rs := xs.map fun c => (c.idx, if raw then levelV 1 c.nargs (unmug c.blks) else
    match structOut (unmug c.blks) with | some l' => levelV 1 c.nargs l' | none => [(0, 0)])
  ((rs.map fun r => r.2.length).foldl (· + ·) 0, (rs.filter fun r => r.2.any (·.2 == 0)).map (·.1))

-- on all 1,076, raw and after the loop: `(55, [])` both times (the full sweeps: `tools/sweeps/KidSrcCheck.lean`,
-- re-run 2026-12-07: same); here the slice `data20`
#guard corpus true data20 == (6, [])
#guard corpus false data20 == (6, [])

end KidSrcCheck
end SkaModel
end Formalization

import checks.Ska.KidRubWitness

/-! # The pass form with kids that dominate over the KEPT edges (track O40, TEST ONLY)

Track O38 found `PassKeepsKid` false (`witCopyTwin`, `checks/Ska/KidRubWitness.lean`): after
`+remove-useless-branching` the COPY kid `7` dominates the bad block `13` only over the edges the level
keeps.  The redesign (the coordinator's choice of the Prop): in `KidAt` the kid `K` dominates `G` over
the edges the level KEEPS, i.e. every path of blocks from `0` to `G` that avoids the level's excluded
edges passes `K` (a block that no such path reaches is dominated by every block: the walk of `+alias`
drops it anyway).  The rest (`Src`, `Behind`, `KidCopy`, `Guard`) keeps the plain `Dom`.

Executed here as `levelsK`: O33's `levelsG` (`checks/Ska/KidSigCheck.lean`, the mode `2` of the guard,
the meet through one kept edge) whose OUTER dominator lists (the verdict at a bad block, and the dead
blocks of the next level's `ExN`) are `keptDl` of the level's context.  `keptDl` is exact: it follows
the kept predecessors only, and gives every block (`full`) to a block that no kept path reaches.
-/

namespace Formalization
namespace SkaModel
namespace KidKeptCheck

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck
  KidSigCheck KidRubWitness

/-- **The dominators over the kept edges** of a level's context (`c.pr` lists the kept predecessors,
`liveCtx`): per block, the blocks on every kept path from `0`, or every block if no kept path reaches it;
and whether a kept path reaches it. -/
def keptDl (c : Ctx) : Array (List Nat) × Array Bool :=
  let n := c.a.size
  let full := (1 <<< n) - 1
  let (rk, d) := c.order.foldl (fun (st : Array Bool × Array Nat) o =>
    let (rk, d) := st
    if o == 0 then (rk.setIfInBounds 0 true, d.setIfInBounds 0 1) else
    match (c.pr.getD o []).filter fun p => rk.getD p false with
    | [] => (rk, d.setIfInBounds o full)
    | p :: qs => (rk.setIfInBounds o true,
        d.setIfInBounds o (qs.foldl (fun m q => m &&& d.getD q full) (d.getD p full) ||| (1 <<< o))))
    (Array.replicate n false, Array.replicate n full)
  ((List.range n).toArray.map fun q => (List.range n).filter fun L => (d.getD q full).testBit L, rk)

/-- The test ending `P` has two sides whose blobs are equal (what `+remove-useless-branching` collapses
into a `%hop`, possibly to the side the test had decided against: `witMeetTwin`; track O44). -/
def twinAt (a : Blk) (P : Nat) : Bool := match getB a P with
  | some bP => match (sides bP.fin).map (·.2.1) with
    | [y, z] => decide (getB a y = getB a z)
    | _ => false
  | none => false

/-- The COPY core of a kid `K` (track O50k; `Opt.GuardEdge`'s first clauses): `K` has one kept predecessor `q`,
whose test of `s` has `K` on its side `1 - v`, `q` has a dominator `J ≠ 0` with the parameter `s`, and every kept
edge into `J` passing a register there leaves a block that knows it `= v`: `(J, the kept ~ sources)`, if some
kept `~` edge is left (else `K` is a COPY kid, `kidG`). -/
def copyCore (kn : Nat → Nat → Nat → Bool) (c : Ctx) (K : Nat) : Option (Nat × List Nat) :=
  match c.pr.getD K [] with
  | [q] => match getB c.a q with
    | some bq => match (sides bq.fin).filter (·.2.1 == K) with
      | [(s, _, dv, _)] =>
        let v := 1 - dv
        (c.dl.getD q []).findSome? fun J => if J == 0 then none else
          match splitIns c.a c.pr J s with
          | some (vals, sig) => if vals.all (fun (E, u) => kn E u v) && !sig.isEmpty then some (J, sig) else none
          | none => none
      | _ => none
    | none => none
  | _ => none

/-- **The COPY guard as an edge** (track O50k, `Opt.GuardEdge`; O50j's repair, executed in
`scratch-2026-12-08/track-o50j/J.lean`): the side `d` of a test of `r` at `P` into `Y`, when a COPY core `K`
dominates `P` over the kept edges (`dk`), its join `J` dominates `P`, and ONE block dominating every kept `~`
source knows `r = 1 - d` (`guardG`'s mode `2`). -/
def guardEdge (kn : Nat → Nat → Nat → Bool) (c : Ctx) (dk : Array (List Nat)) (P Y : Nat) : Bool :=
  match getB c.a P with
  | some bP => match (sides bP.fin).filter (·.2.1 == Y) with
    | [(r, _, d, _)] => (dk.getD P []).any fun K => match copyCore kn c K with
      | some (J, sig) => (c.dl.getD P []).contains J &&
          (c.dl.getD (sig.headD 0) []).any fun D => sig.all (fun E => (c.dl.getD E []).contains D) && kn D r (1 - d)
      | none => false
    | _ => false
  | none => false

/-- `nextCtx` with the dead blocks of the level dominated over its kept edges.  With `tw` (track O44) a
decided test whose two sides are equal blobs (`twinAt`) excludes no edge.  With `cp` (track O50e) the next
level's knowledge has the COPY decision (`Opt.Src.copy`).  With `ge` (track O50k) the COPY guard as an edge
excludes its edge too (`guardEdge`, `Opt.ExN`'s third clause). -/
def nextCtxK (tw : Bool) (mk : Ctx → Nat → Bool) (gm : Nat) (c ck : Ctx) (kn : Nat → Nat → Nat → Bool)
    (cp : Bool := false) (ge : Bool := false) : Ctx × (Nat → Nat → Nat → Bool) :=
  let dk := (keptDl ck).1
  let dead : Array Bool := (List.range c.a.size).toArray.map fun G =>
    (dk.getD G []).any fun K => kidG kn ck gm K G != 0
  let ex := fun P Y => dead.getD P false || (ge && guardEdge kn ck dk P Y) || (!(tw && twinAt c.a P) && match getB c.a P with
    | some bP => match (sides bP.fin).filter (·.2.1 == Y) with
      | [(r, _, d, _)] => kn P r (1 - d)
      | _ => false
    | none => false)
  let ck' := liveCtx c ex
  let t' := mkTab mk ck' false cp
  (ck', knT t' mk ck' false cp)

/-- `levelsG` over the kept dominators: per bad block `(B, level, verdict, reached by a kept path at
that level)`.  With `pz` (track O48) the verdict is taken at the LAST level only (`kmax`), with the
parameter rule (`knowM`'s `pv`: a `~` argument agrees with every fact) in the knowledge of that level's
context, while the levels' excluded edges come from the old knowledge; a block no kept path reaches
(verdict `3`) and an ORPHAN kid (`4`, every reachable edge into it excluded) count.  The parameter rule's
"some kept edge passes a register" is not antitone in the excluded edges, so a first level's verdict
does not stand: `witTwoSig` holds at level `1` through the edge `16 → 30`, which a later level excludes. -/
def levelsK (tw : Bool) (mk : Ctx → Nat → Bool) (gm kmax n : Nat) (l : List (Nat × Blob)) (pz : Bool := false)
    (cp : Bool := false) : List (Nat × Nat × Nat × Bool) :=
  let c := mkCtx l
  let bad := badBlocks n c.a (reach c.a)
  if bad.isEmpty then [] else
  let R := reach c.a
  let step (st : List (Nat × Nat × Nat × Bool) × Ctx × (Nat → Nat → Nat → Bool)) (k : Nat) :=
    let (res, ck, kn) := st
    if !pz && res.all (·.2.2.1 != 0) then st else
    let (dk, rk) := keptDl ck
    let last := k + 1 == kmax
    let kv := if pz && last then knT (mkTab mk ck true cp) mk ck true cp else kn
    let res' := res.map fun (B, lv, vd, r) => if (!pz && vd != 0) || (pz && !last) then (B, lv, vd, r) else
      let v := if pz && !rk.getD B false then 3 else ((dk.getD B []).map fun K =>
        if pz && K != 0 && R.getD K false && (ck.pr.getD K []).isEmpty then 4 else kidG kv ck gm K B).foldl max 0
      (B, if v == 0 then 0 else k + 1, v, rk.getD B false)
    if k + 1 < kmax && (pz || !res'.all (·.2.2.1 != 0)) then let (ck', kn') := nextCtxK tw mk gm c ck kn cp; (res', ck', kn')
    else (res', ck, kn)
  let t0 := mkTab mk c false cp
  ((List.range kmax).foldl step (bad.map (·, 0, 0, true), c, knT t0 mk c false cp)).1

/-- Per pass: `(holds, highest level, every verdict at a block a kept path reaches)`. -/
def perPassK (tw : Bool) (mk : Ctx → Nat → Bool) (gm n : Nat) (l : List (Nat × Blob)) : List (Bool × Nat × Bool) :=
  (trace l).map fun (_, l') => let r := levelsK tw mk gm 3 n l'
    (r.all (·.2.2.1 != 0), r.foldl (fun m x => max m x.2.1) 0, r.all (·.2.2.2))

/-- `corpusG` on `levelsK`: `(straights, maps, pairs, highest level, failures, verdicts at a block no
kept path reaches)`.  `pz`: `levelsK`'s (track O48). -/
def corpusK (tw : Bool) (gm : Nat) (idxs : List Nat) (pz : Bool := false) :
    Nat × Nat × Nat × Nat × List (Nat × Nat × List Nat) × List (Nat × Nat × Nat) :=
  (data.filter fun c => idxs.isEmpty || idxs.contains c.idx).foldl (fun (ns, nst, nb, ml, fs, vs) c =>
    let tr := trace (unmug c.blks)
    let rs := tr.zipIdx.map fun ((_, l'), i) => (i, levelsK tw mkOne gm 3 c.nargs l' pz)
    (ns + 1, nst + tr.length, nb + (rs.map fun r => r.2.length).foldl (· + ·) 0,
     rs.foldl (fun m r => r.2.foldl (fun m x => max m x.2.1) m) ml,
     fs ++ rs.filterMap (fun r => if r.2.all (·.2.2.1 != 0) then none else
       some (c.idx, r.1, (r.2.filter (·.2.2.1 == 0)).map (·.1))),
     vs ++ rs.flatMap fun r => (r.2.filter (!·.2.2.2)).map fun x => (c.idx, r.1, x.1))) (0, 0, 0, 0, [], [])

/-- The kids of the bad block `B` at level `k` (the level's context `ck`, knowledge `kn`): `(K, verdict)`. -/
def kidsOf (gm : Nat) (ck : Ctx) (kn : Nat → Nat → Nat → Bool) (B : Nat) : List (Nat × Nat) :=
  ((keptDl ck).1.getD B []).filterMap fun K => let v := kidG kn ck gm K B; if v == 0 then none else some (K, v)

/-- The contexts and knowledge of levels `0 .. kmax - 1` (`nextCtxK` iterated). -/
def ctxsK (tw : Bool) (mk : Ctx → Nat → Bool) (gm kmax : Nat) (l : List (Nat × Blob)) (cp : Bool := false)
    (ge : Bool := false) : List (Ctx × (Nat → Nat → Nat → Bool)) :=
  let c := mkCtx l
  ((List.range kmax).foldl (fun (acc : List _ × Ctx × _) _ =>
    let (out, ck, kn) := acc
    let (ck', kn') := nextCtxK tw mk gm c ck kn cp ge
    (out ++ [(ck, kn)], ck', kn')) ([], c, knT (mkTab mk c false cp) mk c false cp)).1

-- `witCopyTwin` (track O38): the kids of `13` per level, raw, after `+remove-hops`, after
-- `+remove-useless-branching`: there the COPY kid `7` dominates `13` over the kept edges of level `1`
#guard ((trace witCopyTwin).take 3).map (fun (_, l') =>
    (ctxsK false mkOne 2 2 l').map fun (ck, kn) => kidsOf 2 ck kn 13) ==
  [[[], [(7, 2), (13, 1)]], [[], [(7, 2), (13, 1)]], [[], [(7, 2)]]]
-- so the form holds after every pass of `witCopyTwin` (O33's `perPassG` fails after the first
-- `+remove-useless-branching`, `checks/Ska/KidRubWitness.lean`)
#guard perPassK false mkOne 2 2 witCopyTwin == List.replicate 10 (true, 2, true)
-- on the eight witnesses it is O33's form (verdicts and levels), and no verdict is vacuous
#guard wits8.all fun (l, n) =>
  (perPassK false mkOne 2 n l).map (fun x => (x.1, x.2.1)) == perPassG mkOne 2 n l && (perPassK false mkOne 2 n l).all (·.2.2)
-- **THE CORPUS, per pass**: it holds after every pass of every round on all 1,076 raw straights (7,628
-- maps, 535 (bad block, map) pairs, level `1` suffices), and every bad block is reached by a kept path
-- (no verdict rests on a vacuous domination; the full sweep: `tools/sweeps/KidKeptCheck.lean`, re-run 2026-12-07:
-- same); here the slice `data20`
#guard corpusK false 2 (data20.map (·.idx)) == (54, 384, 60, 1, [], [])

end KidKeptCheck
end SkaModel
end Formalization

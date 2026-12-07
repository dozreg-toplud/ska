import checks.Ska.KidPassCheck

/-! # The `~` edges of a join parameter, raw and per pass (track O33, TEST ONLY)

**The raw clause** (the coordinator's, from the code: a `~` argument is made only by `+sect`'s lens-hop,
one end of the `%6`'s own join per threaded parameter, and by `+soft-emit`'s `%mean` plain hop): "every
parameter of a join takes `~` on at most one incoming edge".  EXECUTED on the 1,076 raw straights
(`sigs`): 70 joins, 265 parameters with a `~` edge, and the clause is **FALSE at 5 parameters**, four
joins of straight 549 and one of 954, each time the parameter `0` with TWO `~` edges (`twoSig`).  The
place: `+to-straight`'s `+chase`.  A bypassable block (no parameters, no body, a `%hop`) is skipped by
every jump that is not a branch even when its `%hop` passes arguments, so the hop predecessors of an
empty `%hop ~[~] J` take its `~` straight into `J`.  In 954 the two sources `2654`, `2655` are the two
sides of the test `2896`, which hopped to one empty inner join, and in 549 the source `4390` hopped to
the kept `~` source `2982` (kept because four tests branch to it).
**What does hold** (`oneSide`): at every one of the 265 parameters, ONE refining side `L` of one test
dominates every `~` source.  The chased sources are predecessors of the bypassed one, and a `Dom` of a
block other than the block itself dominates its predecessors.  `witTwoSig` (track O31) breaks it,
because its sources `10`, `20` lie behind two different tests; the other witnesses keep it.

**The pass form** (`levelsG mkOne 2`): O31's candidate (`Src` and the kids over the edges of the level
below that are not excluded, `exAt`, the meet through ONE kept edge), with the COPY guard "ONE block
`D` dominating every `~` source knows the guard's value" (`guardG` mode `2`) in place of "at most
one `~` edge, each knows" (mode `1`, O31's `perPassE mkOne 1`; `knowM` memoizes `knowArr` per register,
`nextCtx` is `exAt` on it, and both agree with O31's on the eight witnesses).  For one source the two
modes are the same, because `Src` passes down `Dom`.  It holds after every pass on `witHop`, `witRub`,
`witGuard`, `witOpen` and `witOne`, and is false raw on `witMid`, `witSkip` and `witTwoSig`.  On the
corpus it holds after EVERY pass of every round of all 1,076 raw straights (7,628 maps, 535 (bad block,
map) pairs, level `1`), where mode `1` fails on 591 at the COPY kids `1078` and `1083` (`corpusG`).
-/

namespace Formalization
namespace SkaModel
namespace KidSigCheck

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck
  KidPassCheck

/-! ## The raw clause -/

/-- Per reachable join parameter with a `~` edge: `(J, position, the ~ sources)`. -/
def sigs (l : List (Nat × Blob)) : List (Nat × Nat × List Nat) :=
  let a := mkBlk l
  let R := reach a
  let pr := predsA a R
  (blocks a).flatMap fun (o, b) => if !R.getD o false then [] else
    b.par.zipIdx.filterMap fun (_, k) =>
      let t := (insAt a pr o k).filterMap fun (E, u) => if u.isNone then some E else none
      if t.isEmpty then none else some (o, k, t)

/-- The refining sides `(L, X, register, value)` whose block `L` dominates every `~` source. -/
def oneSide (c : Ctx) (sig : List Nat) : List (Nat × Nat × Nat × Nat) :=
  let common := (c.dl.getD (sig.headD 0) []).filter fun L => sig.all fun E => (c.dl.getD E []).contains L
  common.flatMap fun L => match c.pr.getD L [] with
    | [X] => match getB c.a X with
      | some bX => ((sides bX.fin).filter fun (_, L', _, ref) => L' == L && ref).map fun (r, _, w, _) => (L, X, r, w)
      | none => []
    | _ => []

/-- Over the raw straights: `(straight, J, position, ~ sources, oneSide holds)`. -/
def rawSigs (xs : List Case := data) : List (Nat × Nat × Nat × List Nat × Bool) :=
  xs.flatMap fun cs => let l := unmug cs.blks; let c := mkCtx l
    (sigs l).map fun (J, k, sig) => (cs.idx, J, k, sig, !(oneSide c sig).isEmpty)

/-- The parameters with two `~` edges or more. -/
def twoSig (xs : List Case := data) : List (Nat × Nat × Nat × List Nat) :=
  ((rawSigs xs).filter (·.2.2.2.1.length > 1)).map fun (i, J, k, sig, _) => (i, J, k, sig)

/-- The slice of the two guards below: every 20th raw straight, and `549`, `954` (the five parameters). -/
def dataSig : List Case := (data.zipIdx.filter fun (c, i) => i % 20 == 0 || c.idx == 549 || c.idx == 954).map (·.1)

-- on all 1,076: 70 joins, 265 parameters with a `~` edge, ONE refining side dominates the sources at every one;
-- the raw clause is FALSE at five parameters (all at position `0`) (the full sweeps: `tools/sweeps/KidSigCheck.lean`,
-- re-run 2026-12-07: same).  Here the slice `dataSig`: 17 joins, 61 parameters, the same five
#guard let r := rawSigs dataSig; ((r.map fun x => (x.1, x.2.1)).eraseDups.length, r.length, r.all (·.2.2.2.2)) ==
  (17, 61, true)
#guard twoSig dataSig == [(549, 2983, 0, [4390, 2982]), (549, 3122, 0, [4324, 3121]), (549, 3331, 0, [4258, 3330]),
  (549, 3610, 0, [4192, 3609]), (954, 1390, 0, [2655, 2654])]
/-- Straight `i`'s predecessors of the blocks `os` and the sides of the tests `ts`. -/
def around (i : Nat) (os ts : List Nat) : List (Nat × List Nat) × List (Nat × List (Nat × Nat × Nat × Bool)) :=
  let c := mkCtx ((data.find? (·.idx == i)).map (unmug ·.blks) |>.getD [])
  (os.map fun o => (o, c.pr.getD o []), ts.map fun t => (t, ((getB c.a t).map (sides ·.fin)).getD []))

-- `954`: the two sources are the two sides of ONE test `2896` (a `%brz`); `549`: `4390` and the kept `2982` share
-- the test `4398` (`2982` has four predecessors, all tests)
#guard around 954 [2654, 2655] [2896] ==
  ([(2654, [2896]), (2655, [2896])], [(2896, [(844, 2654, 0, true), (844, 2655, 1, false)])])
#guard (around 549 [4390, 2982] []).1 == [(4390, [4398]), (2982, [4398, 3814, 3469, 3194])]
-- the witnesses: only `witTwoSig` has two `~` sources, and only there no side dominates both
#guard ([witHop, witRub, witGuard, witOpen, witMid, witSkip, witOne, witTwoSig].map fun l =>
    (sigs l).map fun (J, k, sig) => (J, k, sig, !(oneSide (mkCtx l) sig).isEmpty)) ==
  [[], [], [(30, 0, [20], true)], [(30, 0, [10], true)], [], [(30, 0, [10], true)], [(30, 0, [10], true)],
   [(30, 0, [20, 10], false)]]

/-! ## The pass form: O31's candidate with ONE dominating knower at the guard -/

/-- The copies into each register: `(D, u)` for the first `%mov u s` of each block `D` (`knowArr`'s). -/
def movsOf (c : Ctx) : Std.HashMap Nat (List (Nat × Nat)) :=
  (blocks c.a).foldl (fun m (D, b) =>
    (b.body.foldl (fun (seen : List Nat) op => match op with
      | Pole.mov _ s' => if seen.contains s' then seen else s' :: seen
      | _ => seen) []).foldl (fun m s' =>
        match b.body.findSome? (fun op => match op with
          | Pole.mov u s'' => if s'' == s' then some u else none
          | _ => none) with
        | some u => m.insert s' ((D, u) :: m.getD s' [])
        | none => m) m) {}

/-- `(J, k)` per join parameter `s`: `s` is the parameter `k` of the block `J` (track O48). -/
def parsOf (c : Ctx) : Std.HashMap Nat (Nat × Nat) :=
  (blocks c.a).foldl (fun m (J, b) => b.par.zipIdx.foldl (fun m (s, k) => m.insert s (J, k)) m) {}

/-- **`knowArr` memoized per `(s, v)`** (the copies of a register are shared by many registers, and
`knowArr` recomputes them per path of copies; a register in progress reads as unknown).  Track O48: with
`pv` (`parsOf`; `{}` is the old form) also the PARAMETER rule, R3 as `+param-info` makes it: `s` is the
parameter `k` of a join `J ≠ 0` that dominates `q`, some kept edge into `J` passes a register there, and
every one that does leaves a block that knows it `= v`; an edge passing `~` is skipped (`~` is SSA's
undef: it agrees with every fact).  Track O50e: with `cv` (`parsOf`; `{}` the old form) also the COPY decision
(`Opt.Src.copy`): `s` the parameter `k` of a join `J ≠ 0` that dominates `q`, no kept edge into `J` passes `~`
there, every kept one passes a register its source knows `= v`, and SOME edge into `J` (kept or not: `pr0`, all
reachable predecessors) passes a register its source knows `= v`. -/
partial def knowM (mk : Ctx → Nat → Bool) (c : Ctx) (mv : Std.HashMap Nat (List (Nat × Nat)))
    (pv cv : Std.HashMap Nat (Nat × Nat)) (pr0 : Array (List Nat)) (s v : Nat) :
    StateM (Std.HashMap (Nat × Nat) (Array Bool)) (Array Bool) := do
  match (← get)[(s, v)]? with
  | some a => return a
  | none =>
    modify (·.insert (s, v) (Array.replicate c.a.size false))
    let movs ← (mv.getD s []).mapM fun (D, u) => do return (D, ← knowM mk c mv pv cv pr0 u v)
    let parJ ← match pv[s]? with
      | some (J, k) =>
        if J == 0 then pure none else do
        let vals := (insAt c.a c.pr J k).filterMap fun (E, u) => u.map (E, ·)
        if vals.isEmpty then pure none else do
        let oks ← vals.mapM fun (E, u) => do return (← knowM mk c mv pv cv pr0 u v).getD E false
        pure (if oks.all id then some J else none)
      | none => pure none
    let cpJ ← match cv[s]? with
      | some (J, k) =>
        if J == 0 then pure none else do
        let ins := insAt c.a c.pr J k
        if ins.any (·.2.isNone) then pure none else do
        let oks ← ins.mapM fun (E, u) => match u with
          | some u => do return (← knowM mk c mv pv cv pr0 u v).getD E false
          | none => pure false
        if !oks.all id then pure none else do
        let all := (insAt c.a pr0 J k).filterMap fun (E, u) => u.map (E, ·)
        let e0 ← all.anyM fun (E, u) => do return (← knowM mk c mv pv cv pr0 u v).getD E false
        pure (if e0 then some J else none)
      | none => pure none
    let k := c.order.foldl (fun k q =>
      let ds := c.dl.getD q []
      let b := behindL c q s v ||
        movs.any (fun (D, ar) => ds.contains D && ar.getD D false) ||
        ds.any (fun J => J != 0 && mk c J && let ps := c.pr.getD J []
          ps.any (fun E => k.getD E false) && ps.all (fun E => k.getD E false)) ||
        parJ.any (fun J => ds.contains J) || cpJ.any (fun J => ds.contains J)
      k.setIfInBounds q b) (Array.replicate c.a.size false)
    modify (·.insert (s, v) k)
    return k

/-- The arrays of `knowM` for the tested registers and those passed into a tested join parameter.  (A
TABLE, not a closure: a definition whose body is a `fun` is eta-expanded by the compiler, and its
`let`s are then recomputed at every call; so are those of `exAt`.)  `pz` (track O48): the parameter rule;
`cp` (track O50e): the COPY decision. -/
def mkTab (mk : Ctx → Nat → Bool) (c : Ctx) (pz : Bool := false) (cp : Bool := false) :
    Std.HashMap (Nat × Nat) (Array Bool) :=
  let R := reach c.a
  let ts := ((blocks c.a).flatMap fun (o, b) => if R.getD o false then (sides b.fin).map (·.1) else []).eraseDups
  let us := ((blocks c.a).flatMap fun (J, _) => ts.flatMap fun s => match splitIns c.a c.pr J s with
    | some (vals, _) => vals.map (·.2)
    | none => []).eraseDups
  let mv := movsOf c
  let pv := if pz then parsOf c else {}
  let cv := if cp then parsOf c else {}
  let pr0 := predsA c.a R
  ((ts ++ us).eraseDups.foldlM (fun _ r => do
    let _ ← knowM mk c mv pv cv pr0 r 0
    let _ ← knowM mk c mv pv cv pr0 r 1
    return ()) () |>.run {}).2

/-- `knowAt mk c (noDead c) q s v` read from the table (others fall back to `knowAt`; with `pz` or `cp`, to
`knowM` with the parameter rule or the COPY decision). -/
def knT (tab : Std.HashMap (Nat × Nat) (Array Bool)) (mk : Ctx → Nat → Bool) (c : Ctx) (pz cp : Bool)
    (q s v : Nat) : Bool :=
  match tab[(s, v)]? with
  | some a => a.getD q false
  | none => if pz || cp then ((knowM mk c (movsOf c) (if pz then parsOf c else {}) (if cp then parsOf c else {})
      (predsA c.a (reach c.a)) s v).run tab).1.getD q false
    else knowAt mk c (noDead c) q s v

/-- The guard at `G` of the `~` sources `sig` into `J`, mode `gm`: `0` every source knows the guard's
value (`guardV`), `1` the same with at most one source (O31), `2` ONE block dominating every source
knows it. -/
def guardG (kn : Nat → Nat → Nat → Bool) (c : Ctx) (gm G J : Nat) (sig : List Nat) : Bool :=
  (gm != 1 || sig.length ≤ 1) &&
  (c.dl.getD G []).any fun L => match c.pr.getD L [] with
    | [X] => (c.dl.getD X []).contains J && match getB c.a X with
      | some bX => (sides bX.fin).any fun (cr, L', u', _) => L' == L &&
          if gm == 2 then
            (c.dl.getD (sig.headD 0) []).any fun D => sig.all (fun E => (c.dl.getD E []).contains D) && kn D cr (1 - u')
          else sig.all fun E => kn E cr (1 - u')
      | none => false
    | _ => false

/-- `kidV` with the knowledge `kn` and the guard of mode `gm`. -/
def kidG (kn : Nat → Nat → Nat → Bool) (c : Ctx) (gm K G : Nat) : Nat :=
  match c.pr.getD K [] with
  | [q] => match getB c.a q with
    | none => 0
    | some bq => match (sides bq.fin).filter (·.2.1 == K) with
      | [(s, _, dv, _)] =>
        let v := 1 - dv
        if kn q s v then 1
        else if (c.dl.getD q []).any (fun J => J != 0 &&
            match splitIns c.a c.pr J s with
            | none => false
            | some (vals, sig) => vals.all (fun (E, u) => kn E u v) && (sig.isEmpty || guardG kn c gm G J sig)) then 2
        else 0
      | _ => 0
  | _ => 0

/-- From the context of level `k` and its knowledge to level `k + 1`: the edges `exAt` excludes are
those out of a block dominated by a kid of level `k`, and those on the side `d` of a test of `r` whose
source knows `r = 1 - d`. -/
def nextCtx (mk : Ctx → Nat → Bool) (gm : Nat) (c ck : Ctx) (kn : Nat → Nat → Nat → Bool) :
    Ctx × (Nat → Nat → Nat → Bool) :=
  let dead : Array Bool := (List.range c.a.size).toArray.map fun G =>
    (c.dl.getD G []).any fun K => kidG kn ck gm K G != 0
  let ex := fun P Y => dead.getD P false || match getB c.a P with
    | some bP => match (sides bP.fin).filter (·.2.1 == Y) with
      | [(r, _, d, _)] => kn P r (1 - d)
      | _ => false
    | none => false
  let ck' := liveCtx c ex
  let t' := mkTab mk ck'
  (ck', knT t' mk ck' false false)

/-- `levelsE` on `nextCtx`: per bad block `(B, level, verdict)`; a level is built only while some bad
block has no verdict yet. -/
def levelsG (mk : Ctx → Nat → Bool) (gm kmax n : Nat) (l : List (Nat × Blob)) : List (Nat × Nat × Nat) :=
  let c := mkCtx l
  let bad := badBlocks n c.a (reach c.a)
  if bad.isEmpty then [] else
  let step (st : List (Nat × Nat × Nat) × Ctx × (Nat → Nat → Nat → Bool)) (k : Nat) :=
    let (res, ck, kn) := st
    if res.all (·.2.2 != 0) then st else
    let res' := res.map fun (B, lv, vd) => if vd != 0 then (B, lv, vd) else
      let v := ((c.dl.getD B []).map fun K => kidG kn ck gm K B).foldl max 0
      (B, if v == 0 then 0 else k + 1, v)
    if k + 1 < kmax && !res'.all (·.2.2 != 0) then let (ck', kn') := nextCtx mk gm c ck kn; (res', ck', kn')
    else (res', ck, kn)
  let t0 := mkTab mk c
  ((List.range kmax).foldl step (bad.map (·, 0, 0), c, knT t0 mk c false false)).1

def perPassG (mk : Ctx → Nat → Bool) (gm n : Nat) (l : List (Nat × Blob)) : List (Bool × Nat) :=
  (trace l).map fun (_, l') => let r := levelsG mk gm 3 n l'
    (r.all (·.2.2 != 0), r.foldl (fun m x => max m x.2.1) 0)

-- mode `1` is O31's `perPassE mkOne 1` on the eight witnesses (the memo changes nothing)
#guard wits8.all fun (l, n) => perPassG mkOne 1 n l == perPassE mkOne 1 n l
-- mode `2`: after every pass on the five witnesses with X17's rule and one `~` source; FALSE raw on
-- `witMid`, `witSkip` (X17's rule false) and `witTwoSig` (two `~` sources under no common knower)
#guard wits8.map (fun (l, n) => perPassG mkOne 2 n l) ==
  [List.replicate 7 (true, 1), List.replicate 10 (true, 1), List.replicate 10 (true, 1),
   [(true, 1), (true, 1)] ++ List.replicate 5 (true, 2), List.replicate 7 (false, 0), List.replicate 10 (false, 0),
   [(true, 1), (true, 1)] ++ List.replicate 8 (true, 2), List.replicate 10 (false, 0)]

/-- Per pass over the raw straights (`idxs`, or all): `(straights, block maps, (bad block, map) pairs,
highest level, failures (straight, map, the bad blocks without a verdict))`. -/
def corpusG (gm : Nat) (idxs : List Nat) : Nat × Nat × Nat × Nat × List (Nat × Nat × List Nat) :=
  (data.filter fun c => idxs.isEmpty || idxs.contains c.idx).foldl (fun (ns, nst, nb, ml, fs) c =>
    let tr := trace (unmug c.blks)
    let rs := tr.zipIdx.map fun ((_, l'), i) => (i, levelsG mkOne gm 3 c.nargs l')
    (ns + 1, nst + tr.length, nb + (rs.map fun r => r.2.length).foldl (· + ·) 0,
     rs.foldl (fun m r => r.2.foldl (fun m x => max m x.2.1) m) ml,
     fs ++ rs.filterMap fun r => if r.2.all (·.2.2 != 0) then none else
       some (c.idx, r.1, (r.2.filter (·.2.2 == 0)).map (·.1)))) (0, 0, 0, 0, [])

-- **THE CORPUS, per pass**: mode `2` holds after every pass of every round on all 1,076 raw straights
-- (7,628 maps, 535 (bad block, map) pairs, level `1` suffices everywhere; the full sweep:
-- `tools/sweeps/KidSigCheck.lean`, re-run 2026-12-07: same); here the slice `data20`
#guard corpusG 2 (data20.map (·.idx)) == (54, 384, 60, 1, [])
-- O31's mode `1` (at most one `~` source) fails on 591 from the first `+remove-empty-middle` on, at the
-- COPY kids `1078` and `1083` (`diag591`: the bypassed empty `~` source had two hop predecessors)
#guard corpusG 1 [591] == (1, 7, 21, 1, [(591, 3, [1078, 1083]), (591, 4, [1078, 1083]), (591, 5, [1078, 1083]),
  (591, 6, [1078, 1083])])

end KidSigCheck
end SkaModel
end Formalization

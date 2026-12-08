import checks.Glue.BakeDirCheck

/-!
# `DirFragLabs` at hinted `%6` tests (track B17, 2026-12-09): the labels repeat

`+past-fork` (`nock-compilation.hoon`, `++  past-fork`; the model's `pastFork`) wraps, at a hinted
test, each branch `[o laz]` of the fresh fork in the shell `[o [*sure ~ [o laz]~]]`: the label `o` is
the branch's and the bond's under it.  So a member of `DirFrag` with a hinted `%6` test (a direct call
in the test) ends under `%done` with its labels repeated, and the old `DirFragLabs` (without
`sixCold`) was FALSE.  Here, on track B16's harness (`TestNodup.lean`: `[0 a]`, `[1 k]`, the call
`cxY` and calls in cons halves, by cons / `%6` / `%7` / `%10`) with hinted tests added:

* the witness `[6 CALL [0 2] [0 3]]` (at `cxEnv`, and at `cxEnvT` whose callee need `this` makes
  `CalleeNec` hold at every `lib`): labels `[3, 3, 4, 4]`;
* the class split by `sixCold`: the 23,439 cold nomms have their labels apart; of the 21,549 hot ones,
  21,486 repeat a label, and all have their labels apart once the shells' entries (no fork, bonds at
  their own label only, sure need `none`) are left out;
* the ghost-position clause (aim 1 of B17) on the cold class: from 326 `%next` goals (the `%done`
  results of cold nomms with two entries or more), a goal with a root fork at the `consShape` nomms (the
  only ones `shapeOK` code runs there) and a goal without a root fork at every nomm: in all 41,376 runs
  the result's labels are apart and every label of the goal that the result has sits where the goal
  had it (its ancestor labels and its role: a bond, or the yes / no label of a fork beside the other).
  At a goal with a root fork, the 44,688 runs of non-`consShape` nomms (unreachable in `shapeOK` code)
  break it 14,821 times (3,054 repeat, 11,767 move a goal label): B16's `%10` with a hinted `v`.
* the 84 members are all cold.
-/

namespace Formalization.SkaModel.SccLoop.BakeDirHot

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.BakeDirCheck

/-- `PureBut DirCall` at `cxEnv`: the only call is `[2 p [1 k] cxBell]` -/
def pbB : Nomm → Bool
  | .cons p q | .n5 p q | .n7 p q => pbB p && pbB q
  | .n10 _ p q => pbB p && pbB q
  | .n0 _ | .n1 _ => true
  | .n3 p | .n4 p => pbB p
  | .n6 c a b => pbB c && pbB a && pbB b
  | .n2 p (.n1 _) (some (b, none)) => pbB p && decide (b = cxBell)
  | _ => false

def tcb (nm : Nomm) : Bool := tailCallsB cxEnv nm && sixCount nm == 0

/-- `cxEnv` with the callee's need `this` (`split this` never fails: `CalleeNec` at every `lib`). -/
def cxEnvT : CallEnv := { cxEnv with need := fun b => if b = cxBell then some NeedOrd.this else none }

def nd (ls : List Nat) : Bool := ls.eraseDups.length == ls.length

/-- A `+past-fork` shell: no fork, bonds at its own label only, sure need `none`. -/
def shellE (e : Nat × Lazy LS) : Bool :=
  e.2.fork.isEmpty && (e.2.bond.all fun b => b.1 == e.1) && decide (e.2.sure.ned = Need.none)

def runDone (env : CallEnv) (nm : Nomm) : Option (NextL LS × Comp.Gen FM) :=
  runLC (S := LS) (Map := FM) env Option.none nm (CGoalL.done : CGoalL LS) [] (gen0 : Comp.Gen FM)

/-- 0 no run, 1 labels apart, 2 a label repeats but not without the shells, 3 even without them. -/
def wCode (env : CallEnv) (nm : Nomm) : Nat :=
  match runDone env nm with
  | some (nex, _) => if nd ((entries nex.laz).map Prod.fst) then 1
      else if nd (((entries nex.laz).filter fun e => !shellE e).map Prod.fst) then 2 else 3
  | none => 0

def wit : Nomm := Nomm.n6 cxY (Nomm.n0 2) (Nomm.n0 3)

-- the witness: in the class, not `TailCalls` without `%6`, hot; its labels repeat at both envs
#guard (pbB wit, shapeOK wit, tcb wit, Comp.sixCold cxEnv wit, wCode cxEnv wit, wCode cxEnvT wit) =
  (true, true, false, false, 2, 2)
#guard ((runDone cxEnvT wit).map fun x => (entries x.1.laz).map Prod.fst) = some [3, 3, 4, 4]

/-! ## The harness -/

def H0 : List Nomm := [Nomm.n0 2, Nomm.n0 3, Nomm.n0 6, Nomm.n1 (A 0), cxY, Nomm.cons (Nomm.n0 2) cxY,
  Nomm.cons cxY (Nomm.n0 3), Nomm.n7 (Nomm.n0 3) cxY]
def H1 : List Nomm := H0 ++ (H0.flatMap fun a => H0.flatMap fun b =>
  [Nomm.cons a b, Nomm.n6 (Nomm.n0 2) a b, Nomm.n6 cxY a b, Nomm.n7 a b, Nomm.n10 2 a b])
def H2 : List Nomm := ((H1.flatMap fun a => H1.flatMap fun b =>
  [Nomm.n7 a b, Nomm.cons a b, Nomm.n6 (Nomm.n0 3) a b, Nomm.n6 (Nomm.cons (Nomm.n0 2) cxY) a b,
    Nomm.n10 6 a b]).zipIdx.filterMap fun (x, i) => if i % 11 == 0 then some x else none).filter
  fun nm => pbB nm && shapeOK nm && !tcb nm
def HC : List Nomm := (H1 ++ H2).filter fun nm => pbB nm && shapeOK nm && !tcb nm

-- cold: all apart; hot: 21,486 of 21,549 repeat, all apart without the shells
#guard let cold := HC.filter (Comp.sixCold cxEnv)
  let hot := HC.filter fun nm => !Comp.sixCold cxEnv nm
  (cold.length, counts [0, 1, 2, 3] (cold.map (wCode cxEnv)), hot.length, counts [0, 1, 2, 3] (hot.map (wCode cxEnv))) =
  (23439, [0, 23439, 0, 0], 21549, [0, 63, 21486, 0])

/-! ## The ghost positions (aim 1): each label's ancestor labels and role -/

mutual
/-- The entries' labels with their places: the ancestor labels, and `0` (a bond), `1` (a fork's
yes label, beside its no label) or `2` (a fork's no label, beside its yes label). -/
def posL (path : List Nat) : Lazy LS → List (Nat × (List Nat × Nat × Nat))
  | .mk _ f b => posB path b ++ posF path f
def posB (path : List Nat) : List (Nat × Lazy LS) → List (Nat × (List Nat × Nat × Nat))
  | [] => []
  | (o, l) :: r => (o, (path, 0, 0)) :: posL (path ++ [o]) l ++ posB path r
def posF (path : List Nat) : List ((Nat × Lazy LS) × (Nat × Lazy LS)) → List (Nat × (List Nat × Nat × Nat))
  | [] => []
  | ((oy, y), (on, n)) :: r => (oy, (path, 1, on)) :: posL (path ++ [oy]) y ++ (on, (path, 2, oy)) ::
      posL (path ++ [on]) n ++ posF path r
end

/-- The labels of `b` that `a` has sit at the same place. -/
def samePos (a b : Lazy LS) : Bool :=
  (posL [] b).all fun (x, p) => (posL [] a).all fun (x', p') => x != x' || p == p'

def goalsC : List (NextL LS × Comp.Gen FM) := (((HC.filter (Comp.sixCold cxEnv)).filterMap fun x =>
  match runDone cxEnv x with
  | some (nex, g) => if (entries nex.laz).length > 1 then some (nex, g) else none
  | none => none).zipIdx.filterMap fun (x, i) => if i % 60 == 0 then some x else none)
def nmsC : List Nomm := H1.filter fun nm => pbB nm && shapeOK nm && Comp.sixCold cxEnv nm

/-- 0 no run, 1 labels apart and the goal's at their places, 2 a label repeats, 3 a goal label moved -/
def relCode (nm : Nomm) (gx : NextL LS × Comp.Gen FM) : Nat :=
  match runLC (S := LS) (Map := FM) cxEnv Option.none nm (CGoalL.next gx.1.laz gx.1.th) [] gx.2 with
  | some (nex, _) => if !nd ((entries nex.laz).map Prod.fst) then 2 else if samePos gx.1.laz nex.laz then 1 else 3
  | none => 0

-- 326 goals (196 with a root fork, 191 with a root bond), 264 nomms (36 of `consShape`)
#guard (goalsC.length, (goalsC.filter fun x => !x.1.laz.fork.isEmpty).length,
  (goalsC.filter fun x => !x.1.laz.bond.isEmpty).length, nmsC.length, (nmsC.filter consShape).length) =
  (326, 196, 191, 264, 36)
-- where `shapeOK` code runs: all hold
#guard (let r := goalsC.flatMap fun gx => if gx.1.laz.fork.isEmpty then nmsC.map (relCode · gx)
    else (nmsC.filter consShape).map (relCode · gx)
  (r.length, counts [0, 1, 2, 3] r)) = (41376, [0, 41376, 0, 0])
-- a root-forked goal at a non-`consShape` nomm (unreachable): it breaks
#guard (let r := goalsC.flatMap fun gx => if gx.1.laz.fork.isEmpty then []
    else (nmsC.filter fun nm => !consShape nm).map (relCode · gx)
  (r.length, counts [0, 1, 2, 3] r)) = (44688, [0, 29867, 3054, 11767])

/-! ## The shape inside calls (track B18)

`shapeOK` stops at a call (`[2 p q]` is `true`) and its `noSix` does not count a call's `%6`.  So in
a call's subject, or under a call in `q` of `[7 p q]`, a root fork reaches a hinted `p` that is not of
`consShape`: `+past` parks the fork under a fresh bond, the half that keeps it in place meets the
parked one at `+copy`, and the labels repeat.  `Comp.shapeDeep` (`shapeOK` at every depth, counting
the calls' `%6`) leaves them out; the 84 members have it. -/

def callB (p : Nomm) : Nomm := Nomm.n2 p (Nomm.n1 cxFol) (some (cxBell, none))
def lvB : List Nomm := [Nomm.n0 1, Nomm.n0 2, Nomm.n0 3, cxY]
def sixB : List Nomm := lvB.flatMap fun a => lvB.map fun b => Nomm.n6 (Nomm.n0 2) a b
def zB : List Nomm := (lvB.flatMap fun a => lvB.flatMap fun b => [Nomm.cons a b, Nomm.n10 2 a b, Nomm.n10 6 a b]) ++
  ((lvB.flatMap fun a => lvB.flatMap fun b => [Nomm.cons a b, Nomm.n10 2 a b]).flatMap fun c =>
     lvB.flatMap fun d => [Nomm.cons c d, Nomm.cons d c, Nomm.n10 2 c d, Nomm.n10 2 d c])
/-- `[2 [7 z s] [1 k] bl]` and `[7 z [2 s [1 k] bl]]` for a cold `%6` `s` and a hinted `z`. -/
def inCall : List Nomm := sixB.flatMap fun s => zB.flatMap fun z => [callB (Nomm.n7 z s), Nomm.n7 z (callB s)]
def oldCls (nm : Nomm) : Bool := pbB nm && shapeOK nm && Comp.sixCold cxEnvT nm && !tcb nm

def wCall : Nomm := callB (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 1) cxY) (Nomm.n0 1)) (Nomm.n6 (Nomm.n0 2) (Nomm.n0 2) (Nomm.n0 3)))
def wSeven : Nomm := Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 1) cxY) (Nomm.n0 1)) (callB (Nomm.n6 (Nomm.n0 2) (Nomm.n0 2) (Nomm.n0 3)))

-- the witnesses: in the old class (`shapeOK`), not `shapeDeep`, their labels repeat
#guard ([wCall, wSeven].map fun nm => (oldCls nm, Comp.shapeDeep nm, wCode cxEnvT nm)) = [(true, false, 2), (true, false, 2)]
#guard ([wCall, wSeven].map fun nm => (runDone cxEnvT nm).map fun x => (entries x.1.laz).map Prod.fst) =
  [some [12, 5, 6, 10, 5, 6], some [13, 5, 6, 11, 5, 6]]
-- all 17,920 in the old class: 2,862 repeat (1,764 even without shells); 2,016 have `shapeDeep`, all apart
#guard let r := inCall.filter oldCls
  let d := r.filter Comp.shapeDeep
  (inCall.length, r.length, counts [0, 1, 2, 3] (r.map (wCode cxEnvT)), d.length, counts [0, 1, 2, 3] (d.map (wCode cxEnvT))) =
  (17920, 17920, [0, 15058, 1098, 1764], 2016, [0, 2016, 0, 0])
-- the members have `shapeDeep`
#guard ((memberEnvs.filter fun (_, nm) => Comp.shapeDeep nm).length, memberEnvs.length) = (84, 84)

/-! ## The members are cold -/

#guard ((memberEnvs.filter fun (e, nm) => Comp.sixCold e nm).length, memberEnvs.length) = (84, 84)
/-! ## Track B19: do the shells add nothing to `+coerce-lazy`? Not always (the route of `DirFragHot`)

`deshell l`: every `+past-fork` shell entry (`shellE`) replaced by its one bond's tree, at the same
label.  The route of `DirFragHot` (B17 7.2): the d = true top over the labels apart WITHOUT the
shells, IF `+coerce-lazy` of a result and of its `deshell` left the same blocks (a shell's
sure need is `none`; but its locals are NOT always empty).  TESTED at every fourth hot nomm of
the harness: the labels of `deshell` of the result are apart with the jump not among them, and
`+coerce-lazy` (at `this` and at a pair, `Cape.no`) leaves the same registers, labels and blocks at 5,350
and 5,366 of the 5,388, NOT at the others: there a shell has looks (`lok`), which `+coerce-lazy` serves
into the label's block beside the inner tree's ops.  So the route needs the top over a label shared
by a shell and its inner tree (both coerced into one block), not `deshell` alone. -/

instance : Inhabited (Lazy LS) := ⟨Lazy.ofSure Sure.bunt⟩

mutual
partial def deshell : Lazy LS → Lazy LS
  | Lazy.mk s f b => Lazy.mk s (f.map fun ((oy, y), (on, n)) => ((oy, unShell oy y), (on, unShell on n)))
      (b.map fun (o, l) => (o, unShell o l))

partial def unShell (o : Nat) (l : Lazy LS) : Lazy LS :=
  if shellE (o, l) then (match l.bond with | [(_, inner)] => unShell o inner | _ => deshell l) else deshell l
end

/-- `+coerce-lazy` of the tree `l` after the run, at the order `ord`: registers, labels, blocks. -/
def coOut (nex : NextL LS) (g1 : Comp.Gen FM) (ord : NeedOrd) (l : Lazy LS) :
    Option (Nat × Nat × List (Nat × Option Blob)) :=
  (needOrdAllocRegs ord g1).bind fun (nedF, g2) =>
    (coerceLazyL nedF Cape.no nex.th.there l g2).map fun (_, g3) =>
      (g3.re, g3.bo, (g3.blocks.ks.eraseDups.mergeSort fun a b => decide (a ≤ b)).map fun k => (k, g3.blocks.f k))

/-- At a nomm: 0 no run, 1 `deshell`'s labels apart and the jump not among them, 2 not; and
whether `+coerce-lazy` agrees at `this` and at a pair. -/
def dsCode (nm : Nomm) : Nat × Bool × Bool :=
  match runDone cxEnv nm with
  | none => (0, false, false)
  | some (nex, g1) =>
    let ls := (entries (deshell nex.laz)).map Prod.fst
    let pr := NeedOrd.pair NeedOrd.this NeedOrd.this
    (if nd ls && !ls.contains nex.th.there then 1 else 2,
      coOut nex g1 NeedOrd.this nex.laz == coOut nex g1 NeedOrd.this (deshell nex.laz),
      coOut nex g1 pr nex.laz == coOut nex g1 pr (deshell nex.laz))

def hotS : List Nomm :=
  ((HC.filter fun nm => !Comp.sixCold cxEnv nm).zipIdx.filterMap fun (x, i) => if i % 4 == 0 then some x else none)

-- the witness: shells `3`, `4` around the branches; without them `[3, 4]`, and `+coerce-lazy` agrees
#guard ((runDone cxEnv wit).map fun x => (entries (deshell x.1.laz)).map Prod.fst, dsCode wit) =
  (some [3, 4], 1, true, true)
-- 5,388 hot nomms: `deshell`'s labels all apart (jump not among them); `+coerce-lazy` DIFFERS at 38 (at
-- `this`) and 22 (at the pair): a shell's sure need is `none` but its locals are not always empty
#guard let r := hotS.map dsCode
  (hotS.length, counts [0, 1, 2] (r.map (·.1)), (r.filter (·.2.1)).length, (r.filter (·.2.2)).length) =
  (5388, [0, 5388, 0], 5350, 5366)
-- every disagreement has a shell with locals (the first: the shell at `3` looks at `2`)
#guard (hotS.filter fun nm => !(dsCode nm).2.1).all fun nm => ((runDone cxEnv nm).map fun x =>
  (entries x.1.laz).any fun e => shellE e && !(HoonSet.toList e.2.sure.lok).isEmpty) == some true

/-! ## Track B20: the top per label (the route of `DirFragHot`)

The clause the proof takes (`Comp.coerceLazyL_spec`, `Comp.finishTopF_genB`): `+coerce-lazy` puts in
front of each label's block one piece of ops per entry at that label (the last coerced first), each
filling its own entry's sure need (a shell's piece checks the shell's looks), and the pieces' fills
compose when the registers of the entries at one label are apart (`LabDisj`, which `RunOKGD` has).
TESTED here: `LabDisj` at every hot nomm of the harness, and at every fourth (`hotS`, at `this` and
at a pair) the jump at no label, the entries' registers distinct and below `re`, and the pieces: the
coercion one entry at a time keeps each block's parameters and end, puts ops in front of its body,
and leaves the blocks `coerceLazyL` leaves. -/

/-- `LabDisj`: the entries at one label have pairwise apart registers. -/
def labDisjB : List (Nat × Lazy LS) → Bool
  | [] => true
  | e :: rest => (rest.all fun e' => e.1 != e'.1 ||
      (flattenNeed e.2.sure.ned).all fun r => !(flattenNeed e'.2.sure.ned).contains r) && labDisjB rest

/-- The coercion one entry at a time: each step keeps the block's parameters and end and puts ops in
front of its body; the pieces, with their labels. -/
def stepAll (nedF : Need) : List (Nat × Lazy LS) → Comp.Gen FM → List (Nat × List Pole) →
    Option (Comp.Gen FM × List (Nat × List Pole))
  | [], g, acc => some (g, acc)
  | (o, l) :: rest, g, acc =>
    match coerceLazy (Map := FM) nedF o l.sure Cape.no g with
    | none => none
    | some ((), g') =>
      match g.blocks.f o, g'.blocks.f o with
      | some b, some b' =>
        if b'.par == b.par && b'.fin == b.fin && b.body.isSuffixOf b'.body then
          stepAll nedF rest g' (acc ++ [(o, b'.body.take (b'.body.length - b.body.length))])
        else none
      | _, _ => none

/-- At a nomm: a label repeats; `LabDisj`; the jump at no label; every entry's registers distinct
and below `re`; the pieces (the block at each label is its pieces, the last first, in front of the
run's body, and the steps leave the blocks `coerceLazyL` leaves). -/
def perCode (env : CallEnv) (ord : NeedOrd) (nm : Nomm) : Option (Bool × Bool × Bool × Bool × Bool) :=
  match runDone env nm with
  | none => none
  | some (nex, g1) =>
    let es := entries nex.laz
    let ls := es.map Prod.fst
    let regsOK := es.all fun e => (flattenNeed e.2.sure.ned).all (· < g1.re) && nd (flattenNeed e.2.sure.ned)
    match needOrdAllocRegs ord g1 with
    | none => none
    | some (nedF, g2) =>
      let all := (nex.th.there, nex.laz) :: es
      let pc := match stepAll nedF all g2 [], coerceLazyL (Map := FM) nedF Cape.no nex.th.there nex.laz g2 with
        | some (gS, ps), some ((), gL) =>
          gS.blocks.ks.eraseDups.length == gL.blocks.ks.eraseDups.length &&
          (gL.blocks.ks.all fun k => gS.blocks.f k == gL.blocks.f k) &&
          (all.map Prod.fst).eraseDups.all fun o =>
            match g2.blocks.f o, gL.blocks.f o with
            | some b, some b' => b'.body == ((ps.filter (·.1 == o)).reverse.map Prod.snd).flatten ++ b.body
            | _, _ => false
        | _, _ => false
      some (!nd ls, labDisjB es, !ls.contains nex.th.there, regsOK, pc)

def hotAll : List Nomm := HC.filter fun nm => !Comp.sixCold cxEnv nm

def cnt5 (r : List (Option (Bool × Bool × Bool × Bool × Bool))) : List Nat :=
  [(r.filter (·.isSome)).length, (r.filter fun x => x.map (·.1) == some true).length,
   (r.filter fun x => x.map (·.2.1) == some true).length, (r.filter fun x => x.map (·.2.2.1) == some true).length,
   (r.filter fun x => x.map (·.2.2.2.1) == some true).length, (r.filter fun x => x.map (·.2.2.2.2) == some true).length]

-- the witness: labels `[3, 3, 4, 4]`, all clauses hold
#guard perCode cxEnvT NeedOrd.this wit = some (true, true, true, true, true)
-- `hotS` at `this` and at a pair: run, repeat (5,371), `LabDisj`, jump, registers, pieces: all 5,388
#guard (cnt5 (hotS.map (perCode cxEnv NeedOrd.this)), cnt5 (hotS.map (perCode cxEnv (NeedOrd.pair NeedOrd.this NeedOrd.this)))) =
  ([5388, 5371, 5388, 5388, 5388, 5388], [5388, 5371, 5388, 5388, 5388, 5388])
-- every hot nomm: 21,486 of 21,549 repeat a label, `LabDisj` at all
#guard let r := hotAll.map fun nm => (runDone cxEnv nm).map fun x =>
    (!nd ((entries x.1.laz).map Prod.fst), labDisjB (entries x.1.laz))
  (hotAll.length, (r.filter fun x => x.map (·.1) == some true).length, (r.filter fun x => x.map (·.2) == some true).length) =
  (21549, 21486, 21549)

end Formalization.SkaModel.SccLoop.BakeDirHot

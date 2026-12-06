import checks.Ska.SccLoopHintSoftCheck
import checks.Ska.SccLoopSoftShapeCheck

/-! # Normal sures and the crash point of `+inter1-to-inter2`, executed (track W4, TEST ONLY)

The collapse part of the fields `run`, `ans` (`shapeColT`) and `must` (`lazeCollapseT`) rests on
two facts of the model's runs (`Compiler.shapeColT_some`, `lazeCollapseT_some`): every sure need
of the lazy need the run returns is NORMAL (no `[%pair [%none ~] [%none ~]]`, `SureNorm`; then
`I1.AllN` of `l2i` of it, `l2i_normal`), and `+inter1-to-inter2` answers on it (`i12 .. isSome`:
it crashes only at `+axe-in-less-cape` of axis `0`, so no look of any sure need is `0`).

Executed here, with the functions of the checks that run the models (imported, not copied):
* the `%done` run `runLCS2` from `gen0` at every compile of the REGISTERED corpus that
  `SccLoopHintRegCheck.lean` (`regsmall`, 257) and `SccLoopHintSoftCheck.lean` (the sets `soft`,
  171, `mean`, 55, `order`, 18) run, at their environments (`envG`, `envM`, `envO`: the dump's
  rings, `sof` per call): `doneOk` = [the run answers, every sure normal, `I1.AllN (l2i ..)`, no
  look at `0`, `i12 cape (l2i ..)` answers, `sureOfS` of the root answers];
* the `laze` of `runShape` at every sweep compile (`%may` and `%must`, 109) of
  `SccLoopSoftShapeCheck.lean` at the dumped views: `lazeOk` = the same facts on
  `lazeToI1` of it.

Result: NOTHING FAILS: all six facts hold at all 501 `%done` runs (418 of them with a fork or a
bond in the lazy need) and all six at all 109 sweep `laze`s (108 with a fork or a bond).

Track W6: at the views of every sweep compile, `runShape` and `lazeRealG` at `%must` and at `%may`
answer at EVERY member of the SCC, not only at the member the compile took (`allMembersOk`): 244
(sweep compile, member) pairs, none fails. -/

namespace Formalization.SkaModel.SccLoop.SureNormCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck

mutual
/-- Every sure need of a lazy need satisfies `p`. -/
def lzAll (p : Sure LS → Bool) : Lazy LS → Bool
  | Lazy.mk s f b => p s && lzAllF p f && lzAllB p b
def lzAllF (p : Sure LS → Bool) : List ((Nat × Lazy LS) × (Nat × Lazy LS)) → Bool
  | [] => true
  | ((_, y), (_, n)) :: r => lzAll p y && lzAll p n && lzAllF p r
def lzAllB (p : Sure LS → Bool) : List (Nat × Lazy LS) → Bool
  | [] => true
  | (_, i) :: r => lzAll p i && lzAllB p r
end

mutual
/-- Every sure need of a `laze` satisfies `p`. -/
def lzeAll (p : SureO LS → Bool) : Laze LS → Bool
  | Laze.mk s f b => p s && lzeAllF p f && lzeAllB p b
def lzeAllF (p : SureO LS → Bool) : List ((Nat × Laze LS) × (Nat × Laze LS)) → Bool
  | [] => true
  | ((_, y), (_, n)) :: r => lzeAll p y && lzeAll p n && lzeAllF p r
def lzeAllB (p : SureO LS → Bool) : List (Nat × Laze LS) → Bool
  | [] => true
  | (_, i) :: r => lzeAll p i && lzeAllB p r
end

mutual
/-- `I1.AllN` as a `Bool`. -/
def allNB : I1 LS → Bool
  | I1.mk n _ f => ordNormal n && allNBF f
def allNBF : List (I1 LS × I1 LS) → Bool
  | [] => true
  | (y, n) :: r => allNB y && allNB n && allNBF r
end

/-- No look at `0`. -/
def lokOk (lok : LS) : Bool := (HoonSet.toList lok).all (· != 0)

/-- The facts at the `%done` run of a record. -/
def doneOk (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => []
  | some d =>
    match runLCS2 (S := LS) (Map := FM) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => [false]
    | some (nex, _) =>
      [true, lzAll (fun s => ordNormal (needToOrd s.ned)) nex.laz, allNB (l2i nex.laz),
       lzAll (fun s => lokOk s.lok) nex.laz, (i12 d.cape (l2i nex.laz)).isSome,
       (sureOfS (needToOrd nex.laz.sure.ned) nex.laz.sure.lok d.cape).isSome]

def all6 : List Bool := [true, true, true, true, true, true]

/-- The `%done` run's lazy need has a fork or a bond (the walks are not of one node). -/
def doneBranchy (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : Bool :=
  match decode r with
  | Option.none => false
  | some d =>
    match runLCS2 (S := LS) (Map := FM) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | some (⟨Lazy.mk _ f b, _⟩, _) => !f.isEmpty || !b.isEmpty
    | _ => false

/-! ## The `%done` runs of the registered corpus -/

-- the lazy needs are not of one node: the counts with a fork or a bond (of 257, 171, 55, 18)
#guard ((HintRegCheck.regs.filter fun g => doneBranchy (HintRegCheck.envG g) HintRegCheck.snd g.d).length,
  (HintSoftCheck.regs.filter fun g => doneBranchy (HintSoftCheck.envG g) HintSoftCheck.snd g.d).length,
  (HintSoftCheck.regsM.filter fun g => doneBranchy (HintSoftCheck.envM g) HintSoftCheck.sndM g.d).length,
  (HintSoftCheck.regsO.filter fun g => doneBranchy (HintSoftCheck.envO g) HintSoftCheck.sndO g.d).length,
  HintSoftCheck.regsO.length) = (184, 165, 52, 17, 18)

#guard HintRegCheck.regs.all fun g => doneOk (HintRegCheck.envG g) HintRegCheck.snd g.d == all6
#guard HintSoftCheck.regs.all fun g => doneOk (HintSoftCheck.envG g) HintSoftCheck.snd g.d == all6
#guard HintSoftCheck.regsM.all fun g => doneOk (HintSoftCheck.envM g) HintSoftCheck.sndM g.d == all6
#guard HintSoftCheck.regsO.all fun g => doneOk (HintSoftCheck.envO g) HintSoftCheck.sndO g.d == all6

/-! ## The `laze` of `runShape` at the sweeps -/

open SoftShapeCheck in
/-- The sweep's `laze` has a fork or a bond. -/
def lazeBranchy (a : Any) : Option Bool :=
  let c := cfgOf a
  let mem := ents a.mem
  (bellOf a).bind fun k =>
    let e := envView c.env c.scc (fun k => ((look mem k).map (·.need)).getD NeedOrd.none)
      (fun k => ((look mem k).map (·.sure)).getD NeedOrd.none)
    let m := c.info k
    (runShape (S := LS) (shapeEnvOf c.xs e) Option.none m.nm GoalS.done rsSt0).map fun p =>
      match p.1 with
      | Laze.mk _ f b => !f.isEmpty || !b.isEmpty

open SoftShapeCheck in
/-- The facts at the `laze` of a sweep compile (`[]` at a `%done` compile). -/
def lazeOk (a : Any) : List Bool :=
  if a.mode == Mode.done then [] else
  let c := cfgOf a
  let mem := ents a.mem
  match bellOf a with
  | Option.none => [false]
  | some k =>
    let e := envView c.env c.scc (fun k => ((look mem k).map (·.need)).getD NeedOrd.none)
      (fun k => ((look mem k).map (·.sure)).getD NeedOrd.none)
    let m := c.info k
    match runShape (S := LS) (shapeEnvOf c.xs e) Option.none m.nm GoalS.done rsSt0 with
    | Option.none => [false]
    | some (l, _) =>
      [true, lzeAll (fun s => ordNormal s.ned) l, allNB (lazeToI1 l), lzeAll (fun s => lokOk s.lok) l,
       (i12 m.cape (lazeToI1 l)).isSome, (sureOfS l.sure.ned l.sure.lok m.cape).isSome]

#guard (SoftShapeCheck.all.filter fun a => a.mode != Mode.done).length = 109
-- 108 of the 109 sweep `laze`s have a fork or a bond
#guard (SoftShapeCheck.all.filter fun a => a.mode != Mode.done && match lazeBranchy a with | some true => true | _ => false).length = 108
#guard SoftShapeCheck.all.all fun a => a.mode == Mode.done || lazeOk a == all6

/-! ## `runShape` at every member of every sweep state (track W6) -/

open SoftShapeCheck in
/-- At the views of a sweep compile, `runShape` and `lazeRealG` (at `%must` and at `%may`) answer at
EVERY member of the SCC (`true` at a `%done` compile). -/
def allMembersOk (a : Any) : Bool :=
  if a.mode == Mode.done then true else
  let c := cfgOf a
  let mem := ents a.mem
  let e := envView c.env c.scc (fun k => ((look mem k).map (·.need)).getD NeedOrd.none)
    (fun k => ((look mem k).map (·.sure)).getD NeedOrd.none)
  c.scc.all fun k =>
    (runShape (S := LS) (shapeEnvOf c.xs e) Option.none (c.info k).nm GoalS.done rsSt0).isSome &&
      (lazeRealG (S := LS) c.xs Mode.must e (c.info k)).isSome &&
      (lazeRealG (S := LS) c.xs Mode.may e (c.info k)).isSome

-- 244 (sweep compile, member) pairs
#guard ((SoftShapeCheck.all.filter fun a => a.mode != Mode.done).map fun a =>
  (SoftShapeCheck.cfgOf a).scc.length).foldl (· + ·) 0 = 244
#guard SoftShapeCheck.all.all allMembersOk

end Formalization.SkaModel.SccLoop.SureNormCheck

import lemmas.RunS.RunPreOptRead2
import lemmas.Fin.FinSoftStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `WalkPreN` from the fields that are left (track TOT, run twenty-eight: the carry of `BlkShape`)

`WalkPreN` (`PreOptN.lean`) says that the walk at mono `|` hands back the eighteen fields of `PreOptN`.  Thirteen of
them are theorems of the walk's track (RN1) at the state that `+run` toward `%done` hands back, under the statics
(the closure of the walk at the empty code table):

* `par`, `two`, `arity`, `some`: the pass `BlkShape` (`run_shapePreOptN_static`, `lemmas/RunS/RunPreOptRead2.lean`);
* `need`, `th`, `regs`, `nreq`, `qsrc`: `run_preOptRead2_static`;
* `rsrc`: `run_rsrc_static`;
* `nodef`, `bond`, `qreg`: `run_preOptRead_static` (`lemmas/RunS/RunPreOptRead.lean`).

Their hypotheses (`EnvStat`, (SOUND) of the flags at the empty table, the class `Cls` of the nomm) follow from the
statics that `WalkPreN` has in front, by the route of FIN's `s1All_env` (`lemmas/Fin/FinSoftStatic.lean`): the class
from (CALLED) and the normal socks of the callees (`Drv.clsSide_of_called`, `Cls.of_side`), (SOUND) by
`Drv.sndOf_sound_empty`.

* `PreOptNRest`: the five fields that are left, word for word as in `PreOptN`: `proxy`, `args`, `view`, `psrc`,
  `cel`.
* `WalkPreNRest`: the text of `WalkPreN` with `PreOptNRest` in the place of `PreOptN`.  NOT PROVED: the walk's
  track (RN1).
* **`walkPreN_of_rest : WalkPreNRest → WalkPreN`** (THEOREM).

THE WALK AT MONO `&` (`WalkPre`, eleven fields of `PreOpt`): eight are theorems by the twins of the walk's track at
`runModel true` (`run_shapePreOptN_static_H`, `run_preOptRead2_static_H`, `run_preOptRead_static_H`; no class):
`par`, `two`, `arity`, `some`, `need`, `th`, `regs`, `nodef`.

* `PreOptRest`: the three fields that are left: `proxy`, `view`, `cel` (both cases).
* `WalkPreRest`: the text of `WalkPre` with `PreOptRest`.  NOT PROVED: the walk's track (RN1).
* **`walkPre_of_rest : WalkPreRest → WalkPre`** (THEOREM).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)

/-- **The fields of `PreOptN` that are not theorems of the walk yet**, word for word. -/
structure PreOptNRest (nex : NextL LS) (s : GenSf TM) : Prop where
  /-- (local) a proxy register is only read, and the base of a proxy is no proxy -/
  proxy : (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none) ∧
    ∀ k e, HoonMap.get s.g.cond k = some e → HoonMap.get s.g.cond e.1 = none
  /-- (local) no jump passes a register that the end of a head block fills in the view -/
  args : ∀ o b j r, HoonMap.get s.g.blocks o = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    ∀ k, unproxy s.g.cond r ∉ (reqOps s.soft k).filterMap aliasDst ∧ unproxy s.g.cond r ∉ entSoft nex s k
  /-- (paths) single assignment of the view with soft labels, entered at its block 0, nothing given -/
  view : GInv (fun _ => False) (preViewN nex s) 0
  /-- (paths) the source of a request of a soft call is no parameter of a block at or below the head block of the
  call -/
  psrc : ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
    GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par
  /-- (CEL; local) seen through `unproxy`, a `%hed` / `%tal` of a register is behind a `%cel` of it in its own
  body, with no write of the register between -/
  cel : ∀ o b i p r, HoonMap.get s.g.blocks o = Option.some b →
    (b.body.map (renPole (unproxy s.g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
    ∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s.g.cond)))[j]? = Option.some (Pole.cel r) ∧
      ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r

/-- `PreOptN` gives the rest. -/
theorem PreOptN.rest {nex : NextL LS} {s : GenSf TM} (p : PreOptN nex s) : PreOptNRest nex s :=
  ⟨p.proxy, p.args, p.view, p.psrc, p.cel⟩

/-- **"The walk at mono `|` gives the five fields that are left"**: the text of `WalkPreN` with `PreOptNRest` in
the place of `PreOptN`.  NOT PROVED, for the track of the walk (RN1). -/
def WalkPreNRest : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOptNRest nex s1

/-- `WalkPreN` gives it. -/
theorem walkPreNRest_of (h : WalkPreN) : WalkPreNRest :=
  fun env code nm nex s1 a a' so b c d e => (h env code nm nex s1 a a' so b c d e).rest

/-- **The thirteen fields that are theorems, at the state the walk at mono `|` hands back**, under the statics of
`WalkPreN` (of which `EnvStat`, (CALLED) and the normal socks of the callees are used). -/
theorem preOptN_of_rest {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (sndOf code)) (hnorm : ∀ b, b ∈ callB nm → Drv.sockNorm b.less = true)
    (hcal : Called env nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hR : PreOptNRest nex s1) : PreOptN nex s1 := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hsound := Drv.sndOf_sound_empty (gul := A 0) code
  have hcl : Cls env (sndOf code) code false true Option.none nm (A 0) :=
    Cls.of_side (gul := A 0) nm
      (Drv.clsSide_of_called (fun a n h => ⟨n, h⟩) (fun _ => rfl) hst.bell nm hcal hnorm) none
  obtain ⟨hpar, htwo, harity, hsome⟩ :=
    run_shapePreOptN_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst hsound hcl
      hrun
  obtain ⟨⟨hneed, hth, hregs, hnreq⟩, hqsrc⟩ :=
    run_preOptRead2_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst hsound hcl
      hrun
  have hrsrc := run_rsrc_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst hsound
    hcl hrun
  obtain ⟨hnodef, hbond, hqreg⟩ :=
    run_preOptRead_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst hsound hcl
      hrun
  exact ⟨hpar, htwo, harity, hR.proxy, hneed, hth, hregs, hR.args, hnreq, hR.view, hR.psrc, hrsrc, hnodef, hbond,
    hqreg, hqsrc, hR.cel, hsome⟩

/-- **`WalkPreN` from the five fields that are left.** -/
theorem walkPreN_of_rest (h : WalkPreNRest) : WalkPreN :=
  fun env code nm nex s1 hst hnorm hso hh hcal hax hrun =>
    preOptN_of_rest hst hnorm hcal hrun (h env code nm nex s1 hst hnorm hso hh hcal hax hrun)

/-! ## The walk at mono `&` (the twins of the walk's track at `runModel true`, which take no class) -/

/-- **The fields of `PreOpt` that are not theorems of the walk yet**, word for word: `proxy`, `view`, `cel`. -/
structure PreOptRest (nex : NextL LS) (s : GenSf TM) : Prop where
  /-- (local) a proxy register is only read, and the base of a proxy is no proxy -/
  proxy : (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none) ∧
    ∀ k e, HoonMap.get s.g.cond k = some e → HoonMap.get s.g.cond e.1 = none
  /-- (paths) single assignment of the view, entered at its block 0, nothing given from outside -/
  view : GInv (fun _ => False) (preView nex s) 0
  /-- (CEL; local) both cases of the cell guard (`+kern-need`, `+mono-try-call`) -/
  cel : ∀ o b i p r, HoonMap.get s.g.blocks o = Option.some b →
    (b.body.map (renPole (unproxy s.g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
    (∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s.g.cond)))[j]? = Option.some (Pole.cel r) ∧
      ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r) ∨
    (o ≠ 0 ∧ o ≠ nex.th.there ∧ r ∉ b.par.map (unproxy s.g.cond) ∧ r ∉ entRegs nex o ∧
      (∀ l, l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r) ∧
      ∀ o' b' j, HoonMap.get s.g.blocks o' = Option.some b' → j ∈ getJmps b'.fin → j.there = o →
        ∃ s1 z w, b'.fin = Termin.clq s1 z w ∧ unproxy s.g.cond s1 = r ∧ w.there ≠ o)

/-- `PreOpt` gives the rest. -/
theorem PreOpt.rest {nex : NextL LS} {s : GenSf TM} (p : PreOpt nex s) : PreOptRest nex s :=
  ⟨p.proxy, p.view, p.cel⟩

/-- **"The walk at mono `&` gives the three fields that are left"**: the text of `WalkPre` with `PreOptRest` in the
place of `PreOpt`.  NOT PROVED, for the track of the walk (RN1). -/
def WalkPreRest : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    Hinted env.cod nm → CalledM env nm → Axis10 nm →
    runModel true env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOptRest nex s1

/-- `WalkPre` gives it. -/
theorem walkPreRest_of (h : WalkPre) : WalkPreRest :=
  fun env code nm nex s1 a a' b c d e => (h env code nm nex s1 a a' b c d e).rest

/-- **The eight fields of `PreOpt` that are theorems, at the state the walk at mono `&` hands back**, under
`EnvStat` alone (the twins of the walk's track take no class). -/
theorem preOpt_of_rest {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hst : EnvStat env (sndOf code)) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel true env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (hR : PreOptRest nex s1) : PreOpt nex s1 := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hsound := Drv.sndOf_sound_empty (gul := A 0) code
  obtain ⟨hpar, htwo, harity, hsome⟩ :=
    run_shapePreOptN_static_H (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) hst hsound hrun
  obtain ⟨⟨hneed, hth, hregs, -⟩, -⟩ :=
    run_preOptRead2_static_H (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) hst hsound hrun
  obtain ⟨hnodef, -, -⟩ :=
    run_preOptRead_static_H (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) hst hsound hrun
  exact ⟨hpar, htwo, harity, hR.proxy, hneed, hth, hregs, hR.view, hnodef, hR.cel, hsome⟩

/-- **`WalkPre` from the three fields that are left.** -/
theorem walkPre_of_rest (h : WalkPreRest) : WalkPre :=
  fun env code nm nex s1 hst hnorm hh hcal hax hrun =>
    preOpt_of_rest hst hrun (h env code nm nex s1 hst hnorm hh hcal hax hrun)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.preOpt_of_rest
#print axioms Formalization.SkaModel.Total.walkPre_of_rest
#print axioms Formalization.SkaModel.Total.preOptN_of_rest
#print axioms Formalization.SkaModel.Total.walkPreN_of_rest

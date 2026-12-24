import lemmas.RunS.RunPreOptRead2
import lemmas.RunS.RunViewTop
import lemmas.RunS.RunMonoCel
import lemmas.Fin.FinSoftStatic

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `WalkPreN` from the fields that are left (track TOT, run twenty-eight: the carry of `BlkShape`)

`WalkPreN` (`PreOptN.lean`) says that the walk at mono `|` hands back the eighteen fields of `PreOptN`.  Sixteen of
them are theorems of the walk's track (RN1) at the state that `+run` toward `%done` hands back, under the statics
(the closure of the walk at the empty code table):

* `par`, `two`, `arity`, `some`: the pass `BlkShape` (`run_shapePreOptN_static`, `lemmas/RunS/RunPreOptRead2.lean`);
* `need`, `th`, `regs`, `nreq`, `qsrc`: `run_preOptRead2_static`;
* `rsrc`: `run_rsrc_static`;
* `nodef`, `bond`, `qreg`: `run_preOptRead_static` (`lemmas/RunS/RunPreOptRead.lean`);
* `args`: `run_args_static`; `proxy`, `cel`: `run_proxy_static`, `run_cel_static` (track W, 2026-12-23).

Their hypotheses (`EnvStat`, (SOUND) of the flags at the empty table, the class `Cls` of the nomm) follow from the
statics that `WalkPreN` has in front, by the route of FIN's `s1All_env` (`lemmas/Fin/FinSoftStatic.lean`): the class
from (CALLED) and the normal socks of the callees (`Drv.clsSide_of_called`, `Cls.of_side`), (SOUND) by
`Drv.sndOf_sound_empty`.

* `PreOptNRest`: the two fields that are left, word for word as in `PreOptN`: `view`, `psrc`.
  (`args` left it on 2026-12-23: `run_args_static` of the walk's track, `lemmas/RunS/RunPreOptRead2.lean`;
  `proxy` and `cel` left it the same day: `run_proxy_static`, `run_cel_static` of track W, same file, from the
  field `cel : BlkCel s` of `BlkShape`.)
* `WalkPreNRest`: the text of `WalkPreN` with `PreOptNRest` in the place of `PreOptN`.  **A THEOREM since
  2026-12-24: `walkPreNRest`** at the end of this file (track V: `run_viewN_static` of
  `lemmas/RunS/RunViewTop.lean`, the view pass of the walk's law).
* **`walkPreN_of_rest : WalkPreNRest → WalkPreN`** (THEOREM).

THE WALK AT MONO `&` (`WalkPre`, eleven fields of `PreOpt`): ten are theorems by the twins of the walk's track at
`runModel true` (`run_shapePreOptN_static_H`, `run_preOptRead2_static_H`, `run_preOptRead_static_H`; no class):
`par`, `two`, `arity`, `some`, `need`, `th`, `regs`, `nodef`, `proxy`, `cel`.

* `PreOptRest`: the one field that is left: `view`.  (`proxy` left it on 2026-12-23: `run_proxy_static_H` of
  track W.  `cel`, both cases of the cell guard, left it the same day: `run_cel_static_H` of the walk's track,
  `lemmas/RunS/RunMonoCel.lean`, from the clauses (G), (K), (M) of the law.)
* `WalkPreRest`: the text of `WalkPre` with `PreOptRest`.  **A THEOREM since 2026-12-24: `walkPreRest`** at the
  end of this file (track V: `run_view_static_H`).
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
  /-- (paths) single assignment of the view with soft labels, entered at its block 0, nothing given -/
  view : GInv (fun _ => False) (preViewN nex s) 0
  /-- (paths) the source of a request of a soft call is no parameter of a block at or below the head block of the
  call -/
  psrc : ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
    GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par

/-- `PreOptN` gives the rest. -/
theorem PreOptN.rest {nex : NextL LS} {s : GenSf TM} (p : PreOptN nex s) : PreOptNRest nex s :=
  ⟨p.view, p.psrc⟩

/-- **"The walk at mono `|` gives the two fields that are left"**: the text of `WalkPreN` with `PreOptNRest` in
the place of `PreOptN`.  A THEOREM since 2026-12-24: `walkPreNRest`, at the end of this file. -/
def WalkPreNRest : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOptNRest nex s1

/-- `WalkPreN` gives it. -/
theorem walkPreNRest_of (h : WalkPreN) : WalkPreNRest :=
  fun env code nm nex s1 a a' so b c d e => (h env code nm nex s1 a a' so b c d e).rest

/-- **The sixteen fields that are theorems, at the state the walk at mono `|` hands back**, under the statics of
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
  have hargs := run_args_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst hsound
    hcl hrun
  obtain ⟨hnodef, hbond, hqreg⟩ :=
    run_preOptRead_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst hsound hcl
      hrun
  have hproxy := run_proxy_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst hsound
    hcl hrun
  have hcel := run_cel_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hst hsound
    hcl hrun
  exact ⟨hpar, htwo, harity, hproxy, hneed, hth, hregs, hargs, hnreq, hR.view, hR.psrc, hrsrc, hnodef, hbond,
    hqreg, hqsrc, hcel, hsome⟩

/-- **`WalkPreN` from the two fields that are left.** -/
theorem walkPreN_of_rest (h : WalkPreNRest) : WalkPreN :=
  fun env code nm nex s1 hst hnorm hso hh hcal hax hrun =>
    preOptN_of_rest hst hnorm hcal hrun (h env code nm nex s1 hst hnorm hso hh hcal hax hrun)

/-! ## The walk at mono `&` (the twins of the walk's track at `runModel true`, which take no class) -/

/-- **The field of `PreOpt` that is not a theorem of the walk yet**, word for word: `view`. -/
structure PreOptRest (nex : NextL LS) (s : GenSf TM) : Prop where
  /-- (paths) single assignment of the view, entered at its block 0, nothing given from outside -/
  view : GInv (fun _ => False) (preView nex s) 0

/-- `PreOpt` gives the rest. -/
theorem PreOpt.rest {nex : NextL LS} {s : GenSf TM} (p : PreOpt nex s) : PreOptRest nex s :=
  ⟨p.view⟩

/-- **"The walk at mono `&` gives the field that is left"**: the text of `WalkPre` with `PreOptRest` in the
place of `PreOpt`.  A THEOREM since 2026-12-24: `walkPreRest`, at the end of this file. -/
def WalkPreRest : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    Hinted env.cod nm → CalledM env nm → Axis10 nm →
    runModel true env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOptRest nex s1

/-- `WalkPre` gives it. -/
theorem walkPreRest_of (h : WalkPre) : WalkPreRest :=
  fun env code nm nex s1 a a' b c d e => (h env code nm nex s1 a a' b c d e).rest

/-- **The ten fields of `PreOpt` that are theorems, at the state the walk at mono `&` hands back**, under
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
  have hproxy := run_proxy_static_H (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) hst hsound hrun
  have hcel := run_cel_static_H (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) hst hsound hrun
  exact ⟨hpar, htwo, harity, hproxy, hneed, hth, hregs, hR.view, hnodef, hcel, hsome⟩

/-- **`WalkPre` from the field that is left.** -/
theorem walkPre_of_rest (h : WalkPreRest) : WalkPre :=
  fun env code nm nex s1 hst hnorm hh hcal hax hrun =>
    preOpt_of_rest hst hrun (h env code nm nex s1 hst hnorm hh hcal hax hrun)

/-! ## The two premises of the walk are theorems (track V, 2026-12-24)

The statics in front of `WalkPreNRest` give the hypotheses of `run_viewN_static` (`lemmas/RunS/RunViewTop.lean`)
by the route of `preOptN_of_rest` (the class from (CALLED) and the normal socks, (SOUND) by
`Drv.sndOf_sound_empty`); (TERM) of the end state comes from the totality side (`runBody_ret_inst`,
`RunPost.keeps`, `termOK_gen0`).  The same at mono `&` (`run_view_static_H`, `runBodyM_ret_inst`).  The first
argument of the two end theorems is the scaffold `VwTodo` of the view pass, which has no field. -/

/-- **`WalkPreNRest` IS PROVED** (mono `|`: the fields `view` and `psrc`). -/
theorem walkPreNRest : WalkPreNRest := by
  intro env code nm nex s1 hst hnorm hso hh hcal hax hrun
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hsound := Drv.sndOf_sound_empty (gul := A 0) code
  have hcl : Cls env (sndOf code) code false true Option.none nm (A 0) :=
    Cls.of_side (gul := A 0) nm
      (Drv.clsSide_of_called (fun a n h => ⟨n, h⟩) (fun _ => rfl) hst.bell nm hcal hnorm) none
  obtain ⟨r, s', e, post⟩ := runBody_ret_inst hso hh hcal hax
  rw [hrun] at e
  cases e
  have T1 : TermOK s1.g := post.keeps.g.keep.term termOK_gen0
  obtain ⟨v, p⟩ := run_viewN_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) ⟨⟩
    hst hsound hcl hrun T1
  exact ⟨v, p⟩

/-- **`WalkPreRest` IS PROVED** (mono `&`: the field `view`). -/
theorem walkPreRest : WalkPreRest := by
  intro env code nm nex s1 hst hnorm hh hcal hax hrun
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hsound := Drv.sndOf_sound_empty (gul := A 0) code
  obtain ⟨r, s', e, post⟩ := runBodyM_ret_inst (env := env) (code := code) hh hcal hax
  rw [hrun] at e
  cases e
  have T1 : TermOK s1.g := post.keeps.g.keep.term termOK_gen0
  exact ⟨run_view_static_H (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) ⟨⟩ hst hsound hrun T1⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.walkPreNRest
#print axioms Formalization.SkaModel.Total.walkPreRest
#print axioms Formalization.SkaModel.Total.preOpt_of_rest
#print axioms Formalization.SkaModel.Total.walkPre_of_rest
#print axioms Formalization.SkaModel.Total.preOptN_of_rest
#print axioms Formalization.SkaModel.Total.walkPreN_of_rest

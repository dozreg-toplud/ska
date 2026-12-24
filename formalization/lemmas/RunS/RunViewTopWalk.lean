import lemmas.RunS.RunViewTop
import lemmas.Total.WalkPreNRest
import lemmas.Total.RetMono
import lemmas.Total.UnaryRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The walk's two premises of the top, behind the scaffold (track V, run six, 2026-12-24)

This leaf imports `lemmas/Total` and is NOT imported by `lemmas/RunS/All.lean`.  IT IS A STAGING FILE: when
`VwTodo` has no field, the two theorems move to `lemmas/Total` with `⟨⟩` in the place of `hT`, and this file is
deleted.

`WalkPreNRest` and `WalkPreRest` (`lemmas/Total/WalkPreNRest.lean`) are the two premises of the top
`Top.fullTopF : WalkPreRest → WalkPreNRest → PokeLink → Ska.Full` that the walk's track owes.  Here each is a
theorem behind `hT : VwTodo`:

* `walkPreNRest_vw`: the statics that `WalkPreNRest` has in front give the hypotheses of `run_viewN_static`
  (`RunViewTop.lean`) by the route of `preOptN_of_rest` (the class from (CALLED) and the normal socks, (SOUND) by
  `Drv.sndOf_sound_empty`), and (TERM) of the end state by the totality side (`runBody_ret_inst`, `RunPost.keeps`,
  `termOK_gen0`);
* `walkPreRest_vw`: the same at mono `&` (`run_view_static_H`, `runBodyM_ret_inst`).

`hT` goes to `run_viewN_static` / `run_view_static_H` and nowhere else.  `#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **`WalkPreNRest` behind the scaffold** (mono `|`: the fields `view` and `psrc`). -/
theorem walkPreNRest_vw (hT : VwTodo) : WalkPreNRest := by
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
  obtain ⟨v, p⟩ := run_viewN_static (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) (code := code) hT
    hst hsound hcl hrun T1
  exact ⟨v, p⟩

/-- **`WalkPreRest` behind the scaffold** (mono `&`: the field `view`). -/
theorem walkPreRest_vw (hT : VwTodo) : WalkPreRest := by
  intro env code nm nex s1 hst hnorm hh hcal hax hrun
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hsound := Drv.sndOf_sound_empty (gul := A 0) code
  obtain ⟨r, s', e, post⟩ := runBodyM_ret_inst (env := env) (code := code) hh hcal hax
  rw [hrun] at e
  cases e
  have T1 : TermOK s1.g := post.keeps.g.keep.term termOK_gen0
  exact ⟨run_view_static_H (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) hT hst hsound hrun T1⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.walkPreNRest_vw
#print axioms Formalization.SkaModel.Total.walkPreRest_vw

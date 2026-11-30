import lemmas.Ska.CompHintXSound
import lemmas.Ska.CompHintClsGlue

/-!
# J's hinted class in the glue's form (README Gaps 24.23, 24.24)

The text of `CompHintClsGlue.lean` for `hcX` (it was `hcW` until 2026-11-30;
`hcX` takes in more real arms, so the glue's class is now `hcX`'s, renamed):

* `HintClsBX snd lib`: `(hcX snd (sockBat bl.less) bl.fol nm).top`,
  `HintTabW env N nm`, `FitHX lib env (sockBat bl.less) (Fits bl.less) bl.fol nm`
  (the fits, the battery reads and `+mack` of the constant `%mean`'s traps
  at the bell's own subjects; what the check knows of the battery is read
  from the bell's `less`).
* **`InFragHX`**: `MonoCalls` on hint-free nomms, or `HintClsBX`;
  `inFragHX_iff`.
* **`rawMonoH_inFragHX`**: `RawMonoH` of `InFragHX`, with no hypotheses
  (`hintClsX_contract_less`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock

variable {Map : Type → Type} [HoonMap Map] [Comp.HoonMapKeys Map]
variable {S : Type} [Comp.HoonSet S]

/-- **J's hinted class at the bell** (`hcX`, `bat` read from the bell's `less`). -/
def HintClsBX (snd : Nomm → NeedOrd → Bool) (lib : Lib) : MonoClass := fun env N bl nm =>
  (Comp.hcX snd (Comp.sockBat bl.less) bl.fol nm).top = true ∧ Comp.HintTabW env N nm ∧
    Comp.FitHX lib env (Comp.sockBat bl.less) (SkaModel.Fits bl.less) bl.fol nm

/-- **The hinted analogue of the class of `inFragM`.** -/
def InFragHX (S : Type) [Comp.HoonSet S] (snd : Nomm → NeedOrd → Bool) (lib : Lib) : MonoClass :=
  orM (noHintM (MonoCalls S lib)) (HintClsBX snd lib)

theorem inFragHX_iff {snd : Nomm → NeedOrd → Bool} {lib : Lib} {env : Comp.CallEnv} {N : Needs} {bl : Bell}
    {nm : Nomm} :
    InFragHX S snd lib env N bl nm ↔
      (MonoCalls S lib env N bl nm ∧ nm.noHint = true) ∨
        ((Comp.hcX snd (Comp.sockBat bl.less) bl.fol nm).top = true ∧ Comp.HintTabW env N nm ∧
          Comp.FitHX lib env (Comp.sockBat bl.less) (SkaModel.Fits bl.less) bl.fol nm) :=
  Iff.rfl

/-- **The raw whole-subject contract at `finishLUCH` on `HintClsBX`.** -/
theorem rawMonoH_hintClsX (lib : Lib) (snd : Nomm → NeedOrd → Bool) :
    RawMonoH S Map lib snd (HintClsBX snd lib) := by
  intro code bl nm env s N _ _ hf _ hs
  obtain ⟨hm, ht, hfit⟩ := hf
  have C := Comp.hintClsX_contract_less lib env snd N bl hm ht hfit hs
  intro x hx args hargs
  simp only [if_true, Option.some.injEq] at hargs
  subst hargs
  exact C.2 x hx

/-- **J's hinted class at the glue's form**, unconditionally: `RawMonoH` of `InFragHX`. -/
theorem rawMonoH_inFragHX [Opt.MapKeys Map] (lib : Lib) (snd : Nomm → NeedOrd → Bool) :
    RawMonoH S Map lib snd (InFragHX S snd lib) :=
  rawMonoH_or (rawMonoH_of_D snd (rawMonoD_calls lib)) (rawMonoH_hintClsX lib snd)

end Glue
end SkaModel
end Formalization

import lemmas.Ska.MeanRunFin
import lemmas.Ska.DownParVSoftProd

/-!
# `MeanRunEnd` from the run (track C9t)

W28v's `MeanRunEnd` (`DI` and `MI` at the run's end, and (track W29) the product's `HeadNext`, `Ska/MeanRunFin.lean`) is `kurs_run` at the triple product
`DMO (AndI DI SoftSt)` (`kuStepsGS_DMO` over the product's bundle `kuStepsGS_prod`, at the cond ghost): the family's
start is `diFam_soft`'s, `mi_gen0`, `os_gen0` and `HeadNext` of the empty map (`diFam_DMO`), its end `fam_runEnd`,
and `MI` moves to the ghost `()` by `MI.frame`.  **`meanRunEnd_of`** asks what `kuStepsGS_prod` asks (the run
facts `RunCondAt`, `BodyKeepAt`, the count `DISectCount`) and the asking steps' state facts `DMOAsk` (EXECUTED).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`HeadNext` of the empty soft map.** -/
theorem headNext_empty : HeadNext (HoonMap.empty : Map SoftCall) :=
  fun k c hc => by simp [HoonMap.get_empty] at hc

/-- **The triple product over a family that projects to `DI`, with its start** (track C9t). -/
theorem diFam_DMO {Γ : Type} {D : List (GEl S Γ) → GenSf Map → Prop} {γ : Γ} (F : DIFam D γ) :
    DIFam (S := S) (Map := Map) (DMO D) γ :=
  ⟨gFam_DMO F.fam, fun _ _ h => F.di _ _ h.1,
    ⟨F.start, ⟨⟨mi_gen0 γ, os_gen0 _⟩, by show HeadNext (GenSf.ofGen (gen0 : Comp.Gen Map)).soft; exact headNext_empty⟩⟩⟩

/-- **`MeanRunEnd` from the run** (track C9t, C9s 7.1): `fam_runEnd` at `diFam_DMO (diFam_soft _)` and
`kuStepsGS_DMO` over `kuStepsGS_prod` at the cond ghost; `DI` by `di_runEnd`, `MI` at the ghost `()` by
`MI.frame` (no step).  It asks the run facts of `+sect` (`RunCondAt`, `BodyKeepAt`), the definitions `DISectDefs` (track C13; was the count `DISectCount`)
(the asks of `runEndDPV_prod`) and the state facts `DMOAsk` (EXECUTED). -/
theorem meanRunEnd_of [MapKeys Map] (hrc : RunCondAt (S := S) (Map := Map)) (hbk : BodyKeepAt (S := S) (Map := Map))
    (hdf : DISectDefs (S := S) (Map := Map) (CondCk (S := S)))
    (hA : DMOAsk (S := S) (Map := Map) (Γ := Comp.Gen Map × CGoalL S) (AndI DI SoftSt))
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} : MeanRunEnd (S := S) (Map := Map) env snd nm := by
  intro nex g1 h
  have F := diFam_DMO (S := S) (Map := Map) (diFam_soft ((gen0 : Comp.Gen Map), (CGoalL.done : CGoalL S)))
  have Kd := kuStepsGS_DMO (fun _ _ d => d.1) (fun _ _ d => softSt_headLt d.2)
    (kuStepsGS_prod hrc hbk hdf diRst_cond ckAny_cond) hA
  have E := fam_runEnd F Kd (mapPot_empty _) env snd nm h
  refine ⟨di_runEnd F Kd (mapPot_empty _) env snd nm h, ?_, E.2.2⟩
  have M := E.2.1.1.frame (Gs' := [(nex.goal, ([] : List (Lazy S)), ())]) (TieKeep.refl _) E.2.1.1.lab (Nat.le_refl _)
    fun e' he' p hp => by
      simp only [List.mem_singleton] at he'; subst he'
      exact Or.inl ⟨_, List.mem_singleton_self _, hp⟩
  exact M

#check @headNext_empty
#check @diFam_DMO
#check @meanRunEnd_of
#print axioms meanRunEnd_of

end Raw
end SkaModel
end Formalization

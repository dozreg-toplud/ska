import lemmas.Ska.CompRingRunH
import lemmas.Ska.CompRingRunEq
import lemmas.Ska.CompHintEq

/-!
# `runLCHR` is `runLCMR` without hints and `runLCH` without rings (track K, README Gaps 19 (h))

`runLCHR env snd mono` (`CompRingRunH.lean`) is the run with the hint cases whose case `%2` is
`callLMR` (calls through rings).  It generalises both older runs:

* **`runLCHR_noHint`**: on a nomm with no `%11`, `%12`, `%mean` it is `runLCMR env mono` (the
  hint-free cases are the same text), so the hint-free pill links against `runLCMR` hold of it;
* **`runLCHR_noRing`**: in an environment with no ring at all (`env.noRing`) it is `runLCH env snd
  mono` on every nomm (`callLMR_eq`), so `runLCH` is its no-ring instance; `finishLUR_noRing`: and
  then `finishLUR (runLCHR env snd true ~)` is `finishLUCH env snd`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

private theorem ok_and' {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa using h

/-- **Without hints, `runLCHR` is `runLCMR`.** -/
theorem runLCHR_noHint [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) :
    ∀ (nm : Nomm), nm.noHint = true → ∀ (sup : Option Nomm) (goal : CGoalL S) (region : List Nat),
      (runLCHR env snd mono sup nm goal region : CM Map (NextL S)) = runLCMR env mono sup nm goal region := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h sup goal region
    simp only [Nomm.noHint] at h
    obtain ⟨h1, h2⟩ := ok_and' h
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup p :=
      funext fun g => funext fun rg => ihp h1 sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup q :=
      funext fun g => funext fun rg => ihq h2 sup g rg
    simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX, ep, eq] <;> rfl
  | n0 _ => intro _ _ _ _; simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX] <;> rfl
  | n1 _ => intro _ _ _ _; simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX] <;> rfl
  | n2 p q info ihp ihq =>
    intro h sup goal region
    simp only [Nomm.noHint] at h
    obtain ⟨h1, h2⟩ := ok_and' h
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup p :=
      funext fun g => funext fun rg => ihp h1 sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup q :=
      funext fun g => funext fun rg => ihq h2 sup g rg
    simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX, ep, eq] <;> rfl
  | n3 p ihp =>
    intro h sup goal region
    simp only [Nomm.noHint] at h
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup p :=
      funext fun g => funext fun rg => ihp h sup g rg
    simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX, ep] <;> rfl
  | n4 p ihp =>
    intro h sup goal region
    simp only [Nomm.noHint] at h
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup p :=
      funext fun g => funext fun rg => ihp h sup g rg
    simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX, ep] <;> rfl
  | n5 p q ihp ihq =>
    intro h sup goal region
    simp only [Nomm.noHint] at h
    obtain ⟨h1, h2⟩ := ok_and' h
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup p :=
      funext fun g => funext fun rg => ihp h1 sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup q :=
      funext fun g => funext fun rg => ihq h2 sup g rg
    simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX, ep, eq] <;> rfl
  | n6 p q r ihp ihq ihr =>
    intro h sup goal region
    simp only [Nomm.noHint] at h
    obtain ⟨h12, h3⟩ := ok_and' h
    obtain ⟨h1, h2⟩ := ok_and' h12
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup p :=
      funext fun g => funext fun rg => ihp h1 sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup q :=
      funext fun g => funext fun rg => ihq h2 sup g rg
    have er : (runLCHR env snd mono sup r : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup r :=
      funext fun g => funext fun rg => ihr h3 sup g rg
    simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX, ep, eq, er] <;> rfl
  | n7 p q ihp ihq =>
    intro h sup goal region
    simp only [Nomm.noHint] at h
    obtain ⟨h1, h2⟩ := ok_and' h
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup p :=
      funext fun g => funext fun rg => ihp h1 sup g rg
    have eq : (runLCHR env snd mono (some p) q : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono (some p) q :=
      funext fun g => funext fun rg => ihq h2 (some p) g rg
    simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX, ep, eq] <;> rfl
  | n10 a v q ihv ihq =>
    intro h sup goal region
    simp only [Nomm.noHint] at h
    obtain ⟨h1, h2⟩ := ok_and' h
    have ep : (runLCHR env snd mono sup v : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup v :=
      funext fun g => funext fun rg => ihv h1 sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCMR env mono sup q :=
      funext fun g => funext fun rg => ihq h2 sup g rg
    simp only [runLCHR, runLCHG, runLCMR, runLCG, runLCX, ep, eq] <;> rfl
  | n11s _ _ _ _ => intro h; simp [Nomm.noHint] at h
  | n11d _ _ _ _ _ _ => intro h; simp [Nomm.noHint] at h
  | n12 _ _ _ _ => intro h; simp [Nomm.noHint] at h
  | mean _ _ _ _ _ _ _ => intro h; simp [Nomm.noHint] at h

/-- **In an environment with no ring, `runLCHR` is `runLCH`** (every nomm, hints included): the
old hinted run is the no-ring instance of the run through rings. -/
theorem runLCHR_noRing [HoonMapKeys Map] (env : CallEnv) (hr : ∀ b, env.ring b = Option.none)
    (snd : Nomm → NeedOrd → Bool) (mono : Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat),
      (runLCHR env snd mono sup nm goal region : CM Map (NextL S)) = runLCH env snd mono sup nm goal region := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup goal region
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup p :=
      funext fun g => funext fun rg => ihp sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup q :=
      funext fun g => funext fun rg => ihq sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ep, eq] <;> rfl
  | n0 _ => intro _ _ _; simp only [runLCHR, runLCH, runLCHG, runLCX] <;> rfl
  | n1 _ => intro _ _ _; simp only [runLCHR, runLCH, runLCHG, runLCX] <;> rfl
  | n2 p q info ihp ihq =>
    intro sup goal region
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup p :=
      funext fun g => funext fun rg => ihp sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup q :=
      funext fun g => funext fun rg => ihq sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ep, eq]
    exact callLMR_eq env mono _ _ p q (fun b _ _ => hr b) sup goal region
  | n3 p ihp =>
    intro sup goal region
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup p :=
      funext fun g => funext fun rg => ihp sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ep] <;> rfl
  | n4 p ihp =>
    intro sup goal region
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup p :=
      funext fun g => funext fun rg => ihp sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ep] <;> rfl
  | n5 p q ihp ihq =>
    intro sup goal region
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup p :=
      funext fun g => funext fun rg => ihp sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup q :=
      funext fun g => funext fun rg => ihq sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ep, eq] <;> rfl
  | n6 p q r ihp ihq ihr =>
    intro sup goal region
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup p :=
      funext fun g => funext fun rg => ihp sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup q :=
      funext fun g => funext fun rg => ihq sup g rg
    have er : (runLCHR env snd mono sup r : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup r :=
      funext fun g => funext fun rg => ihr sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ep, eq, er] <;> rfl
  | n7 p q ihp ihq =>
    intro sup goal region
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup p :=
      funext fun g => funext fun rg => ihp sup g rg
    have eq : (runLCHR env snd mono (some p) q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono (some p) q :=
      funext fun g => funext fun rg => ihq (some p) g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ep, eq] <;> rfl
  | n10 a v q ihv ihq =>
    intro sup goal region
    have ev : (runLCHR env snd mono sup v : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup v :=
      funext fun g => funext fun rg => ihv sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup q :=
      funext fun g => funext fun rg => ihq sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ev, eq] <;> rfl
  | n11s tag q body ihq =>
    intro sup goal region
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup q :=
      funext fun g => funext fun rg => ihq sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, eq] <;> rfl
  | n11d tag h q body ihh ihq =>
    intro sup goal region
    have eh : (runLCHR env snd mono sup h : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup h :=
      funext fun g => funext fun rg => ihh sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup q :=
      funext fun g => funext fun rg => ihq sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, eh, eq] <;> rfl
  | n12 p q ihp ihq =>
    intro sup goal region
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup p :=
      funext fun g => funext fun rg => ihp sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup q :=
      funext fun g => funext fun rg => ihq sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ep, eq] <;> rfl
  | mean p b q body k ihp ihq =>
    intro sup goal region
    have ep : (runLCHR env snd mono sup p : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup p :=
      funext fun g => funext fun rg => ihp sup g rg
    have eq : (runLCHR env snd mono sup q : CGoalL S → List Nat → CM Map (NextL S)) = runLCH env snd mono sup q :=
      funext fun g => funext fun rg => ihq sup g rg
    simp only [runLCHR, runLCH, runLCHG, runLCX, ep, eq] <;> rfl

variable [HoonMapKeys Map]

/-- **`finishLUR` at the hinted run through rings, in an environment with no ring, is
`finishLUCH`.** -/
theorem finishLUR_noRing (env : CallEnv) (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool)
    (nm : Nomm) :
    finishLUR (S := S) (Map := Map) (runLCHR env snd true Option.none) nm = finishLUCH (S := S) env snd nm := by
  unfold finishLUR finishLUCH
  rw [runLCHR_noRing env hr snd true nm]

end Comp
end SkaModel
end Formalization

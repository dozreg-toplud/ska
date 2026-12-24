import core.Statement
import lemmas.SpecEquiv

/-!
# The definitions of `core/Statement.lean` in the form the proofs use

`core/Statement.lean` is stated with `Nock`, `Fas` and `Hax` of
`core/Nock.lean` (`Ska.Slot` and `Ska.Edit` there are `Fas` and `Hax`; the
`Slot` and `Edit` below are those of `lemmas/Spec.lean`, written `Nock.Slot`
and `Nock.Edit` because the names of `Ska` come first in this namespace).  Each of its definitions that runs Nock is restated here
with `Eval`, `Slot` and `Edit` of `lemmas/Spec.lean`, or with the executor
`nock`, through `nock_iff_eval`, `nock_eq_some_iff_spec`, `fas_iff_slot` and
`hax_iff_edit` of `lemmas/SpecEquiv.lean`.
-/

namespace Formalization
namespace Ska

open Nock

theorem pull_iff_eval {core arm : Noun} {axis : Nat} :
    Pull core axis arm ↔ Eval core (n3 (A 9) (A axis) (slot 1)) arm :=
  nock_iff_eval

theorem pull_iff_nock {core arm : Noun} {axis : Nat} :
    Pull core axis arm ↔ nock core (n3 (A 9) (A axis) (slot 1)) = some arm :=
  nock_eq_some_iff_spec.symm

theorem slam_iff_eval {gate sam out : Noun} :
    Slam gate sam out ↔ ∃ battery bunt context, gate = C battery (C bunt context) ∧
      Eval (C battery (C sam context)) (n3 (A 9) (A 2) (slot 1)) out := by
  simp only [Slam, Pull, nock_iff_eval]

theorem slam_iff_nock {gate sam out : Noun} :
    Slam gate sam out ↔ ∃ battery bunt context, gate = C battery (C bunt context) ∧
      nock (C battery (C sam context)) (n3 (A 9) (A 2) (slot 1)) = some out := by
  simp only [Slam, Pull, nock_eq_some_iff_spec]

/-- `SlamAt` is one run of `[9 arm_axis 0 inner_axis]`; the proofs take the sub-core, pull the
arm from it and slam the gate, as the statements were written before `SlamAt`. -/
theorem slamAt_iff {i a : Nat} {core sam out : Noun} :
    SlamAt i a core sam out ↔
      ∃ sub gate, Slot (A i) core sub ∧ Pull sub a gate ∧ Slam gate sam out := by
  simp only [SlamAt, Pull, Slot, T3, T2, fas_iff_slot, ← slot?_iff, ← nock_eq_some_iff_spec,
    nock_op9, nock_op0, slot?_one, Option.bind_some]
  constructor
  · rintro ⟨gate, h, hs⟩
    cases hsl : slot? i core with
    | none => simp [hsl] at h
    | some sub => exact ⟨sub, gate, rfl, by simpa [hsl] using h, hs⟩
  · rintro ⟨sub, gate, h1, h2, hs⟩
    exact ⟨gate, by simp [h1, h2], hs⟩

/-- `Poke`, with the gate named. -/
theorem poke_def {core ovo prod core' : Noun} :
    Poke core ovo prod core' ↔ ∃ gate, Pull core axPoke gate ∧ Slam gate ovo (C prod core') :=
  Iff.rfl

/-- `Top`, with the sub-core and the gate named. -/
theorem top_def {core s f gul ton core' : Noun} :
    Top core s f gul ton core' ↔
      ∃ eval gate inner,
        Slot (A axEval) core eval ∧ Pull eval axTop gate ∧
          Slam gate (C (C s f) gul) (C ton inner) ∧ Edit (A axInner) inner core core' := by
  simp only [Top, slamAt_iff]
  constructor
  · rintro ⟨inner, ⟨e, g, h1, h2, h3⟩, h4⟩; exact ⟨e, g, inner, h1, h2, h3, h4⟩
  · rintro ⟨e, g, inner, h1, h2, h3, h4⟩; exact ⟨inner, ⟨e, g, h1, h2, h3⟩, h4⟩

/-- `Mook`, with the sub-core and the gate named. -/
theorem mook_def {core ton toon core' : Noun} :
    Mook core ton toon core' ↔
      ∃ eval gate inner,
        Slot (A axEval) core eval ∧ Pull eval axMook gate ∧
          Slam gate ton (C toon inner) ∧ Edit (A axInner) inner core core' := by
  simp only [Mook, slamAt_iff]
  constructor
  · rintro ⟨inner, ⟨e, g, h1, h2, h3⟩, h4⟩; exact ⟨e, g, inner, h1, h2, h3, h4⟩
  · rintro ⟨e, g, inner, h1, h2, h3, h4⟩; exact ⟨inner, ⟨e, g, h1, h2, h3⟩, h4⟩

/-- `Mock`, with the core of hoon.hoon and the gate named. -/
theorem mock_def {core s f gul toon : Noun} :
    Mock core s f gul toon ↔
      ∃ hoon gate, Slot (A axQua) core hoon ∧ Pull hoon axMock gate ∧
        Slam gate (C (C s f) gul) toon :=
  slamAt_iff

/-- `CueHoon`, with the core of hoon.hoon and the gate named. -/
theorem cueHoon_def {core jammed cued : Noun} :
    CueHoon core jammed cued ↔
      ∃ hoon gate, Slot (A axTwo) core hoon ∧ Pull hoon axCue gate ∧ Slam gate jammed cued :=
  slamAt_iff

theorem top_iff_slot {core s f gul ton core' : Noun} :
    Top core s f gul ton core' ↔
      ∃ eval gate inner,
        Nock.Slot axEval core eval ∧ Pull eval axTop gate ∧ Slam gate (C (C s f) gul) (C ton inner) ∧
          Nock.Edit axInner inner core core' := by
  simp only [top_def, Slot, Edit, fas_iff_slot, hax_iff_edit]

theorem mook_iff_slot {core ton toon core' : Noun} :
    Mook core ton toon core' ↔
      ∃ eval gate inner,
        Nock.Slot axEval core eval ∧ Pull eval axMook gate ∧ Slam gate ton (C toon inner) ∧
          Nock.Edit axInner inner core core' := by
  simp only [mook_def, Slot, Edit, fas_iff_slot, hax_iff_edit]

theorem mock_iff_slot {core s f gul toon : Noun} :
    Mock core s f gul toon ↔
      ∃ hoon gate, Nock.Slot axQua core hoon ∧ Pull hoon axMock gate ∧ Slam gate (C (C s f) gul) toon := by
  simp only [mock_def, Slot, fas_iff_slot]

/-- `NockEquivalence`, with `Eval` for `Nock`. -/
theorem nockEquivalence_iff_eval :
    NockEquivalence ↔
      ∀ core₀ core s f p gul, FromPill core₀ → Reach core₀ core →
        (Eval s f p → ∃ core', Top core s f gul (C (A 0) p) core') ∧
          ((∃ core', Top core s f (A 0) (C (A 0) p) core') → Eval s f p) := by
  simp only [NockEquivalence, nock_iff_eval]

end Ska
end Formalization

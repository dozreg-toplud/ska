import lemmas.Link.Mold.CodeTab

/-!
# `+laze-past-if`: where it returns (helper k23)

The entry of `+laze-past-if` (tools/linkgen/spec-k23.txt) opens the model by this lemma, as `lazePast_cases` of
lemmas/Link/Mold/CodeTab.lean does for `+laze-past`.  The model lets a crash of `+sound` through (`shLiftS`), so no
premise about `+sound` is needed (`+past-if` has one, `h_snd`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- `+laze-past-if` where it returns: the need kept (`+sound` says yes), an entry made after `+sound` says no, an
entry made without a call of `+sound` (the look set is not small). -/
theorem lazePastIf_cases {env : ShapeEnv} {laz : Laze LS} {nom : Nomm} {st : RSt LS} {r : Laze LS × RSt LS}
    (h : lazePastIf env laz nom st = some r) :
    (HoonSet.small laz.sure.lok = true ∧ soundFar env.cod 3 nom laz.sure.ned = some true ∧ r = (laz, st)) ∨
    (HoonSet.small laz.sure.lok = true ∧ soundFar env.cod 3 nom laz.sure.ned = some false ∧
      ∃ e, lazeEntNe ⟨st.idg, [], laz.sure⟩ = some e ∧ r = (⟨SureO.bunt, e :: laz.ents⟩, { st with idg := st.idg + 1 })) ∨
    (HoonSet.small laz.sure.lok = false ∧
      ∃ e, lazeEntNe ⟨st.idg, [], laz.sure⟩ = some e ∧ r = (⟨SureO.bunt, e :: laz.ents⟩, { st with idg := st.idg + 1 })) := by
  unfold lazePastIf at h
  cases hs : HoonSet.small laz.sure.lok with
  | true =>
    rcases hh : soundFar env.cod 3 nom laz.sure.ned with _ | _ | _ <;>
      simp only [hs, hh, soundS, shLiftS, idS, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_none,
        Option.map_some, Option.map_none, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, Option.some.injEq] at h
    · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
      cases he : lazeEntNe ⟨st.idg, [], laz.sure⟩ with
      | none => simp [he] at h
      | some e => simp [he] at h; exact ⟨e, rfl, h.symm⟩
    · exact Or.inl ⟨rfl, rfl, h.symm⟩
  | false =>
    simp only [hs, shLiftS, idS, bind, StateT.bind, pure, StateT.pure, Option.bind_some, ↓reduceIte,
      Bool.false_eq_true] at h
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    cases he : lazeEntNe ⟨st.idg, [], laz.sure⟩ with
    | none => simp [he] at h
    | some e => simp [he] at h; exact ⟨e, rfl, h.symm⟩

end Link
end Formalization

#print axioms Formalization.Link.lazePastIf_cases

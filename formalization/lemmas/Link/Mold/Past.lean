import lemmas.Run.Model.Ska.CompLazyRun

/-!
# `+past`: where it returns (track PS)

The entry of `+past` (tools/linkgen/spec-k3.txt) opens the model by this lemma, as `lazePast_cases` of
lemmas/Link/Mold/CodeTab.lean does for `+laze-past`: the test `hinted cod nom` stands as a hypothesis, which the
link of `+hinted` is rewritten by.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- `+past` where it returns: the three ways of the Hoon (nothing asked; asked and not hinted; asked and hinted,
where the block is emitted). -/
theorem pastL_cases {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {cod : Bell → Option Bool}
    {nex : NextL S} {nom : Nomm} {region : List Nat} {g : Gen Map} {r : NextL S × Gen Map}
    (h : pastL cod nex nom region g = some r) :
    (Lazy.sureEmpty nex.laz.sure = true ∧ r = (nex, g)) ∨
    (Lazy.sureEmpty nex.laz.sure = false ∧ hinted cod nom = some false ∧ r = (nex, g)) ∨
    (Lazy.sureEmpty nex.laz.sure = false ∧ hinted cod nom = some true ∧
      (do let o ← emit ⟨[], [], Termin.hop nex.th⟩
          setTag o region
          pure (⟨⟨Sure.bunt, ⟨o, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 o⟩ : NextL S) : CM Map (NextL S)) g = some r) := by
  unfold pastL at h
  cases he : Lazy.sureEmpty nex.laz.sure with
  | true => simp only [he, ↓reduceIte, pure, StateT.pure, Option.some.injEq] at h; exact Or.inl ⟨rfl, h.symm⟩
  | false =>
    rcases hh : hinted cod nom with _ | _ | _ <;> simp only [he, hh, Bool.false_eq_true, ↓reduceIte] at h
    · exact absurd h (by simp)
    · simp only [pure, StateT.pure, Option.some.injEq] at h; exact Or.inr (Or.inl ⟨rfl, rfl, h.symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, h⟩)

end Link
end Formalization

#print axioms Formalization.Link.pastL_cases

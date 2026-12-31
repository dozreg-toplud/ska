import proofs.Sound.Optimizer.OptAliasPass

/-!
# The ops that `+alias` keeps of a body

`abody_kept`: every op the walk of `+alias` keeps of a body is an op of the body with its registers renamed.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map]

set_option linter.unusedSectionVars false

/-- The ops the walk keeps of a body are ops of the body renamed. -/
theorem abody_kept {pick : List Nat → Nat} : ∀ (ops : List Pole) (st : ABody) (out : List Pole) (st' : ABody),
    aliasBody pick ops st = some (out, st') → ∀ op' ∈ out, ∃ op ∈ ops, ∃ σ, op' = renameP σ op
  | [], st, out, st', h => by
    simp only [aliasBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact fun _ h => absurd h List.not_mem_nil
  | op :: l, st, out, st', h => by
    simp only [aliasBody] at h
    obtain ⟨⟨res, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out2, st2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    intro op' hm
    rcases List.mem_append.mp hm with hm | hm
    · cases res with
      | none => cases hm
      | some o1 =>
        simp only [Option.toList_some, List.mem_singleton] at hm
        subst hm
        exact ⟨op, List.mem_cons_self, st.old, aop_rename h1⟩
    · obtain ⟨op0, hop0, σ, e⟩ := abody_kept l st1 out2 st2 h2 op' hm
      exact ⟨op0, List.mem_cons_of_mem _ hop0, σ, e⟩

end Opt
end SkaModel
end Formalization

import lemmas.Total.OptCarry.OptAliasWalk

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasStart.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# The facts at the start of a block of `+alias`

At the start of a walked block `o`, the facts are the join of the facts at
the end of every predecessor that `rev.gen` still lists, refined after a
one-predecessor `%brn`, `%brz` or `%clq` by the side that goes to `o`
(`aliasStart`), and the immediates the intersection (`aliasStartImms`).

**`ast_start`**: if the facts at the end of one listed predecessor `q` hold of
the register file `R` there (`FactsOK`), then so do the facts of
`aliasStart`, given that when `q` is the only predecessor its end (in the
code after) goes to `o` on `R` (`GoesTo`: the side the execution took).
`ast_joinL`, `ast_joinR` (the pointwise join with an equal value kept is
weaker than each side), `ast_fold` (the fold over the other predecessors), and
the refinement: a `%brn` that goes to `o` on one side only knows its test is
`0` or `1`, both sides `o` that it is a loobean; a `%brz` taken to its `z`
side knows `0`, to its other side `1` when the test was known loobean; a
`%clq` to its `z` side knows a cell.  **`ast_imms`**: the immediates of one
predecessor that hold on `R` give those of the start.
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt
open Nock
variable {Map : Type → Type} [HoonMap Map]

set_option linter.unusedSectionVars false

section
variable {R : Nat → Option Noun}

/-! ## The parameters (`aliasPars`) -/

theorem ast_join_names {a b : InfoReg} {x : Nat} (h : ANames (joinReg a b) x) : ANames a x ∧ ANames b x := by
  rcases h with h | h | h | h | h
  · simp only [joinReg] at h; split at h
    · rename_i e; exact ⟨Or.inl h, Or.inl (e ▸ h)⟩
    · cases h
  · simp only [joinReg] at h; split at h
    · rename_i e; exact ⟨Or.inr (Or.inl h), Or.inr (Or.inl (e ▸ h))⟩
    · cases h
  · simp only [joinReg, List.mem_filter, decide_eq_true_eq] at h
    exact ⟨Or.inr (Or.inr (Or.inl h.1)), Or.inr (Or.inr (Or.inl h.2))⟩
  · simp only [joinReg, List.mem_filter, decide_eq_true_eq] at h
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h.1))), Or.inr (Or.inr (Or.inr (Or.inl h.2)))⟩
  · simp only [joinReg] at h; split at h
    · rename_i e; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h))), Or.inr (Or.inr (Or.inr (Or.inr (e ▸ h))))⟩
    · cases h

theorem ast_fold_names {x : Nat} : ∀ (t : List InfoReg) (acc : InfoReg),
    ANames (t.foldl (fun b a => joinReg a b) acc) x → ANames acc x ∧ ∀ c ∈ t, ANames c x
  | [], acc, h => ⟨h, fun _ hc => absurd hc List.not_mem_nil⟩
  | c :: t, acc, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ast_fold_names t _ h
    obtain ⟨hc, hacc⟩ := ast_join_names h1
    exact ⟨hacc, fun c' hc' => by
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · exact h2 c' hc'⟩

/-- **The names of `param-info`** are names of every edge's facts. -/
theorem ast_param_names {ins : List (Option InfoReg)} {a : InfoReg} {x : Nat} (ha : some a ∈ ins)
    (h : ANames (paramInfo ins) x) : ANames a x := by
  have hm : a ∈ ins.filterMap id := List.mem_filterMap.mpr ⟨some a, ha, rfl⟩
  unfold paramInfo at h
  split at h
  · exact absurd h ab_nm_empty
  · rename_i hd tl heq
    rw [heq] at hm
    dsimp only at h
    have hj : ANames (tl.foldl (fun b a => joinReg a b) hd) x := by
      split at h
      · exact h
      · rcases h with h | h | h | h | h <;> simp at h
    obtain ⟨h1, h2⟩ := ast_fold_names tl hd hj
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h1
    · exact h2 a hm

theorem ast_mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {ins : List β} {e : α},
    l.mapM f = some ins → e ∈ l → ∃ y, y ∈ ins ∧ f e = some y
  | [], _, _, _, he => absurd he List.not_mem_nil
  | a :: l, ins, e, h, he => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨y, hy, hfy⟩ := ast_mapM_mem hbs he
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

end

end Opt
end TotOpt
end SkaModel
end Formalization

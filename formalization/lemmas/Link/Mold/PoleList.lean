import lemmas.Link.L2Base
import lemmas.Link.State.Inj

/-!
# The mold `(list pole)`: injectivity of its encoder (helper k6)

`+kern-need` compares two lists of ops by `!=(ops-1 ops)` (Hoon `desk/lib/nock-compilation.hoon`, the `%both`
case of its trap), the model by `ops1 ≠ ops` (`kernBoth`, `lemmas/Run/Model/Ska/CompTop.lean`).  The Nock tests
the nouns: with `listNoun_pole_inj_iff` (`@[simp]`) the test on the nouns is the test of the model.  The proof is
by the decoders of `lemmas/Link/State/Inj.lean` (`poleDec_toNoun`, `listDec_listNoun`).
-/

namespace Formalization
namespace Link

open Nock SkaModel State.Dec

theorem Pole.toNoun_inj {a b : Pole} (h : a.toNoun = b.toNoun) : a = b := by
  rw [← poleDec_toNoun a, ← poleDec_toNoun b, h]

/-- The encoder of `(list pole)` is injective: `=(a b)` on the nouns is `a = b`. -/
@[simp] theorem listNoun_pole_inj_iff {a b : List Pole} :
    listNoun Pole.toNoun a = listNoun Pole.toNoun b ↔ a = b := by
  constructor
  · intro h
    rw [← listDec_listNoun poleDec Pole.toNoun poleDec_toNoun a, ← listDec_listNoun poleDec Pole.toNoun poleDec_toNoun b, h]
  · rintro rfl; rfl

/-- The test `=(~ l)` on the noun of any list (`?>  =(~ args.then.nex)` of `+lazy-bound`: a `(list (unit @uvre))`). -/
theorem nil_eq_listNoun_any {α : Type} (f : α → Noun) (l : List α) : (A 0 = listNoun f l) = (l = []) := by
  cases l <;> simp [listNoun, A, C]

theorem listNoun_eq_nil_any {α : Type} (f : α → Noun) (l : List α) : (listNoun f l = A 0) = (l = []) := by
  cases l <;> simp [listNoun, A, C]

/-- The last step of a state run, `(pure x) w = some r`, read as an equation for `r` (so that `simp_all`
substitutes `r`; the plain unfolding gives `(x, w) = r`, which it does not). -/
theorem stateT_pure_some {σ α : Type} (a : α) (s : σ) (r : α × σ) :
    (StateT.pure (m := Option) a s = some r) = (r = (a, s)) :=
  propext ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩

end Link
end Formalization

#print axioms Formalization.Link.Pole.toNoun_inj
#print axioms Formalization.Link.listNoun_pole_inj_iff
#print axioms Formalization.Link.nil_eq_listNoun_any

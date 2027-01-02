import proofs.Link.Analysis.AnaBakeTouch
import proofs.Link.Analysis.SockOf
import proofs.Link.State.Inj

/-!
# The cache `par` of `+know`

`+know` keeps the products that it read off the values of `+ev` (`siteProd` at a call with a value) in the map `par`,
under the value, what is known of the callee's subject, and where that is from.  The model of `+know` has no cache.  The
links say instead that a run from any noun of `Par` ends at some noun of `Par`: the map of such a noun gives a key
nothing but the product that the model computes for it.
-/

namespace Formalization
/-! The declarations are in the namespace `AnaR`. -/

namespace Compiler
namespace AnaR

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake

/-- A key of `par`: the value, what is known of the callee's subject, and where that is from. -/
abbrev ParKey : Type := EvVal × Sock × Noun

noncomputable local instance : DecidableEq ParKey := fun _ _ => Classical.propDecidable _

instance parKeyT : TKey ParKey where
  enc k := C k.1.toNoun (C k.2.1.toNoun k.2.2)
  enc_inj := by
    rintro ⟨v, k, s⟩ ⟨v', k', s'⟩ h
    simp only [Noun.cell.injEq] at h
    rw [Link.State.EvVal.toNoun_inj h.1, sock_toNoun_inj h.2.1, h.2.2]

/-- `n` is the noun of a map from keys to the products that the model computes for them. -/
def ParOK (n : Noun) : Prop :=
  ∃ m : FinMap ParKey Anno, n = m.toNoun Anno.toNoun ∧
    ∀ k a, FinMap.get m k = some a → siteProd none (some k.1) k.2.1 k.2.2 = some a

/-- The nouns that `par` can be. -/
abbrev Par : Type := {n : Noun // ParOK n}

/-- The empty cache. -/
noncomputable def parNil : Par :=
  ⟨A 0, Treap.empty, (FinMap.toNoun_empty _).symm, fun k a h => by
    have : Treap.get (Treap.empty : FinMap ParKey Anno) k = some a := h
    rw [Treap.get_empty] at this; cases this⟩

/-- **A lookup in the cache**: nothing, or the product of the model. -/
theorem par_get (p : Par) (v : EvVal) (k : Sock) (src : Noun) :
    nock (C by.get.battery (C (C v.toNoun (C k.toNoun src)) (C by.battery (C p.1 layer2)))) by.get.battery = some (A 0) ∨
    ∃ a, siteProd none (some v) k src = some a ∧
      nock (C by.get.battery (C (C v.toNoun (C k.toNoun src)) (C by.battery (C p.1 layer2)))) by.get.battery
        = some (C (A 0) a.toNoun) := by
  obtain ⟨n, m, rfl, hm⟩ := p
  have h := by_get_toNoun Anno.toNoun m (v, k, src)
  cases e : FinMap.get m (v, k, src) with
  | none => rw [e] at h; exact Or.inl h
  | some a => rw [e] at h; exact Or.inr ⟨a, hm _ _ e, h⟩

/-- **A write to the cache** of the product of the model. -/
theorem par_put (p : Par) (v : EvVal) (k : Sock) (src : Noun) (a : Anno) (ha : siteProd none (some v) k src = some a) :
    ∃ p' : Par, nock (C by.put.battery (C (C (C v.toNoun (C k.toNoun src)) a.toNoun) (C by.battery (C p.1 layer2))))
      by.put.battery = some p'.1 := by
  obtain ⟨n, m, rfl, hm⟩ := p
  refine ⟨⟨_, FinMap.put m (v, k, src) a, rfl, fun k' a' h => ?_⟩, by_put_toNoun Anno.toNoun m (v, k, src) a⟩
  have h' : Treap.get (Treap.put m (v, k, src) a) k' = some a' := h
  rw [Treap.get_put] at h'
  split at h'
  · rename_i e; cases h'; rw [e]; exact ha
  · exact hm _ _ h'

end AnaR
end Compiler
end Formalization

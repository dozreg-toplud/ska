import lemmas.Link.Lib.SetOps
import lemmas.Link.Lib.Sets

/-!
# `+gas:in` on a canonical set of atoms (track L2M, run seven)

The walk of `+switch-chains` marks the blocks of a chain as done by `(~(gas in done) ids)`.  Its twin keeps `done`
in any set type `S` whose noun is the pill's canonical treap (`CanonSet`), so the link of `+gas:in` is wanted at
that generality: `putIn_l2` and `hasIn_l2` of `Lib/SetOps.lean` have it, `gasInT_l2` is for the driver's treap only.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

/-- `put:in` of the pill's function on the noun of a canonical set is the noun of the model's `put`. -/
theorem putInF_canon {S : Type} [HoonSet S] [CanonSet S] (s : S) (x : Nat) :
    putInF mugF (A x) (HoonSet.toNoun s) = some (HoonSet.toNoun (HoonSet.put s x)) := by
  obtain ⟨out, hp, hs, hh⟩ := putInF_spec mugF (HoonSet.toNoun s) (A x) (CanonSet.set s)
  have e : out = HoonSet.toNoun (HoonSet.put s x) := canon_eq _ hs (fun kn => by
    rw [hh, CanonSet.mem]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨x, (HoonSet.mem_put s x x).2 (Or.inl rfl), rfl⟩
      · exact ⟨k, (HoonSet.mem_put s x k).2 (Or.inr hk), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases (HoonSet.mem_put s x k).1 hk with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨k, h, rfl⟩)
  subst e
  exact hp

theorem gasInF_canon {S : Type} [HoonSet S] [CanonSet S] : ∀ (l : List Nat) (s : S),
    gasInF mugF (HoonSet.toNoun s) (l.map A) = some (HoonSet.toNoun (l.foldl HoonSet.put s))
  | [], _ => rfl
  | x :: rest, s => by
    simp only [List.map_cons, gasInF, putInF_canon s x, List.foldl_cons]
    exact gasInF_canon rest (HoonSet.put s x)

/-- **`+gas:in`** on a canonical set of atoms: the members put in order. -/
theorem gasIn_l2 (lib : Lib) {S : Type} [HoonSet S] [CanonSet S] (s : S) (l : List Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.gas.battery (C (listNoun A l) (C in.battery (C (HoonSet.toNoun s) layer2))))
      in.gas.battery = some (Tone.zero (HoonSet.toNoun (l.foldl HoonSet.put s))) := by
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (gas_in_gate _ _ _ (gasInF_canon l s))

end Link
end Formalization

#print axioms Formalization.Link.gasIn_l2

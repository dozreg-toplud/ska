import lemmas.Link.Lib.By
import lemmas.Ska.OptSwitch

/-!
# Facts of the optimizer's MODEL that close an ORDER gap of a library link (track LIB)

`+switch-chains` computes `nex`, the first label no block has, by `%+  roll  ~(tap in ~(key by blocks))`: the
Nock folds the keys in the TAP order of the key set.  The model (`Opt.nexOf`, `lemmas/Ska/OptSwitch.lean`) folds
`MapKeys.keys`, a list the class fixes only up to its members (`mem_keys`, `nodup`).  The folded function is
`max m (o + 1)`, so the fold does not read the order: over ANY list without repeats that has the keys of the map
it is `nexOf`.  No change of the model.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp

/-- The step of the roll of `nex` is a maximum. -/
theorem nexStep_max (m o : Nat) : (if o ≥ m then o + 1 else m) = max m (o + 1) := by
  split <;> omega

/-- The roll of `nex` does not read the order of its list. -/
theorem nexFold_perm {l l' : List Nat} (h : l.Perm l') (m : Nat) :
    l.foldl (fun m o => if o ≥ m then o + 1 else m) m = l'.foldl (fun m o => if o ≥ m then o + 1 else m) m := by
  apply h.foldl_eq'
  intro x _ y _ z
  simp only [nexStep_max]
  omega

/-- **The roll of `nex` over any list of the keys, each once, is the model's `nexOf`.** -/
theorem nexOf_of_keys {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] (bl : Map Blob) {l : List Nat}
    (hd : l.Nodup) (hm : ∀ k, k ∈ l ↔ (HoonMap.get bl k).isSome) :
    l.foldl (fun m o => if o ≥ m then o + 1 else m) 0 = Opt.nexOf bl := by
  unfold Opt.nexOf
  apply nexFold_perm
  rw [List.perm_ext_iff_of_nodup hd (Opt.MapKeys.nodup bl)]
  intro k
  rw [hm, Opt.MapKeys.mem_keys]

/-- The same at the list the Nock of `+switch-chains` folds: the tap of the key set of the map. -/
theorem nexOf_tap [Opt.MapKeys (TreapMap mugF)] (bl : TreapMap mugF Blob) :
    ((keySetC bl).tap.map Prod.fst).foldl (fun m o => if o ≥ m then o + 1 else m) 0 = Opt.nexOf bl :=
  nexOf_of_keys bl (cs_tap_nodup _) (fun k => by rw [mem_cs_tap, mem_keySetC])

#print axioms nexOf_of_keys
#print axioms nexOf_tap

end Link
end Formalization

import proofs.Link.Restated.RevHops
import proofs.Link.Restated.AliasLink
import proofs.Link.Library.Rep
import proofs.Link.Library.JugOps
import proofs.Total.OptKeysT

/-!
# `+rev-cfg`: its two gates

`+rev-cfg` is `+rep:by` over the blocks with a gate that rolls `add:ja` over the jumps of the block.  The
model is `revCfgC` (`proofs/Link/Restated/RevHops.lean`: `topo-set` a set, `+get-jmps` as the Nock answers at `%lti`).
Here the gate on a block (`revStepO`, its fold a `foldlM`, the form that `roll_link` asks) and `revCfgC` as the fold
that `repByK_link` asks.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

variable {S : Type} [HoonSet S]

/-- The gate of the `+rep:by` at the block `v` of the name `o`. -/
def revStepO (ts : S) (o : Nat) (v : Blob) (acc : TreapMap Hoon.mugF (List Nat)) :
    Option (TreapMap Hoon.mugF (List Nat)) :=
  if o ∈ HoonSet.toList ts then (getJmpsH v.fin).foldlM (fun a j => some (addJa a j.there o)) acc else some acc

theorem foldlM_some_jmp (o : Nat) : ∀ (l : List Jmp) (acc : TreapMap Hoon.mugF (List Nat)),
    l.foldlM (fun a j => some (addJa a j.there o)) acc = some (l.foldl (fun a j => addJa a j.there o) acc)
  | [], _ => rfl
  | j :: l, acc => by
    rw [List.foldlM_cons, List.foldl_cons]
    exact foldlM_some_jmp o l _

theorem revStepO_eq (bl : TreapMap Hoon.mugF Blob) (ts : S) (acc : TreapMap Hoon.mugF (List Nat)) {o : Nat} {v : Blob}
    (h : HoonMap.get bl o = some v) : revStepO ts o v acc = some (revStepC bl ts acc o) := by
  unfold revStepO revStepC
  simp only [h]
  by_cases hm : o ∈ HoonSet.toList ts
  · rw [ite_eq_left hm, ite_eq_left hm]; exact foldlM_some_jmp o _ acc
  · rw [ite_eq_right hm, ite_eq_right hm]

theorem revFold (bl : TreapMap Hoon.mugF Blob) (ts : S) : ∀ (ks : List Nat) (acc : TreapMap Hoon.mugF (List Nat)),
    (∀ k ∈ ks, (HoonMap.get bl k).isSome) →
    ks.foldlM (fun s k => (HoonMap.get bl k).bind fun v => revStepO ts k v s) acc = some (ks.foldl (revStepC bl ts) acc)
  | [], _, _ => rfl
  | k :: ks, acc, h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h k (by simp))
    have h1 : ((HoonMap.get bl k).bind fun v => revStepO ts k v acc) = some (revStepC bl ts acc k) := by
      rw [hv]; exact revStepO_eq bl ts acc hv
    rw [List.foldlM_cons, List.foldl_cons, h1]
    exact revFold bl ts ks _ (fun k' hk => h k' (by simp [hk]))

/-- **`+rev-cfg` as the fold of its gate over the keys.** -/
theorem revCfgC_fold (bl : TreapMap Hoon.mugF Blob) (ts : S) :
    (HoonMapKeys.keys bl).foldlM (fun s k => (HoonMap.get bl k).bind fun v => revStepO ts k v s) HoonMap.empty
      = some (revCfgC bl ts) :=
  revFold bl ts _ _ (fun k hk => (HoonMapKeys.mem_keys bl k).1 hk)

end Link
end Formalization

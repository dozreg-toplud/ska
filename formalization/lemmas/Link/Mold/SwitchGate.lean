import lemmas.Link.ModelEq.SwitchC
import lemmas.Link.Lib.Rep
import lemmas.Total.OptKeysT

/-!
# Hand lemmas for the gate of `+switch-chains` (track L2M, run seven)

The gate builds `uses` by `+rep:by` over the blocks; `repBy_l2` folds over `TreapMap.rap`, the twin `usesC` over
the keys of the class `Opt.MapKeys` with a lookup per key.  On treaps the keys ARE those of `rap`
(`Total.optMapKeys`), and each is there: `usesC_rap` is the fold in the form of `repBy_l2`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon

/-- **`uses` as the fold of `+rep:by`**: over the pairs of `rap`, the gate's model on each block. -/
theorem usesC_rap (bl : BlM) :
    (TreapMap.rap bl).foldlM (fun s p => (some (usesBlockC p.2 s) : Option UsesM)) HoonMap.empty
      = some (usesC bl) := by
  have key : ∀ (l : List (Nat × Blob)) (acc : UsesM), (∀ p ∈ l, HoonMap.get bl p.1 = some p.2) →
      l.foldlM (fun s p => (some (usesBlockC p.2 s) : Option UsesM)) acc
        = some (usesFoldC bl (l.map Prod.fst) acc) := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons p t ih =>
      intro acc h
      have hp := h p (List.mem_cons_self ..)
      rw [List.foldlM_cons]
      show (some (usesBlockC p.2 acc) : Option UsesM).bind _ = _
      rw [Option.bind_some, ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      unfold usesFoldC
      simp only [List.map_cons, List.foldl_cons, hp]
  exact key _ _ (fun p hp => (TreapMap.mem_rap bl p.1 p.2).1 hp)

/-- The roll of `nex` in the form of the roll's link: the step `nexStepC` per key. -/
theorem nexRollC_step (keys : List Nat) : nexRollC keys = keys.foldl (fun m o => nexStepC m o) 0 := rfl

end Link
end Formalization

#print axioms Formalization.Link.usesC_rap
#print axioms Formalization.Link.nexRollC_step

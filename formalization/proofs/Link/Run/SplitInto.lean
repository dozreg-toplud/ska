import proofs.Link.Run.SoftInto
import proofs.Link.Run.SpinDrop

/-!
# `+split`, `+into`

The model's `spinSplit` in the state monad is `spinSplitT` of the gate (what `spinSplit_link` asks for), and the mode of
`gen` through the two gates (`splitEntS`, `intoEntS`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Comp.Lazy Compiler

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

theorem spinSplit_T {α β γ : Type} (f : α → CMS Map (β × γ)) (L : List α) :
    spinSplit f L = fun s => spinSplitT (fun x s => f x s) L s := by
  funext s; exact (spinSplitT_model f L s).symm

instance keepsDropS_softSplit (e : LazyEnt S) : KeepsDropS (softSplit e : CMS Map _) := by
  rw [softSplit_eqH]; infer_instance

instance keepsDrop_splitEnt (e : LazyEnt S) : KeepsDrop (splitEnt e : CM Map _) := by
  unfold splitEnt; keeps_drop

instance keepsDrop_intoEnt (axe : Nat) (e : LazyEnt S) : KeepsDrop (intoEnt axe e : CM Map _) := by
  unfold intoEnt; keeps_drop

instance keepsDropS_splitEntS (e : LazyEnt S) : KeepsDropS (splitEntS e : CMS Map _) := by
  unfold splitEntS; keeps_drop_soft

instance keepsDropS_intoEntS (axe : Nat) (e : LazyEnt S) : KeepsDropS (intoEntS axe e : CMS Map _) := by
  unfold intoEntS; keeps_drop_soft

end Link
end Formalization

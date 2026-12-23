import lemmas.Run.Model.Ska.CoerceSoft
import lemmas.Link.Mold.Soft
import lemmas.Link.Mold.Sock
import lemmas.Link.MoldsGen

/-!
# `(list soft-walk)` of `+soft-cons`, `+soft-walks` (helper k3)

`+soft-walks` flops its list and walks it from the head; the model `softWalksM` is a `foldrM`.  `softWalksR` is the
Hoon's loop, `softWalks_eq` says that the model is that loop on the list reversed.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- `soft-walk`: `[src=@uvre ned=need k=sock res=@uvre]`. -/
def softWalkNoun (w : SoftWalk) : Noun := C (A w.1) (C (needNoun w.2.1) (C w.2.2.1.toNoun (A w.2.2.2)))

variable {Map : Type → Type} [HoonMap Map]

/-! The mode of `gen` through `crashM`, `+emir`, `+emit` (for the `KeepsDrop` instances of the models that call
them: `softWalkM`, `softConsM`; track PS). -/

instance keepsDrop_crashM {α : Type} : KeepsDrop (crashM : CM Map α) :=
  ⟨fun g r h => by simp [crashM] at h⟩

instance keepsDrop_emir (o : Nat) (b : Blob) : KeepsDrop (emir o b : CM Map Unit) :=
  ⟨fun g r h => by
    simp only [emir, Option.some.injEq] at h; subst h
    dsimp only
    split <;> rfl⟩

instance keepsDrop_emit (b : Blob) : KeepsDrop (emit b : CM Map Nat) := by
  unfold emit; keeps_drop

/-- The trap of `+soft-walks`. -/
def softWalksR : List SoftWalk → Nat → CM Map Nat
  | [], nxt => pure nxt
  | j :: t, nxt => do
    let n ← softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 nxt
    softWalksR t n

theorem softWalksR_eq : ∀ (l : List SoftWalk) (nxt : Nat), (softWalksR l nxt : CM Map Nat)
    = l.foldlM (fun n (j : SoftWalk) => softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt
  | [], nxt => rfl
  | j :: t, nxt => by
    rw [softWalksR, List.foldlM_cons]
    exact congrArg _ (funext fun n => softWalksR_eq t n)

theorem softWalks_eq (wal : List SoftWalk) (nxt : Nat) : (softWalksM wal nxt : CM Map Nat) = softWalksR wal.reverse nxt := by
  rw [softWalksR_eq, List.foldlM_reverse]
  rfl

end Link
end Formalization

#print axioms Formalization.Link.softWalks_eq

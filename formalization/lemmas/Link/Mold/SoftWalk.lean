import lemmas.Run.Model.Ska.CoerceSoft
import lemmas.Link.Mold.Soft
import lemmas.Link.Mold.Sock
import lemmas.Link.L2Fold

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

/-- A walk from its parts (the fold of the literal that the run of `+soft-cons` builds; with it, `listNoun_fold1
softWalkNoun` of `lemmas/Link/L2Fold.lean`). -/
theorem softWalk_fold (src : Nat) (ned : Need) (k : Sock) (res : Nat) :
    C (A src) (C (needNoun ned) (C k.toNoun (A res))) = softWalkNoun (src, ned, k, res) := rfl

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

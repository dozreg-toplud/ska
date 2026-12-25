import proofs.Link.Optimizer.Middle
import proofs.Sound.Optimizer.OptAliasLti
import proofs.Total.OptKeysT

/-!
# `+remove-empty-middle` of the Nock is the model's pass where no block ends in `%lti`

The link of the arm (proofs/generated/tools/linkgen/spec-22.txt) speaks of `removeEmptyMiddleL`, the loop at the jug that the Nock builds
(`readersH`: `+get-regs` of the Nock answers at a `%lti`, the model's does not).  Under `Opt.NoLti` that jug is the
restated function's (`rdFoldH_eq`), and the restated function equals the model function with no side condition
(`removeEmptyMiddleT_eq`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana Compiler Hoon

theorem removeEmptyMiddleL_eq (fuel : Nat) (bl : TreapMap mugF Blob) (h : Opt.NoLti bl) :
    removeEmptyMiddleL fuel bl = removeEmptyMiddle fuel bl := by
  have e : readersH bl = (readersT bl : FinMap Nat (FinMap Nat Unit)) := by
    unfold readersH
    rw [rdFoldH_eq bl h]
    rfl
  rw [← removeEmptyMiddleT_eq (M := FinMap) fuel bl]
  unfold removeEmptyMiddleL middleLoopL
  rw [middleLoopK_eq, e]
  rfl

end Link
end Formalization

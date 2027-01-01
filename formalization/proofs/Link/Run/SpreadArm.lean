import proofs.Model.Ska.CompRets
import proofs.Link.Support.GrowFormSoft

/-!
# `+spread` and `+whole-of`, for their links

Both arms call themselves twice, the second time on the state of the first: the instances say that a call keeps the
mode of `gen`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

instance keepsDropS_spreadS (nex : NextL S) (ret : Rets) : KeepsDropS (spreadS nex ret : CMS Map (List Nat × Nat)) := by
  fun_induction spreadS (Map := Map) nex ret <;> keeps_drop_soft

instance keepsDrop_wholeOf (ret : Rets) (v : List Nat) : KeepsDrop (wholeOf ret v : CM Map (List Pole × Nat)) := by
  fun_induction wholeOf (Map := Map) ret v <;> keeps_drop

end Link
end Formalization

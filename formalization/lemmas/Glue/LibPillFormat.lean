import lemmas.Glue.LibPill
import lemmas.Compiler.MookTon

/-!
# Glue: the format leaves of `libP` (`FormatLeaves13`)

Proved here: `rendRestTonFree` (`RendRestTonFree`) and `evalMookSame`
(`EvalMookSame`), from `Compiler/MookTon.lean`; `SkipMsgTonFree` from the
return of the cord alone (`skipMsgTonFree_of`), the tone half being
`skip_msg_ton`.

Open: `SkipMsgReturns` (the cord of `+skip` returns: `+sub`, `+scow %ud`
through the `co` core, `+crip` through `+rap`) and `SoftTankUnit`.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Pill Hoon Compiler

/-- **Leaf F1 proved.** -/
theorem rendRestTonFree : RendRestTonFree :=
  ⟨fun h t ton => rend_hunk_ton layer4 h t ton (A 0), fun dat ton => rend_spot_ton layer4 dat ton (A 0)⟩

/-- **Leaf F4 proved.** -/
theorem evalMookSame : EvalMookSame := fun yel ton cr hc _ => mookMsg_same yel ton (A 0) cr hc

/-- What is left of `SkipMsgTonFree`: the cord of `+skip` returns. -/
def SkipMsgReturns : Prop := ∀ yel, 1024 < yel → (skipN yel).isSome

/-- Leaf F3 from the return of the cord. -/
theorem skipMsgTonFree_of (h : SkipMsgReturns) : SkipMsgTonFree :=
  fun yel ton hy => ⟨skip_msg_ton layer4 ton (A 0) yel, h yel hy⟩

end Glue
end SkaModel
end Formalization

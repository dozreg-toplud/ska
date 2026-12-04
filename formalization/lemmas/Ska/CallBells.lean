import lemmas.Ska.NommSem

/-! # The bells of the direct calls of a nomm

`callBells` (moved here unchanged from `Ska/CompHintCls.lean` by track K17, so that the link of
`+inlined`, `Compiler/CompInlinedL.lean`, can name it without the hint class above it). -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The bells of the direct calls, anywhere. -/
def callBells : Nomm → List Bell
  | Nomm.cons p q => callBells p ++ callBells q
  | Nomm.n2 p q info => (match info with | some (b, _) => [b] | Option.none => []) ++ callBells p ++ callBells q
  | Nomm.n3 p => callBells p
  | Nomm.n4 p => callBells p
  | Nomm.n5 p q => callBells p ++ callBells q
  | Nomm.n6 p q r => callBells p ++ callBells q ++ callBells r
  | Nomm.n7 p q => callBells p ++ callBells q
  | Nomm.n10 _ v q => callBells v ++ callBells q
  | Nomm.n11s _ q _ => callBells q
  | Nomm.n11d _ h q _ => callBells h ++ callBells q
  | Nomm.n12 p q => callBells p ++ callBells q
  | Nomm.mean p _ q _ _ => callBells p ++ callBells q
  | _ => []

end Comp
end SkaModel
end Formalization

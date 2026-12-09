import lemmas.Compiler.CompSccLoopSoftFinGate
import lemmas.Ska.RunTotal

/-!
# The one walk lemma of the soft asks (track C9g)

`+kern`, `+mede` and `+collapse-lazy-atom` walk a lazy tree (`walkLazyS`) and, at a node whose label
holds a soft entry, ask (`+soft-ask`) a part of the node's target instead of writing ops.  What an ask
keeps depends on the node (its label and sure need) and on the state where the walk started, so the
walk lemma takes both as parameters:

* **`kcsN_walkLazyS`**: `walkLazyS f` keeps any invariant `I` (which may name the start state) when its
  gate `f oL sur` keeps `I` at every node meeting the consumer's clause `Q oL sur` (`Nodes Q`: the root
  and every fork and bond entry, to any depth).  `kcs_walkLazyS` (`Q := True`, `CompSccLoopSoftOk.lean`)
  is a case of it, and the walks of `CompRunAllReqOA.lean` call it (track M28: their own walk over
  `WalkP`, `kcsW_walkLazyS`, is gone; `walkP_entries` gives the nodes).

Instances: `DI`'s four asks (`Ska/DownParVRunAsk.lean`); `MI`'s are one more (its invariant and clause).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

section WalkNodes
variable {I : GenSf Map → Prop} {Q : Nat → Sure S → Prop} {f : Nat → Sure S → CMS Map Unit}
  (hf : ∀ o s, Q o s → KCS I (f o s))
include hf

/-- **The walk keeps `I`** when its gate does at every node meeting `Q` (track C9g; an instance of `as_walkLazyS`,
track M21). -/
theorem kcsN_walkLazyS : ∀ (o : Nat) (l : Lazy S), Nodes Q o l → KCS I (walkLazyS f o l) := fun o l hn =>
  as_walkLazyS kcs_bindSteps o l fun e he => by
    rcases List.mem_cons.mp he with rfl | h
    · exact hf _ _ hn.1
    · exact hf _ _ (hn.2 e h)

end WalkNodes

#check @kcsN_walkLazyS

end Comp
end SkaModel
end Formalization

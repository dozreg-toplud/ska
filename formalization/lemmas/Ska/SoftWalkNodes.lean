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
  and `kcsW_walkLazyS` (`WalkP`, at `CSet`, `CompRunAllReqOA.lean`) are cases of it.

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

mutual
/-- **The walk keeps `I`** when its gate does at every node meeting `Q` (track C9g). -/
theorem kcsN_walkLazyS : ∀ (o : Nat) (l : Lazy S), Nodes Q o l → KCS I (walkLazyS f o l)
  | o, mk s fk bd, hn => by
    unfold walkLazyS
    exact KCS.bind' (hf o s hn.1) fun _ => KCS.ite' _ (KCS.pure' _)
      (KCS.bind' (kcsN_walkForksS fk fun e he => hn.2 e (by simp only [entries, List.mem_append]; exact Or.inr he))
        fun _ => kcsN_walkBondsS bd fun e he => hn.2 e (by simp only [entries, List.mem_append]; exact Or.inl he))

theorem kcsN_walkForksS : ∀ (fk : List ((Nat × Lazy S) × (Nat × Lazy S))),
    (∀ e ∈ forkEntries fk, Q e.1 e.2.sure) → KCS I (walkForksS f fk)
  | [], _ => by unfold walkForksS; exact KCS.pure' _
  | ((oy, y), (on, n)) :: rest, hn => by
    unfold walkForksS
    exact KCS.bind' (kcsN_walkLazyS oy y ⟨hn (oy, y) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩)
      fun _ => KCS.bind' (kcsN_walkLazyS on n ⟨hn (on, n) (by simp [forkEntries]),
        fun e he => hn e (by simp [forkEntries, he])⟩)
      fun _ => kcsN_walkForksS rest fun e he => hn e (by simp [forkEntries, he])

theorem kcsN_walkBondsS : ∀ (bd : List (Nat × Lazy S)),
    (∀ e ∈ bondEntries bd, Q e.1 e.2.sure) → KCS I (walkBondsS f bd)
  | [], _ => by unfold walkBondsS; exact KCS.pure' _
  | (o, l) :: rest, hn => by
    unfold walkBondsS
    exact KCS.bind' (kcsN_walkLazyS o l ⟨hn (o, l) (by simp [bondEntries]), fun e he => hn e (by simp [bondEntries, he])⟩)
      fun _ => kcsN_walkBondsS rest fun e he => hn e (by simp [bondEntries, he])
end

end WalkNodes

#check @kcsN_walkLazyS

end Comp
end SkaModel
end Formalization

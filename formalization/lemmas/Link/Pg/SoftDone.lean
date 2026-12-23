import lemmas.RunS.SoftKeeps
import lemmas.Link.MoldsGen

/-!
# `+soft-done`: the mode of `gen` through `+soft-emit` (track PG, run three)

The loop of `+soft-done` (Hoon 5414) calls `+soft-emit` on each entry of `soft.gen` with the `gen` the last call
returned; the run of the loop needs the mode of that `gen` (`drop = false`) to go on.  `softEmit_keeps`
(lemmas/RunS/SoftKeeps.lean) has it for the model; here it is the instance `KeepsDrop` that the tactic `l2_drops`
of the link scripts looks for.
-/

namespace Formalization
namespace Link

open SkaModel SkaModel.Comp Compiler

instance keepsDrop_softEmit (o : Nat) (s : SoftCall) :
    KeepsDrop (softEmit o s : CM (TreapMap Hoon.mugF) Unit) :=
  ⟨fun g r h => (SkaModel.RunSpec.softEmit_keeps (Map := TreapMap Hoon.mugF) o s g r.1 r.2 h).2⟩

#print axioms keepsDrop_softEmit

end Link
end Formalization

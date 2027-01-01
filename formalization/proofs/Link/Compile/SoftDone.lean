import proofs.Sound.Run.SoftKeeps
import proofs.Link.Support.MoldsGen
import proofs.Link.Hoon.TreapList
import proofs.Model.Ska.CompRingCall

/-!
# `+soft-done`: the mode of `gen` through `+soft-emit`

The loop of `+soft-done` calls `+soft-emit` on each entry of `soft.gen` with the `gen` the last call
returned; the run of the loop needs the mode of that `gen` (`drop = false`) to go on.  `softEmit_keeps`
(proofs/Sound/Run/SoftKeeps.lean) has it for the model; here it is the instance `KeepsDrop` that the tactic `link_drops`
of the link scripts looks for.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

instance keepsDrop_softEmit (mine : Rets) (o : Nat) (s : SoftCall) :
    KeepsDrop (softEmit mine o s : CM (TreapMap Hoon.mugF) Unit) :=
  ⟨fun g r h => (SkaModel.RunSpec.softEmit_keeps (Map := TreapMap Hoon.mugF) mine o s g r.1 r.2 h).2⟩

end Link
end Formalization

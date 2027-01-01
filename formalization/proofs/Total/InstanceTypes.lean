import proofs.Total.RegFast
import proofs.Sound.Analysis.PokeModel
import proofs.Model.Checks.Ska.RawStGenCheck

/-!
# The types of the state of the instance

The three types from which the state of the instance is made: `JX` (the rest of `long-ska`), `CRX` (the rest of the
cache) and `StX` (the state).  They stand in a file of their own, apart from the proofs about them, because the
encoders of the state (`proofs/Link/State/StateEncoders.lean`) need these types and nothing else of those proofs.
The generated second facts of the trap of `+run` use the encoders, and with the types here they do not wait for
the long line of files under `proofs/Sound/Run` and `proofs/Sound/Compile` to be built.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel

/-- **The rest of `long-ska` in the instance**: the registrations of the scan model, `call.cole.jets` and `held`.  (The
flags `pure`, `total` of `code.long-ska` are in the entries of the code table, `VarEntry.flags`.) -/
structure JX (M : Type → Type → Type) (R : Type) where
  reg : R
  cole : M Bell Ring
  /-- `held.long-ska`, `(map bell [hel=cape fre=cape])`: what every call site of a compiled bell holds of its
  subject (the held rule), and what every call site makes anew for the call (the made-anew rule).  The analysis
  model does not thread it (no law reads it as a fact), so it stands with the rest of `long-ska`. -/
  held : M Bell (Cape × Cape)

/-- **The rest of the cache in the instance**: `sure.cache`, `inl.cache` and `rets.cache` (the mold is
`[nary mono sccs rets inl sure]`). -/
structure CRX (M : Type → Type → Type) where
  sure : M Bell NeedOrd
  inl : M Bell Nomm
  rets : M Bell Rets

end Formalization.SkaModel.Total

namespace Formalization
namespace SkaModel
namespace QRet

open Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.PokeM Formalization.SkaModel.Total

/-- The state of the instance. -/
abbrev StX (M : Type → Type → Type) (H : Type) : Type := CSt M TM (JX M Total.Regs) H (CRX M)

end QRet
end SkaModel
end Formalization

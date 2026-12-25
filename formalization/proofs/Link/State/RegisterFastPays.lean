import proofs.generated.Link.RegisterFast.SecondFact
import proofs.Link.Library.LibPill
import proofs.Link.State.PokeArm

/-! # `+register-fast` on the pill's core

The generated link `Gen.RegisterFast.«s8/register-fast».link` at the pill's own core `ana` and library `libP`,
stated on `nock`: the text of `RegisterFastLink` (`proofs/Link/Analysis/RegisterFastRegs.lean`), with no
hypothesis. -/

namespace Formalization.Link
open Nock SkaModel Formalization.Pill Formalization.Compiler

set_option maxRecDepth 100000 in
theorem registerFast_ctx : fits Gen.RegisterFast.store Gen.RegisterFast.register_fast_context ana := by prove_fits_constant

theorem registerFast_link : ∀ (h f : Sock) (r : Total.Regs) (p : Bool × Total.Regs),
    Total.Regs.registerFast h f r = some p →
    nock (C register_fast.battery (C (C h.toNoun (C f.toNoun r.toNoun)) ana)) register_fast.battery
      = some (C (flag p.1) p.2.toNoun) := by
  intro h f r p hp
  have hm := Gen.RegisterFast.«s8/register-fast».link SkaModel.Glue.libP registerFast_ctx h f r
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) p hp (A 0) []
  rw [show register_fast.battery = Gen.RegisterFast.formula8 by kernel_rfl]
  exact nock_of_minkR hm

end Formalization.Link

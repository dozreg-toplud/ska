import lemmas.Link.Gen.RegisterFast.L2
import lemmas.Glue.LibPill
import lemmas.Link.State.PokeArm

/-! # `+register-fast` on the pill's core (helpers k25, k28; rows pass one)

The link `Gen.RegisterFast.«s8/register-fast».l2` at the pill's own core `ana` and library `libP`, stated on `nock`:
the text of `Compiler.RegFastPays` (track ANA) and `Gate.RegisterFastL` (track GATE), with no hypothesis.  The proof
is helper k25's. -/

namespace Formalization.Link
open Nock SkaModel Formalization.Pill Formalization.Compiler

set_option maxRecDepth 100000 in
theorem registerFast_ctx : den Gen.RegisterFast.st Gen.RegisterFast.register_fast_ctxK ana := by den_fitH

theorem registerFast_pays : ∀ (h f : Sock) (r : Total.Regs) (p : Bool × Total.Regs),
    Total.registerFastN h f r = some p →
    nock (C register_fast.battery (C (C h.toNoun (C f.toNoun r.toNoun)) ana)) register_fast.battery
      = some (C (flag p.1) p.2.toNoun) := by
  intro h f r p hp
  have hm := Gen.RegisterFast.«s8/register-fast».l2 SkaModel.Glue.libP registerFast_ctx h f r
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) p hp (A 0) []
  rw [show register_fast.battery = Gen.RegisterFast.fol8 by kernel_rfl]
  exact nock_of_minkR hm

#print axioms registerFast_pays

end Formalization.Link

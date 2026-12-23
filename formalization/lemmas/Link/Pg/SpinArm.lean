import lemmas.Link.Lib.Higher

/-!
# The arm of the wet gate `+spin` on layer two (track PG, run three)

`+spin` is a wet gate, `|*  [a=(list) b=* c=_|=(^ [** +<+])]`.  The arms of the wet `+turn` and `+roll` have a
CONSTANT bunt (`7 [8 [1 BUNT] [1 battery] 0 1] ..`), so the analysis runs them at compile time and a caller's nomm
calls the battery directly.  The bunt of `+spin` is COMPUTED: `(list)` is `9 1407 0 3` (the arm `+list` of layer
one) kicked twice, and the bunt of `c` is a gate that holds the subject.  So the bell `s15/spin` (the formula
`Pill.spin.arm` on the subject `Pill.layer2`) is really called by a caller's nomm (helper k9, `+copy-lazy`), and the
run stops at `minkR lib gul tr Pill.layer2 Pill.spin.arm` unless it has this fact.

`spinArm_l2`: the arm returns the gate `[spin.battery spinBunt layer2]`.  The bunt is left opaque (the kernel
computes it once): a caller replaces the sample (`10 [6 ..]`) and calls the battery, where `spin_l2`
(lemmas/Link/Lib/Higher.lean) takes over.  Used by the link scripts through the row `Pill.spin.arm` of `STDLEM`
(tools/linkgen/l2gen.py).  (The same two facts stand in the old tree, `spin_arm_l2` and `spin_gate_eq` of
lemmas/Compiler/CompCopyLib.lean, on `nock`; they are proved here again so that a generated table does not import
that tree.)
-/

namespace Formalization
namespace Link

open Nock SkaModel Pill

/-- The gate that the arm of `+spin` builds on layer two, computed by the kernel. -/
noncomputable def spinGate : Noun := (evalFuel 2000 layer2 spin.arm).getD (A 0)

theorem spinArm_nock : nock layer2 spin.arm = some spinGate := nock_of_evalFuel (fuel := 2000) (by kernel_rfl)

/-- Its sample: the bunt of `[a=(list) b=* c=_|=(^ [** +<+])]`. -/
noncomputable def spinBunt : Noun := (slot? 6 spinGate).getD (A 0)

theorem spinGate_eq : spinGate = C spin.battery (C spinBunt layer2) := by kernel_rfl

/-- **The arm of the wet `+spin`** on layer two: the gate with the battery of `+spin`, its bunt, layer two. -/
theorem spinArm_l2 (lib : Lib) (gul : Noun) (tr : Trace) :
    minkR lib gul tr layer2 spin.arm = some (Tone.zero (C spin.battery (C spinBunt layer2))) := by
  rw [← spinGate_eq]
  exact minkR_of_nock lib gul tr spinArm_nock

#print axioms spinArm_l2

end Link
end Formalization

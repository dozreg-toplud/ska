import lemmas.Link.Lib.SetOps
import lemmas.Link.Mold.OptOnce

/-!
# `+sy` on layer two (helper k23)

`+sy` of hoon.hoon is `si:nl`, a wet gate in the core `+nl`.  The bell `s15/sy` builds the gate on the subject
`Pill.layer2` and a caller replaces the sample and calls the gate `s15/sy/$`, `(~(gas in *(set)) a)` with `+in` read at
slot 15.  `syArm_l2`: the arm, by the kernel (as `spinArm_l2` of lemmas/Link/Pg/SpinArm.lean); the bunt stays opaque.
`syGate_l2`: the gate on a list of atoms is `syL`, the look set of the list.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp

/-- The formula of the arm `+sy`. -/
def syArm : Noun := C (A 7) (C (C (A 9) (C (A 175) (C (A 0) (A 1)))) (C (A 9) (C (A 10) (C (A 0) (A 1)))))

/-- The formula of the gate `+sy`. -/
def syBat : Noun := C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 1))))
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 15)))) nh2f957d2c0088)) comp.hc5808a113229)))

noncomputable def syGate : Noun := (evalFuel 2000 layer2 syArm).getD (A 0)

theorem syArm_nock : nock layer2 syArm = some syGate := nock_of_evalFuel (fuel := 2000) (by kernel_rfl)

/-- The sample of the gate and the battery of the core `+nl`. -/
noncomputable def syBunt : Noun := (slot? 6 syGate).getD (A 0)
noncomputable def nlBat : Noun := (slot? 14 syGate).getD (A 0)

theorem syGate_eq : syGate = C syBat (C syBunt (C nlBat layer2)) := by kernel_rfl

/-- **The arm `+sy`** on layer two. -/
theorem syArm_l2 (lib : Lib) (gul : Noun) (tr : Trace) :
    minkR lib gul tr layer2 syArm = some (Tone.zero (C syBat (C syBunt (C nlBat layer2)))) := by
  rw [← syGate_eq]
  exact minkR_of_nock lib gul tr syArm_nock

theorem sy_gate (l : List Noun) (B out : Noun) (h : gasInF mugF (A 0) l = some out) :
    nock (C syBat (C (listN l) (C B layer2))) syBat = some out := by
  have hg := gas_in_gate l (A 0) out h
  nock_open syBat
  simp [nh2f957d2c0088, nh04cea99e3f91, nh9b8bee008c88, nhffd13a8c57dc, nhdcffa01abc8b, nh2f8564d9a255, nh9d5312e12a2d,
    comp.hc5808a113229, comp.h3a8a0573cb23, comp.h0c47e6a1c2cd, comp.h9d5312e12a2d,
    nock_exec, in_arm, in.arm_at, in.gas.arm_at, gas_in_arm, hg]

/-- **The gate `+sy`** on a list of atoms: the look set of the list. -/
theorem syGate_l2 (lib : Lib) (l : List Nat) (B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C syBat (C (listNoun A l) (C B layer2))) syBat
      = some (Tone.zero (HoonSet.toNoun (syL l))) := by
  have h := gasInF_cs l HoonSet.empty
  rw [HoonSet.toNoun_empty] at h
  rw [listNoun_listN, syL, ← silt_cs_ls]
  exact minkR_of_nock lib gul tr (sy_gate _ _ _ h)

#print axioms syArm_l2
#print axioms syGate_l2

end Link
end Formalization

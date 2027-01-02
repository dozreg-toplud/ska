import proofs.Link.Analysis.HeSock
import proofs.Nock.KernelRfl

/-!
# `+mask-mug`, `+he-sig-in` and `+he-sig`

The two hashes that `+recursive-call` compares before its tests, of the analysis core `ana`.  `+mask-mug` (arm `84`)
is `Ana.maskMug`, `+he-sig-in` (arm `5623`) is `Ana.heSigIn` and `+he-sig` (arm `10942`) is `Ana.heSig`, each with the
pill's `+mug`.  The arms are cut from `ana` here, by the kernel.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

set_option linter.unusedSimpArgs false

/-- The battery of the gate `+mask-mug`. -/
def maskMugBat : Noun :=
  (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 12217) (C (A 0) (A 32767)))) (C (A 9)
  (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A
  31)))) (C (A 9) (C (A 341) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A
  0) (A 29)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2))))))))))

/-- The arm `+mask-mug`. -/
def maskMugArm : Noun :=
  C (A 8) (C (C (A 1) (C (A 1) (C (A 1) (A 0)))) (C (C (A 1) maskMugBat) (C (A 0) (A 1))))

theorem maskMug_at : slot? 84 ana = some maskMugArm := by kernel_rfl

@[nock_exec] theorem maskMug_arm (d : Noun) :
    nock d maskMugArm = some (C maskMugBat (C (C (A 1) (C (A 1) (A 0))) d)) := by
  unfold maskMugArm; simp only [nock_exec]

/-- The battery of the gate `+he-sig-in`. -/
def heSigInBat : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 0)
  (A 12)) (C (C (A 8) (C (C (A 9) (C (A 2676) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7)
  (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6)
  (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0) (A 12))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A
  12217) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))))))
  (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 1) (A 1))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A
  13))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 1)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C
  (A 8) (C (C (A 9) (C (A 756) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0)
  (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) (C (A 0) (A 26)))) (C (A 0) (A 1)))))))) (C (A
  7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 25)) (C (A 0) (A 27)))) (C (A 0) (A
  1)))))))))) (C (A 0) (A 2))))))))))))))))

/-- The arm `+he-sig-in`. -/
def heSigInArm : Noun :=
  C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) heSigInBat) (C (A 0) (A 1))))

theorem heSigIn_at : slot? 5623 ana = some heSigInArm := by kernel_rfl

@[nock_exec] theorem heSigIn_arm (d : Noun) :
    nock d heSigInArm = some (C heSigInBat (C (C (A 1) (A 0)) d)) := by
  unfold heSigInArm; simp only [nock_exec]

/-- The battery of the gate `+he-sig`. -/
def heSigBat : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A
  8) (C (C (A 9) (C (A 5623) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0)
  (A 29)))) (C (A 0) (A 2)))))))))))

/-- The arm `+he-sig`. -/
def heSigArm : Noun :=
  C (A 7) (C (C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) heSigBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A
  1953718630) (C (A 1) (C (A 113702601581928) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))

theorem heSig_at : slot? 10942 ana = some heSigArm := by kernel_rfl

@[nock_exec] theorem heSig_arm (d : Noun) :
    nock d heSigArm = some (C heSigBat (C (C (A 1) (A 0)) d)) := by
  unfold heSigArm; simp only [nock_exec]

/-- **The gate `+mask-mug`** is `Ana.maskMug`. -/
theorem mask_mug_gate (c : Cape) (s : Sock) :
    nock (C maskMugBat (C (C c.toNoun s.toNoun) ana)) maskMugBat = some (A (maskMug mugF c s)) := by
  have h1 := ca_app_pill c s
  have h2 := mug_layer2 (Ca.app c s).toNoun
  have hlib : slot? 7 ana = some lib := patch_prod.lib.arm_at
  unfold maskMugBat maskMug
  simp [nock_exec, hlib, ana_layer2, ca.lib.arm_at, ca_lib_arm, ca.app.arm_at, ca_app_arm, h1, Pill.mug.arm_at, h2]

theorem endIn_layer2 : EndIn layer2 := ⟨end.arm_at, ⟨bex.arm_at, arith_layer1.2.2.1⟩, arith_layer1.2.2.2.2.2.2.2.2.2.2.2⟩

theorem conIn_layer2 : ConIn layer2 := mugNeeds_layer2.2.1.2.1.1

theorem disIn_layer2 : DisIn layer2 := mugNeeds_layer2.2.1.2.2.2.2.1

/-- **The gate `+he-sig-in`** is `Ana.heSigIn`. -/
theorem he_sig_in_gate : ∀ (c : Cape) (d : Noun),
    nock (C heSigInBat (C (C c.toNoun d) ana)) heSigInBat = some (A (heSigIn mugF c d))
  | .yes, d => by
    have h1 := mug_layer2 d
    have h2 := end_gate layer2 endIn_layer2 _ 0 12 (mugF d) (BiteIs.cell 0 12)
    have h3 := bex_gate layer2 endIn_layer2.2.1.2 (mugF d % 4096)
    simp only [Nat.pow_zero, Nat.one_mul, Nat.reducePow] at h2
    unfold heSigInBat heSigIn
    simp [nock_exec, Cape.toNoun, ana_layer2, Pill.mug.arm_at, h1, end.arm_at, end_arm, h2, bex.arm_at, bex_arm, h3]
  | .no, d => by
    unfold heSigInBat heSigIn
    simp [nock_exec, Cape.toNoun]
  | .cell a b, .atom n => by
    unfold heSigInBat heSigIn
    simp [nock_exec, Cape.toNoun]
  | .cell a b, .cell x y => by
    have h1 := he_sig_in_gate a x
    have h2 := he_sig_in_gate b y
    have h3 := con_gate layer2 conIn_layer2.2 (heSigIn mugF a x) (heSigIn mugF b y)
    conv => lhs; arg 2; unfold heSigInBat
    simp [nock_exec, Cape.toNoun, ana_layer2, h1, h2, con.arm_at, con_arm, h3, heSigIn]

/-- **The gate `+he-sig`** is `Ana.heSig`. -/
theorem he_sig_gate (s : Sock) :
    nock (C heSigBat (C s.toNoun ana)) heSigBat = some (A (heSig mugF s)) := by
  cases s with
  | void => unfold heSigBat heSig; simp [nock_exec, Sock.toNoun]
  | mk c d =>
    have h := he_sig_in_gate c d
    unfold heSigBat heSig
    simp [nock_exec, Sock.toNoun, heSigIn_at, h]

end Compiler
end Formalization

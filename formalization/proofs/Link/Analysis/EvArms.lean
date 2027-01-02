import proofs.Link.Analysis.EvEval
import proofs.Link.Analysis.RecCall
import proofs.Link.Analysis.FolLoopLink
import proofs.Link.Library.Bits

/-!
# The small arms that the fold of a call reads

`+kon-of` (arm `1532` of the analysis core `ana`) is `Ana.konOf`, `+ev-bat` (arm `175092`) is `Ana.evBat`, `+battery-of`
(arm `4` of the library core) answers exactly where `Ana.batteryOf` does, `+ev-deep` (arm `1375`) is `Ana.evDeep`, and
the arms `+ev` and `+eval:ev` build the gate that `EvLink` speaks of.  The arms are cut from the pill by the kernel.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

set_option linter.unusedSimpArgs false

/-- The battery of the gate `+kon-of`. -/
def konOfBat : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A
  1)) (C (A 0) (A 13)))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0)))))
  (C (C (A 1) (A 1)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A
  0) (A 31)))) (C (A 9) (C (A 4) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0)
  (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 24))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3))
  (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 25))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2))))))))))))) (C (A
  6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 7) (C (C (A
  9) (C (A 42) (C (A 0) (A 31)))) (C (A 9) (C (A 95) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C
  (C (A 0) (A 29)) (C (A 0) (A 28)))) (C (A 0) (A 2)))))))) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8)
  (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 31)))) (C (A 9) (C (A 4) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A
  10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 24))) (C (A 0)
  (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 25))) (C (A 0) (A
  1)))))))))) (C (A 0) (A 2)))))))))))))))))))

/-- The arm `+kon-of`. -/
def konOfArm : Noun := C (A 8) (C (C (A 1) (C (A 0) (A 1))) (C (C (A 1) konOfBat) (C (A 0) (A 1))))

theorem konOf_at : slot? 1532 ana = some konOfArm := by kernel_rfl

@[nock_exec] theorem konOf_arm (d : Noun) : nock d konOfArm = some (C konOfBat (C (C (A 0) (A 1)) d)) := by
  unfold konOfArm; simp only [nock_exec]

theorem ca_lot_arm (d : Noun) : nock d ca.lot.arm = some (C ca.lot.battery (C (C (A 1) (A 0)) d)) := by
  nock_open ca.lot.arm; simp only [nock_exec]

/-- **The gate `+kon-of`** is `Ana.konOf`. -/
theorem kon_of_gate (kon : Cape) : ∀ src : Noun,
    nock (C konOfBat (C (C src kon.toNoun) ana)) konOfBat = some (konOf kon src).toNoun
  | .atom a => by
    have h1 := ca_lot_pill kon a
    conv => lhs; arg 2; unfold konOfBat
    by_cases h0 : a = 0
    · subst h0; simp [nock_exec, konOf, Cape.toNoun]
    · have h0' : ¬ (0 = a) := fun h => h0 h.symm
      have hl : ∃ r, Ca.lot kon a = some r := by simp [Ca.lot, h0]
      obtain ⟨r, hr⟩ := hl
      rw [hr, Option.map_some] at h1
      cases kon <;> simp only [Cape.toNoun] at h1 ⊢ <;>
        simp [nock_exec, konOf, h0, h0', hr, ana_lib, ca.lib.arm_at, ca_lib_arm, ca.lot.arm_at, ca_lot_arm, h1, Cape.toNoun]
  | .cell x y => by
    have h1 := kon_of_gate kon x
    have h2 := kon_of_gate kon y
    have h3 := ca_con_gate (C ca.battery lib) (konOf kon x) (konOf kon y)
    conv => lhs; arg 2; unfold konOfBat
    cases kon <;> simp only [Cape.toNoun] at h1 h2 ⊢ <;>
      simp [nock_exec, konOf, ana_lib, ca.lib.arm_at, ca_lib_arm, ca.con.arm_at, ca_con_arm, h1, h2, h3]

theorem evDeep_at : slot? 1375 ana = some (C (A 1) (A 1024)) := by kernel_rfl

/-- The battery of the gate `+ev-bat`. -/
def evBatBat : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 342) (C (A 0) (A 1))))))
  (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A
  0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1)
  (A 0)) (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 63)))) (C (A 9) (C (A 22) (C (A 0) (A
  1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 6) (C
  (C (A 3) (C (A 0) (A 5))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A
  5)))))) (C (A 1) (A 0))))))))))

/-- The arm `+ev-bat`. -/
def evBatArm : Noun := C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) evBatBat) (C (A 0) (A 1))))

theorem evBat_at : slot? 175092 ana = some evBatArm := by kernel_rfl

@[nock_exec] theorem evBat_arm (d : Noun) : nock d evBatArm = some (C evBatBat (C (C (A 1) (A 0)) d)) := by
  unfold evBatArm; simp only [nock_exec]

/-- **The gate `+ev-bat`** is `Ana.evBat`. -/
theorem ev_bat_gate (s : Sock) :
    nock (C evBatBat (C s.toNoun ana)) evBatBat = some (unitNoun id (evBat s)) := by
  have h1 := so_pull_pill s 2
  obtain ⟨p, hp⟩ := so_pull_some (a := 2) (by omega) s
  rw [hp, Option.map_some] at h1
  unfold evBatBat evBat
  rw [hp]
  generalize s.toNoun = ns at h1 ⊢
  cases p with
  | void =>
    simp only [Sock.toNoun] at h1
    simp [nock_exec, ana_lib, so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm, h1, Sock.toNoun, unitNoun]
  | mk c d =>
    have h2 := ca_all_gate (C ca.battery lib) c
    simp only [Sock.toNoun] at h1
    cases d <;> cases ha : Ca.all c <;> rw [ha] at h2 <;>
      simp [nock_exec, ana_lib, so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm, h1, Sock.toNoun, unitNoun,
        ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm, h2, ha, Hoon.loob]

/-- The battery of the gate `+xeb`. -/
def xebBat : Noun :=
  (C (A 8) (C (C (A 9) (C (A 10710) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0)
  (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 14)))) (C (A 0) (A 2))))))))

/-- The hint of the arm `+xeb`. -/
def xebHint : Noun :=
  (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 6448504) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1))))

/-- The arm `+xeb`. -/
def xebArm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) xebBat) (C (A 0) (A 1))))) xebHint)

theorem xeb_at : slot? 10716 layer2 = some xebArm := by kernel_rfl

@[nock_exec] theorem xeb_arm (d : Noun) : nock d xebArm = some (C xebBat (C (A 0) d)) := by
  unfold xebArm xebHint; simp only [nock_exec]

theorem xeb_gate (n : Nat) : nock (C xebBat (C (A n) layer2)) xebBat = some (A (Hoon.metF 0 n)) := by
  have h := met_gate layer2 Link.bits_layer2.1 0 n
  unfold xebBat
  simp [nock_exec, met.arm_at, met_arm, h]

/-- The battery of the gate `+battery-of`. -/
def batteryOfBat : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C
  (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C
  (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C
  (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A
  1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A
  16383)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A
  2)))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10716) (C (A 0) (A 16383)))) (C (A 9) (C (A 2)
  (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10716) (C (A 0)
  (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 125))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 8)
  (C (C (A 9) (C (A 2399) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0)
  (A 14)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 8) (C (C (A 9) (C
  (A 21438) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1)
  (A 0)) (C (A 8) (C (C (A 9) (C (A 79) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A
  6)) (C (A 0) (A 14)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 253)))) (C (A 0) (A 2)))))))))) (C (C (C (A 1) (A 0))
  (C (A 0) (A 14))) (C (A 1) (A 0)))))))))))))) (C (A 1) (A 0)))))

/-- The arm `+battery-of`. -/
def batteryOfArm : Noun := C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) batteryOfBat) (C (A 0) (A 1))))

theorem batteryOf_at : slot? 4 lib = some batteryOfArm := by kernel_rfl

@[nock_exec] theorem batteryOf_arm (d : Noun) :
    nock d batteryOfArm = some (C batteryOfBat (C (C (A 0) (A 0)) d)) := by
  unfold batteryOfArm; simp only [nock_exec]

/-- **The gate `+battery-of`** answers exactly where `Ana.batteryOf` does. -/
theorem battery_of_gate (s f : Noun) : ∃ u : Option Noun,
    nock (C batteryOfBat (C (C s f) lib)) batteryOfBat = some (unitNoun id u) ∧ u.isSome = batteryOf s f := by
  rcases s with s | ⟨s1, s2⟩
  rotate_left
  · exact ⟨none, by unfold batteryOfBat; simp [nock_exec, unitNoun], by simp [batteryOf]⟩
  rcases f with f | ⟨f1, f2⟩
  rotate_left
  · exact ⟨none, by unfold batteryOfBat; simp [nock_exec, unitNoun], by simp [batteryOf]⟩
  by_cases hs : s = 0
  · subst hs; exact ⟨none, by unfold batteryOfBat; simp [nock_exec, unitNoun], by simp [batteryOf]⟩
  by_cases hf : f = 0
  · subst hf
    have hs' : ¬ (0 = s) := fun h => hs h.symm
    exact ⟨none, by unfold batteryOfBat; simp [nock_exec, unitNoun, hs'], by simp [batteryOf]⟩
  have hs' : ¬ (0 = s) := fun h => hs h.symm
  have hf' : ¬ (0 = f) := fun h => hf h.symm
  obtain ⟨ha, hsu, hm, _, _, _, _, _, _, _, hdv, hmd⟩ := Hoon.arith_layer1
  have h1 := peg_gate layer1 ⟨ha, hmd, hm, hdv⟩ s (by omega) 2 (by omega)
  rw [show Hoon.pegF s 2 = 2 * s by rw [pegF_two]; omega] at h1
  have h2 := xeb_gate (2 * s)
  have h3 := xeb_gate f
  have h4 := lth_gate layer1 Hoon.arith_layer1.2.2.2.1.2 (Hoon.metF 0 f) (Hoon.metF 0 (2 * s))
  have h5 := sub_gate layer1 hsu.2 (Hoon.metF 0 (2 * s)) (Hoon.metF 0 f)
  have h6 := fun k => rsh_gate layer2 Link.bits_layer2.1 (C (A 0) (A k)) 0 k f (BiteIs.cell 0 k)
  simp only [Nat.pow_zero, Nat.one_mul] at h6
  by_cases hlt : Hoon.metF 0 f < Hoon.metF 0 (2 * s)
  · refine ⟨none, ?_, by simp [batteryOf, hlt]⟩
    unfold batteryOfBat
    simp [nock_exec, unitNoun, hs', hf', ca.lib.layer1.arm_at, ca.lib.layer2.arm_at, peg.arm_at, peg_arm, h1, xeb_at, h2, h3,
      lth.arm_at, lth_arm, h4, hlt, Hoon.loob]
  · have h7 := h6 (Hoon.metF 0 f - Hoon.metF 0 (2 * s))
    by_cases he : 2 * s = f / 2 ^ (Hoon.metF 0 f - Hoon.metF 0 (2 * s))
    · refine ⟨some (A (2 * s)), ?_, by simp [batteryOf, hlt, hs, hf, ← he]⟩
      rw [← he] at h7
      unfold batteryOfBat
      simp [nock_exec, unitNoun, hs', hf', ca.lib.layer1.arm_at, ca.lib.layer2.arm_at, peg.arm_at, peg_arm, h1, xeb_at, h2, h3,
        lth.arm_at, lth_arm, h4, hlt, Hoon.loob, sub.arm_at, sub_arm, h5 (by omega), rsh.arm_at, rsh_arm, h7]
    · refine ⟨none, ?_, by simp [batteryOf, he]⟩
      unfold batteryOfBat
      simp [nock_exec, unitNoun, hs', hf', ca.lib.layer1.arm_at, ca.lib.layer2.arm_at, peg.arm_at, peg_arm, h1, xeb_at, h2, h3,
        lth.arm_at, lth_arm, h4, hlt, Hoon.loob, sub.arm_at, sub_arm, h5 (by omega), rsh.arm_at, rsh_arm, h7, he]

/-! ## The arms `+ev` and `+eval:ev` -/

/-- The battery of the door `+ev`. -/
noncomputable def evCoreBat : Noun := (slot? 24365 ana).getD (A 0)

/-- The bunt of the sample of `+ev`. -/
def evBunt : Noun :=
  (C (C (A 1) (A 0)) (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))) (C (A 0) (C (A 0) (C (A 0) (A 1))))))

/-- The hint of the arm `+ev`. -/
def evHint : Noun :=
  (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 30309) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1))))

/-- The arm `+ev`. -/
noncomputable def evArm : Noun :=
  C (A 7) (C (C (A 8) (C (C (A 1) evBunt) (C (C (A 1) evCoreBat) (C (A 0) (A 1))))) evHint)

theorem ev_at : slot? 380 ana = some evArm := by kernel_rfl

/-- The bunt of the sample of `+eval:ev`. -/
def evEvalBunt : Noun :=
  (C (A 0) (C (A 0) (A 0)))

/-- The hint of the arm `+eval:ev`. -/
def evEvalHint : Noun :=
  (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 1818326629) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1))))

/-- The battery of the gate `+eval:ev`. -/
noncomputable def evEvalBat : Noun := (slot? 114413 evCoreBat).getD (A 0)

/-- The arm `+eval:ev`. -/
noncomputable def evEvalArm : Noun :=
  C (A 7) (C (C (A 8) (C (C (A 1) evEvalBunt) (C (C (A 1) evEvalBat) (C (A 0) (A 1))))) evEvalHint)

theorem evEval_at : slot? 1787 evCoreBat = some evEvalArm := by kernel_rfl

theorem ev_arm (d : Noun) : nock d evArm = some (C evCoreBat (C evBunt d)) := by
  unfold evArm evHint; simp only [nock_exec]

theorem evEval_arm (d : Noun) : nock d evEvalArm = some (C evEvalBat (C evEvalBunt d)) := by
  unfold evEvalArm evEvalHint; simp only [nock_exec]

theorem evArm_far : FFar evArm := by decide +kernel
theorem evEvalArm_far : FFar evEvalArm := by decide +kernel
theorem evEvalBat_cut : ftrunc 8 evEvalBat = evEvalCut := by decide +kernel

/-- The gate `+eval:ev` is not among the formulas that an evaluator runs as `nock` does. -/
theorem FFar.ne_evEval {f : Noun} (h : FFar f) : f ≠ evEvalBat :=
  fun e => h.2.2.2.2.2.2.2.2.2.2.2 (e ▸ evEvalBat_cut)

theorem evCore_eq : evCore = C evCoreBat (C evBunt ana) := by
  unfold evCore; rw [ev_at, Option.bind_some, ev_arm]; rfl

theorem evDoor_eq (suk reg hot sta src kok : Noun) :
    evDoor suk reg hot sta src kok = C evCoreBat (C (C suk (C reg (C hot (C sta (C src kok))))) ana) := by
  unfold evDoor; rw [evCore_eq]; simp [nock_exec]

/-- The core of the gate `+eval:ev` that the analysis slams. -/
noncomputable def evGate {R : Type} (regsNoun : R → Noun) (c : EvCall R) : Noun :=
  C evEvalBat (C (C c.fol (C (A c.fuel) (flag c.cor)))
    (C evCoreBat (C (C c.suk.toNoun (C (regsNoun c.reg) (C (A 0) (C (flag c.sta) (C c.src c.kok.toNoun))))) ana)))

/-- The evaluator `c` runs the gate `+eval:ev` as `ev`. -/
def EvRuns {R : Type} (c : Noun → Noun → Option Noun) (regsNoun : R → Noun) (ev : EvCall R → Option EvEnd) : Prop :=
  ∀ q, c (evGate regsNoun q) evEvalBat = (ev q).map EvEnd.toNoun

/-- **The gate `+eval:ev`**, where `EvLink` holds. -/
theorem ev_eval_gate {ev : EvCall Total.Regs → Option EvEnd} (h : EvLink ev) (q : EvCall Total.Regs) (e : EvEnd)
    (he : ev q = some e) : nock (evGate Total.Regs.toNoun q) evEvalBat = some e.toNoun := by
  rw [← h q e he, evDoor_eq]
  unfold evSlam evGate
  rw [show slot? 2811 (C evCoreBat (C (C q.suk.toNoun (C q.reg.toNoun (C (A 0) (C (flag q.sta) (C q.src q.kok.toNoun))))) ana))
    = some evEvalArm from by rw [← evEval_at]; simp [nock_exec], Option.bind_some, evEval_arm]
  simp [nock_exec]

attribute [irreducible] evCoreBat evArm evEvalBat evEvalArm

end Compiler
end Formalization

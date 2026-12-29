import proofs.generated.ArmParts.WorkerAxes
import proofs.generated.ArmParts.WorkerCut
import proofs.Link.Workers.Kept
import proofs.generated.Link.RemoveDeadCode.SecondFact.s7_get_regs

namespace Formalization.Link.Workers.Trim
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Worker SkaModel.Opt
open Gen.RemoveDeadCode
attribute [local irreducible] optimizeContext layer2

noncomputable def rctx := (slot? WorkerAxis.s5ToS7 optimizeContext).getD (A 0)

theorem rctx_at : slot? WorkerAxis.s5ToS7 optimizeContext = some rctx := by
  unfold rctx optimizeContext
  kernel_rfl

theorem rctx_l2 : slot? WorkerAxis.s7ToLayer2 rctx = some layer2 := by
  unfold rctx optimizeContext layer2
  kernel_rfl

noncomputable def safeArm := (slot? armtab.«s7/get-reg-safe-assignment».cax rctx).getD (A 0)
noncomputable def regsArm := (slot? armtab.«s7/get-regs».cax rctx).getD (A 0)
noncomputable def regsFol := plainBody regsArm

theorem safe_at : slot? armtab.«s7/get-reg-safe-assignment».cax rctx = some safeArm := by
  unfold safeArm rctx optimizeContext
  kernel_rfl

theorem regs_at : slot? armtab.«s7/get-regs».cax rctx = some regsArm := by
  unfold regsArm rctx optimizeContext
  kernel_rfl

theorem safe_gate : nock rctx safeArm = some (C safeBody (C (plainBunt safeArm) rctx)) := by
  have h : PlainArm safeArm := by
    unfold PlainArm plainBody plainBunt safeArm rctx optimizeContext
    kernel_rfl
  have e : plainBody safeArm = safeBody := by
    unfold plainBody safeArm rctx optimizeContext
    kernel_rfl
  rw [← e]; exact plainArm_nock h _

theorem regs_gate : nock rctx regsArm = some (C regsFol (C (plainBunt regsArm) rctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt regsArm rctx optimizeContext
  kernel_rfl

set_option maxHeartbeats 2400000 in
theorem safe_link (p : Pole) :
    nock (C safeBody (C p.toNoun rctx)) safeBody = some (unitNoun A (safeAssign p)) := by
  cases p <;> simp [safeBody,nock_exec,Pole.toNoun,safeAssign,unitNoun,
    Tag.imm,Tag.mov,Tag.con,Tag.hed,Tag.tal,Tag.inc,Tag.lob,Tag.cel,Tag.equ,
    Tag.hmp,Tag.hme,Tag.hcp,Tag.hce,Tag.hdp,Tag.hde,Tag.hsp,Tag.hse,
    Tag.cal,Tag.caf,Tag.cam,Tag.csl,Tag.csf,Tag.csm,Tag.spy,Tag.nok] <;> rfl

theorem regs_formula : regsFol = store.env «s7/get-regs/$».row.f := by
  unfold regsFol plainBody regsArm rctx optimizeContext
  kernel_rfl

set_option maxRecDepth 100000 in
theorem regs_context : fits store get_regs_context rctx := by
  unfold rctx optimizeContext; prove_fits

theorem pole_regs (p : Pole) :
    nock (C regsFol (C p.toNoun rctx)) regsFol = some (listNoun A (poleRegs p)) := by
  rw [regs_formula,get_regs_formula]
  exact nock_of_minkR («s7/get-regs».link libP regs_context (.inl p) rctx_l2 (A 0) [])

theorem fin_regs (t : Termin) (h : ∀ n s z o, t ≠ .lti n s z o) :
    nock (C regsFol (C t.toNoun rctx)) regsFol = some (listNoun A (finRegs t)) := by
  rw [regs_formula,get_regs_formula,← finRegsH_eq t h]
  exact nock_of_minkR («s7/get-regs».link libP regs_context (.inr t) rctx_l2 (A 0) [])

theorem gas_mask {u : SetN} {s : List Nat} (hu : mask u = observed s) (xs : List Nat) :
    mask (xs.foldl Treap.ins u) = observed (xs ++ s) := by
  induction xs generalizing u s with
  | nil => exact hu
  | cons x xs ih =>
    have h : mask (Treap.ins u x) = observed (x :: s) := by
      funext i
      have e := Bool.eq_iff_iff.mp (congrFun hu i)
      simp only [mask,observed,decide_eq_true_eq] at e
      change decide (i ∈ HoonSet.toList (HoonSet.put u x)) = _
      simp [HoonSet.mem_put,observed,e]
    rw [List.foldl_cons,ih h]
    funext i
    simp [observed,or_left_comm]

end Formalization.Link.Workers.Trim

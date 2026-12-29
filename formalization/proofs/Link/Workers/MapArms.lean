import proofs.generated.ArmParts.WorkerCut
import proofs.Link.Workers.Start
import proofs.Link.Restated.BindLink
import proofs.Link.Library.RunBy

/-! The map-regs gate and the inner gates it constructs. -/
namespace Formalization.Link.Workers.Trim.Rename
open Nock Pill Hoon Gate
attribute [local irreducible] layer2 optimizeContext

noncomputable def mapArm := (slot? armtab.«s7/map-regs».cax rctx).getD (A 0)
noncomputable def liftArm := (slot? armtab.«s15/lift».cax layer2).getD (A 0)
noncomputable def liftOuter := plainBody liftArm

theorem map_at : slot? armtab.«s7/map-regs».cax rctx = some mapArm := by
  unfold mapArm rctx optimizeContext
  kernel_rfl

theorem map_gate : nock rctx mapArm = some (C mapBody (C (plainBunt mapArm) rctx)) := by
  have h : PlainArm mapArm := by
    unfold PlainArm plainBody plainBunt mapArm rctx optimizeContext
    kernel_rfl
  have e : plainBody mapArm = mapBody := by
    unfold plainBody mapArm rctx optimizeContext
    kernel_rfl
  rw [← e]; exact plainArm_nock h _

theorem lift_at : slot? armtab.«s15/lift».cax layer2 = some liftArm := by
  unfold liftArm layer2
  kernel_rfl

theorem lift_make : nock layer2 liftArm = some (C liftOuter (C (plainBunt liftArm) layer2)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt liftArm layer2
  kernel_rfl

theorem lift_slam (ren : Noun) :
    nock (C liftOuter (C ren layer2)) liftOuter =
      some (C liftBat (C (A 0) (C liftOuter (C ren layer2)))) := by
  have h : PlainArm liftOuter := by
    unfold PlainArm liftOuter plainBunt plainBody liftArm layer2
    kernel_rfl
  have e : plainBody liftOuter = liftBat := by
    unfold liftOuter plainBody liftArm layer2
    kernel_rfl
  have z : plainBunt liftOuter = A 0 := by
    unfold liftOuter plainBunt plainBody liftArm layer2
    kernel_rfl
  rw [← e,← z]; exact plainArm_nock h _

theorem map_slam (ren : Noun) :
    nock (C mapBody (C ren rctx)) mapBody = some (C bBody (C bBunt (C mapBody (C ren rctx)))) := by
  conv => lhs; arg 2; unfold mapBody
  simp [nock_exec,bBunt]

end Formalization.Link.Workers.Trim.Rename

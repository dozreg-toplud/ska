import proofs.generated.ArmParts.EntryAxes
import proofs.generated.ArmParts.EntryCut
import proofs.Link.Entries.Compiled
import proofs.Link.Library.Arith
import proofs.Sound.Nary.InputShape

/-! The six local shape analysis arms in the exact s6 context, with the
formulas split out for symbolic evaluation. -/
namespace Formalization.Link.Entries.Input
set_option maxRecDepth 8192
open Nock Pill Hoon SkaModel Compiler Gate

noncomputable def ctx := (slot? EntryAxis.s5ToK optimizeContext).getD (A 0)

theorem l1 : slot? EntryAxis.kToLayer1 ctx = some layer1 := by
  unfold ctx optimizeContext
  kernel_rfl

theorem l2 : slot? EntryAxis.kToLayer2 ctx = some layer2 := by
  unfold ctx optimizeContext
  kernel_rfl

noncomputable def useVArm := (slot? armtab.«s6/use-val».cax ctx).getD (A 0)
noncomputable def useV := plainBody useVArm

theorem useV_body : useV = useVBody := by
  unfold useV plainBody useVArm ctx optimizeContext
  kernel_rfl

theorem useV_at : slot? armtab.«s6/use-val».cax ctx = some useVArm := by
  unfold useVArm ctx optimizeContext
  kernel_rfl

theorem useV_gate : nock ctx useVArm = some (C useV (C (plainBunt useVArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt useVArm ctx optimizeContext
  kernel_rfl

noncomputable def openVArm := (slot? armtab.«s6/open-val».cax ctx).getD (A 0)
noncomputable def openV := plainBody openVArm

theorem openV_body : openV = openVBody := by
  unfold openV plainBody openVArm ctx optimizeContext
  kernel_rfl

theorem openV_at : slot? armtab.«s6/open-val».cax ctx = some openVArm := by
  unfold openVArm ctx optimizeContext
  kernel_rfl

theorem openV_gate : nock ctx openVArm = some (C openV (C (plainBunt openVArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt openVArm ctx optimizeContext
  kernel_rfl

noncomputable def joinVArm := (slot? armtab.«s6/join-val».cax ctx).getD (A 0)
noncomputable def joinV := plainBody joinVArm

theorem joinV_body : joinV = joinVBody := by
  unfold joinV plainBody joinVArm ctx optimizeContext
  kernel_rfl

theorem joinV_at : slot? armtab.«s6/join-val».cax ctx = some joinVArm := by
  unfold joinVArm ctx optimizeContext
  kernel_rfl

theorem joinV_gate : nock ctx joinVArm = some (C joinV (C (plainBunt joinVArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt joinVArm ctx optimizeContext
  kernel_rfl

noncomputable def editVArm := (slot? armtab.«s6/edit-val».cax ctx).getD (A 0)
noncomputable def editV := plainBody editVArm

theorem editV_body : editV = editVBody := by
  unfold editV plainBody editVArm ctx optimizeContext
  kernel_rfl

theorem editV_at : slot? armtab.«s6/edit-val».cax ctx = some editVArm := by
  unfold editVArm ctx optimizeContext
  kernel_rfl

theorem editV_gate : nock ctx editVArm = some (C editV (C (plainBunt editVArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt editVArm ctx optimizeContext
  kernel_rfl

noncomputable def useNArm := (slot? armtab.«s6/use-nomm».cax ctx).getD (A 0)
noncomputable def useN := plainBody useNArm

theorem useN_body : useN = useNBody := by
  unfold useN plainBody useNArm ctx optimizeContext
  kernel_rfl

theorem useN_at : slot? armtab.«s6/use-nomm».cax ctx = some useNArm := by
  unfold useNArm ctx optimizeContext
  kernel_rfl

theorem useN_gate : nock ctx useNArm = some (C useN (C (plainBunt useNArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt useNArm ctx optimizeContext
  kernel_rfl

noncomputable def shapeNArm := (slot? armtab.«s6/input-shape».cax ctx).getD (A 0)
noncomputable def shapeN := plainBody shapeNArm

theorem shapeN_body : shapeN = shapeNBody := by
  unfold shapeN plainBody shapeNArm ctx optimizeContext
  kernel_rfl

theorem shapeN_at : slot? armtab.«s6/input-shape».cax ctx = some shapeNArm := by
  unfold shapeNArm ctx optimizeContext
  kernel_rfl

theorem shapeN_gate : nock ctx shapeNArm = some (C shapeN (C (plainBunt shapeNArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt shapeNArm ctx optimizeContext
  kernel_rfl

end Formalization.Link.Entries.Input

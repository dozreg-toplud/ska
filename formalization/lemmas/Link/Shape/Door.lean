import lemmas.Link.Shape.RunShape
import lemmas.Link.Drv.ShapeGate
import lemmas.Link.Drv.BodyPill

/-!
# The door of `member` for the walk of `+run-shape` (helper k30, 2026-12-24)

`door_ok`: what the bells of the arm and of its callees know of the door holds at the pill's core (`den_fit`), and the
parts of the payload stand at their axes.  About two minutes, nearly all of it in the nineteen `den_fit`.
-/


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Formalization.Link.Shape

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

theorem rsFol_eq : rsFol = Gen.RunShape.fol68 := by unfold rsFol fastBody doorArm memBat; kernel_rfl
theorem cndFol1_eq : Gen.Cnd.fol1 = Gen.RunShape.fol66 := by kernel_rfl

/-! ## The door -/

/-- The part of the library at which `+safe-nomm` and `+safe-fol-fol` stand. -/
theorem drvK_ana : slot? 15 drvK = some ana := by kernel_rfl

section
variable (scN codeN jetsN callsN jhN mlN topN bN : Noun)

theorem payT_ctx (lsN : Noun) : slot? 7 (memPayT scN lsN jhN mlN topN bN) = some drvK := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]
theorem payT_s52 (lsN : Noun) : slot? 52 (memPayT scN (C codeN lsN) jhN mlN topN bN) = some codeN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]
theorem payT_s54 (lsN : Noun) : slot? 54 (memPayT scN lsN jhN mlN topN bN) = some jhN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]
theorem payT_s6846 (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 6846 (memPayT scN (C codeN (C (Frame.jetsNoun j pend) callsN)) jhN mlN topN bN) =
      some (FinMap.toNoun (fun x => x) j.cole) := by
  simp [memPayT, Frame.jetsNoun, slot?, axisPath, axisPathFuel, slotAtPath]
end

theorem drvK_lib : slot? 63 drvK = some Pill.lib := by kernel_rfl

local macro "door_den" : tactic => `(tactic| (
  intros
  unfold doorS genShNoun genNoun softFrame memPayT drvK
  den_fit))

set_option maxHeartbeats 4000000 in
theorem door_ok (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend scN callsN mlN topN bN : Noun) :
    DoorOK memBat (memPayT scN (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) callsN)) (A 0) mlN topN bN)
      drvK ana (gen0 : Gen TM) HoonMap.empty HoonMap.empty (codeTabOf j.flags L.code) j.cole where
  hrun := rfl
  slp := payT_ctx _ _ _ _ _ _
  sl8 := (slot_part (payT_ctx _ _ _ _ _ _) (by rfl) (by rfl) (by rfl)).symm.trans drvK_ana
  s52 := by rw [← codeNoun_tab]; exact payT_s52 _ _ _ _ _ _ _
  s54 := payT_s54 _ _ _ _ _ _
  s6846 := payT_s6846 _ _ _ _ _ _ _ _ _
  slib := (slot_part (payT_ctx _ _ _ _ _ _) (by rfl) (by rfl) (by rfl)).symm.trans drvK_lib
  s2 := (slot_part (payT_ctx _ _ _ _ _ _) (by rfl) (by rfl) (by rfl)).symm.trans drvK_l2
  s1 := (slot_part (payT_ctx _ _ _ _ _ _) (by rfl) (by rfl) (by rfl)).symm.trans drvK_l1
  self := by door_den
  past := by door_den
  pastIf := by door_den
  copy := by door_den
  split := by door_den
  noneq := by door_den
  entne := by door_den
  lfrom := by door_den
  into := by door_den
  lerf := by door_den
  bound := by door_den
  sect := by door_den
  sound := by door_den
  konst := by door_den
  csure := by door_den
  nsoft := by unfold drvK; den_fit
  hint := by unfold drvK; den_fit
  safeN := by den_fit
  safeF := by den_fit

end Formalization.Link.Shape

#print axioms Formalization.Link.Shape.door_ok

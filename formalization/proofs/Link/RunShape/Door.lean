import proofs.Link.RunShape.RunShape
import proofs.Link.Compile.ShapeGate
import proofs.Link.Compile.BodyPill

/-!
# The door of `member` for the walk of `+run-shape`

`door_ok`: what the bells of the arm and of its callees know of the door holds at the pill's core (`prove_fits`), and the
parts of the payload stand at their axes.  The nineteen `prove_fits` are one walk each (`link_fits_walk` of
`proofs/Link/Support/StoreNoun.lean`): a third of a second per fact.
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

theorem rsFol_eq : rsFol = Gen.RunShape.formula70 := by unfold rsFol fastBody doorArm memBat; kernel_rfl
theorem cndFol1_eq : Gen.CalleeNeed.formula1 = Gen.RunShape.formula68 := by kernel_rfl

/-! ## The door -/

/-- The part of the library at which `+safe-nomm` and `+safe-fol-fol` stand. -/
theorem compileSccContext_ana : slot? 15 compileSccContext = some ana := by kernel_rfl

section
variable (scN codeN jetsN callsN jhN mlN topN bN : Noun)

theorem payT_ctx (lsN : Noun) : slot? 7 (memPayT scN lsN jhN mlN topN bN) = some compileSccContext := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]
theorem payT_s52 (lsN : Noun) : slot? 52 (memPayT scN (C codeN lsN) jhN mlN topN bN) = some codeN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]
theorem payT_s54 (lsN : Noun) : slot? 54 (memPayT scN lsN jhN mlN topN bN) = some jhN := by
  simp [memPayT, slot?, axisPath, axisPathFuel, slotAtPath]
theorem payT_s6846 (j : JX FinMap Total.Regs) (pend : Noun) :
    slot? 6846 (memPayT scN (C codeN (C (Frame.jetsNoun j pend) callsN)) jhN mlN topN bN) =
      some (FinMap.toNoun Ring.toNoun j.cole) := by
  simp [memPayT, Frame.jetsNoun, slot?, axisPath, axisPathFuel, slotAtPath]
end

theorem compileSccContext_lib : slot? 63 compileSccContext = some Pill.lib := by kernel_rfl

local macro "prove_fits_run_door" : tactic => `(tactic| (
  intros
  unfold doorS genShNoun genNoun softFrame memPayT compileSccContext
  prove_fits))

set_option maxHeartbeats 4000000 in
theorem door_ok (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend scN callsN mlN topN bN : Noun) (mi : Rets) :
    DoorOK memBat (memPayT scN (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) callsN)) (A 0) mlN topN bN)
      compileSccContext ana (gen0 : Gen TM) HoonMap.empty HoonMap.empty mi (codeTabOf L.code) j.cole where
  hrun := rfl
  slp := payT_ctx _ _ _ _ _ _
  sl8 := (slot_part (payT_ctx _ _ _ _ _ _) (by rfl) (by rfl) (by rfl)).symm.trans compileSccContext_ana
  s52 := by rw [← codeNoun_tab]; exact payT_s52 _ _ _ _ _ _ _
  s54 := payT_s54 _ _ _ _ _ _
  s6846 := payT_s6846 _ _ _ _ _ _ _ _ _
  slib := (slot_part (payT_ctx _ _ _ _ _ _) (by rfl) (by rfl) (by rfl)).symm.trans compileSccContext_lib
  s2 := (slot_part (payT_ctx _ _ _ _ _ _) (by rfl) (by rfl) (by rfl)).symm.trans compileSccContext_layer2
  s1 := (slot_part (payT_ctx _ _ _ _ _ _) (by rfl) (by rfl) (by rfl)).symm.trans compileSccContext_layer1
  self := by prove_fits_run_door
  past := by prove_fits_run_door
  pastIf := by prove_fits_run_door
  copy := by prove_fits_run_door
  split := by prove_fits_run_door
  noneq := by prove_fits_run_door
  entne := by prove_fits_run_door
  lfrom := by prove_fits_run_door
  into := by prove_fits_run_door
  lerf := by prove_fits_run_door
  bound := by prove_fits_run_door
  sect := by prove_fits_run_door
  sound := by prove_fits_run_door
  csound := by prove_fits_run_door
  konst := by prove_fits_run_door
  rord := by prove_fits_run_door
  csure := by prove_fits_run_door
  nsoft := by unfold compileSccContext; prove_fits
  hint := by unfold compileSccContext; prove_fits
  safeN := by prove_fits
  safeF := by prove_fits

end Formalization.Link.Shape

import proofs.generated.ArmParts.WorkerAxes
import proofs.Link.RunShape.RunShape
import proofs.Link.Workers.Callee

/- The shape pass uses a fresh compiler door in drop mode. -/
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Formalization.Link.Shape

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

open Workers.Coerce Workers.Body

def rsArm := (slot? armtab.«s6/comp/$/run-shape».bax battery).getD (A 0)
def rsFol := fastBody rsArm

theorem rsFol_eq : rsFol = Gen.RunShape.formula67 := by
  unfold rsFol fastBody rsArm battery; kernel_rfl

theorem cndFol_eq : calleeFol = Gen.RunShape.formula66 := by
  unfold calleeFol plainBody calleeArm battery; kernel_rfl

theorem compileSccContext_ana : slot? WorkerAxis.kToAna compileSccContext = some ana := by kernel_rfl
theorem compileSccContext_lib : slot? WorkerAxis.kToLib compileSccContext = some Pill.lib := by kernel_rfl

def dropGen : Gen TM := {gen0 with drop := true}

local macro "prove_fits_run_door" : tactic => `(tactic| (
  intros
  unfold doorS genShNoun genNoun softFrame dropGen gen0 pay battery Workers.Coerce.gate args compileSccContext
  prove_fits))

set_option maxHeartbeats 4000000 in
theorem door_ok (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend b : Noun) :
    DoorOK battery (pay (args L j pend) b)
      compileSccContext ana dropGen HoonMap.empty HoonMap.empty (codeTabOf L.code) j.cole where
  hrun := rfl
  slp := by unfold pay; kernel_rfl
  sl8 := by simp only [WorkerAxis.payAna, pay,nock_exec]
  codeAt := by rw [← codeNoun_tab]; simp only [WorkerAxis.payCode, pay,args,nock_exec]
  zeroAt := by simp only [WorkerAxis.payZero, pay,nock_exec]
  coleAt := by simp only [WorkerAxis.payCole, pay,args,Frame.jetsNoun,nock_exec]
  slib := by simp only [WorkerAxis.payLib, pay,nock_exec]
  s2 := layer₂ _ _
  s1 := by simp only [WorkerAxis.payLayer1, pay,nock_exec]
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
  nsoft := by unfold compileSccContext; prove_fits
  hint := by unfold compileSccContext; prove_fits
  safeN := by prove_fits
  safeF := by prove_fits

end Formalization.Link.Shape

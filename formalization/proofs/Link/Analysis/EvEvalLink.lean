import proofs.Link.Analysis.EvGoLink
import proofs.Link.Analysis.EvArms
import proofs.Link.State.PokeArm
import proofs.Link.Library.LibPill
import proofs.Total.EvalM
import proofs.generated.Link.Ev.SecondFact.s8_ev_eval

/-!
# The Nock of `+eval:ev` computes `evalM`

`EvLink` is stated in `proofs/Link/Analysis/EvEval.lean`.  The link of
`+eval` from the generator is taken at the core of the door that the analysis makes, over its own core `ana`, and the
premise on `+go` is `goF_runs`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization
namespace Link

open Nock Hoon SkaModel SkaModel.Ana SkaModel.Total Compiler Gen.Ev Pill

/-- The core of the door at a call of the analysis, `hot = ~` and `sta = |`. -/
noncomputable def evDoorCore (c : EvCall Total.Regs) : Noun :=
  C evCoreBat (C (C c.suk.toNoun (C c.reg.toNoun (C (A 0) (C (A 1) (C c.src c.kok.toNoun))))) ana)

theorem evDoorCore_fits (c : EvCall Total.Regs) : fits store eval_context (evDoorCore c) := by
  unfold evDoorCore
  refine fits_cellI ?_ (fits_cellI ?_ ?_)
  · unfold evCoreBat; prove_fits_constant
  · prove_fits
  · prove_fits_constant

/-- The state at the start fits the bell of `+peak`. -/
theorem evInit_fits (cor : Bool) : fits store (Knowledge.slotP store [true, false, true] «s8/ev/peak/$».row.k)
    (EvSt.init 200000 cor : EvSt FinMap).toNoun := by
  cases cor with
  | false => rw [evInit_false]; prove_fits
  | true => rw [evInit_true]; prove_fits

theorem evDoorCore_ctx (c : EvCall Total.Regs) :
    EvCtx ⟨c.suk, c.reg.chainCape, false, c.src, c.kok⟩ c.reg (evDoorCore c) where
  suk := by unfold evDoorCore; simp only [nock_exec]
  regs := by unfold evDoorCore; simp only [nock_exec]
  lib := by unfold evDoorCore; simp only [nock_exec]
  chain := rfl
  l1 := by unfold evDoorCore; simp only [nock_exec]
  l2 := by unfold evDoorCore; simp only [nock_exec]
  sta := ⟨rfl⟩
  src := by unfold evDoorCore; simp only [nock_exec]
  kok := by unfold evDoorCore; simp only [nock_exec]
  hot := by unfold evDoorCore; simp only [nock_exec]
  batt := by unfold evDoorCore; simp only [nock_exec]

theorem evEvalBat_eq : formula34 = evEvalBat := by unfold evEvalBat evCoreBat; kernel_rfl

/-- **The Nock of `+eval:ev` computes `evalM`.** -/
theorem evalM_link : EvLink evalM := by
  intro c e he
  unfold evalM at he
  split at he
  · cases he
  rename_i hn
  simp only [not_or, Bool.not_eq_true, ne_eq, Classical.not_not] at hn
  obtain ⟨hs, hf⟩ := hn
  rw [eval_eq_top] at he
  have x := evDoorCore_ctx c
  have hctx := evDoorCore_fits c
  have h := «s8/ev/eval».link Glue.libP hctx _ c.reg _ c.fol c.cor x.suk x.regs x.lib x.chain x.l1 x.l2 x.sta x.src x.kok x.hot
    x.batt (goF_keeps _ evFuel) (goF_runs hctx x evFuel) evInit_fits e he (A 0) []
  have h' := nock_of_minkR h
  rw [evEvalBat_eq] at h'
  rw [evDoor_eq, hs, hf]
  unfold evSlam
  rw [show slot? 2811 (C evCoreBat (C (C c.suk.toNoun (C c.reg.toNoun (C (A 0) (C (flag false) (C c.src c.kok.toNoun))))) ana))
    = some evEvalArm from by rw [← evEval_at]; simp [nock_exec], Option.bind_some, evEval_arm]
  simp only [nock_exec]
  exact h'

end Link
end Formalization

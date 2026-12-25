import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_mono
import proofs.Link.Mono.RunOfGate
import proofs.Link.Mono.RunDoor

/-! # The link of the gate of `+run` with `mono` set: `RunLinkInCompileUnary` is a theorem

The link of the gate of `+run` with the flag `mono` set is a generated theorem of the table `RunTrap` (module
`proofs/generated/Link/RunTrap/SecondFact/s6_comp_run_mono.lean`, entry `'s6/comp/$/run/$@mono'` of
`proofs/generated/tools/linkgen/spec-38.txt`).  Here:

* `runGateM : RunGateStmtM DM runFol Gen.CalleeNeed.formula1` at `DM := fits Gen.RunTrap.store CTX`: the generated theorem in the
  text of `proofs/Link/Run/RunGateMonoText.lean` (with the two formula equalities of `RunDoor.lean`);
* `run_door_at` of `RunDoor.lean`: the context of the gate fits the knowledge of its row, in the form of `hDM`
  (and of `hD`: the gate with `mono` not set is the same row).

`runLinkInCompileUnary : RunLinkInCompileUnary` (`proofs/Link/Mono/Cut.lean`) is `runLinkInCompileUnary_of_gate` at the two. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.Pill
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.SkaModel.Top
open Formalization.Link.Gate

/-- **The gate of `+run` at `mono` `&`**, in the text of `RunGateMonoText.lean`. -/
theorem runGateM :
    RunGateStmtM (fits Gen.RunTrap.store (Knowledge.slotP Gen.RunTrap.store [true, true] Gen.RunTrap.«s6/comp/$/run/$».row.k))
      runFol Gen.CalleeNeed.formula1 := by
  rw [runFol_rt, cndFol_rt]
  unfold RunGateStmtM
  intro lib bat pay sofs
  exact Gen.RunTrap.«s6/comp/$/run@mono».link lib

/-- **`RunLinkInCompileUnary`** (`proofs/Link/Mono/Cut.lean`): the gate of `+run` at `mono` `&` at the door of the trap of
`+compile-unary`. -/
theorem runLinkInCompileUnary : RunLinkInCompileUnary := runLinkInCompileUnary_of_gate runGateM run_door_at

end Formalization.Link

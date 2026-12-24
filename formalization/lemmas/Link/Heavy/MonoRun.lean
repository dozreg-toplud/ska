import lemmas.Link.Gen.RunTrapc_M.L2
import lemmas.Link.Mono.RunOfGate
import lemmas.Link.Heavy.RunDoor

/-! # The gate of `+run` at `mono` `&` for the top; `MonoRunL` is a theorem (track RUM, run two, 2026-12-24)

The two terms that `fullTop_at_gates` (`lemmas/Link/Mono/TopOfGates.lean`, track PIL) asks of the `&` side, at the
committed gate of `+run` at `mono` `&` (the table `Gen/RunTrapc_M`, entry `'s6/comp/$/run/$@M'` of
`tools/linkgen/spec-rum.txt`):

* `runGateM : RunGateStmtM DM runFol Gen.Cnd.fol1` at `DM := den Gen.RunTrap.st CTX`: the generated theorem in the
  text of `lemmas/Link/RunGateT2U.lean` (the two formula equalities of `Heavy/RunDoor.lean`);
* `run_door_at` of `Heavy/RunDoor.lean`: the `den` of the gate's context at the door, in the form of `hDM` (and of
  `hD`: the gate at `mono` `|` is the same row).

`monoRunL : MonoRunL` (`lemmas/Link/Mono/Cut.lean`) is `monoRunL_of_gate` at the two. -/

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

/-- **The gate of `+run` at `mono` `&`**, in the text of `RunGateT2U.lean`. -/
theorem runGateM :
    RunGateStmtM (den Gen.RunTrap.st (K.slotP Gen.RunTrap.st [true, true] Gen.RunTrap.«s6/comp/$/run/$».row.k))
      runFol Gen.Cnd.fol1 := by
  rw [runFol_rt, cndFol_rt]
  unfold RunGateStmtM
  intro lib bat pay sofs
  exact Gen.RunTrap.«s6/comp/$/run@M».l2 lib

/-- **`MonoRunL`** (`lemmas/Link/Mono/Cut.lean`): the gate of `+run` at `mono` `&` at the door of the trap of
`+compile-unary`. -/
theorem monoRunL : MonoRunL := monoRunL_of_gate runGateM run_door_at

end Formalization.Link

#print axioms Formalization.Link.runGateM
#print axioms Formalization.Link.monoRunL

import lemmas.Link.Heavy.RunDoor
import lemmas.Link.Gen.RunTrapc_s6_comp_run.L2
import lemmas.Link.Drv.PartsOfGate

/-! # `NaryPartsAtL` from the committed table `RunTrap` (track PIL, run fourteen, 2026-12-24)

The gate of `+run` at `mono` `|` is the generated theorem `Gen.RunTrap.«s6/comp/$/run».l2` (the table
`RunTrapc_s6_comp_run`, over the trap `RunTrapc_s6_comp_run_0` and its fourteen cases).  Here:

* `runGate_tab`: that theorem in the text `RunGateStmt` of `lemmas/Link/Drv/RunGateT2.lean`, at the table's formulas
  (the same statement: `S/drv/r9/cmpgate.py` says `SAME` on the generated text; the three tactic lines ran on the
  scratch twin of the table, `S/pil/r14/GateTest2.lean`, under the `open` lines of this file);
* `runGate_rt`: the same at the pill's formulas `runFol`, `Gen.Cnd.fol1` (the form `fullTop_at_gates` of
  `lemmas/Link/Mono/TopOfGates.lean` takes, beside the gate at `mono` `&` of `Heavy/MonoRun.lean`);
* **`naryPartsAtL_rt : NaryPartsAtL`**: `naryPartsAtL_of_gate` (`lemmas/Link/Drv/PartsOfGate.lean`) at that gate,
  the two formula equalities `runFol_rt`, `cndFol_rt` and the `den` of the door `run_door_at` of
  `lemmas/Link/Heavy/RunDoor.lean` (track RUM).

No hypothesis is left on this side of the top `fullTopI : NaryPartsAtL → MonoRunL → Ska.Full`. -/

set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- **The gate of `+run` at `mono` `|`**, the generated theorem of the table `RunTrap`, in the text of
`RunGateT2.lean`, at the table's formulas. -/
theorem runGate_tab :
    RunGateStmt (den Gen.RunTrap.st (K.slotP Gen.RunTrap.st [true, true] Gen.RunTrap.«s6/comp/$/run/$».row.k))
      Gen.RunTrap.fol87 Gen.RunTrap.fol5 := by
  unfold RunGateStmt
  intro lib bat pay sofs
  exact Gen.RunTrap.«s6/comp/$/run».l2 lib

/-- **The gate of `+run` at `mono` `|` at the pill's formulas** (`runFol_rt`, `cndFol_rt`). -/
theorem runGate_rt :
    RunGateStmt (den Gen.RunTrap.st (K.slotP Gen.RunTrap.st [true, true] Gen.RunTrap.«s6/comp/$/run/$».row.k))
      runFol Gen.Cnd.fol1 := by
  rw [runFol_rt, cndFol_rt]
  exact runGate_tab

/-- **`NaryPartsAtL`**: the first hypothesis of the top `fullTopI`, with nothing assumed. -/
theorem naryPartsAtL_rt : NaryPartsAtL :=
  naryPartsAtL_of_gate (H := runGate_tab) (hfR := runFol_rt) (hfC := cndFol_rt) (hD := run_door_at)

end Formalization.Link

#print axioms Formalization.Link.runGate_tab
#print axioms Formalization.Link.runGate_rt
#print axioms Formalization.Link.naryPartsAtL_rt

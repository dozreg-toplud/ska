import proofs.Link.Mono.RunDoor
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run
import proofs.Link.Compile.PartsOfGate

/-! # `CompileSccPartsLinkAtMember` from the generated table `RunTrap`

The link of the gate of `+run` with the flag `mono` not set is the generated theorem
`Gen.RunTrap.«s6/comp/$/run».link` (the table `RunTrap`, module
`proofs/generated/Link/RunTrap/SecondFact/s6_comp_run.lean`, over the trap `s6_comp_run_0.lean` and the files of its
cases).  Here:

* `runGate_tab`: that theorem in the text `RunGateStmt` of `proofs/Link/Compile/RunGateText.lean`, at the table's
  formulas;
* **`compileSccPartsLinkAtMember : CompileSccPartsLinkAtMember`**: `compileSccPartsLinkAtMember_of_gate`
  (`proofs/Link/Compile/PartsOfGate.lean`) at that gate, the two formula equalities `runFol_rt`, `cndFol_rt`,
  and the fact `run_door_at` of `proofs/Link/Mono/RunDoor.lean` that the context of the gate fits the knowledge
  of its row.

`compileSccPartsLinkAtMember` has no hypothesis.  `proofs/Link/Mono/CompiledLinksProved.lean` uses it for the
links of `+compiled-mono` and `+compiled-nary`. -/

set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- **The gate of `+run` at `mono` `|`**, the generated theorem of the table `RunTrap`, in the text of
`RunGateText.lean`, at the table's formulas. -/
theorem runGate_tab :
    RunGateStmt (fits Gen.RunTrap.store (Knowledge.slotP Gen.RunTrap.store [true, true] Gen.RunTrap.«s6/comp/$/run/$».row.k))
      Gen.RunTrap.formula87 Gen.RunTrap.formula5 := by
  unfold RunGateStmt
  intro lib bat pay sofs
  exact Gen.RunTrap.«s6/comp/$/run».link lib

/-- **`CompileSccPartsLinkAtMember`**, with nothing assumed. -/
theorem compileSccPartsLinkAtMember : CompileSccPartsLinkAtMember :=
  compileSccPartsLinkAtMember_of_gate (H := runGate_tab) (hfR := runFol_rt) (hfC := cndFol_rt) (hD := run_door_at)

end Formalization.Link

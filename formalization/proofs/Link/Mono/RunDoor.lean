import proofs.generated.Link.RunTrap.FirstFact
import proofs.Link.Compile.MemRun
import proofs.generated.Link.CalleeNeed.SecondFact
import proofs.Link.Mono.Close

/-! # The gate of `+run` of the table `RunTrap` at the door of `comp`

The four facts of the committed table `RunTrap` that the instances of the gate of `+run` need beside the gate
itself (`runLinkInCompileUnary_of_gate` of `proofs/Link/Mono/RunOfGate.lean` at `mono` `&`; the same row serves `mono` `|`):

* `runFol_rt : runFol = Gen.RunTrap.formula97`: the formula of the gate of `+run:comp` (`proofs/Link/Compile/MemLink.lean`)
  is the one the table's gate runs;
* `cndFol_rt : Gen.CalleeNeed.formula1 = Gen.RunTrap.formula5`: the formula of the gate of `+callee-need:comp` of the table `CalleeNeed`
  (the leaf `hcn` of the texts `RunGateText`, `RunGateMonoText`) is this table's;
* `run_door_fits`: the `fits` of the gate's context at the door of `comp` WITH THE FIRST `gen`.  The bell of the gate
  knows the `gen` of the door as a constant (`re = 0`, `bo = 1`, `id = 0`, no block, no tag, no condition, no soft
  call: `+run` is entered on a fresh door, Hoon 4087, 4184, 4204), so the fact holds at `gen0` and at no other
  `gen`; the texts `RunGateText`, `RunGateMonoText` ask it there.  The context is written as the row's knowledge below the sample
  (`Knowledge.slotP st [true, true] ROW.k`): the generated gate tables name it by an `abbrev` of this term
  (`run_mono_context` at `mono` `&`), so the fact applies to each of them as it stands;
* `run_door_at`: the same fact in the exact form of the hypothesis `hD` of `runLinkInCompileUnary_of_gate`
  (`proofs/Link/Mono/RunOfGate.lean`) and of `compileSccPartsLinkAtMember_of_gate`
  (`proofs/Link/Compile/PartsOfGate.lean`): at the door `memDoorK` of the trap of `+compile-unary` (`lsX s pend`,
  `jets-hot = ~`), at `D := fits Gen.RunTrap.store CTX`.  One fact for both values of `mono` (the row is the same),
  passed as a term with no rewrite.

The file rests on the first-fact files of `RunTrap` only (no second fact of the table).  `run_door_fits` is one walk
of the door's noun against the row's knowledge (`prove_fits`, by `link_fits_walk` of `proofs/Link/Support/StoreNoun.lean`),
which takes the battery of the door from the store's own cells and never builds it. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- The formula of the gate of `+run:comp` is the one of the table `RunTrap`. -/
theorem runFol_rt : runFol = Gen.RunTrap.formula97 := by unfold runFol fastBody doorArm memBat; kernel_rfl

/-- The formula of the gate of `+callee-need:comp` of the table `CalleeNeed` is the one of the table `RunTrap`. -/
theorem cndFol_rt : Gen.CalleeNeed.formula1 = Gen.RunTrap.formula5 := by kernel_rfl

/-- **The context of the gate of `+run` at the door of `comp` with the first `gen`** (any cache noun, any sample
of `comp` with `top = ~`). -/
theorem run_door_fits (cN mi scN lsN jhN mlN bN : Noun) :
    fits Gen.RunTrap.store (Knowledge.slotP Gen.RunTrap.store [true, true] Gen.RunTrap.«s6/comp/$/run/$».row.k)
      (C memBat (C (genSfNoun (GenSf.ofGen gen0) cN (C (A 0) mi)) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genSfNoun genNoun softFrame
  prove_fits

open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.SkaModel.Top
open Formalization.Link.Gate

/-- **The `fits` of the gate's context at the door of the trap of `+compile-unary`**, as its users ask it (`hD` of
`runLinkInCompileUnary_of_gate` and of `compileSccPartsLinkAtMember_of_gate`): for both values of `mono`. -/
theorem run_door_at : ∀ (s : SX) (scN pend mlN bN : Noun) (c : CacheX) (mi : Rets),
    fits Gen.RunTrap.store (Knowledge.slotP Gen.RunTrap.store [true, true] Gen.RunTrap.«s6/comp/$/run/$».row.k)
      (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (C (A 0) mi.toNoun)) scN (lsX s pend) (A 0) mlN bN) := by
  intro s scN pend mlN bN c mi
  unfold memDoorK
  exact run_door_fits (Frame.cacheNoun c) mi.toNoun scN (lsX s pend) (A 0) mlN bN

end Formalization.Link

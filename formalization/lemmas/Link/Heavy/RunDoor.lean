import lemmas.Link.Gen.RunTrap.Links
import lemmas.Link.Drv.MemRun
import lemmas.Link.Gen.Cnd.L2
import lemmas.Link.Mono.Close

/-! # The gate of `+run` of the table `RunTrap` at the door of `comp` (track RUM, run two, 2026-12-24)

The four facts of the committed table `RunTrap` that the instances of the gate of `+run` need beside the gate
itself (`monoRunL_of_gate` of `lemmas/Link/Mono/RunOfGate.lean` at `mono` `&`; the same row serves `mono` `|`):

* `runFol_rt : runFol = Gen.RunTrap.fol87`: the formula of the gate of `+run:comp` (`lemmas/Link/Drv/MemLink.lean`)
  is the one the table's gate runs;
* `cndFol_rt : Gen.Cnd.fol1 = Gen.RunTrap.fol5`: the formula of the gate of `+callee-need:comp` of the table `Cnd`
  (the leaf `hcn` of the texts `HT2`, `HT2U`) is this table's;
* `run_door_den`: the `den` of the gate's context at the door of `comp` WITH THE FIRST `gen`.  The bell of the gate
  knows the `gen` of the door as a constant (`re = 0`, `bo = 1`, `id = 0`, no block, no tag, no condition, no soft
  call: `+run` is entered on a fresh door, Hoon 3439, 3531, 3551), so the fact holds at `gen0` and at no other
  `gen`; the texts `HT2`, `HT2U` ask it there.  The context is written as the row's knowledge below the sample
  (`K.slotP st [true, true] ROW.k`): the generated gate tables name it by an `abbrev` of this term
  (`run_M_ctxK` at `mono` `&`), so the fact applies to each of them as it stands;
* `run_door_at`: the same fact in the exact form of the hypotheses `hD` and `hDM` of `fullTop_of_gates` /
  `fullTop_at_gates` (`lemmas/Link/Mono/TopOfGates.lean`) and of `monoRunL_of_gate`: at the door `memDoorK` of the
  trap of `+compile-unary` (`lsX s pend`, `jets-hot = ~`), at `D := den Gen.RunTrap.st CTX`.  One fact for both
  values of `mono` (the row is the same), passed as a term with no rewrite.

NOT BUILT OVER `RunTrap` BY ITS AUTHOR (layer one of the table is built by the heavy audit only).  Built on the
scratch twin of the table, the chain `XRT`: layer one of the two (`Store`, `Links`, `Tab*`, `Tree`, `Ok`, the 601
`Rows*` files) is the same text but for the table's name (compared 2026-12-24), so the numbers `fol87`, `fol5` and
the row's knowledge are the same.  The twin is this file with `Gen.XRT` for `Gen.RunTrap`: second machine,
`S/rum/o/e4.log`, exit 0, 1898 jobs, 0 sorry; with `run_door_at`: `S/rum/o/k2.log`, exit 0, 2322 jobs, 0 sorry.
It rests on layer one of `RunTrap` only (no part of the callee chain, no case table). -/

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
theorem runFol_rt : runFol = Gen.RunTrap.fol87 := by unfold runFol fastBody doorArm memBat; kernel_rfl

/-- The formula of the gate of `+callee-need:comp` of the table `Cnd` is the one of the table `RunTrap`. -/
theorem cndFol_rt : Gen.Cnd.fol1 = Gen.RunTrap.fol5 := by kernel_rfl

/-- **The context of the gate of `+run` at the door of `comp` with the first `gen`** (any cache noun, any sample
of `comp` with `top = ~`). -/
theorem run_door_den (cN scN lsN jhN mlN bN : Noun) :
    den Gen.RunTrap.st (K.slotP Gen.RunTrap.st [true, true] Gen.RunTrap.«s6/comp/$/run/$».row.k)
      (C memBat (C (genSfNoun (GenSf.ofGen gen0) cN (A 0)) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay drvK genSfNoun genNoun softFrame
  den_fit

open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.SkaModel.Top
open Formalization.Link.Gate

/-- **The `den` of the gate's context at the door of the trap of `+compile-unary`**, as the tops ask it (`hD`,
`hDM` of `fullTop_at_gates`; `hD` of `monoRunL_of_gate`): for both values of `mono`. -/
theorem run_door_at : ∀ (s : SX) (scN pend mlN bN : Noun) (c : CacheX),
    den Gen.RunTrap.st (K.slotP Gen.RunTrap.st [true, true] Gen.RunTrap.«s6/comp/$/run/$».row.k)
      (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN (lsX s pend) (A 0) mlN bN) := by
  intro s scN pend mlN bN c
  unfold memDoorK
  exact run_door_den (Frame.cacheNoun c) scN (lsX s pend) (A 0) mlN bN

end Formalization.Link

#print axioms Formalization.Link.runFol_rt
#print axioms Formalization.Link.cndFol_rt
#print axioms Formalization.Link.run_door_den
#print axioms Formalization.Link.run_door_at

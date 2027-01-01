import proofs.Link.Compile.MemLink
import proofs.generated.Link.NeedFits.SecondFact
import proofs.generated.Link.SoftCons.SecondFact
import proofs.generated.Link.Inter.SecondFact
import proofs.generated.Link.Comp.SecondFact

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The callees of `member` that have a row, at the pill's core

`memDone_compileSccContext` (`MemLink.lean`) leaves one hypothesis per callee: the product of the callee's formula on the sample of
`member`, in plain `nock`.  Here the callees whose arm has a generated link are replaced by that link: `+bake-need`
(table `NeedFits`), `+need-to-ordered` (`SoftCons`), `+sure-of` (`Inter`), `+collapse-shape` (`Inter`, with its premise
`h_alloc` proved by the row of `+need-ord-alloc-regs` of the same table), `+add-ops` (`Comp`).  For each:

* the formula of the pill's arm IS the formula of the table (`bakFol_eq`, .., by the kernel);
* the context fits what the bell knows (`bak_fits`, .., `fits st X_context ..`): at `compileSccContext`, and at the door `[memBat gen
  memPay]`, by `prove_fits` (every literal one kernel evaluation).  So these `fits` facts are THEOREMS at the pill's
  core, not hypotheses.  The bell of `+collapse-shape` knows that `sofs.gen` is `~`: its frame is `[cache soft
  sofp 0]`;
* the two library layers are at their axes (`compileSccContext_layer2`, `compileSccContext_layer1`, `pay_layer2`, `pay_layer1`);
* the link of the table, run with no scry gate at the library `rpLib`, is plain `nock` (`nock_of_minkR`).

`compileSccContext_dso_fits`, `compileSccContext_din_fits` (`CompileScc.lean`) are the same facts for `+scc-of` and `+compile-scc-in`: with
them `compileScc_pill` takes no `fits` hypothesis. -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The context of the frame -/

theorem memPay_ctx (scN lsN jhN mlN bN : Noun) : slot? 7 (memPay scN lsN jhN mlN bN) = some compileSccContext := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

theorem pay_layer2 (scN lsN jhN mlN bN : Noun) : slot? 262143 (memPay scN lsN jhN mlN bN) = some layer2 :=
  (slot_part (memPay_ctx scN lsN jhN mlN bN) (by rfl) (by rfl) (by rfl)).symm.trans compileSccContext_layer2

theorem pay_layer1 (scN lsN jhN mlN bN : Noun) : slot? 524287 (memPay scN lsN jhN mlN bN) = some layer1 :=
  (slot_part (memPay_ctx scN lsN jhN mlN bN) (by rfl) (by rfl) (by rfl)).symm.trans compileSccContext_layer1

/-! ## The formulas -/

theorem bakFol_eq : bakFol = Gen.NeedFits.formula5 := by unfold bakFol fastBody; kernel_rfl
theorem ntoFol_eq : ntoFol = Gen.SoftCons.formula0 := by unfold ntoFol fastBody; kernel_rfl
theorem surFol_eq : surFol = Gen.Inter.formula9 := by unfold surFol plainBody; kernel_rfl
theorem colFol_eq : colFol = Gen.Inter.formula33 := by unfold colFol fastBody doorArm memBat; kernel_rfl
theorem aoFol_eq : aoFol = Gen.Comp.formula0 := by unfold aoFol fastBody doorArm memBat; kernel_rfl

/-! ## The contexts fit -/

set_option maxRecDepth 100000 in
theorem bak_fits : fits Gen.NeedFits.store Gen.NeedFits.bake_need_context compileSccContext := by unfold compileSccContext; prove_fits
set_option maxRecDepth 100000 in
theorem nto_fits : fits Gen.SoftCons.store Gen.SoftCons.need_to_ordered_context compileSccContext := by unfold compileSccContext; prove_fits
set_option maxRecDepth 100000 in
theorem sur_fits : fits Gen.Inter.store Gen.Inter.sure_of_context compileSccContext := by unfold compileSccContext; prove_fits

set_option maxRecDepth 100000 in
theorem col_fits (g : Gen (TreapMap mugF)) (cN sfN spN miN scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    fits Gen.Inter.store Gen.Inter.collapse_shape_context
      (C memBat (C (genNoun g (C cN (C sfN (C spN (C (A 0) miN))))) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genNoun
  rw [hrun]
  prove_fits

set_option maxRecDepth 100000 in
theorem ao_fits (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    fits Gen.Comp.store Gen.Comp.add_ops_context (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genNoun
  rw [hrun]
  prove_fits

/-! ## The five callees in plain `nock` -/

/-- **`+bake-need` on the pill** (`hb` of `memDone_compileSccContext`). -/
theorem bak_run (ned : Need) (know : Sock) (r : Need × List (Nat × Noun)) (h : bakeGo ned know [] = some r) :
    nock (C bakFol (C (C (needNoun ned) know.toNoun) compileSccContext)) bakFol =
      some (C (needNoun r.1) (listNoun (fun x : Nat × Noun => C (A x.1) x.2) r.2)) := by
  rw [bakFol_eq]
  exact nock_of_minkR (Gen.NeedFits.«s6/bake-need».link rpLib bak_fits ned know r h (A 0) [])

/-- **`+need-to-ordered` on the pill** (`hn3`, `hn4` of `memDone_compileSccContext`). -/
theorem nto_run (ned : Need) : nock (C ntoFol (C (needNoun ned) compileSccContext)) ntoFol = some (needToOrd ned).toNoun := by
  rw [ntoFol_eq]
  exact nock_of_minkR (Gen.SoftCons.«s6/need-to-ordered».link rpLib nto_fits ned (A 0) [])

/-- **`+sure-of` on the pill** (`hs` of `memDone_compileSccContext`). -/
theorem sur_run (sur : SureO LS) (less : Cape) (r : NeedOrd) (h : sureOfS sur.ned sur.lok less = some r) :
    nock (C surFol (C (C (sureONoun sur) less.toNoun) compileSccContext)) surFol = some r.toNoun := by
  rw [surFol_eq]
  exact nock_of_minkR (Gen.Inter.«s6/sure-of».link rpLib sur_fits sur less compileSccContext_layer2 compileSccContext_layer1 r h (A 0) [])

/-- **`+collapse-shape` on the door of `member`** (`hk` of `memDone_compileSccContext`), the frame `[cache soft sofp sofs mine]` with `eN` for `[sofs mine]`. -/
theorem col_run (g : Gen (TreapMap mugF)) (cN sfN spN miN scN lsN jhN mlN bN : Noun) (nex : NextL LS) (less : Lore) (fre : Cape)
    (hrun : g.drop = false) (r : (Need × Lazy LS × Nat) × Gen (TreapMap mugF))
    (h : collapseShapeS nex less fre g = some r) :
    nock (C colFol (C (C (nextNoun nex) (C less.toNoun fre.toNoun))
        (memDoorK (genNoun g (C cN (C sfN (C spN (C (A 0) miN))))) scN lsN jhN mlN bN))) colFol =
      some (C (C (needNoun r.1.1) (C (lazyNoun r.1.2.1) (A r.1.2.2))) (genNoun r.2 (C cN (C sfN (C spN (C (A 0) miN)))))) := by
  rw [colFol_eq]
  unfold memDoorK
  exact nock_of_minkR (Gen.Inter.«s6/comp/$/collapse-shape».link rpLib g
    (col_fits g cN sfN spN miN scN lsN jhN mlN bN hrun) nex less fre hrun (pay_layer2 scN lsN jhN mlN bN)
    (pay_layer1 scN lsN jhN mlN bN)
    r h (A 0) [])

/-- **`+add-ops` on the door of `member`** (`ha` of `memDone_compileSccContext`). -/
theorem ao_run (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (o : Nat) (ops : List Pole)
    (hrun : g.drop = false) (r : Unit × Gen (TreapMap mugF)) (h : addOps o ops g = some r) :
    nock (C aoFol (C (C (A o) (listNoun Pole.toNoun ops)) (memDoorK (genNoun g fr) scN lsN jhN mlN bN))) aoFol =
      some (genNoun r.2 fr) := by
  rw [aoFol_eq]
  unfold memDoorK
  exact nock_of_minkR (Gen.Comp.«s6/comp/$/add-ops».link rpLib g (ao_fits g fr scN lsN jhN mlN bN hrun) o ops hrun
    (pay_layer2 scN lsN jhN mlN bN) r h (A 0) [])

end Formalization.Link

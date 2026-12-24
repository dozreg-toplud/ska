import lemmas.Link.Drv.MemLink
import lemmas.Link.Gen.Fits.L2
import lemmas.Link.Gen.B18.L2
import lemmas.Link.Gen.Inter.L2
import lemmas.Link.Gen.Comp.L2
import lemmas.Link.Gen.Alloc.L2

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The callees of `member` that have a row, at the pill's core (track DRV, run five, 2026-12-24)

`memDone_drvK` (`MemLink.lean`) leaves one hypothesis per callee: the product of the callee's formula on the
sample of `member`, in plain `nock`.  Here the callees whose arm has a generated link pay theirs: `+bake-need`
(table `Fits`), `+need-to-ordered` (`B18`), `+sure-of` (`Inter`), `+collapse-shape` (`Inter`, with its premise
`h_alloc` paid by the row of `+need-ord-alloc-regs`, table `Alloc`), `+add-ops` (`Comp`).  For each:

* the formula of the pill's arm IS the formula of the table (`bakFol_eq`, .., by the kernel);
* the context fits what the bell knows (`bak_den`, .., `den st X_ctxK ..`): at `drvK`, and at the door `[memBat gen
  memPay]`, by `den_fit` (every literal one kernel evaluation).  So these `den` facts are THEOREMS at the pill's
  core, not hypotheses.  The bell of `+collapse-shape` knows that `sofs.gen` is `~`: its frame is `[cache soft
  sofp 0]`;
* the two library layers are at their axes (`drvK_l2`, `drvK_l1`, `pay_l2`, `pay_l1`);
* the link of the table, run with no scry gate at the library `rpLib`, is plain `nock` (`nock_of_minkR`).

`drvK_dso_den`, `drvK_din_den` are the same facts for `+scc-of` and `+compile-scc-in` (the hypotheses `hDso`,
`hDin` of `compileScc_pill`). -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The library layers -/

theorem drvK_l1 : slot? 131071 drvK = some layer1 := by kernel_rfl

theorem memPay_ctx (scN lsN jhN mlN bN : Noun) : slot? 7 (memPay scN lsN jhN mlN bN) = some drvK := by
  simp [memPay, slot?, axisPath, axisPathFuel, slotAtPath]

theorem pay_l2 (scN lsN jhN mlN bN : Noun) : slot? 262143 (memPay scN lsN jhN mlN bN) = some layer2 :=
  (slot_part (memPay_ctx scN lsN jhN mlN bN) (by rfl) (by rfl) (by rfl)).symm.trans drvK_l2

theorem pay_l1 (scN lsN jhN mlN bN : Noun) : slot? 524287 (memPay scN lsN jhN mlN bN) = some layer1 :=
  (slot_part (memPay_ctx scN lsN jhN mlN bN) (by rfl) (by rfl) (by rfl)).symm.trans drvK_l1

/-! ## The formulas -/

theorem bakFol_eq : bakFol = Gen.Fits.fol5 := by unfold bakFol fastBody; kernel_rfl
theorem ntoFol_eq : ntoFol = Gen.B18.fol0 := by unfold ntoFol fastBody; kernel_rfl
theorem surFol_eq : surFol = Gen.Inter.fol9 := by unfold surFol plainBody; kernel_rfl
theorem colFol_eq : colFol = Gen.Inter.fol31 := by unfold colFol fastBody doorArm memBat; kernel_rfl
theorem aoFol_eq : aoFol = Gen.Comp.fol0 := by unfold aoFol fastBody doorArm memBat; kernel_rfl
theorem allocFol_eq : Gen.Inter.fol30 = Gen.Alloc.fol0 := by kernel_rfl

/-! ## The contexts fit -/

set_option maxRecDepth 100000 in
theorem bak_den : den Gen.Fits.st Gen.Fits.bake_need_ctxK drvK := by unfold drvK; den_fit
set_option maxRecDepth 100000 in
theorem nto_den : den Gen.B18.st Gen.B18.need_to_ordered_ctxK drvK := by unfold drvK; den_fit
set_option maxRecDepth 100000 in
theorem sur_den : den Gen.Inter.st Gen.Inter.sure_of_ctxK drvK := by unfold drvK; den_fit
set_option maxRecDepth 100000 in
theorem drvK_dso_den : den Gen.Drv.st Gen.Drv.scc_of_hit_ctxK drvK := by unfold drvK; den_fit
set_option maxRecDepth 100000 in
theorem drvK_din_den : den Gen.Drv.st Gen.Drv.compile_scc_in_hit_ctxK drvK := by unfold drvK; den_fit

set_option maxRecDepth 100000 in
theorem col_den (g : Gen (TreapMap mugF)) (cN sfN spN scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    den Gen.Inter.st Gen.Inter.collapse_shape_ctxK
      (C memBat (C (genNoun g (C cN (C sfN (C spN (A 0))))) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay drvK genNoun
  rw [hrun]
  den_fit

set_option maxRecDepth 100000 in
theorem alloc_den (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    den Gen.Alloc.st Gen.Alloc.need_ord_alloc_regs_ctxK
      (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay drvK genNoun
  rw [hrun]
  den_fit

set_option maxRecDepth 100000 in
theorem ao_den (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    den Gen.Comp.st Gen.Comp.add_ops_ctxK (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay drvK genNoun
  rw [hrun]
  den_fit

/-! ## The five callees in plain `nock` -/

/-- **`+bake-need` on the pill** (`hb` of `memDone_drvK`). -/
theorem bak_run (ned : Need) (know : Sock) (r : Need × List (Nat × Noun)) (h : bakeGo ned know [] = some r) :
    nock (C bakFol (C (C (needNoun ned) know.toNoun) drvK)) bakFol =
      some (C (needNoun r.1) (listNoun (fun x : Nat × Noun => C (A x.1) x.2) r.2)) := by
  rw [bakFol_eq]
  exact nock_of_minkR (Gen.Fits.«s6/bake-need».l2 rpLib bak_den ned know r h (A 0) [])

/-- **`+need-to-ordered` on the pill** (`hn3`, `hn4` of `memDone_drvK`). -/
theorem nto_run (ned : Need) : nock (C ntoFol (C (needNoun ned) drvK)) ntoFol = some (needToOrd ned).toNoun := by
  rw [ntoFol_eq]
  exact nock_of_minkR (Gen.B18.«s6/need-to-ordered».l2 rpLib nto_den ned (A 0) [])

/-- **`+sure-of` on the pill** (`hs` of `memDone_drvK`). -/
theorem sur_run (sur : SureO LS) (less : Cape) (r : NeedOrd) (h : sureOfS sur.ned sur.lok less = some r) :
    nock (C surFol (C (C (sureONoun sur) less.toNoun) drvK)) surFol = some r.toNoun := by
  rw [surFol_eq]
  exact nock_of_minkR (Gen.Inter.«s6/sure-of».l2 rpLib sur_den sur less drvK_l2 drvK_l1 r h (A 0) [])

/-- **`+collapse-shape` on the door of `member`** (`hk` of `memDone_drvK`), the frame `[cache soft sofp ~]`. -/
theorem col_run (g : Gen (TreapMap mugF)) (cN sfN spN scN lsN jhN mlN bN : Noun) (nex : NextL LS) (less : Cape)
    (hrun : g.drop = false) (r : (Need × Lazy LS × Nat) × Gen (TreapMap mugF))
    (h : collapseShapeS nex less g = some r) :
    nock (C colFol (C (C (nextNoun nex) less.toNoun)
        (memDoorK (genNoun g (C cN (C sfN (C spN (A 0))))) scN lsN jhN mlN bN))) colFol =
      some (C (C (needNoun r.1.1) (C (lazyNoun r.1.2.1) (A r.1.2.2))) (genNoun r.2 (C cN (C sfN (C spN (A 0)))))) := by
  rw [colFol_eq]
  unfold memDoorK
  exact nock_of_minkR (Gen.Inter.«s6/comp/$/collapse-shape».l2 rpLib g
    (col_den g cN sfN spN scN lsN jhN mlN bN hrun) nex less hrun (pay_l2 scN lsN jhN mlN bN)
    (pay_l1 scN lsN jhN mlN bN)
    (fun ord g' g2 nd gul tr hd he => by
      rw [allocFol_eq]
      exact Gen.Alloc.«s6/comp/$/need-ord-alloc-regs».l2 rpLib g'
        (alloc_den g' _ scN lsN jhN mlN bN hd) ord hd (nd, g2) he gul tr)
    r h (A 0) [])

/-- **`+add-ops` on the door of `member`** (`ha` of `memDone_drvK`). -/
theorem ao_run (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (o : Nat) (ops : List Pole)
    (hrun : g.drop = false) (r : Unit × Gen (TreapMap mugF)) (h : addOps o ops g = some r) :
    nock (C aoFol (C (C (A o) (listNoun Pole.toNoun ops)) (memDoorK (genNoun g fr) scN lsN jhN mlN bN))) aoFol =
      some (genNoun r.2 fr) := by
  rw [aoFol_eq]
  unfold memDoorK
  exact nock_of_minkR (Gen.Comp.«s6/comp/$/add-ops».l2 rpLib g (ao_den g fr scN lsN jhN mlN bN hrun) o ops hrun
    (pay_l2 scN lsN jhN mlN bN) r h (A 0) [])

end Formalization.Link

#print axioms Formalization.Link.bak_run
#print axioms Formalization.Link.nto_run
#print axioms Formalization.Link.sur_run
#print axioms Formalization.Link.col_run
#print axioms Formalization.Link.ao_run
#print axioms Formalization.Link.drvK_dso_den
#print axioms Formalization.Link.drvK_din_den

import proofs.Link.Compile.BodyPill
import proofs.Link.Compile.SoftDoneText
variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The callee link T4 (`+soft-done`) at the door of `member`

`SoftDoneText scN lsN` (`BodyPill.lean`) follows from `softDone_text`
(`proofs/Link/Compile/SoftDoneText.lean`: the gate of the table `Gen.SoftDone` with the link of `+soft-emit` proved from
the gate
of the table `Gen.SoftEmit`) at `rpLib` and the door of `member`: the formula by the kernel
(`sdFol_eq`), the two context facts by `prove_fits` (`sd_fits` on the table `SoftDone`; `se_fits` on the table `SoftEmit`, at
every gen of the mode `%run` and every frame), the two layers by `pay_layer2`, `pay_layer1`.  `g.g.drop = false`
is the antecedent of `SoftDoneText` (the callers hold it by theorem: `memDone_open`, `memDoneP_open`). -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

theorem sdFol_eq : sdFol = Gen.SoftDone.formula1 := by unfold sdFol doorArm memBat; kernel_rfl

set_option maxRecDepth 100000 in
theorem sd_fits (g : GenSf (TreapMap mugF)) (cN sofs scN lsN jhN mlN bN : Noun) (hrun : g.g.drop = false) :
    fits Gen.SoftDone.store Gen.SoftDone.soft_done_arm_context
      (C memBat (C (genSfNoun g cN sofs) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genSfNoun genNoun
  rw [hrun]
  prove_fits

set_option maxRecDepth 100000 in
theorem se_fits (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    fits Gen.SoftEmit.store Gen.SoftEmit.soft_emit_context (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genNoun
  rw [hrun]
  prove_fits

/-- **T4 at the door of `member`, at every class and every state of the mode `%run`.** -/
theorem softDoneText_drv (scN lsN : Noun) : SoftDoneText scN lsN := by
  intro b mN g cN mi hd g' hg gul tr
  rw [sdFol_eq]
  unfold memDoorK
  exact softDone_text rpLib mi g (sd_fits g cN (C (A 0) mi.toNoun) scN lsN (A 0) (mapN mN) b.toNoun hd)
    (fun g1 fr1 hd1 => se_fits g1 fr1 scN lsN (A 0) (mapN mN) b.toNoun hd1) hd
    (pay_layer2 scN lsN (A 0) (mapN mN) b.toNoun) (pay_layer1 scN lsN (A 0) (mapN mN) b.toNoun) g' hg gul tr

end Formalization.Link

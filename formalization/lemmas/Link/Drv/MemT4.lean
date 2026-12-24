import lemmas.Link.Drv.BodyPill
import lemmas.Link.Pg.SoftDoneT4
variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The callee link T4 (`+soft-done`) at the door of `member` (track PG, run seven, 2026-12-24; the step is track
DRV's probe of run nine, `S/drv/r9/MemT4Probe.lean`)

`HT4P scN lsN` (`BodyPill.lean`) was the field `t4` of the cut `NaryParts`.  It is track PG's `softDone_T4`
(`lemmas/Link/Pg/SoftDoneT4.lean`: the gate of the table `Gen.PgSd` with the link of `+soft-emit` paid from the gate
of the table `Gen.SoftEmit`, helper k32's) at `rpLib` and the door of `member`: the formula by the kernel
(`sdFol_eq`), the two context facts by `den_fit` (`sd_den` on the table `PgSd`; `se_den` on the table `SoftEmit`, at
every gen of the mode `%run` and every frame), the two layers by `pay_l2`, `pay_l1`.  `SoftRing g` and
`g.g.drop = false` are the antecedents of `HT4P` (the callers hold both by theorem: `memDone_open`,
`memDoneP_open`).  So the field `t4` leaves `NaryParts` (`GateEq.lean`). -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

theorem sdFol_eq : sdFol = Gen.PgSd.fol1 := by unfold sdFol doorArm memBat; kernel_rfl

set_option maxRecDepth 100000 in
theorem sd_den (g : GenSf (TreapMap mugF)) (cN sofs scN lsN jhN mlN bN : Noun) (hrun : g.g.drop = false) :
    den Gen.PgSd.st Gen.PgSd.soft_done_arm_ctxK
      (C memBat (C (genSfNoun g cN sofs) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay drvK genSfNoun genNoun
  rw [hrun]
  den_fit

set_option maxRecDepth 100000 in
theorem se_den (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    den Gen.SoftEmit.st Gen.SoftEmit.soft_emit_ctxK (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay drvK genNoun
  rw [hrun]
  den_fit

/-- **T4 at the door of `member`, at every class and every state of the mode `%run` with `SoftRing`.** -/
theorem ht4_drv (scN lsN : Noun) : HT4P scN lsN := by
  intro b mN g cN hd hsr g' hg gul tr
  rw [sdFol_eq]
  unfold memDoorK
  exact softDone_T4 rpLib g (sd_den g cN (A 0) scN lsN (A 0) (mapN mN) b.toNoun hd)
    (fun g1 fr1 hd1 => se_den g1 fr1 scN lsN (A 0) (mapN mN) b.toNoun hd1) hd
    (pay_l2 scN lsN (A 0) (mapN mN) b.toNoun) (pay_l1 scN lsN (A 0) (mapN mN) b.toNoun) hsr g' hg gul tr

end Formalization.Link

#print axioms Formalization.Link.sdFol_eq
#print axioms Formalization.Link.sd_den
#print axioms Formalization.Link.se_den
#print axioms Formalization.Link.ht4_drv

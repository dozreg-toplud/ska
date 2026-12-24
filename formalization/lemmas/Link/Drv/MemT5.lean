import lemmas.Link.Drv.BodyPill
import lemmas.Link.Gen.PgTs.L2
variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The callee link T5 (`+to-straight`) at the door of `member` (track DRV, run nine; the gate's theorem is track
PG's, run six, the table `PgTs` helper k34's)

`HT5P scN lsN` (`BodyPill.lean`) was the field `t5` of the cut `NaryParts`.  It is the gate's theorem
`Gen.PgTs.«s6/comp/$/to-straight».l2` at `rpLib` and the door of `member`: the formula by the kernel (`tsFol_eq`)
and the table's own line `to_straight_fol`, the context by `den_fit` (`ts_den`), the two layers by `pay_l2`,
`pay_l1`.  The bell of the gate knows the mode of `gen` (`%run`), as the bell of `+add-ops` does (`ao_den`,
`MemRows.lean`): the `den` of the member door needs `g.drop = false`, so `HT5P` carries that antecedent (DRV run
nine; both callers hold it by theorem, `memDone_open` and `memDoneP_open`, the second through `coerceSoftM_run`).
The text of this step is PG 6's (`S/pg/r6/T5.lean`, checked there on its scratch table `XPgTf`).  So the field `t5`
leaves `NaryParts` (`GateEq.lean`). -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.Tarjan Formalization.Hoon

set_option maxRecDepth 100000 in
theorem ts_den (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    den Gen.PgTs.st Gen.PgTs.to_straight_ctxK (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay drvK genNoun
  rw [hrun]
  den_fit

theorem tsFol_eq : tsFol = Gen.PgTs.st.env Gen.PgTs.«s6/comp/$/to-straight/$».row.f := by
  unfold tsFol fastBody doorArm memBat; kernel_rfl

/-- **T5 at the door of `member`, at every class and every state of the mode `%run`.** -/
theorem ht5_drv (scN lsN : Noun) : HT5P scN lsN := by
  intro b mN g fr ned o hrun s hs gul tr
  rw [tsFol_eq, Gen.PgTs.to_straight_fol]
  unfold memDoorK
  exact Gen.PgTs.«s6/comp/$/to-straight».l2 rpLib (ts_den g fr scN lsN (A 0) (mapN mN) b.toNoun hrun) memBat
    (memPay scN lsN (A 0) (mapN mN) b.toNoun) fr g (ned, o) rfl (pay_l2 scN lsN (A 0) (mapN mN) b.toNoun)
    (pay_l1 scN lsN (A 0) (mapN mN) b.toNoun) s hs gul tr

end Formalization.Link

#print axioms Formalization.Link.ts_den
#print axioms Formalization.Link.tsFol_eq
#print axioms Formalization.Link.ht5_drv

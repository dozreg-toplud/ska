import proofs.Link.Compile.BodyPill
import proofs.generated.Link.ToStraight.SecondFact
variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The callee link T5 (`+to-straight`) at the door of `member`

`ToStraightText scN lsN` (`BodyPill.lean`) is the gate's theorem
`Gen.ToStraight.«s6/comp/$/to-straight».link` at `rpLib` and the door of `member`: the formula by the kernel (`tsFol_eq`)
and the table's own line `to_straight_formula`, the context by `prove_fits` (`ts_fits`), the two layers by `pay_layer2`,
`pay_layer1`.  The bell of the gate knows the mode of `gen` (`%run`), as the bell of `+add-ops` does (`ao_fits`,
`MemRows.lean`): the `fits` of the member door needs `g.drop = false`, so `ToStraightText` has that antecedent
(both callers hold it by theorem, `memDone_open` and `memDoneP_open`, the second through `coerceSoftM_run`). -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.Tarjan Formalization.Hoon

set_option maxRecDepth 100000 in
theorem ts_fits (g : Gen (TreapMap mugF)) (fr scN lsN jhN mlN bN : Noun) (hrun : g.drop = false) :
    fits Gen.ToStraight.store Gen.ToStraight.to_straight_context (C memBat (C (genNoun g fr) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genNoun
  rw [hrun]
  prove_fits

theorem tsFol_eq : tsFol = Gen.ToStraight.store.env Gen.ToStraight.«s6/comp/$/to-straight/$».row.f := by
  unfold tsFol fastBody doorArm memBat; kernel_rfl

/-- **T5 at the door of `member`, at every class and every state of the mode `%run`.** -/
theorem toStraightText_drv (scN lsN : Noun) : ToStraightText scN lsN := by
  intro b mN g fr ned o hrun s hs gul tr
  rw [tsFol_eq, Gen.ToStraight.to_straight_formula]
  unfold memDoorK
  exact Gen.ToStraight.«s6/comp/$/to-straight».link rpLib (ts_fits g fr scN lsN (A 0) (mapN mN) b.toNoun hrun) memBat
    (memPay scN lsN (A 0) (mapN mN) b.toNoun) fr g (ned, o) rfl (pay_layer2 scN lsN (A 0) (mapN mN) b.toNoun)
    (pay_layer1 scN lsN (A 0) (mapN mN) b.toNoun) s hs gul tr

end Formalization.Link

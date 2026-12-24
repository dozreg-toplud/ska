import lemmas.Link.Drv.BodyPill
import lemmas.Link.Gen.CoerceLazy.L2

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The callee text (T3) is a theorem: `+coerce-lazy` at the door of `member` (track DRV, run nine, 2026-12-24)

`HT3P scN lsN` (`BodyPill.lean`) was the field `t3` of the cut `NaryParts`: the Nock of the gate of
`+coerce-lazy:comp` at the door that `member` builds returns the noun of the model's `coerceLazyLS`.  The arm has
a committed generated link since helper k28's rows head six (table `CoerceLazy`, closed by helper k21):
`Gen.CoerceLazy.«s6/comp/$/coerce-lazy».l2`, with no named premise.  Here it is put at the door, in the pattern of
`MemRows.lean`:

* `clFol_eq`: the formula of the pill's arm IS the formula of the table (by the kernel);
* `cl_den`: the context fits what the bell knows, at the door `[memBat gen memPay]` with the gen in the soft form
  (`den_fit`);
* the two library layers are at their axes of the payload (`pay_l2`, `pay_l1`);
* **`ht3_drv : HT3P scN lsN`**, for every class noun and every `long-ska`.

So the field `t3` leaves `NaryParts` (`GateEq.lean`). -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

theorem clFol_eq : clFol = Gen.CoerceLazy.fol37 := by unfold clFol fastBody doorArm memBat; kernel_rfl

set_option maxRecDepth 100000 in
theorem cl_den (g : GenSf (TreapMap mugF)) (cN sofs scN lsN jhN mlN bN : Noun) (hrun : g.g.drop = false) :
    den Gen.CoerceLazy.st Gen.CoerceLazy.coerce_lazy_ctxK
      (C memBat (C (genSfNoun g cN sofs) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay drvK genSfNoun genNoun
  rw [hrun]
  den_fit

/-- **(T3): `+coerce-lazy` at the door of `member`**, from the committed link of the arm. -/
theorem ht3_drv (scN lsN : Noun) : HT3P scN lsN := by
  intro b mN ned less o laz g cN hd r hr gul tr
  rw [clFol_eq]
  unfold memDoorK
  exact Gen.CoerceLazy.«s6/comp/$/coerce-lazy».l2 rpLib g
    (cl_den g cN (A 0) scN lsN (A 0) (mapN mN) b.toNoun hd) ned o laz less hd
    (pay_l2 scN lsN (A 0) (mapN mN) b.toNoun) (pay_l1 scN lsN (A 0) (mapN mN) b.toNoun) r hr gul tr

end Formalization.Link

#print axioms Formalization.Link.clFol_eq
#print axioms Formalization.Link.cl_den
#print axioms Formalization.Link.ht3_drv

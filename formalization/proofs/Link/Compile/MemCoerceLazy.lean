import proofs.Link.Compile.BodyPill
import proofs.generated.Link.CoerceLazy.SecondFact

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The callee text (T3) is a theorem: `+coerce-lazy` at the door of `member`

`CoerceLazyText scN lsN` (`BodyPill.lean`): the Nock of the gate of
`+coerce-lazy:comp` at the door that `member` builds returns the noun of the model's `coerceLazyLS`.  The arm has
the generated link
`Gen.CoerceLazy.«s6/comp/$/coerce-lazy».link`.  Here it is put at the door, in the pattern of
`MemRows.lean`:

* `clFol_eq`: the formula of the pill's arm IS the formula of the table (by the kernel);
* `cl_fits`: the context fits what the bell knows, at the door `[memBat gen memPay]` with the gen in the soft form
  (`prove_fits`);
* the two library layers are at their axes of the payload (`pay_layer2`, `pay_layer1`);
* **`coerceLazyText_drv : CoerceLazyText scN lsN`**, for every class noun and every `long-ska`.

So the field `t3` leaves `NaryParts` (`CompiledLinks.lean`). -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

theorem clFol_eq : clFol = Gen.CoerceLazy.formula40 := by unfold clFol fastBody doorArm memBat; kernel_rfl

set_option maxRecDepth 100000 in
theorem cl_fits (g : GenSf (TreapMap mugF)) (cN sofs scN lsN jhN mlN bN : Noun) (hrun : g.g.drop = false) :
    fits Gen.CoerceLazy.store Gen.CoerceLazy.coerce_lazy_context
      (C memBat (C (genSfNoun g cN sofs) (memPay scN lsN jhN mlN bN))) := by
  unfold memPay compileSccContext genSfNoun genNoun
  rw [hrun]
  prove_fits

/-- **(T3): `+coerce-lazy` at the door of `member`**, from the committed link of the arm. -/
theorem coerceLazyText_drv (scN lsN : Noun) : CoerceLazyText scN lsN := by
  intro b mN ned less o laz g cN mi hd r hr gul tr
  rw [clFol_eq]
  unfold memDoorK
  exact Gen.CoerceLazy.«s6/comp/$/coerce-lazy».link rpLib g
    (cl_fits g cN (C (A 0) mi.toNoun) scN lsN (A 0) (mapN mN) b.toNoun hd) ned o laz less hd
    (pay_layer2 scN lsN (A 0) (mapN mN) b.toNoun) (pay_layer1 scN lsN (A 0) (mapN mN) b.toNoun) r hr gul tr

end Formalization.Link

import lemmas.Total.InstanceXFuel
import lemmas.Total.PokeFuel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The poke model with a fuelled `+optimize`, on the instance with nothing chosen but fuel (track TOT, run sixteen)

`fullAnswers_fuel_inst` (`PokeFuel.lean`, run fifteen) restated of `armsXC` and its invariant `InvX`.  NOT a new
result: it carries the same OPEN premise `OptInAll` ((OPT-IN): what the driver level of `+optimize` takes of the
straight it is handed), now over `InvX`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- `FullAnswers` of the poke model with the fuelled `+optimize` (`pokeSF`, `optArm`), on `armsXC`, under
(OPT-IN). -/
theorem fullAnswers_fuelX [Opt.MapKeys TM] (A0 : Arms M TM (JX M R) H (CRX M)) (Ps : Nat → Opt.Passes TM)
    {lib : Lib} {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {X : RegsX R} {RG : R → Prop} (hhe : env.he = Compiler.heSock) (hfast : FastOK env RG) (hX : RegsOK RG X)
    (hsoft : SoftRetX M R lib sccFuelX)
    (hopt : OptInAll (armsXC A0 env jet fold frozen X) Ps (InvX (M := M) (H := H) lib RG)) :
    FullAnswers (pokeSF (armsXC A0 env jet fold frozen X) (optArm Ps)) (InvX (M := M) (H := H) lib RG) :=
  fullAnswers_fuel _ _ (fullAnswersX A0 hhe hfast hX hsoft) (optAnswers_of_in hopt)

end Formalization.SkaModel.Total

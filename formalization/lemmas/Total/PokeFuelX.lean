import lemmas.Total.InstanceXFuel
import lemmas.Total.PokeFuel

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
theorem fullAnswers_fuelX [Opt.MapKeys TM] (A0 : Arms M TM (JX M R) H (M Bell NeedOrd)) (Ps : Nat → Opt.Passes TM)
    {lib : Lib} {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {newOf : R → Noun} {RG : R → Prop} (hhe : env.he = Compiler.heSock) (hfast : FastOK env RG)
    (hsoft : SoftRetX M R lib sccFuelX)
    (hopt : OptInAll (armsXC A0 env jet fold frozen newOf) Ps (InvX (M := M) (H := H) lib RG)) :
    FullAnswers (pokeSF (armsXC A0 env jet fold frozen newOf) (optArm Ps)) (InvX (M := M) (H := H) lib RG) :=
  fullAnswers_fuel _ _ (fullAnswersX A0 hhe hfast hsoft) (optAnswers_of_in hopt)

end Formalization.SkaModel.Total

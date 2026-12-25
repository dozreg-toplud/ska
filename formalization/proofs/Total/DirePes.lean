import proofs.Total.DireRet
import proofs.Total.FinishWire
import proofs.Total.PesMidProof

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The `%dire` poke returns, with `PesMid` proved

`pesMid : PesMid` (`PesMidProof.lean`) is put into `finishOpt_of_steps`: of the
five statements of the steps behind the walk (`FinishMid.lean`), `BakeMid`, `PesMid` and `StraightN` are
theorems, and `CoerceMid` and `SoftMid` are the two premises left of `FinishOpt`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **`FinishOpt` from the two statements left**: `+collapse-shape` with `+coerce-lazy`, and `+soft-done`. -/
theorem finishOpt_of_two (hC : CoerceMid) (hS : SoftMid) : FinishOpt := finishOpt_of_steps hC hS pesMid

end Formalization.SkaModel.Total

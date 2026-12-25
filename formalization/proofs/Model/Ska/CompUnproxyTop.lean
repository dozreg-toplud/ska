import core.Nock
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompStraightMap
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompUnproxy
import proofs.Model.Ska.Contract
import proofs.Model.Ska.Interp
import proofs.Model.Ska.MedeSpec
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- One step of `mapVals`. -/
def mapStep {ν μ : Type} (u : ν → μ) (m : Map ν) (acc : Map μ) (k : Nat) : Map μ :=
  match HoonMap.get m k with
  | some b => HoonMap.put acc k (u b)
  | none => acc

/-- A map with every value mapped, built over the keys. -/
def mapVals {ν μ : Type} (u : ν → μ) (m : Map ν) : Map μ :=
  (HoonMapKeys.keys m).foldl (mapStep u m) HoonMap.empty

end Comp
end SkaModel
end Formalization

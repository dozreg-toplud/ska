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
import proofs.Model.Ska.CompUnproxyTop
import proofs.Model.Ska.Contract
import proofs.Model.Ska.Interp
import proofs.Model.Ska.MedeSpec
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Opt
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Sound/Optimizer/OptAliasField.lean`, which holds the declarations that go with them. -/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map]

set_option linter.unusedSectionVars false

/-- The register an op writes. -/
def aliasDst : Pole → Option Nat
  | Pole.imm _ d => some d
  | Pole.mov _ d => some d
  | Pole.inc _ d => some d
  | Pole.con _ _ d => some d
  | Pole.hed _ d => some d
  | Pole.tal _ d => some d
  | Pole.spy _ _ d => some d
  | Pole.nok _ _ d => some d
  | Pole.cal _ _ d => some d
  | Pole.caf _ _ d _ => some d
  | Pole.cam _ _ d _ => some d
  | Pole.csl _ _ d => some d
  | Pole.csf _ _ d _ => some d
  | Pole.csm _ _ d _ => some d
  | Pole.rtl _ d => some d
  | _ => none

/-- The registers an op reads. -/
def aliasReads (op : Pole) : List Nat :=
  match aliasDst op with
  | some d => (poleRegs op).erase d
  | none => poleRegs op

/-- The definitions of a block: its parameters and the destinations of its
ops. -/
def blockDefs (b : Blob) : List Nat := b.par ++ b.body.filterMap aliasDst

end Opt
end SkaModel
end Formalization

import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.CompLeap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompStraightMap
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.CompUnproxy
import lemmas.Run.Model.Ska.CompUnproxyTop
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Opt
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/OptAliasField.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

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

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

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- A terminator with its registers renamed and its labels kept. -/
def renFin (u : Nat → Nat) : Termin → Termin
  | Termin.clq s z o => Termin.clq (u s) (renJmp u z) (renJmp u o)
  | Termin.eqq l r z o => Termin.eqq (u l) (u r) (renJmp u z) (renJmp u o)
  | Termin.brn s z o => Termin.brn (u s) (renJmp u z) (renJmp u o)
  | Termin.brz s z o => Termin.brz (u s) (renJmp u z) (renJmp u o)
  | Termin.hop t => Termin.hop (renJmp u t)
  | Termin.jmp a v => Termin.jmp a (v.map u)
  | Termin.jmf a v n => Termin.jmf a (v.map u) n
  | Termin.jsp a s => Termin.jsp a (u s)
  | Termin.jsf a s n => Termin.jsf a (u s) n
  | Termin.don s => Termin.don (u s)
  | Termin.dox v n => Termin.dox (v.map u) n
  | Termin.bom x => Termin.bom x
  | Termin.lti n s z o => Termin.lti n (u s) (renJmp u z) (renJmp u o)

/-- A block with its registers renamed and its labels kept. -/
def renBlob (u : Nat → Nat) (b : Blob) : Blob := ⟨b.par.map u, b.body.map (renPole u), renFin u b.fin⟩

end Comp
end SkaModel
end Formalization

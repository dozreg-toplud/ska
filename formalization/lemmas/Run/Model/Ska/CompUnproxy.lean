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
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CompUnproxy.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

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
  | Termin.bom x => Termin.bom x
  | Termin.lti n s z o => Termin.lti n (u s) (renJmp u z) (renJmp u o)

/-- A block with its registers renamed and its labels kept. -/
def renBlob (u : Nat → Nat) (b : Blob) : Blob := ⟨b.par.map u, b.body.map (renPole u), renFin u b.fin⟩

end Comp
end SkaModel
end Formalization

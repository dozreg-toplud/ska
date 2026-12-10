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
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/MedeSpec.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The loop of `+mede` (line 5875) with `crashNeedS`. -/
def medeLoopS (o : Nat) : Noun → Need → CMS Map Unit
  | _, Need.none => pure ()
  | som, Need.this r => liftS (addOps o [Pole.imm som r])
  | Noun.atom n, Need.pair p q => crashNeedS o (Sum.inl n) (Need.pair p q)
  | Noun.cell a b, Need.pair p q => do medeLoopS o a p; medeLoopS o b q
  | Noun.atom n, Need.both r h t => crashNeedS o (Sum.inl n) (Need.both r h t)
  | Noun.cell a b, Need.both r h t => do
      liftS (addOps o [Pole.imm (C a b) r])
      medeLoopS o a h
      medeLoopS o b t

/-- **`+mede`** (line 5863) reading `soft.gen`. -/
def medeLS (th : Jmp) (som : Noun) (laz : Lazy S) : CMS Map Nat := do
  let o ← liftS (emit ⟨[], [], Termin.hop th⟩)
  let s ← get
  if s.g.drop then pure o else do
    walkLazyS (fun o sur => do
      let ned ← liftS (sureRequireLook sur)
      medeLoopS o som ned) o laz
    pure o

end Comp
end SkaModel
end Formalization

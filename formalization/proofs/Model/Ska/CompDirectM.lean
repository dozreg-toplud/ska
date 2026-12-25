import core.Nock
import proofs.Model.Hoon.CompSetTreapKeys
import proofs.Model.Hoon.TreapList
import proofs.Model.Hoon.TreapMap
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Hoon.Canon
import proofs.Model.Hoon.DelBy
import proofs.Model.Hoon.MapModel
import proofs.Model.Hoon.Maps
import proofs.Model.Hoon.Mug
import proofs.Model.Hoon.Muk
import proofs.Model.Hoon.RepBy
import proofs.Model.Hoon.TapBy
import proofs.Model.Hoon.Treap
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompCall
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompStraightMap
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompUnproxy
import proofs.Model.Ska.Contract
import proofs.Model.Ska.FolLoop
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

/-- **The loop of `+mono-try-call`**: the need `ned` of the callee with its
registers, the register `r` that holds the noun to take apart, the block `o`
to go to once it is taken apart; `fail` is the pessimistic call block. -/
def monoTryLoop (fail : Nat) : Need → Nat → Nat → CM Map Nat
  | Need.none, _, o => pure o
  -- `%lax-in-a-shape`: the need of a callee holds no `%lax`
  | Need.lax _ _ _ _, _, _ => crashM
  | Need.this rn, r, o =>
      if r = rn then crashM else emit ⟨[], [Pole.mov r rn], Termin.hop (jmp0 o)⟩
  | Need.pair h t, r, o => do
      let rt ← re
      let rh ← re
      let ot ← monoTryLoop fail t rt o
      let oh ← monoTryLoop fail h rh ot
      let os ← emit ⟨[], [Pole.hed r rh, Pole.tal r rt], Termin.hop (jmp0 oh)⟩
      emit ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩
  | Need.both rn h t, r, o => do
      let rt ← re
      let rh ← re
      let ot ← monoTryLoop fail t rt o
      let oh ← monoTryLoop fail h rh ot
      if r = rn then crashM else do
      let os ← emit ⟨[], [Pole.hed r rh, Pole.tal r rt, Pole.mov r rn], Termin.hop (jmp0 oh)⟩
      emit ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩

/-- **`+mono-try-call`** of `[ned opt [sub pes]]`. -/
def monoTryCall (ned : Need) (opt sub pes : Nat) : CM Map Nat :=
  monoTryLoop pes ned sub opt

end Comp
end SkaModel
end Formalization

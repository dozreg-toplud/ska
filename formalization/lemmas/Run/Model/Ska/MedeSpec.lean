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

/-- The loop of `+mede` (Hoon line 5991) reading `sofp.gen`.  `o`: the block or soft label of the entry;
`blk`: the block the immediates go to (for a soft entry the block of its call); `soft`: the entry is a soft
one; `x`: for a soft entry the axis of the part of the noun that `ned` is the need of, else 1. -/
def medeLoopS (o blk : Nat) (soft : Bool) : Noun → Need → Nat → CMS Map Unit
  | _, Need.none, _ => pure ()
  | som, Need.this r, _ => liftS (addOps blk [Pole.imm som r])
  | som, Need.lax g r h t, _ => liftS (addOps blk (Pole.imm som r :: (laxWholeOps r g r h t).tail))
  | Noun.atom n, Need.pair p q, x => crashNeedS o (Sum.inl n) (Need.pair p q) x
  | Noun.cell a b, Need.pair p q, x => do
      medeLoopS o blk soft a p (if soft then Hoon.pegF x 2 else 1)
      medeLoopS o blk soft b q (if soft then Hoon.pegF x 3 else 1)
  | Noun.atom n, Need.both r h t, x => crashNeedS o (Sum.inl n) (Need.both r h t) x
  | Noun.cell a b, Need.both r h t, x => do
      liftS (addOps blk [Pole.imm (C a b) r])
      medeLoopS o blk soft a h (if soft then Hoon.pegF x 2 else 1)
      medeLoopS o blk soft b t (if soft then Hoon.pegF x 3 else 1)

/-- The gate of `+mede` (Hoon line 5975) reading `sofp.gen`: for a soft entry the immediates go to the block of
its call, an atom where a cell is wanted is asked for at its axis, and the label is retired. -/
def medeGateS (som : Noun) (o : Nat) (sur : Sure S) : CMS Map Unit := do
  let sof ← sofpGet o
  softLookA sof sur.lok
  let blk := match sof with
    | Option.none => o
    | some sp => sp.o
  let (ned, lop) ← liftS (sureRequireLook sur)
  if sof.isSome && lop ≠ [] then crashS else do
  liftS (addOps blk lop)
  medeLoopS o blk sof.isSome som ned 1
  match sof with
  | Option.none => pure ()
  | some _ => softEnd o

/-- **`+mede`** (Hoon line 5967) reading `sofp.gen`. -/
def medeLS (th : Jmp) (som : Noun) (laz : Lazy S) : CMS Map Nat := do
  let o ← liftS (emit ⟨[], [], Termin.hop th⟩)
  let s ← get
  if s.g.drop then pure o else do
    walkLazyS (medeGateS som) o laz
    pure o

end Comp
end SkaModel
end Formalization

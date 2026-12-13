import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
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

/-! Definitions moved from `lemmas/Ska/CollapseSpecSoft.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

/-- `+$soft-call` (line 2999): the kind (`%call` 0, `%tail` 1, `%mean` 2),
the callee and its ring, its need with the call's registers, what it reads
first, the blocks `plain`, `head`, `last`, the product and the block after,
`aux` (the block of the epilogue of a deferred `%mean` and its hint; `~` for
a call), and the nouns to take apart with their needs. -/
structure SoftCall where
  kin : Nat
  b : Bell
  rin : Option Noun
  ned : Need
  sur : NeedOrd
  plain : Nat
  head : Nat
  last : Nat
  pro : Nat
  out : Nat
  aux : Option (Nat × Noun) := Option.none
  key : Option Noun := Option.none
  req : List (Nat × Need)

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The state of `+run` with `soft.gen`.** -/
structure GenSf (Map : Type → Type) where
  g : Gen Map
  soft : Map SoftCall

/-- The arms of `+comp` that read or write `soft.gen` thread `GenSf`. -/
abbrev CMS (Map : Type → Type) := StateT (GenSf Map) Option

/-- `+soft-new` (line 5203): the entry `[kin b rin ned sur o o o pro out aux key ~]` at `o` (`aux` is
`~` for a call, `[epil body]` for a deferred `%mean`; `key` the memo key of the call). -/
def softNew (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun) := Option.none) (key : Option Noun := Option.none) : CMS Map Unit := fun s =>
  some ((), ⟨s.g, HoonMap.put s.soft o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, key, []⟩⟩)

/-- A step of `CM` on the `Gen` part, `soft.gen` kept. -/
def liftS {α : Type} (m : CM Map α) : CMS Map α := fun s =>
  (m s.g).map fun p => (p.1, ⟨p.2, s.soft⟩)

/-- `(~(has by soft.gen) o)`. -/
def GenSf.isSoft (s : GenSf Map) (o : Nat) : Bool := (HoonMap.get s.soft o).isSome

/-- A step that reads the test `~(has by soft.gen)` of the current state. -/
def withSoft {α : Type} (k : (Nat → Bool) → CMS Map α) : CMS Map α := fun s => k s.isSoft s

/-- `head:(~(got by soft.gen) o)` (`+crash-need`, line 5989): the head block of the entry at `o`
(`+got:by` crashes on a missing entry). -/
def softHead (o : Nat) : CMS Map Nat := fun s => (HoonMap.get s.soft o).map fun c => (c.head, s)

/-- `+soft-ask` (line 5227): `[src ned]` in front of `req` of the entry at `o`, unless dropping
(`+jab:by` crashes on a missing entry). -/
def softAsk (o src : Nat) (ned : Need) : CMS Map Unit := fun s =>
  if s.g.drop then some ((), s) else
  (HoonMap.get s.soft o).map fun c => ((), ⟨s.g, HoonMap.put s.soft o { c with req := (src, ned) :: c.req }⟩)

mutual
/-- `+walk-lazy` in `CMS`. -/
def walkLazyS (f : Nat → Sure S → CMS Map Unit) : Nat → Lazy S → CMS Map Unit
  | o, mk s fk bd => do
    f o s
    if fk.isEmpty && bd.isEmpty then pure () else do
    walkForksS f fk
    walkBondsS f bd

def walkForksS (f : Nat → Sure S → CMS Map Unit) : List ((Nat × Lazy S) × (Nat × Lazy S)) → CMS Map Unit
  | [] => pure ()
  | ((oy, y), (on, n)) :: rest => do
    walkLazyS f oy y
    walkLazyS f on n
    walkForksS f rest

def walkBondsS (f : Nat → Sure S → CMS Map Unit) : List (Nat × Lazy S) → CMS Map Unit
  | [] => pure ()
  | (o, l) :: rest => do
    walkLazyS f o l
    walkBondsS f rest
end

/-- **`+crash-need`** (line 5967) reading `soft.gen`: at a soft block `+soft-ask` (for an
immediate after `[%imm n r]` into a new `r`, put into the HEAD block of the soft call,
`head:(~(got by soft.gen) o)`, where `+soft-emit` puts the moves that read it), elsewhere
`crashNeed`. -/
def crashNeedS (o : Nat) (atom : Sum Nat Nat) (ned : Need) : CMS Map Unit :=
  match atom with
  | Sum.inr p => withSoft fun sf => if sf o then softAsk o p ned else liftS (crashNeed o (Sum.inr p) ned)
  | Sum.inl n => do
      let r ← liftS re
      withSoft fun sf => if sf o then do
          let h ← softHead o
          liftS (addOps h [Pole.imm (A n) r]); softAsk o r ned
        else liftS (addOps o (Pole.imm (A n) r :: Pole.cel r :: (flattenNeed ned).map fun x => Pole.imm (A 0) x))

/-- The gate of `+collapse-lazy-atom` (line 5930) with `crashNeedS`. -/
def collapseGateS (r o : Nat) (oLaz : Nat) (sur : Sure S) : CMS Map Unit := do
  let ned ← liftS (sureRequireLook sur)
  match ned with
  | Need.none => pure ()
  | Need.this r' =>
    if r = r' then pure () else liftS (do
      let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
      addOps oLaz [Pole.mov src r'])
  | _ => do
    let src ← liftS (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
    crashNeedS oLaz (Sum.inr src) ned

/-- The register and block of `+collapse-lazy-atom` (lines 5901 to 5922). -/
def collapseHead (nedSure : Need) (there : Nat) : CM Map (Nat × Nat) :=
  match nedSure with
  | Need.this r => pure (r, there)
  | Need.none => do let r ← re; pure (r, there)
  | Need.pair _ _ => do
      let r ← re
      let o ← emit ⟨[], [], Termin.bom Option.none⟩
      pure (r, o)
  | Need.both r _ _ => do
      let o ← emit ⟨[], [], Termin.bom Option.none⟩
      pure (r, o)

/-- **`+collapse-lazy-atom`** (line 5895) reading `soft.gen`. -/
def collapseLazyAtomLS (nex : NextL S) : CMS Map (Option (Nat × Nat)) := do
  if nex.th.args ≠ [] then fun _ => Option.none else
  if noneEquivalentL nex.laz then pure Option.none else do
  let nedSure ← liftS (sureRequireLook nex.laz.sure)
  let (r, there) ← liftS (collapseHead nedSure nex.th.there)
  let s ← get
  if s.g.drop then pure (some (r, there)) else do
    walkLazyS (collapseGateS r there) there (mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond)
    pure (some (r, there))

end Comp

end SkaModel

end Formalization

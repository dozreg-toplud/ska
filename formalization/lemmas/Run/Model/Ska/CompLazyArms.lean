import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CompLazyArms.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

namespace Lazy

/-- `+sure-empty` (Hoon line 8316): a sure need that asks for nothing: no part of the noun, and no look but at
the noun itself. -/
def sureEmpty (s : Sure S) : Bool := decide (s.ned = Need.none) && HoonSet.small s.lok

/-- `+ent-if` (Hoon line 4615): the entry of block `o` for the sure need `sur`, unless it asks for nothing. -/
def entIf (o : Nat) (way : LazyWay) (sur : Sure S) : List (LazyEnt S) :=
  if sureEmpty sur then [] else [⟨o, way, sur⟩]

/-- `+ent-ne` (Hoon line 4622): an entry that is known to need something.  `none` is the crash `%flat-ne`. -/
def entNe (e : LazyEnt S) : Option (LazyEnt S) :=
  if sureEmpty e.sure then Option.none else some e

/-- `+side` (Hoon line 4632): the entries of the branch `y` of a fork, the fork named by the block `f` of its yes
branch: the sure need of the branch as the entry of its block `o`, and the entries of the branch, each with the
side put in front of its way. -/
def side (f : Nat) (y : Bool) (o : Nat) (laz : Lazy S) : List (LazyEnt S) :=
  entIf o [(f, y)] laz.sure ++ laz.ents.map fun e => { e with way := (f, y) :: e.way }

/-- `+none-equivalent` (Hoon line 8306). -/
def noneEquivalentL (laz : Lazy S) : Bool :=
  sureEmpty laz.sure && laz.ents.all fun e => sureEmpty e.sure

/-- The `roll` of `+walk-lazy` over the entries. -/
def walkEnts (f : Nat → Sure S → CM Map Unit) : List (LazyEnt S) → CM Map Unit
  | [] => pure ()
  | e :: rest => do
    f e.o e.sure
    walkEnts f rest

/-- `+walk-lazy` (Hoon line 5096): the gate `f` on the sure need of `laz` at block `o`, then on every entry at
its block, in the order of the list. -/
def walkLazy (f : Nat → Sure S → CM Map Unit) (o : Nat) (laz : Lazy S) : CM Map Unit := do
  f o laz.sure
  walkEnts f laz.ents

/-- The `turn` of `+from` over the entries: `(ent-ne e(sure (from-sure axe sure.e)))`. -/
def fromEnts (axe : Nat) : List (LazyEnt S) → Option (List (LazyEnt S))
  | [] => some []
  | e :: rest =>
    (fromSure axe e.sure).bind fun s' => (entNe { e with sure := s' }).bind fun e' =>
      (fromEnts axe rest).map fun r => e' :: r

/-- `+from` (Hoon line 6266). -/
def fromL (axe : Nat) (laz : Lazy S) : Option (Lazy S) :=
  (fromSure axe laz.sure).bind fun s' => (fromEnts axe laz.ents).map fun es => ⟨s', es⟩

/-- `+spin-split` (Hoon line 8276): the gate on each element in turn, the two products in two lists. -/
def spinSplit {M : Type → Type} [Monad M] {α β γ : Type} (f : α → M (β × γ)) : List α → M (List β × List γ)
  | [] => pure ([], [])
  | a :: rest => do
    let (b, c) ← f a
    let (bs, cs) ← spinSplit f rest
    pure (b :: bs, c :: cs)

/-- The gate of `+split` (Hoon line 6514) for an entry that is no soft label: its sure need is split by
`+split-sure` into its own block, and each half is an entry unless it asks for nothing. -/
def splitEnt (e : LazyEnt S) : CM Map (List (LazyEnt S) × List (LazyEnt S)) := do
  let (h, t) ← splitSure e.sure e.o
  pure (entIf e.o e.way h, entIf e.o e.way t)

/-- The body of `+split` (Hoon lines 6508 to 6523) past the block `o`, for a need with no soft label: the sure
need is split by `+split-sure` into block `o`, each entry's into its own block. -/
def splitLoop (laz : Lazy S) (o : Nat) : CM Map (Lazy S × Lazy S) := do
  let (sh, st) ← splitSure laz.sure o
  if laz.ents.isEmpty then pure (⟨sh, []⟩, ⟨st, []⟩) else do
  let (hed, tel) ← spinSplit splitEnt laz.ents
  pure (⟨sh, hed.flatten⟩, ⟨st, tel.flatten⟩)

/-- The gate of `+into` (Hoon line 6424) for an entry that is no soft label. -/
def intoEnt (axe : Nat) (e : LazyEnt S) : CM Map (List (LazyEnt S) × List (LazyEnt S)) := do
  let (don, rec) ← intoSure axe e.sure e.o
  pure (entIf e.o e.way don, entIf e.o e.way rec)

/-- The body of `+into` (Hoon lines 6418 to 6433) past the block `o`, for a need with no soft label: the same
walk as `splitLoop` with `+into-sure`, the donor's half first. -/
def intoLoopL (axe : Nat) (laz : Lazy S) (o : Nat) : CM Map (Lazy S × Lazy S) := do
  let (sd, sr) ← intoSure axe laz.sure o
  if laz.ents.isEmpty then pure (⟨sd, []⟩, ⟨sr, []⟩) else do
  let (don, rec) ← spinSplit (intoEnt axe) laz.ents
  pure (⟨sd, don.flatten⟩, ⟨sr, rec.flatten⟩)

/-- `(malt (turn l |=(e [key e])))` and `get` on it: the last entry of `l`
under the key, through the map laws. -/
def index {α : Type} (key : α → Nat) (l : List α) : Map α :=
  l.foldl (fun m e => HoonMap.put m (key e) e) HoonMap.empty

/-- `(silt (turn l key))` and `has` on it. -/
def seen {α : Type} (key : α → Nat) (l : List α) (k : Nat) : Bool :=
  decide (k ∈ HoonSet.toList ((l.map key).foldl HoonSet.put (HoonSet.empty : S)))

/-- No number is in the list twice.  The test `=(~(wyt by index) (lent ents.second))` of `+copy-lazy` (Hoon line
6318) on the blocks of the entries: the map made of the list has as many keys as the list has entries. -/
def tagsOnce : List Nat → Bool
  | [] => true
  | x :: rest => !(rest.contains x) && tagsOnce rest

/-- The gate of the `spin` of `+copy-lazy` (Hoon line 6321) for an entry of `first` that is no soft label: an
entry of `second` for the same block is united with it by `+copy-need-make-ops`, the moves into that block.  A
crash where the ways differ (`%flat-tag-way`) and where the united need asks for nothing (`+ent-ne`). -/
def mergeEnt (idx : Map (LazyEnt S)) (e : LazyEnt S) : CM Map (LazyEnt S) :=
  match HoonMap.get idx e.o with
  | Option.none => pure e
  | some m =>
    if e.way ≠ m.way then fun _ => Option.none else do
    let (ned, ops) ← copyNeed e.sure.ned m.sure.ned []
    addOps e.o ops
    fun g => (entNe ⟨e.o, e.way, ⟨ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩).map fun e' => (e', g)

/-- The `spin` of `+copy-lazy` over the entries of `first`. -/
def mergeEnts (idx : Map (LazyEnt S)) : List (LazyEnt S) → CM Map (List (LazyEnt S))
  | [] => pure []
  | e :: rest => do
    let e' ← mergeEnt idx e
    let r ← mergeEnts idx rest
    pure (e' :: r)

/-- `+copy-lazy` (Hoon line 6295) for needs with no soft label: the sure needs are united by
`+copy-need-make-ops` with the moves into block `o`; two entries of the two needs that name the same lazy block
are united the same way into that block, the others are kept, those of `first` first. -/
def copyLazyL (o : Nat) (first second : Lazy S) : CM Map (Lazy S) := do
  let (ned, ops) ← copyNeed first.sure.ned second.sure.ned []
  addOps o ops
  let sur : Sure S := ⟨ned, HoonSet.uni first.sure.lok second.sure.lok⟩
  if second.ents.isEmpty then pure ⟨sur, first.ents⟩ else
  if first.ents.isEmpty then pure ⟨sur, second.ents⟩ else
  if !(tagsOnce (second.ents.map fun e => e.o)) then fun _ => Option.none else do
  let merged ← mergeEnts (index (Map := Map) (fun e : LazyEnt S => e.o) second.ents) first.ents
  pure ⟨sur, merged ++ second.ents.filter fun e => !(seen (S := S) (fun e : LazyEnt S => e.o) first.ents e.o)⟩

end Lazy

end Comp
end SkaModel
end Formalization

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

open Nock Lazy Compiler

/-- `$soft-call` (Hoon line 3010): the kind (`%call` 0, `%tail` 1, `%mean` 2),
the callee and its ring, its need with the call's registers, what it reads
first, the blocks `plain`, `head`, `last`, the product and the block after,
`aux` (the block of the epilogue of a deferred `%mean` and its hint; `~` for
a call), the memo key, and the nouns to take apart: each with its need and the part of the callee's subject
that it is (`[src ned at pre]`, `$soft-part`). -/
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
  req : List (Nat × Need × Nat × Nat)

/-- `$soft-part` (Hoon line 3037): what a soft label names.  `o`: the block of the bond of the call (the key of
`soft`); `node` (the Hoon's `at`): the node of the callee's subject, an axis, or 0 for none; `pre`: the prefix.
For the noun that the entry is a need of: the part at `pre` of that noun is the part at `node` of the subject
the callee gets. -/
structure SoftPart where
  o : Nat
  node : Nat
  pre : Nat
  deriving DecidableEq, Repr

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The state of `+run` with `soft.gen` and `sofp.gen`.** -/
structure GenSf (Map : Type → Type) where
  g : Gen Map
  soft : Map SoftCall
  sofp : Map SoftPart

/-- The arms of `+comp` that read or write `soft.gen` or `sofp.gen` thread `GenSf`. -/
abbrev CMS (Map : Type → Type) := StateT (GenSf Map) Option

/-- `+soft-new` (Hoon line 5240): the entry `[kin b rin ned sur o o o pro out aux key ~]` at `o` (`aux` is
`~` for a call, `[epil body]` for a deferred `%mean`; `key` the memo key of the call). -/
def softNew (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun) := Option.none) (key : Option Noun := Option.none) : CMS Map Unit := fun s =>
  some ((), { s with soft := HoonMap.put s.soft o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, key, []⟩ })

/-- A step of `CM` on the `Gen` part, `soft.gen` and `sofp.gen` kept. -/
def liftS {α : Type} (m : CM Map α) : CMS Map α := fun s =>
  (m s.g).map fun p => (p.1, { s with g := p.2 })

/-- A crash in `CMS`. -/
def crashS {α : Type} : CMS Map α := fun _ => Option.none

/-- `(~(has by soft.gen) o)`. -/
def GenSf.isSoft (s : GenSf Map) (o : Nat) : Bool := (HoonMap.get s.soft o).isSome

/-- A step that reads the test `~(has by soft.gen)` of the current state. -/
def withSoft {α : Type} (k : (Nat → Bool) → CMS Map α) : CMS Map α := fun s => k s.isSoft s

/-- `(~(get by sofp.gen) l)`: the part that the label `l` names, `~` for a block that is no soft label. -/
def sofpGet (l : Nat) : CMS Map (Option SoftPart) := fun s => some (HoonMap.get s.sofp l, s)

/-- `head:(~(got by soft.gen) o)` (`+crash-need`, Hoon line 6111): the head block of the entry at `o`
(`+got:by` crashes on a missing entry). -/
def softHead (o : Nat) : CMS Map Nat := fun s => (HoonMap.get s.soft o).map fun c => (c.head, s)

/-- `+soft-name` (Hoon line 5274): a fresh soft label for a part. -/
def softName (p : SoftPart) : CMS Map Nat := do
  let n ← liftS oo
  fun s => some (n, { s with sofp := HoonMap.put s.sofp n p })

/-- `+soft-end` (Hoon line 5283): a soft label is retired. -/
def softEnd (l : Nat) : CMS Map Unit := fun s => some ((), { s with sofp := HoonMap.del s.sofp l })

/-- `+soft-rel` (Hoon line 5292): the part that a soft label names (`node`, `pre`), as seen from the part at `x`
of the noun: it holds the node (the prefix gets shorter), it is inside the node (a node of its own, no prefix),
or it is beside the node (none of the callee's).  `none` is the crash of `+gep` on a zero axis. -/
def softRel (node pre x : Nat) : Option (Nat × Nat) :=
  if node = 0 then some (0, 1) else
  (gep x pre).bind fun d => match d with
  | some d => some (node, d)
  | Option.none => (gep pre x).map fun y => match y with
    | some y => (Hoon.pegF node y, 1)
    | Option.none => (0, 1)

/-- `~(all in lok)` with a gate that may crash: the gate on the elements in the order of the set, up to the
first that gives no. -/
def allO (f : Nat → Option Bool) : List Nat → Option Bool
  | [] => some true
  | a :: rest => match f a with
    | Option.none => Option.none
    | some false => some false
    | some true => allO f rest

/-- `+soft-look` (Hoon line 5301): no look of a soft entry is inside the node its label names. -/
def softLook (p : SoftPart) (lok : S) : Option Bool :=
  if p.node = 0 then some true else
  allO (fun a => (gep p.pre a).map fun d => match d with
    | Option.none => true
    | some d => decide (d = 1)) (HoonSet.toList lok)

/-- The assertion `?>  |(?=(~ sof) (soft-look u.sof lok.sur))` of the gates of `+kern`, `+lerf`, `+mede` and
`+collapse-lazy-atom`. -/
def softLookA (sof : Option SoftPart) (lok : S) : CMS Map Unit :=
  match sof with
  | Option.none => pure ()
  | some p => match softLook p lok with
    | some true => pure ()
    | _ => crashS

/-- `+soft-sane` (Hoon line 5311): no look of the entry of a soft label is inside its node (`+got:by` crashes
on a label that is retired). -/
def softSane (l : Nat) (sur : Sure S) : CMS Map Bool := fun s =>
  (HoonMap.get s.sofp l).bind fun p => (softLook p sur.lok).map fun b => (b, s)

/-- The assertion `?>  (soft-sane o.e sure.e)` and `(~(got by sofp.gen) o.e)`. -/
def softSaneGot (l : Nat) (sur : Sure S) : CMS Map SoftPart := fun s =>
  (HoonMap.get s.sofp l).bind fun p => match softLook p sur.lok with
    | some true => some (p, s)
    | _ => Option.none

/-- `+soft-make` (Hoon line 5320): the entry for a piece `sur` of the need of a soft entry whose part was `p`
and whose way was `way`: the piece is the need of the part at `x` of the old noun, and lies at `s` of the noun
it is now a need of.  None when the piece needs nothing. -/
def softMake (p : SoftPart) (x s : Nat) (way : LazyWay) (sur : Sure S) : CMS Map (List (LazyEnt S)) :=
  if sureEmpty sur then pure [] else
  match softRel p.node p.pre x with
  | Option.none => crashS
  | some (node, pre) => do
    let n ← softName ⟨p.o, node, if node = 0 then 1 else Hoon.pegF s pre⟩
    pure [⟨n, way, sur⟩]

/-- The gate of the `spin` of `+soft-from` (Hoon line 5340): a soft entry is named anew, its prefix grown by
`axe`.  At a part with `at ≠ 0` and `pre = 0` the Hoon runs `(peg axe 0)` (line 5350), which `+peg` asserts
against: `none` (track GRD, 2026-12-23; before, `pegF axe 0 = 0` was returned).  `+soft-sane` does not exclude
that part at an entry with no look. -/
def softFromEnt (axe : Nat) (e : LazyEnt S) : CMS Map (LazyEnt S) := do
  let p ← sofpGet e.o
  match p with
  | Option.none => pure e
  | some p => do
    let _ ← softSaneGot e.o e.sure
    if p.node ≠ 0 ∧ p.pre = 0 then crashS else do
    softEnd e.o
    let n ← softName ⟨p.o, p.node, if p.node = 0 then 1 else Hoon.pegF axe p.pre⟩
    pure { e with o := n }

/-- The `spin` of `+soft-from`. -/
def softFromEnts (axe : Nat) : List (LazyEnt S) → CMS Map (List (LazyEnt S))
  | [] => pure []
  | e :: rest => do
    let e' ← softFromEnt axe e
    let r ← softFromEnts axe rest
    pure (e' :: r)

/-- `+soft-from` (Hoon line 5330): the fetch of the part at `axe`: the prefix of every soft entry grows by
`axe`.  Runs before `+from`.  The Hoon's test `=(~ sofp.gen)` gives what its next test gives on an empty map,
so the model has the next test alone: a need with no soft entry stays as it is. -/
def softFrom (axe : Nat) (laz : Lazy S) : CMS Map (Lazy S) := fun s =>
  if laz.ents.isEmpty then some (laz, s) else
  if !(laz.ents.any fun e => (HoonMap.get s.sofp e.o).isSome) then some (laz, s) else
  ((softFromEnts axe laz.ents).map fun ents => (⟨laz.sure, ents⟩ : Lazy S)) s

/-- `+soft-split` (Hoon line 5356): `+split` for a soft entry: the halves are parts of their own.  The conses
go to the block of the bond. -/
def softSplit (e : LazyEnt S) : CMS Map (List (LazyEnt S) × List (LazyEnt S)) := do
  let p ← softSaneGot e.o e.sure
  softEnd e.o
  let (h, t) ← liftS (splitSure e.sure p.o)
  let bh ← softMake p 2 1 e.way h
  let bt ← softMake p 3 1 e.way t
  pure (bh, bt)

/-- The loop of `+soft-into` (Hoon line 5385): the need of the edited noun is taken apart along the way to
the axis, and each sibling of that way that needs something is a part of its own.  Its axis `rut` is never 0
(`+into-sure` crashes on the axis 0 before), so its test `=(1 rut)` is `rut ≤ 1` here. -/
def softIntoLoop (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt S)) (ned : Need) (s rut : Nat)
    (out : List (LazyEnt S)) : CMS Map (List (LazyEnt S) × List (LazyEnt S)) :=
  if _h : rut ≤ 1 then pure (bd, out) else
  match ned with
  | Need.none => pure (bd, out)
  | Need.pair pn qn =>
    let c := cap rut
    let on := if c = 2 then pn else qn
    let off := if c = 2 then qn else pn
    let sib := Hoon.pegF s (if c = 2 then 3 else 2)
    match needFrom sib off with
    | Option.none => crashS
    | some nf => do
      let b ← softMake p sib sib way (⟨nf, HoonSet.empty⟩ : Sure S)
      softIntoLoop p way bd on (Hoon.pegF s c) (mas rut) (b ++ out)
  | _ => crashS
termination_by rut
decreasing_by exact mas_lt rut (by omega)

/-- `+soft-into` (Hoon line 5372): `+into` for a soft entry.  What is put in is the part at `axe`.  The looks
of the edited noun are this function's. -/
def softInto (e : LazyEnt S) (axe : Nat) : CMS Map (List (LazyEnt S) × List (LazyEnt S)) := do
  let p ← softSaneGot e.o e.sure
  softEnd e.o
  let (don, rec) ← liftS (intoSure axe e.sure p.o)
  let bd ← softMake p axe 1 e.way don
  let bl ← softMake { p with node := 0 } 1 1 e.way (⟨Need.none, rec.lok⟩ : Sure S)
  softIntoLoop p e.way bd rec.ned 1 axe bl

/-- `+soft-ask` (Hoon line 5397): the noun in `src` is to be taken apart for the soft entry `l`, to meet
`ned`; the noun is the part at `x` of the noun that the entry is a need of.  Nothing when dropping; `+got:by`
and `+jab:by` crash on a missing entry. -/
def softAsk (l src : Nat) (ned : Need) (x : Nat) : CMS Map Unit := fun s =>
  if s.g.drop then some ((), s) else
  (HoonMap.get s.sofp l).bind fun p =>
  (softRel p.node p.pre x).bind fun (node, pre) =>
  (HoonMap.get s.soft p.o).map fun c =>
    ((), { s with soft := HoonMap.put s.soft p.o { c with req := (src, ned, node, pre) :: c.req } })

/-- The `roll` of `+walk-lazy` over the entries, in `CMS`. -/
def walkEntsS (f : Nat → Sure S → CMS Map Unit) : List (LazyEnt S) → CMS Map Unit
  | [] => pure ()
  | e :: rest => do
    f e.o e.sure
    walkEntsS f rest

/-- `+walk-lazy` in `CMS`. -/
def walkLazyS (f : Nat → Sure S → CMS Map Unit) (o : Nat) (laz : Lazy S) : CMS Map Unit := do
  f o laz.sure
  walkEntsS f laz.ents

/-- **`+crash-need`** (Hoon line 6086) reading `sofp.gen`: at a soft label `+soft-ask` with the axis `x` (for
an immediate after `[%imm n r]` into a new `r`, put into the HEAD block of the soft call,
`head:(~(got by soft.gen) o.u.sof)`, where `+soft-emit` puts the moves that read it), elsewhere `crashNeed`. -/
def crashNeedS (o : Nat) (atom : Sum Nat Nat) (ned : Need) (x : Nat) : CMS Map Unit := do
  let sof ← sofpGet o
  match atom with
  | Sum.inr p =>
    match sof with
    | some _ => softAsk o p ned x
    | Option.none => liftS (crashNeed o (Sum.inr p) ned)
  | Sum.inl n => do
      let r ← liftS re
      match sof with
      | some sp => do
          let h ← softHead sp.o
          liftS (addOps h [Pole.imm (A n) r])
          softAsk o r ned x
      | Option.none =>
          liftS (addOps o (Pole.imm (A n) r :: Pole.cel r :: (flattenNeed ned).map fun y => Pole.imm (A 0) y))

/-- The gate of `+collapse-lazy-atom` (Hoon line 6055) reading `sofp.gen`: for a soft entry the atom is asked
for, whole or in parts, and its label is retired. -/
def collapseGateS (r o : Nat) (oLaz : Nat) (sur : Sure S) : CMS Map Unit := do
  let sof ← sofpGet oLaz
  softLookA sof sur.lok
  let (ned, lop) ← liftS (sureRequireLook sur)
  if ned = Need.none then (match sof with | Option.none => pure () | some _ => softEnd oLaz) else
  match sof with
  | some sp =>
    if lop ≠ [] then crashS else do
    let src ← liftS (proxy r sp.o)
    softAsk oLaz src ned 1
    softEnd oLaz
  | Option.none => do
    liftS (addOps oLaz lop)
    match ned with
    | Need.this r' =>
      if r = r' then pure () else liftS (do
        let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
        addOps oLaz [Pole.mov src r'])
    | Need.lax g r' h t =>
      if r = r' then pure () else liftS (do
        let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
        addOps oLaz (laxWholeOps src g r' h t))
    | _ => do
      let src ← liftS (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
      crashNeedS oLaz (Sum.inr src) ned 1

/-- **`+collapse-lazy-atom`** (Hoon line 6012) reading `sofp.gen`. -/
def collapseLazyAtomLS (nex : NextL S) : CMS Map (Option (Nat × Nat)) := do
  if nex.th.args ≠ [] then fun _ => Option.none else
  if noneEquivalentL nex.laz then pure Option.none else do
  let (nedSure, lop) ← liftS (sureRequireLook nex.laz.sure)
  liftS (addOps nex.th.there lop)
  let (r, there) ← liftS (collapseHead nedSure nex.th.there)
  let s ← get
  if s.g.drop then pure (some (r, there)) else do
    walkLazyS (collapseGateS r there) there ⟨⟨Need.this r, nex.laz.sure.lok⟩, nex.laz.ents⟩
    pure (some (r, there))

/-- The gate of `+split` (Hoon line 6514): `+soft-split` for a soft entry, `splitEnt` for any other. -/
def splitEntS (e : LazyEnt S) : CMS Map (List (LazyEnt S) × List (LazyEnt S)) := do
  let sof ← sofpGet e.o
  match sof with
  | some _ => softSplit e
  | Option.none => liftS (splitEnt e)

/-- The body of `+split` (Hoon lines 6508 to 6523) past the block `o`, reading `sofp.gen`. -/
def splitLoopS (laz : Lazy S) (o : Nat) : CMS Map (Lazy S × Lazy S) := do
  let (sh, st) ← liftS (splitSure laz.sure o)
  if laz.ents.isEmpty then pure (⟨sh, []⟩, ⟨st, []⟩) else do
  let (hed, tel) ← spinSplit splitEntS laz.ents
  pure (⟨sh, hed.flatten⟩, ⟨st, tel.flatten⟩)

/-- `+split` (Hoon line 6499) reading `sofp.gen`. -/
def splitLS (nex : NextL S) : CMS Map (Lazy S × Lazy S × Nat) := do
  let o ← liftS (emit ⟨[], [], Termin.hop nex.th⟩)
  let (h, t) ← splitLoopS nex.laz o
  pure (h, t, o)

/-- The gate of `+into` (Hoon line 6424): `+soft-into` for a soft entry, `intoEnt` for any other. -/
def intoEntS (axe : Nat) (e : LazyEnt S) : CMS Map (List (LazyEnt S) × List (LazyEnt S)) := do
  let sof ← sofpGet e.o
  match sof with
  | some _ => softInto e axe
  | Option.none => liftS (intoEnt axe e)

/-- The body of `+into` (Hoon lines 6418 to 6433) past the block `o`, reading `sofp.gen`. -/
def intoLoopLS (axe : Nat) (laz : Lazy S) (o : Nat) : CMS Map (Lazy S × Lazy S) := do
  let (sd, sr) ← liftS (intoSure axe laz.sure o)
  if laz.ents.isEmpty then pure (⟨sd, []⟩, ⟨sr, []⟩) else do
  let (don, rec) ← spinSplit (intoEntS axe) laz.ents
  pure (⟨sd, don.flatten⟩, ⟨sr, rec.flatten⟩)

/-- `+into` (Hoon line 6410) reading `sofp.gen`. -/
def intoLS (nex : NextL S) (axe : Nat) : CMS Map (Lazy S × Lazy S × Nat) := do
  let o ← liftS (emit ⟨[], [], Termin.hop nex.th⟩)
  let (d, r) ← intoLoopLS axe nex.laz o
  pure (d, r, o)

/-- The gate of the `spin` of `+copy-lazy` (Hoon line 6321) reading `sofp.gen`: a soft label is in one need at
a time, so an entry of `first` that `second` has too is no soft label (`?<  (~(has by sofp.gen) o.e)`). -/
def mergeEntS (idx : Map (LazyEnt S)) (e : LazyEnt S) : CMS Map (LazyEnt S) :=
  match HoonMap.get idx e.o with
  | Option.none => pure e
  | some _ => do
    let sof ← sofpGet e.o
    match sof with
    | some _ => crashS
    | Option.none => liftS (mergeEnt idx e)

/-- The `spin` of `+copy-lazy` over the entries of `first`, reading `sofp.gen`. -/
def mergeEntsS (idx : Map (LazyEnt S)) : List (LazyEnt S) → CMS Map (List (LazyEnt S))
  | [] => pure []
  | e :: rest => do
    let e' ← mergeEntS idx e
    let r ← mergeEntsS idx rest
    pure (e' :: r)

/-- `+copy-lazy` (Hoon line 6295) reading `sofp.gen`. -/
def copyLazyLS (o : Nat) (first second : Lazy S) : CMS Map (Lazy S) := do
  let (ned, ops) ← liftS (copyNeed first.sure.ned second.sure.ned [])
  liftS (addOps o ops)
  let sur : Sure S := ⟨ned, HoonSet.uni first.sure.lok second.sure.lok⟩
  if second.ents.isEmpty then pure ⟨sur, first.ents⟩ else
  if first.ents.isEmpty then pure ⟨sur, second.ents⟩ else
  if !(tagsOnce (second.ents.map fun e => e.o)) then crashS else do
  let merged ← mergeEntsS (index (Map := Map) (fun e : LazyEnt S => e.o) second.ents) first.ents
  pure ⟨sur, merged ++ second.ents.filter fun e => !(seen (S := S) (fun e : LazyEnt S => e.o) first.ents e.o)⟩

/-- `+copy` (Hoon line 6287) reading `sofp.gen`. -/
def copyLS (first : NextL S) (second : Lazy S) : CMS Map (NextL S) := do
  let o ← liftS (emit ⟨[], [], Termin.hop first.th⟩)
  let laz ← copyLazyLS o first.laz second
  pure ⟨laz, jmp0 o⟩

/-- The gate of `+kern` (Hoon line 5114) reading `sofp.gen`: for a soft entry the noun is asked for at its call
(`+soft-ask`, the register read by proxy in the block of the bond), and its label is retired. -/
def kernGateS (r o : Nat) (oLaz : Nat) (sur : Sure S) : CMS Map Unit := do
  let sof ← sofpGet oLaz
  softLookA sof sur.lok
  let (ned, lop) ← liftS (sureRequireLook sur)
  if ned = Need.none then (match sof with | Option.none => pure () | some _ => softEnd oLaz) else
  match sof with
  | some sp =>
    if lop ≠ [] then crashS else do
    let src ← liftS (proxy r sp.o)
    softAsk oLaz src ned 1
    softEnd oLaz
  | Option.none => liftS (do
    addOps oLaz lop
    let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
    let ops ← kernNeed src ned
    addOps oLaz ops)

/-- **`+kern`** (Hoon line 5106) reading `sofp.gen`. -/
def kernS (o : Nat) (laz : Lazy S) : CMS Map Nat := do
  let r ← liftS re
  let s ← get
  if s.g.drop then pure r else do
    walkLazyS (kernGateS r o) o laz
    pure r

/-- **`+kerf`** (Hoon line 5088) with `kernS`. -/
def kerfS (nex : NextL S) : CMS Map (Nat × Nat) := do
  let o ← liftS (emit ⟨[], [], Termin.hop nex.th⟩)
  let r ← kernS o nex.laz
  pure (o, r)

/-- The gate of the `levy` of `+lazy-soft-ok` (Hoon line 4941) for one entry: no soft label, or moves alone
meet its need from `lo` (`+movable`).  A crash where `+soft-sane` fails. -/
def softOkEnt (lo : NeedOrd) (e : LazyEnt S) : CMS Map Bool := do
  let sof ← sofpGet e.o
  match sof with
  | Option.none => pure true
  | some _ => do
    let _ ← softSaneGot e.o e.sure
    match lookOrd (needToOrd e.sure.ned) e.sure.lok with
    | Option.none => crashS
    | some w => pure (movable lo w)

/-- `+lazy-soft-ok` (Hoon line 4938): the `levy` over the entries, up to the first that gives no. -/
def lazySoftOk (lo : NeedOrd) : List (LazyEnt S) → CMS Map Bool
  | [] => pure true
  | e :: rest => do
    let b ← softOkEnt lo e
    if b then lazySoftOk lo rest else pure false

/-- The gate of the walk of `+lerf` (Hoon line 4909) reading `sofp.gen`: a soft entry is met by moves alone, in
the block of its call, and its label is retired. -/
def lerfGateS (l : Need) (oLaz : Nat) (sur : Sure S) : CMS Map Unit := do
  let sof ← sofpGet oLaz
  softLookA sof sur.lok
  let (t, lop) ← liftS (sureRequireLook sur)
  if t = Need.none then (match sof with | Option.none => pure () | some _ => softEnd oLaz) else
  match sof with
  | some sp =>
    if lop ≠ [] then crashS else do
    let ops ← liftS (meetMoves sp.o l t)
    liftS (addOps sp.o ops)
    softEnd oLaz
  | Option.none => liftS (do
    addOps oLaz lop
    meet oLaz l t)

/-- **`+lerf`** (Hoon line 4896) reading `sofp.gen`: `~` if the entry of a soft call is not met by moves alone
(`+lazy-soft-ok`). -/
def lerfS (nex : NextL S) (q r : Nomm) : CMS Map (Option (NextL S)) := do
  let laz : Lazy S := ⟨Sure.bunt, nex.laz.ents⟩
  let lo ← liftS (liftO ((lazyWant laz).bind fun w => (layOf q Lay.p).bind fun a => (layOf r Lay.p).map fun b =>
    laxOrd w a b))
  let ok ← lazySoftOk lo laz.ents
  if !ok then pure Option.none else do
  let l ← liftS (needOrdAllocRegs lo)
  let o ← liftS (emit ⟨[], [], Termin.hop nex.th⟩)
  let s ← get
  if s.g.drop then pure () else walkLazyS (lerfGateS l) o laz
  let (ned, ops) ← liftS (copyNeed nex.laz.sure.ned l [])
  liftS (addOps o ops)
  pure (some ⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩)

end Comp

end SkaModel

end Formalization

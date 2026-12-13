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
import lemmas.Run.Model.Ska.Opt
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
a call), the nouns to take apart with their needs, and `cut`: the nodes of
`ned` (axes of the callee's subject) that this function made itself, by a
cons or on the way to an edit (`+soft-made`; a set in the Hoon, read here
by membership only). -/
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
  cut : List Nat := []
  far : List Nat := []

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **The state of `+run` with `soft.gen`.** -/
structure GenSf (Map : Type → Type) where
  g : Gen Map
  soft : Map SoftCall

/-- The arms of `+comp` that read or write `soft.gen` thread `GenSf`. -/
abbrev CMS (Map : Type → Type) := StateT (GenSf Map) Option

/-- `+soft-new` (line 5203): the entry `[kin b rin ned sur o o o pro out aux key ~ ~ ~]` at `o` (`aux` is
`~` for a call, `[epil body]` for a deferred `%mean`; `key` the memo key of the call). -/
def softNew (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun) := Option.none) (key : Option Noun := Option.none) : CMS Map Unit := fun s =>
  some ((), ⟨s.g, HoonMap.put s.soft o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, key, [], [], []⟩⟩)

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

/-- **`+soft-axes`**: the place of each register of the callee's need in its
subject, as an association list whose first match is the last `+put:by`. -/
def softAxes : Need → Nat → List (Nat × Nat) → List (Nat × Nat)
  | Need.none, _, m => m
  | Need.this r, axe, m => (r, axe) :: m
  | Need.pair h t, axe, m => softAxes t (Hoon.pegF axe 3) (softAxes h (Hoon.pegF axe 2) m)
  | Need.both r h t, axe, m =>
      softAxes t (Hoon.pegF axe 3) (softAxes h (Hoon.pegF axe 2) ((r, axe) :: m))

/-- The successors `+soft-free` follows. -/
def finNext : Termin → List Nat
  | Termin.hop t => [t.there]
  | Termin.clq _ z o => [z.there, o.there]
  | Termin.eqq _ _ z o => [z.there, o.there]
  | Termin.brn _ z o => [z.there, o.there]
  | Termin.brz _ z o => [z.there, o.there]
  | _ => []

/-- **The fuel of `+soft-free`**: `2 K + 2` for the `K` keys of the blocks.  The walk visits a block
at most once and pushes at most two successors per visit, so it pops at most `2 K + 1` entries
(`softFreeF_fuel`). -/
def softFuel [HoonMapKeys Map] (bs : Map Blob) : Nat := 2 * (HoonMapKeys.keys bs).length + 2

/-- **`+soft-vias`** with fuel: what the block `o` of a bond does, and what a fork spliced into it, up to `las`
(the walk of `+soft-free`): the moves `[s d]`, latest first (a merge of two needs of one noun keeps one register and
moves it to the other, `+copy-need-make-ops`: both registers of a move hold one noun), and the registers of every
other op and of the block ends (a set in the Hoon, read by membership only).  `none` is a crash (`+got:by`) or the
fuel out. -/
def softViasF (blocks : Map Blob) (las : Nat) :
    Nat → List Nat → List Nat → List (Nat × Nat) × List Nat → Option (List (Nat × Nat) × List Nat)
  | 0, _, _, _ => Option.none
  | _ + 1, [], _, acc => some acc
  | n + 1, i :: todo, seen, acc =>
    if i = las ∨ i ∈ seen then softViasF blocks las n todo seen acc else
    match HoonMap.get blocks i with
    | Option.none => Option.none
    | some b =>
      let acc := b.body.foldl (fun a op => match op with
        | Pole.mov x d => ((x, d) :: a.1, a.2)
        | op => (a.1, Opt.poleRegs op ++ a.2)) acc
      softViasF blocks las n (finNext b.fin ++ todo) (i :: seen) (acc.1, Opt.finRegs b.fin ++ acc.2)

/-- The loop of `+soft-akin`, with fuel. -/
def softAkinF (mov : List (Nat × Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | n + 1, i :: todo, acc =>
    if acc.contains i then softAkinF mov n todo acc else
    softAkinF mov n ((mov.filterMap fun (x, d) => if x = i then some d else Option.none) ++ todo) (i :: acc)

/-- **`+soft-akin`**: `r` and the registers that the moves copy it to, one after another: all hold the noun of
`r`.  The walk pops at most `1 + mov.length` entries. -/
def softAkin (mov : List (Nat × Nat)) (r : Nat) : List Nat := softAkinF mov (2 * mov.length + 2) [r] []

/-- The loop of the gate `one` of `+soft-seat` over the kin of a register at `p` (`n` steps below the root; `low`:
not the root).  A register of the callee's at the axis `a`: the noun of the need sits at `a / 2 ^ n`, unless `a`
does not end in the way `p` or that node is in `cut`: then the part is this function's own to fetch.  A place told
by a register of `far` (one that went around a fork, `+soft-far`) goes to the third list.  `none` is the assertion:
a node of `cut` under a place. -/
def softSeatKin (axs : List (Nat × Nat)) (cut far : List Nat) (low : Bool) (p n : Nat) :
    List Nat → Bool × List Nat × List Nat → Option (Bool × List Nat × List Nat)
  | [], acc => some acc
  | k :: kin, acc =>
    match axs.lookup k with
    | Option.none => softSeatKin axs cut far low p n kin acc
    | some a =>
      if ¬ (Hoon.metF 0 a > n ∧ a % 2 ^ n = p % 2 ^ n) then softSeatKin axs cut far low p n kin (acc.1 || low, acc.2)
      else
      let top := a / 2 ^ n
      if cut.contains top then softSeatKin axs cut far low p n kin (acc.1 || low, acc.2) else
      if (List.range n).any (fun j => cut.contains (a / 2 ^ j)) then Option.none else
      if far.contains k then
        (if acc.2.2.contains top then softSeatKin axs cut far low p n kin acc
         else softSeatKin axs cut far low p n kin (acc.1, acc.2.1, top :: acc.2.2))
      else
      if acc.2.1.contains top then softSeatKin axs cut far low p n kin acc
      else softSeatKin axs cut far low p n kin (acc.1, top :: acc.2.1, acc.2.2)

/-- The gate `one` of `+soft-seat`: a register `r` at `p` in the need.  Below the root, a register whose kin the
block of the bond reads otherwise than by a move (`via.2`), or has none of the callee's, is this function's own
read. -/
def softSeatOne (axs : List (Nat × Nat)) (cut far : List Nat) (via : List (Nat × Nat) × List Nat) (p r : Nat)
    (acc : Bool × List Nat × List Nat) : Option (Bool × List Nat × List Nat) :=
  let kin := softAkin via.1 r
  let low := decide (p ≠ 1)
  let own := acc.1 || (low && (kin.any (fun x => via.2.contains x) || !(kin.any fun x => (axs.lookup x).isSome)))
  softSeatKin axs cut far low p (Hoon.metF 0 p - 1) kin (own, acc.2)

/-- The loop of `+soft-seat` over a need; `p` is the way from the root of the need (1 at first), `acc` the answer
so far.  `none` is the assertion of `softSeatKin`. -/
def softSeatGo (axs : List (Nat × Nat)) (cut far : List Nat) (via : List (Nat × Nat) × List Nat) :
    Need → Nat → Bool × List Nat × List Nat → Option (Bool × List Nat × List Nat)
  | Need.none, _, acc => some acc
  | Need.this r, p, acc => softSeatOne axs cut far via p r acc
  | Need.pair h t, p, acc =>
      (softSeatGo axs cut far via h (Hoon.pegF p 2) acc).bind (softSeatGo axs cut far via t (Hoon.pegF p 3))
  | Need.both r h t, p, acc =>
      ((softSeatOne axs cut far via p r acc).bind (softSeatGo axs cut far via h (Hoon.pegF p 2))).bind
        (softSeatGo axs cut far via t (Hoon.pegF p 3))

/-- **`+soft-seat`**: `[own at fat]` for a need: where its noun sits in the callee's subject (`at`, one axis of the
callee's need for each place; `fat`: the places told only by a register that went around a fork, `far`: there the
noun holds the callee's only as far as the need goes), and whether a part of it is this function's own to fetch
(`own`).  `none` is the assertion of `softSeatKin`. -/
def softSeat (axs : List (Nat × Nat)) (cut far : List Nat) (via : List (Nat × Nat) × List Nat) (ned : Need) :
    Option (Bool × List Nat × List Nat) :=
  (softSeatGo axs cut far via ned 1 (false, [], [])).map fun o =>
    (o.1, o.2.1, o.2.2.filter fun x => !o.2.1.contains x)

/-- The loop of `+soft-made`: the places of the needs on the way to `axe` go to `cut` (`+gas:in`: here in
front).  `none` is the assertion of `softSeat`. -/
def softMadeGo (axs : List (Nat × Nat)) (far : List Nat) (via : List (Nat × Nat) × List Nat) (axe : Nat)
    (ned : Need) (cut : List Nat) : Option (List Nat) :=
  if _h : axe < 2 then some cut else
  match ned with
  | Need.none => some cut
  | Need.this _ => some cut
  | Need.pair h t =>
      match softSeat axs cut far via (Need.pair h t) with
      | Option.none => Option.none
      | some sit => softMadeGo axs far via (mas axe) (if cap axe = 2 then h else t) (sit.2.1 ++ cut)
  | Need.both r h t =>
      match softSeat axs cut far via (Need.both r h t) with
      | Option.none => Option.none
      | some sit => softMadeGo axs far via (mas axe) (if cap axe = 2 then h else t) (sit.2.1 ++ cut)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- **`+soft-made`**: this function takes the need `ned` of the block `o` apart on the way to `axe`, for a cons
(`axe` 2) or an edit of its own.  If `o` is the block of a soft call, every node of the callee's need that a need
on that way is the need of (`softSeat`, which reads the moves of the bond's blocks) goes to `cut` of its entry. -/
def softMade [HoonMapKeys Map] (o : Nat) (ned : Need) (axe : Nat) : CMS Map Unit := fun s =>
  match HoonMap.get s.soft o with
  | Option.none => some ((), s)
  | some c =>
    (softViasF s.g.blocks c.last (softFuel s.g.blocks) [o] [] ([], [])).bind fun via =>
    (softMadeGo (softAxes c.ned 1 []) c.far via axe ned c.cut).bind fun cut =>
    if cut = c.cut then some ((), s)
    else some ((), ⟨s.g, HoonMap.put s.soft o { c with cut := cut }⟩)

/-- **`+soft-mark`**: a cons (`axe` 2) or an edit at `axe` is about to take
apart the needs of the forks and bonds of `laz`, each in its own block
(`+split`, `+into`): `+soft-made` of each (`+walk-lazy` of each fork branch
and each bond).  Nothing when dropping. -/
def softMark [HoonMapKeys Map] (laz : Lazy S) (axe : Nat) : CMS Map Unit := fun s =>
  if s.g.drop then some ((), s) else
  match laz with
  | mk _ fk bd => (do
      walkForksS (fun o sur => softMade o sur.ned axe) fk
      walkBondsS (fun o sur => softMade o sur.ned axe) bd : CMS Map Unit) s

/-- The gate of `+soft-far` at a block: if `o` is the block of a soft call, the registers of the need and their
kin (`softAkin` over the moves of the bond's blocks) go to `far` of its entry (`+gas:in`: here in front). -/
def softFarOne [HoonMapKeys Map] (o : Nat) (ned : Need) : CMS Map Unit := fun s =>
  match HoonMap.get s.soft o with
  | Option.none => some ((), s)
  | some c =>
    if flattenNeed ned = [] then some ((), s) else
    (softViasF s.g.blocks c.last (softFuel s.g.blocks) [o] [] ([], [])).bind fun via =>
    let far := (flattenNeed ned).foldl (fun far r => softAkin via.1 r ++ far) c.far
    if far = c.far then some ((), s)
    else some ((), ⟨s.g, HoonMap.put s.soft o { c with far := far }⟩)

/-- **`+soft-far`**: the needs `bys` go around a fork (`+leap`): where a block of such a need is that of a soft
call, its registers and their kin go to `far` (`+walk-lazy` of each fork branch and each bond of each need).
Nothing when dropping. -/
def softFar [HoonMapKeys Map] : List (Lazy S) → CMS Map Unit
  | [] => pure ()
  | l :: rest => fun s =>
    if s.g.drop then some ((), s) else
    match l with
    | mk _ fk bd => (do
        walkForksS (fun o sur => softFarOne o sur.ned) fk
        walkBondsS (fun o sur => softFarOne o sur.ned) bd
        softFar rest : CMS Map Unit) s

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

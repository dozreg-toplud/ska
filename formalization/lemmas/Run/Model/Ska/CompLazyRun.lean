import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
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

/-! Definitions moved from `lemmas/Ska/CompLazyRun.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `$goal` with a full `need-lazy`. -/
inductive CGoalL (S : Type) where
  | pick (z o : Jmp)
  | done
  | next (laz : Lazy S) (th : Jmp)

/-- `$next` with a full `need-lazy`. -/
structure NextL (S : Type) where
  laz : Lazy S
  th : Jmp

def NextL.goal (n : NextL S) : CGoalL S := CGoalL.next n.laz n.th

/-- `+simple-next`. -/
def simpleNextL (goal : CGoalL S) : CM Map (NextL S) :=
  match goal with
  | CGoalL.next laz th => pure ⟨laz, th⟩
  | CGoalL.done => do
      let r ← re
      let o ← emit ⟨[], [], Termin.don r⟩
      pure ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩
  | CGoalL.pick z o => do
      let r ← re
      let o' ← emit ⟨[], [], Termin.brn r z o⟩
      pure ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o'⟩

/-- `+bomb`. -/
def bombL (miss : Option Nat) : CM Map (NextL S) := do
  let o ← emit ⟨[], [], Termin.bom miss⟩
  pure ⟨ofSure Sure.bunt, jmp0 o⟩

/-- `+split`. -/
def splitL (nex : NextL S) : CM Map (Lazy S × Lazy S × Nat) := do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  let (h, t) ← splitLoop nex.laz o
  pure (h, t, o)

/-- `+into`. -/
def intoL (nex : NextL S) (axe : Nat) : CM Map (Lazy S × Lazy S × Nat) := do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  let (d, r) ← intoLoopL axe nex.laz o
  pure (d, r, o)

/-- `+copy`. -/
def copyL (first : NextL S) (second : Lazy S) : CM Map (NextL S) := do
  let o ← emit ⟨[], [], Termin.hop first.th⟩
  let laz ← copyLazyL o first.laz second
  pure ⟨laz, jmp0 o⟩

/-- `+past`: when the need asks something and `nom` is hinted, the need is
parked in a bond behind a new block, tagged with the region. -/
def pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) : CM Map (NextL S) :=
  if nex.laz.sure.ned = Need.none ∧ HoonSet.small nex.laz.sure.lok = true ∧ nex.laz.fork.isEmpty = true then
    pure nex else
  match hinted cod nom with
  | Option.none => fun _ => Option.none
  | some false => pure nex
  | some true => do
    let o ← emit ⟨[], [], Termin.hop nex.th⟩
    setTag o region
    pure ⟨mk Sure.bunt [] ((o, mk nex.laz.sure nex.laz.fork []) :: nex.laz.bond), jmp0 o⟩

/-- `+lazy-bound`. -/
def lazyBound (nex : NextL S) (region : List Nat) : CM Map (NextL S) := do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  setTag o region
  if nex.th.args = [] then pure ⟨mk Sure.bunt [] [(o, nex.laz)], jmp0 o⟩ else fun _ => Option.none

/-- `+proxy`: a fresh register to read `r` through in the lazy block `o`,
recorded in `cond` with the region of `o` (`got`: a crash when `o` has no
tag). -/
def proxy (r o : Nat) : CM Map Nat := fun g =>
  let p := g.re
  let g := { g with re := g.re + 1 }
  if g.drop then some (p, g) else
  (HoonMap.get g.tags o).map fun tag => (p, { g with cond := HoonMap.put g.cond p (r, tag) })

/-- `+mede`. -/
def medeL (th : Jmp) (som : Noun) (laz : Lazy S) : CM Map Nat := do
  let o ← emit ⟨[], [], Termin.hop th⟩
  let g ← get
  if g.drop then pure o else do
    walkLazy (fun o sur => do
      let ned ← sureRequireLook sur
      medeLoop o som ned) o laz
    pure o

/-- The gate that `+collapse-lazy-atom` walks the lazy need with: a move
from `r` where a block wants the noun whole, a crash where it wants parts
of it. -/
def collapseGate (r o : Nat) (oLaz : Nat) (sur : Sure S) : CM Map Unit := do
  let ned ← sureRequireLook sur
  match ned with
  | Need.none => pure ()
  | Need.this r' =>
    if r = r' then pure () else do
      let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
      addOps oLaz [Pole.mov src r']
  | _ => do
    let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
    crashNeed oLaz (Sum.inr src) ned

/-- `+collapse-lazy-atom`. -/
def collapseLazyAtomL (nex : NextL S) : CM Map (Option (Nat × Nat)) := do
  if nex.th.args ≠ [] then fun _ => Option.none else
  if noneEquivalentL nex.laz then pure Option.none else do
  let nedSure ← sureRequireLook nex.laz.sure
  let (r, there) ← (match nedSure with
    | Need.this r => pure (r, nex.th.there)
    | Need.none => do let r ← re; pure (r, nex.th.there)
    | Need.pair _ _ => do
        let r ← re
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        pure (r, o)
    | Need.both r _ _ => do
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        pure (r, o) : CM Map (Nat × Nat))
  let g ← get
  if g.drop then pure (some (r, there)) else do
    walkLazy (collapseGate r there) there (mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond)
    pure (some (r, there))

/-- `+kern`: the lazy need met from one register `r`, with the moves and the
taking apart in each lazy block (through a proxy in the blocks other than
`o`).  The soft map is empty, so `+soft-ask` is not reached. -/
def kern (o : Nat) (laz : Lazy S) : CM Map Nat := do
  let r ← re
  let g ← get
  if g.drop then pure r else do
    walkLazy (fun oLaz sur => do
      let ned ← sureRequireLook sur
      if ned = Need.none then pure () else do
      let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
      if noSoft oLaz then fun _ => Option.none else do
      let ops ← kernNeed src ned
      addOps oLaz ops) o laz
    pure r

/-- `+lazy-shut`: a big lazy need is met at block `o` from one register. -/
def lazyShut (o : Nat) (laz : Lazy S) : CM Map (Lazy S) :=
  if !(lazyBig (softLess noSoft laz)) then pure laz else do
    let r ← kern o laz
    pure (ofSure ⟨Need.this r, HoonSet.empty⟩)

/-- `+kerf`. -/
def kerf (nex : NextL S) : CM Map (Nat × Nat) := do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  let r ← kern o nex.laz
  pure (o, r)

/-- An `Option` as a step of `CM`. -/
def liftO {α : Type} (x : Option α) : CM Map α := fun g => x.map fun a => (a, g)

/-- `+id`: a fresh region id. -/
def idM : CM Map Nat := fun g => some (g.id, { g with id := g.id + 1 })

/-- `+copy-tag`: the kids of a lazy block are in its region. -/
def copyTag (frm : Nat) (tos : List Nat) : CM Map Unit := fun g =>
  if g.drop then some ((), g) else
  (HoonMap.get g.tags frm).map fun region =>
    ((), { g with tags := tos.foldl (fun m o => HoonMap.put m o region) g.tags })

/-- `+insert-hop`: `a -> b` becomes `a -> o1 ... o2 -> b`, with the body of
`a` moved to `o2`. -/
def insertHop (a o1 o2 : Nat) : CM Map Unit := fun g =>
  if g.drop then some ((), g) else
  (HoonMap.get g.blocks a).bind fun b =>
  match b.fin with
  | Termin.hop _ =>
    if b.par ≠ [] then Option.none else
    let g := { g with blocks := HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩ }
    some ((), { g with blocks := HoonMap.put g.blocks a { b with body := [], fin := Termin.hop ⟨[], o1⟩ } })
  | _ => Option.none

/-- The loop of `+fork-need`: fresh registers of the same shape, twice. -/
def forkNeedGo : Need → CM Map (Need × Need)
  | Need.none => pure (Need.none, Need.none)
  | Need.this _ => do
    let r0 ← re
    let r1 ← re
    pure (Need.this r0, Need.this r1)
  | Need.pair p q => do
    let (h0, h1) ← forkNeedGo p
    let (t0, t1) ← forkNeedGo q
    pure (Need.pair h0 t0, Need.pair h1 t1)
  | Need.both _ h t => do
    let r0 ← re
    let r1 ← re
    let (h0, h1) ← forkNeedGo h
    let (t0, t1) ← forkNeedGo t
    pure (Need.both r0 h0 t0, Need.both r1 h1 t1)

/-- `+fork-need`: two needs of the shape of `ned`, at the blocks `o0` and
`o1`, which hop with their registers to a join block whose parameters are
those of `ned` and which hops to `o`. -/
def forkNeed (ned : Need) (o o0 o1 : Nat) : CM Map (Need × Need) := do
  let (n0, n1) ← forkNeedGo ned
  let barg ← emit ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩
  emir o0 ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, barg⟩⟩
  emir o1 ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, barg⟩⟩
  pure (n0, n1)

/-- `+fork-sure`. -/
def forkSure (sur : Sure S) (o o0 o1 : Nat) : CM Map (Sure S × Sure S) := do
  let (n0, n1) ← forkNeed sur.ned o o0 o1
  pure (⟨n0, sur.lok⟩, ⟨n1, sur.lok⟩)

mutual
/-- The loop of `+fork`: the lazy need forked on the register `rc`, the
sure part at `o0` and `o1` joining to `o`. -/
def forkLoop (rc : Nat) : Lazy S → Nat → Nat → Nat → CM Map (Lazy S × Lazy S)
  | mk sur fk bd, o, o0, o1 => do
    let (s0, s1) ← forkSure sur o o0 o1
    let (f0, f1) ← forkForks rc fk
    let (b0, b1) ← forkBonds rc bd
    pure (mk s0 f0 b0, mk s1 f1 b1)

/-- Its `spin-split` over the forks: each lazy block of a fork gets a block
that branches on a proxy of `rc` to two kids, which join to the old body. -/
def forkForks (rc : Nat) : List ((Nat × Lazy S) × (Nat × Lazy S)) →
    CM Map (List ((Nat × Lazy S) × (Nat × Lazy S)) × List ((Nat × Lazy S) × (Nat × Lazy S)))
  | [] => pure ([], [])
  | ((oy, y), (on, n)) :: rest => do
    let o0ky ← oo
    let o1ky ← oo
    let o0kn ← oo
    let o1kn ← oo
    let oi2y ← oo
    let oi2n ← oo
    copyTag oy [o0ky, o1ky]
    copyTag on [o0kn, o1kn]
    let (ly0, ly1) ← forkLoop rc y oi2y o0ky o1ky
    let (ln0, ln1) ← forkLoop rc n oi2n o0kn o1kn
    let py ← proxy rc oy
    let pn ← proxy rc on
    let oi1y ← emit ⟨[], [], Termin.brz py (jmp0 o0ky) (jmp0 o1ky)⟩
    let oi1n ← emit ⟨[], [], Termin.brz pn (jmp0 o0kn) (jmp0 o1kn)⟩
    insertHop oy oi1y oi2y
    insertHop on oi1n oi2n
    let (r0, r1) ← forkForks rc rest
    pure ((((o0ky, ly0), (o0kn, ln0)) :: r0), (((o1ky, ly1), (o1kn, ln1)) :: r1))

/-- Its `spin-split` over the bonds. -/
def forkBonds (rc : Nat) : List (Nat × Lazy S) → CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))
  | [] => pure ([], [])
  | (ob, lb) :: rest => do
    let o0k ← oo
    let o1k ← oo
    let oi2 ← oo
    copyTag ob [o0k, o1k]
    let (l0, l1) ← forkLoop rc lb oi2 o0k o1k
    let p ← proxy rc ob
    let oi1 ← emit ⟨[], [], Termin.brz p (jmp0 o0k) (jmp0 o1k)⟩
    insertHop ob oi1 oi2
    let (r0, r1) ← forkBonds rc rest
    pure (((o0k, l0) :: r0), ((o1k, l1) :: r1))
end

/-- `+fork`: the goal's lazy need forked on the register `rc`. -/
def forkL (nex : NextL S) (rc : Nat) : CM Map (NextL S × NextL S) := do
  let o0 ← oo
  let o1 ← oo
  if nex.th.args ≠ [] then fun _ => Option.none else do
  let (l0, l1) ← forkLoop rc nex.laz nex.th.there o0 o1
  pure (⟨l0, jmp0 o0⟩, ⟨l1, jmp0 o1⟩)

/-- `~(dif by a) b`: the entries of `a` whose keys are not in `b`. -/
def difM [HoonMapKeys Map] {ν : Type} (a b : Map ν) : Map ν :=
  (HoonMapKeys.keys b).foldl HoonMap.del a

/-- The accumulator of the `rep`s of `+sect`: `tars`, and the arguments of
the yes and no ends and the parameters of the join. -/
abbrev SectAcc (Map : Type → Type) := Map Nat × List (Option Nat) × List (Option Nat) × List Nat

/-- One step of a `rep` of `+sect` over the proxies `made` that a branch
made (`yes`: the yes branch): a proxy read outside the branch's region is
read through a parameter of the join, which the branch passes its
definition to and the other branch nothing. -/
def sectStep (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat) :
    CM Map (SectAcc Map) := fun g =>
  match HoonMap.get made k with
  | Option.none => some (acc, g)
  | some (df, tag) =>
    if tag.any (· == rid) then some (acc, g) else
    match HoonMap.get acc.1 df with
    | some t => some (acc, { g with cond := HoonMap.put g.cond k (t, tag) })
    | Option.none =>
      let tn := g.re
      let g := { g with re := g.re + 1 }
      let acc' : SectAcc Map := if yes
        then (HoonMap.put acc.1 df tn, some df :: acc.2.1, Option.none :: acc.2.2.1, tn :: acc.2.2.2)
        else (HoonMap.put acc.1 df tn, Option.none :: acc.2.1, some df :: acc.2.2.1, tn :: acc.2.2.2)
      some (acc', { g with cond := HoonMap.put g.cond k (tn, tag) })

/-- `~(jab by blocks)` with a gate that may crash. -/
def jabBlock (o : Nat) (f : Blob → Option Blob) : CM Map Unit := fun g =>
  (HoonMap.get g.blocks o).bind fun b => (f b).map fun b' => ((), { g with blocks := HoonMap.put g.blocks o b' })

/-- The `lens-hop` of `+sect`. -/
def lensHop (args : List (Option Nat)) (b : Blob) : Option Blob :=
  match b.fin with
  | Termin.hop t => some { b with fin := Termin.hop { t with args := args } }
  | _ => Option.none

/-- The threading of `+sect` (when not dropping): the proxies the branches
made whose blocks lie outside the branches' region read the join's new
parameters. -/
def sectThread [HoonMapKeys Map] (rid : Nat) (o0end o1end : Nat)
    (condBefore condBetween : Map (Nat × List Nat)) : CM Map Unit := fun g =>
  let made0 := difM g.cond condBetween
  let made1 := difM condBetween condBefore
  (HoonMap.get g.blocks o0end).bind fun b0 => (HoonMap.get g.blocks o1end).bind fun b1 =>
  match b0.fin, b1.fin with
  | Termin.hop t0, Termin.hop t1 =>
    if t0.there ≠ t1.there then Option.none else
    let tgt := t0.there
    (HoonMap.get g.blocks tgt).bind fun bt =>
    (do
      let acc ← (HoonMapKeys.keys made0).foldlM (sectStep rid true made0)
        ((HoonMap.empty, t0.args, t1.args, bt.par) : SectAcc Map)
      let acc ← (HoonMapKeys.keys made1).foldlM (sectStep rid false made1) acc
      jabBlock tgt (fun b => some { b with par := acc.2.2.2 })
      jabBlock o0end (lensHop acc.2.1)
      jabBlock o1end (lensHop acc.2.2.1) : CM Map Unit) g
  | _, _ => Option.none

/-- `+sect`: the blocks where the branches begin, tagged with the region of
the branches, and the fork of their lazy needs. -/
def sect [HoonMapKeys Map] (nex0 nex1 : NextL S) (o0end o1end : Nat) (rb : List Nat)
    (condBefore condBetween : Map (Nat × List Nat)) : CM Map (Lazy S × Nat × Nat) :=
  match rb with
  | [] => fun _ => Option.none
  | rid :: _ => do
    let o0b ← emit ⟨[], [], Termin.hop nex0.th⟩
    let o1b ← emit ⟨[], [], Termin.hop nex1.th⟩
    setTag o0b rb
    setTag o1b rb
    let g ← get
    if g.drop then pure () else sectThread rid o0end o1end condBefore condBetween
    if nex0.th.args ≠ [] then fun _ => Option.none else
    if nex1.th.args ≠ [] then fun _ => Option.none else
    pure (mk Sure.bunt [((o0b, nex0.laz), (o1b, nex1.laz))] [], o0b, o1b)

/-- The `cond` of the state. -/
def getCond : CM Map (Map (Nat × List Nat)) := fun g => some (g.cond, g)

/-- `+copy` of each need of `bys` into `nex`, in order. -/
def copyAll (nex : NextL S) : List (Lazy S) → CM Map (NextL S)
  | [] => pure nex
  | b :: rest => do
    let nex ← copyL nex b
    copyAll nex rest

end Comp
end SkaModel
end Formalization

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

open Nock Lazy Compiler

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

/-- `+past` (Hoon line 5839): when the sure need asks something and `nom` is hinted, the sure need becomes the
entry of a new block, tagged with the region, in front of the entries. -/
def pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) : CM Map (NextL S) :=
  if sureEmpty nex.laz.sure then pure nex else
  match hinted cod nom with
  | Option.none => fun _ => Option.none
  | some false => pure nex
  | some true => do
    let o ← emit ⟨[], [], Termin.hop nex.th⟩
    setTag o region
    pure ⟨⟨Sure.bunt, ⟨o, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 o⟩

/-- `+lazy-bound` (Hoon line 5860): the need of a hinted formula is bound at the block that follows the hint's
prologue. -/
def lazyBound (nex : NextL S) (region : List Nat) : CM Map (NextL S) := do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  setTag o region
  if nex.th.args = [] then pure ⟨⟨Sure.bunt, entIf o [] nex.laz.sure ++ nex.laz.ents⟩, jmp0 o⟩
  else fun _ => Option.none

/-- `+proxy`: a fresh register to read `r` through in the lazy block `o`,
recorded in `cond` with the region of `o` (`got`: a crash when `o` has no
tag). -/
def proxy (r o : Nat) : CM Map Nat := fun g =>
  let p := g.re
  let g := { g with re := g.re + 1 }
  if g.drop then some (p, g) else
  (HoonMap.get g.tags o).map fun tag => (p, { g with cond := HoonMap.put g.cond p (r, tag) })

/-- The gate of `+mede` (Hoon line 5975) at a block that is no soft label: the ops of the looks into `%lax`
needs, then the constant into the registers of the need. -/
def medeGate (som : Noun) (o : Nat) (sur : Sure S) : CM Map Unit := do
  let (ned, lop) ← sureRequireLook sur
  addOps o lop
  medeLoop o som ned

/-- `+mede` (Hoon line 5967), no soft label in the need. -/
def medeL (th : Jmp) (som : Noun) (laz : Lazy S) : CM Map Nat := do
  let o ← emit ⟨[], [], Termin.hop th⟩
  let g ← get
  if g.drop then pure o else do
    walkLazy (medeGate som) o laz
    pure o

/-- The gate that `+collapse-lazy-atom` walks the lazy need with (Hoon line 6055), at a block that is no soft
label: a move from `r` where a block wants the noun whole, a crash where it wants parts of it. -/
def collapseGate (r o : Nat) (oLaz : Nat) (sur : Sure S) : CM Map Unit := do
  let (ned, lop) ← sureRequireLook sur
  if ned = Need.none then pure () else do
  addOps oLaz lop
  match ned with
  | Need.this r' =>
    if r = r' then pure () else do
      let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
      addOps oLaz [Pole.mov src r']
  | Need.lax g r' h t =>
    if r = r' then pure () else do
      let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
      addOps oLaz (laxWholeOps src g r' h t)
  | _ => do
    let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
    crashNeed oLaz (Sum.inr src) ned

/-- The register and block of `+collapse-lazy-atom` (Hoon lines 6022 to 6046), from the sure need with its
looks and the target `there`: a need of parts gets a block that crashes in place of the target. -/
def collapseHead (nedSure : Need) (there : Nat) : CM Map (Nat × Nat) :=
  match nedSure with
  | Need.this r => pure (r, there)
  | Need.lax g r h t => do
      addOps there (laxWholeOps r g r h t).tail
      pure (r, there)
  | Need.none => do let r ← re; pure (r, there)
  | Need.pair _ _ => do
      let r ← re
      let o ← emit ⟨[], [], Termin.bom Option.none⟩
      pure (r, o)
  | Need.both r _ _ => do
      let o ← emit ⟨[], [], Termin.bom Option.none⟩
      pure (r, o)

/-- `+collapse-lazy-atom` (Hoon line 6012), no soft label in the need. -/
def collapseLazyAtomL (nex : NextL S) : CM Map (Option (Nat × Nat)) := do
  if nex.th.args ≠ [] then fun _ => Option.none else
  if noneEquivalentL nex.laz then pure Option.none else do
  let (nedSure, lop) ← sureRequireLook nex.laz.sure
  addOps nex.th.there lop
  let (r, there) ← collapseHead nedSure nex.th.there
  let g ← get
  if g.drop then pure (some (r, there)) else do
    walkLazy (collapseGate r there) there ⟨⟨Need.this r, nex.laz.sure.lok⟩, nex.laz.ents⟩
    pure (some (r, there))

/-- The gate of `+kern` (Hoon line 5114) at a block that is no soft label: the need of the block met from the
register `r` (through a proxy in a block other than `o`), with the moves and the taking apart. -/
def kernGate (r o : Nat) (oLaz : Nat) (sur : Sure S) : CM Map Unit := do
  let (ned, lop) ← sureRequireLook sur
  if ned = Need.none then pure () else do
  addOps oLaz lop
  let src ← (if oLaz = o then pure r else proxy r oLaz : CM Map Nat)
  let ops ← kernNeed src ned
  addOps oLaz ops

/-- `+kern` (Hoon line 5106), no soft label in the need: the lazy need met from one register `r`. -/
def kern (o : Nat) (laz : Lazy S) : CM Map Nat := do
  let r ← re
  let g ← get
  if g.drop then pure r else do
    walkLazy (kernGate r o) o laz
    pure r

/-- `+kerf` (Hoon line 5088). -/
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
  | Need.lax _ _ h t => do
    let g0 ← re
    let g1 ← re
    let r0 ← re
    let r1 ← re
    let (h0, h1) ← forkNeedGo h
    let (t0, t1) ← forkNeedGo t
    pure (Need.lax g0 r0 h0 t0, Need.lax g1 r1 h1 t1)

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

/-- A measure of a need for the recursion of `+meet`: a `%lax` weighs more than the pair of its parts, which
`+meet-lax` goes on with. -/
def Need.lsize : Need → Nat
  | Need.none => 1
  | Need.this _ => 1
  | Need.pair p q => p.lsize + q.lsize + 1
  | Need.both _ h t => h.lsize + t.lsize + 1
  | Need.lax _ _ h t => h.lsize + t.lsize + 2

/-- `+meet-moves` (Hoon line 5011): the moves of a need that is `+movable`, the registers of `l` read by
proxy in block `o`. -/
def meetMoves (o : Nat) : Need → Need → CM Map (List Pole)
  | _, Need.none => pure []
  | _, Need.both _ _ _ => fun _ => Option.none
  | Need.this rl, Need.this rt => do
      let s ← proxy rl o
      pure [Pole.mov s rt]
  | _, Need.this _ => fun _ => Option.none
  | Need.pair lp lq, Need.pair tp tq => do
      let a ← meetMoves o lp tp
      let b ← meetMoves o lq tq
      pure (a ++ b)
  | _, Need.pair _ _ => fun _ => Option.none
  | Need.this rl, Need.lax g r th tt => do
      let s ← proxy rl o
      pure (laxWholeOps s g r th tt)
  | Need.pair lp lq, Need.lax g r th tt => do
      let a ← meetMoves o lp th
      let b ← meetMoves o lq tt
      pure (laxPartsOps g r ++ (a ++ b))
  | Need.lax gl rl lh lt, Need.lax g r th tt => do
      let g' ← proxy gl o
      let s ← proxy rl o
      let a ← meetMoves o lh th
      let b ← meetMoves o lt tt
      pure (Pole.mov g' g :: Pole.mov s r :: (a ++ b))
  | _, Need.lax _ _ _ _ => fun _ => Option.none

mutual
/-- **`+meet`** (Hoon line 4975): in the lazy block `o`, the need `t` met from the registers of `l`, a need of
the same noun that was met where the noun was made.  A `%lax` part is told apart by its flag; where a noun is
wanted whole and came in parts it is consed here. -/
def meet (o : Nat) (l t : Need) : CM Map Unit :=
  if t = Need.none then pure () else
  if movable (needToOrd l) (needToOrd t) then do
    let ops ← meetMoves o l t
    addOps o ops
  else
  match l with
  | Need.none => fun _ => Option.none
  | Need.both _ _ _ => fun _ => Option.none
  | Need.lax g r h tt => meetLax o g r h tt t
  | Need.this r => do
      let src ← proxy r o
      let ops ← kernNeed src t
      addOps o ops
  | Need.pair p q =>
    match t with
    | Need.this rt => wholeInto o (Need.pair p q) rt
    | Need.pair tp tq => do
        meet o p tp
        meet o q tq
    | Need.both rt th tt => do
        wholeInto o (Need.pair p q) rt
        meet o p th
        meet o q tt
    | Need.lax g r th tt => do
        addOps o (laxPartsOps g r)
        meet o p th
        meet o q tt
    -- not reached: `t` is not `%none` here
    | Need.none => pure ()
termination_by (l.lsize, 2)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Need.lsize]
  all_goals omega

/-- `+whole-into` (Hoon line 5050): the noun of the need `l`, whole, into the register `d` in block `o`: consed
where it came in parts. -/
def wholeInto (o : Nat) (l : Need) (d : Nat) : CM Map Unit :=
  match l with
  | Need.none => fun _ => Option.none
  | Need.both _ _ _ => fun _ => Option.none
  | Need.lax g r h tt => meetLax o g r h tt (Need.this d)
  | Need.this r => do
      let s ← proxy r o
      addOps o [Pole.mov s d]
  | Need.pair p q => do
      let h ← re
      let t ← re
      addOps o [Pole.con h t d]
      wholeInto o p h
      wholeInto o q t
termination_by (l.lsize, 1)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Need.lsize]
  all_goals omega

/-- `+meet-lax` (Hoon line 5073) on the fields of the `%lax` need `l`: by its flag, before what block `o`
holds now: two blocks, one meets `t` from the noun, the other from the parts, and a join that gives the
registers of `t` (as `+fork-need` gives those of a need to the branches of a fork). -/
def meetLax (o : Nat) (g r : Nat) (h tt : Need) (t : Need) : CM Map Unit := do
  let o0 ← oo
  let o1 ← oo
  let oin ← oo
  copyTag o [o0, o1]
  let (t0, t1) ← forkNeed t oin o0 o1
  let p ← proxy g o
  let oif ← emit ⟨[], [], Termin.brz p (jmp0 o0) (jmp0 o1)⟩
  insertHop o oif oin
  meet o0 (Need.this r) t0
  meet o1 (Need.pair h tt) t1
termination_by ((Need.lax g r h tt).lsize, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Need.lsize]
  all_goals omega
end

/-- The `roll` of `+lazy-want` over the entries. -/
def wantEnts : List (LazyEnt S) → NeedOrd → Option NeedOrd
  | [], acc => some acc
  | e :: rest, acc => (lookOrd (needToOrd e.sure.ned) e.sure.lok).bind fun w => wantEnts rest (uniOrd acc w)

/-- `+lazy-want` (Hoon line 7737): what the blocks of a lazy need may want of the noun: their needs united, with
their looks. -/
def lazyWant (laz : Lazy S) : Option NeedOrd :=
  (lookOrd (needToOrd laz.sure.ned) laz.sure.lok).bind fun acc => wantEnts laz.ents acc

/-- The gate of the walk of `+lerf` (Hoon line 4909) at a block that is no soft label: the need of the block
met from the registers of `l` (`+meet`). -/
def lerfGate (l : Need) (oLaz : Nat) (sur : Sure S) : CM Map Unit := do
  let (t, lop) ← sureRequireLook sur
  if t = Need.none then pure () else do
  addOps oLaz lop
  meet oLaz l t

/-- **`+lerf`** (Hoon line 4896), no soft label in the need: the blocks of a lazy need of the product of a fork
read it from one need of it (`+lax-ord`), which the fork is then compiled for with the sure need.  The product
is `~` only where the entry of a soft call is not met by moves alone (`+lazy-soft-ok`), so never here. -/
def lerf (nex : NextL S) (q r : Nomm) : CM Map (Option (NextL S)) := do
  let laz : Lazy S := ⟨Sure.bunt, nex.laz.ents⟩
  let lo ← liftO ((lazyWant laz).bind fun w => (layOf q Lay.p).bind fun a => (layOf r Lay.p).map fun b =>
    laxOrd w a b)
  let l ← needOrdAllocRegs lo
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  let g ← get
  if g.drop then pure () else walkLazy (lerfGate l) o laz
  let (ned, ops) ← copyNeed nex.laz.sure.ned l []
  addOps o ops
  pure (some ⟨⟨⟨ned, nex.laz.sure.lok⟩, []⟩, jmp0 o⟩)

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

/-- `+sect` (Hoon line 5870): the blocks where the branches begin, tagged with the region of the branches, and
the need of the fork: the entries of the two branches, each with its side of the fork in front of its way
(`+side`), the fork named by the block of its yes branch. -/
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
    pure (⟨Sure.bunt, Lazy.side o0b true o0b nex0.laz ++ Lazy.side o0b false o1b nex1.laz⟩, o0b, o1b)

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

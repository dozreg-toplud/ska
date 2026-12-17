import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CompTop.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

namespace Formalization
namespace Compiler

open Nock SkaModel

/-! The shapes that `+look-ord` works on.  `consOrd`, `ordHalves`, `ordRebuild` and `sureLook` were written in
`lemmas/Compiler/CompSureOf.lean` as the trap of `+inter1-to-inter2`; since `005da1b5` that trap is the trap of
`+look-ord` (Hoon line 7704), which `+lerf` reads too, so they stand here (relink of 2026-12-15). -/

/-- `+cons-need` on shapes. -/
def consOrd (a b : NeedOrd) : NeedOrd :=
  if a = NeedOrd.none ∧ b = NeedOrd.none then NeedOrd.none else NeedOrd.pair a b

/-- The halves the trap of `+look-ord` walks into: those of a cell or a `%both`, two `%none` for a `%none`, a
`%this` or a `%lax` (`?(%none %this %lax)  [. .]:[%none ~]`). -/
def ordHalves : NeedOrd → NeedOrd × NeedOrd
  | NeedOrd.pair p q => (p, q)
  | NeedOrd.both h t => (h, t)
  | NeedOrd.none => (NeedOrd.none, NeedOrd.none)
  | NeedOrd.this => (NeedOrd.none, NeedOrd.none)
  | NeedOrd.lax _ _ => (NeedOrd.none, NeedOrd.none)

/-- The rebuild of the trap: the cell `x` of `+cons-need` itself under a `%none` or a cell
(`?:  ?=(?(%none ^) -.new)  x`), and under a `%this`, a `%both` or a `%lax` a `%both` of it, or `%this` when it
is `%none` (`?@  -.x  [%this ~]  [%both x]`). -/
def ordRebuild (new x : NeedOrd) : NeedOrd :=
  match new with
  | NeedOrd.none => x
  | NeedOrd.pair _ _ => x
  | _ => match x with
    | NeedOrd.pair a b => NeedOrd.both a b
    | _ => NeedOrd.this

/-- **The trap of `+look-ord`** (Hoon line 7704): the look at `axe` made sure in `new`. -/
def sureLook (axe : Nat) (new : NeedOrd) : NeedOrd :=
  if _h : axe ≤ 1 then (if new = NeedOrd.none then NeedOrd.this else new) else
  ordRebuild new (if cap axe = 2 then consOrd (sureLook (mas axe) (ordHalves new).1) (ordHalves new).2
    else consOrd (ordHalves new).1 (sureLook (mas axe) (ordHalves new).2))
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

end Compiler

namespace SkaModel
namespace Comp

open Nock Compiler

/-- `+hed-need-ord` (Hoon line 8222). -/
def ordHed : NeedOrd → NeedOrd
  | NeedOrd.both h _ => h
  | NeedOrd.pair p _ => p
  | NeedOrd.lax h _ => h
  | NeedOrd.none => NeedOrd.none
  | NeedOrd.this => NeedOrd.none

/-- `+tel-need-ord` (Hoon line 8233). -/
def ordTel : NeedOrd → NeedOrd
  | NeedOrd.both _ t => t
  | NeedOrd.pair _ q => q
  | NeedOrd.lax _ t => t
  | NeedOrd.none => NeedOrd.none
  | NeedOrd.this => NeedOrd.none

/-- The number of the nodes of a shape: a measure for the recursions that do not go by the structure. -/
def _root_.Formalization.SkaModel.NeedOrd.size : NeedOrd → Nat
  | NeedOrd.none => 1
  | NeedOrd.this => 1
  | NeedOrd.pair p q => p.size + q.size + 1
  | NeedOrd.both h t => h.size + t.size + 1
  | NeedOrd.lax h t => h.size + t.size + 1

/-- The end of the `%both` case of `+uni-need-ord`: `[%this ~]` when
`+cons-need` of the halves is `[%none ~]`, else a `%both` of them. -/
def uniBoth (x y : NeedOrd) : NeedOrd :=
  match consOrd x y with
  | NeedOrd.pair p q => NeedOrd.both p q
  | _ => NeedOrd.this

/-- **`+uni-need-ord`** (Hoon line 7575).  `%lax` gives way to a need that is sure: the noun whole where it is
wanted whole, the parts, with what the `%lax` wants of them, where it is taken apart.  The swap `$(a b, b a)`
for a `%lax` on the right alone is written out: the three cases of a `%lax` on the left, mirrored. -/
def uniOrd (a b : NeedOrd) : NeedOrd :=
  if a = b then a else
  match a, b with
  | NeedOrd.none, b => b
  | a, NeedOrd.none => a
  | NeedOrd.lax h t, NeedOrd.lax h' t' => NeedOrd.lax (uniOrd h h') (uniOrd t t')
  | NeedOrd.this, NeedOrd.lax _ _ => NeedOrd.this
  | NeedOrd.both h t, NeedOrd.lax _ _ => NeedOrd.both h t
  | NeedOrd.pair p q, NeedOrd.lax h t => consOrd (uniOrd h p) (uniOrd t q)
  | NeedOrd.lax _ _, NeedOrd.this => NeedOrd.this
  | NeedOrd.lax _ _, NeedOrd.both h t => NeedOrd.both h t
  | NeedOrd.lax h t, NeedOrd.pair p q => consOrd (uniOrd h p) (uniOrd t q)
  | NeedOrd.this, NeedOrd.both h t => NeedOrd.both h t
  | NeedOrd.this, NeedOrd.pair p q => NeedOrd.both p q
  | NeedOrd.this, NeedOrd.this => NeedOrd.this
  | NeedOrd.both h t, NeedOrd.this => NeedOrd.both h t
  | NeedOrd.pair p q, NeedOrd.this => NeedOrd.both p q
  | NeedOrd.pair p q, NeedOrd.pair p' q' => consOrd (uniOrd p p') (uniOrd q q')
  | NeedOrd.pair p q, NeedOrd.both h t => uniBoth (uniOrd p h) (uniOrd q t)
  | NeedOrd.both h t, NeedOrd.pair p q => uniBoth (uniOrd h p) (uniOrd t q)
  | NeedOrd.both h t, NeedOrd.both h' t' => uniBoth (uniOrd h h') (uniOrd t t')
termination_by a.size + b.size
decreasing_by
  all_goals simp_wf
  all_goals simp only [NeedOrd.size]
  all_goals omega

/-- The gate of the `rep` of `+look-ord` (Hoon line 7702): the look at `axe` made sure in `new`.  `none` is the
crash of `+cap` on the axis 0. -/
def lookStep (new : NeedOrd) (axe : Nat) : Option NeedOrd :=
  if axe = 1 then some new else if axe = 0 then Option.none else some (sureLook axe new)

/-- **`+look-ord`** (Hoon line 7698): a shape with the looks of its block: a noun that is looked into is
fetched into. -/
def lookOrd {S : Type} [HoonSet S] (ned : NeedOrd) (lok : S) : Option NeedOrd :=
  (HoonSet.toList lok).foldlM lookStep ned

/-- `$lay` (Hoon line 7661): how a formula holds its product: `w`, whole in one register; a cell, where it makes
it of parts; `p`, as its subject holds the part that it hands on; `x`, it has none (a crash). -/
inductive Lay where
  | w
  | p
  | x
  | cell (h t : Lay)
  deriving DecidableEq, Repr

/-- `+lay-hed`. -/
def layHed : Lay → Lay
  | Lay.cell h _ => h
  | a => a

/-- `+lay-tel`. -/
def layTel : Lay → Lay
  | Lay.cell _ t => t
  | a => a

/-- `+lay-slot` (Hoon line 7665).  Its axis is not 0 where it is called (`+lay-of` gives `%x` for `[%0 0]`). -/
def laySlot (a : Lay) (axe : Nat) : Lay :=
  if _h : axe ≤ 1 then a else
  match a with
  | Lay.cell h t => if cap axe = 2 then laySlot h (mas axe) else laySlot t (mas axe)
  | a => a
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+lay-edit` (Hoon line 7675).  `none` is the crash of `+cap` on the axis 0. -/
def layEdit (rec : Lay) (axe : Nat) (don : Lay) : Option Lay :=
  if axe = 1 then some don else
  if rec = Lay.x then some Lay.x else
  if _h : axe = 0 then Option.none else
  if cap axe = 2 then (layEdit (layHed rec) (mas axe) don).map fun h => Lay.cell h (layTel rec)
  else (layEdit (layTel rec) (mas axe) don).map fun t => Lay.cell (layHed rec) t
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+lay-join` (Hoon line 7687): the product of a fork: of parts where both branches make it of parts, whole
where both have it whole. -/
def layJoin : Lay → Lay → Lay
  | Lay.x, b => b
  | a, Lay.x => a
  | Lay.cell ha ta, Lay.cell hb tb => Lay.cell (layJoin ha hb) (layJoin ta tb)
  | Lay.w, Lay.w => Lay.w
  | _, _ => Lay.p

/-- `+lay-of` (Hoon line 4864): how the formula holds its product, its subject held as `sub`. -/
def layOf : Nomm → Lay → Option Lay
  | Nomm.cons a b, sub => (layOf a sub).bind fun h => (layOf b sub).map fun t => Lay.cell h t
  | Nomm.n0 p, sub => some (if p = 0 then Lay.x else laySlot sub p)
  | Nomm.n1 _, _ => some Lay.w
  | Nomm.n3 _, _ => some Lay.w
  | Nomm.n4 _, _ => some Lay.w
  | Nomm.n5 _ _, _ => some Lay.w
  | Nomm.n12 _ _, _ => some Lay.w
  | Nomm.n6 _ q r, sub => (layOf q sub).bind fun a => (layOf r sub).map fun b => layJoin a b
  | Nomm.n7 p q, sub => (layOf p sub).bind fun s => layOf q s
  | Nomm.n10 a v q, sub => (layOf q sub).bind fun rec => (layOf v sub).bind fun don => layEdit rec a don
  | Nomm.n11s _ q _, sub => layOf q sub
  | Nomm.n11d _ _ q _, sub => layOf q sub
  | Nomm.mean _ _ q _ _, sub => layOf q sub
  | Nomm.n2 _ _ _, _ => some Lay.w

/-- The part `sh` of `+lax-ord` (Hoon line 7767): what the blocks want of the head, with the head whole where
the noun is wanted whole (`whole`: the shape is a `%this` or a `%both`). -/
def laxSh (s : NeedOrd) : NeedOrd :=
  match s with
  | NeedOrd.this => uniOrd (ordHed s) NeedOrd.this
  | NeedOrd.both _ _ => uniOrd (ordHed s) NeedOrd.this
  | _ => ordHed s

/-- `whole` of `+lax-ord`: the blocks want the noun whole (the shape is a `%this` or a `%both`). -/
def laxWhole : NeedOrd → Bool
  | NeedOrd.this => true
  | NeedOrd.both _ _ => true
  | _ => false

/-- The part `st` of `+lax-ord` (Hoon line 7771). -/
def laxSt (s : NeedOrd) : NeedOrd :=
  match s with
  | NeedOrd.this => uniOrd (ordTel s) NeedOrd.this
  | NeedOrd.both _ _ => uniOrd (ordTel s) NeedOrd.this
  | _ => ordTel s

theorem uniOrd_this_size (x : NeedOrd) : (uniOrd x NeedOrd.this).size ≤ x.size := by
  unfold uniOrd
  cases x <;> simp [NeedOrd.size]

theorem laxSh_size (s : NeedOrd) (hn : s ≠ NeedOrd.none) (ht : s ≠ NeedOrd.this) : (laxSh s).size < s.size := by
  cases s with
  | none => exact absurd rfl hn
  | this => exact absurd rfl ht
  | pair p q => simp [laxSh, ordHed, NeedOrd.size]; omega
  | lax h t => simp [laxSh, ordHed, NeedOrd.size]; omega
  | both h t =>
    have := uniOrd_this_size h
    simp only [laxSh, ordHed, NeedOrd.size]; omega

theorem laxSt_size (s : NeedOrd) (hn : s ≠ NeedOrd.none) (ht : s ≠ NeedOrd.this) : (laxSt s).size < s.size := by
  cases s with
  | none => exact absurd rfl hn
  | this => exact absurd rfl ht
  | pair p q => simp [laxSt, ordTel, NeedOrd.size]; omega
  | lax h t => simp [laxSt, ordTel, NeedOrd.size]; omega
  | both h t =>
    have := uniOrd_this_size t
    simp only [laxSt, ordTel, NeedOrd.size]; omega

set_option linter.unusedVariables false in
/-- **`+lax-ord`** (Hoon line 7756): the need that the lazy blocks past a fork have of its product, from what
they may want of it (`s`) and how the branches hold it (`a`, `b`).  A part that the blocks want whole or not at
all is asked for whole.  Of the rest, a part that both branches have whole is asked for whole; one that both
make of parts, in parts; any other is `%lax`.  Since the round of 2026-12-17 (the line `?:  whole  [%this ~]`):
where a block wants the noun whole and a branch does not make it of parts, it is asked for whole, not `%lax`. -/
def laxOrd (s : NeedOrd) (a b : Lay) : NeedOrd :=
  if hn : s = NeedOrd.none then s else
  let a' := if a = Lay.x then b else a
  let b' := if b = Lay.x then a' else b
  if a' = Lay.x then NeedOrd.this else
  if a' = Lay.w ∧ b' = Lay.w then NeedOrd.this else
  if ht : s = NeedOrd.this then NeedOrd.this else
  match a', b' with
  | Lay.cell ha ta, Lay.cell hb tb =>
    let x := consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb)
    if x = NeedOrd.none then NeedOrd.this else x
  | a', b' =>
    if laxWhole s then NeedOrd.this else
    NeedOrd.lax (laxOrd (laxSh s) (layHed a') (layHed b')) (laxOrd (laxSt s) (layTel a') (layTel b'))
termination_by s.size
decreasing_by
  all_goals first | exact laxSh_size s hn ht | exact laxSt_size s hn ht

/-- **`+movable`** (Hoon line 7784): a need `t` of a noun is met from a need `l` of it that was met before by
moves alone: nothing is fetched, nothing is consed. -/
def movable : NeedOrd → NeedOrd → Bool
  | _, NeedOrd.none => true
  | l, NeedOrd.this => decide (l = NeedOrd.this)
  | _, NeedOrd.both _ _ => false
  | NeedOrd.pair lp lq, NeedOrd.pair p q => movable lp p && movable lq q
  | _, NeedOrd.pair _ _ => false
  | NeedOrd.this, NeedOrd.lax _ _ => true
  | NeedOrd.pair lp lq, NeedOrd.lax h t => movable lp h && movable lq t
  | NeedOrd.lax lh lt, NeedOrd.lax h t => movable lh h && movable lt t
  | _, NeedOrd.lax _ _ => false

end Comp
end SkaModel
end Formalization

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- A crash in the monad. -/
def crashM {α : Type} : CM Map α := fun _ => Option.none

/-- `+need-ord-alloc-regs` (Hoon line 6743): registers for a shape.  A `%lax` part gets its flag, its register
and then the registers of its parts. -/
def needOrdAllocRegs : NeedOrd → CM Map Need
  | NeedOrd.none => pure Need.none
  | NeedOrd.this => do let r ← re; pure (Need.this r)
  | NeedOrd.pair p q => do
      let h ← needOrdAllocRegs p
      let t ← needOrdAllocRegs q
      if h = Need.none ∧ t = Need.none then crashM else pure (Need.pair h t)
  | NeedOrd.both p q => do
      let r ← re
      let h ← needOrdAllocRegs p
      let t ← needOrdAllocRegs q
      if h = Need.none ∧ t = Need.none then crashM else pure (Need.both r h t)
  | NeedOrd.lax p q => do
      let g ← re
      let r ← re
      let h ← needOrdAllocRegs p
      let t ← needOrdAllocRegs q
      pure (Need.lax g r h t)

/-- The case `%both` of the loop of `+kern-need`, with the recursive calls
for the head and the tail as `kh` and `kt`: the ops for the tail from a
fresh register, behind a `%tal` if there are any, then the same for the
head behind a `%hed`, then the `%cel` check, then the `%mov` into the
need's register. -/
def kernBoth (r d : Nat) (kh kt : Nat → List Pole → CM Map (List Pole)) (ops : List Pole) :
    CM Map (List Pole) := do
  let rt ← re
  let ops1 ← kt rt ops
  let ops := if ops1 ≠ ops then Pole.tal d rt :: ops1 else ops1
  let rh ← re
  let ops1 ← kh rh ops
  let ops := if ops1 ≠ ops then Pole.hed d rh :: ops1 else ops1
  let ops := Pole.cel d :: ops
  if r = d then crashM else pure (Pole.mov r d :: ops)

/-- The loop of `+kern-need`, with its accumulator `ops`; a pair is a
`%both` on a fresh register. -/
def kernLoop : Nat → Need → List Pole → CM Map (List Pole)
  | _, Need.none, ops => pure ops
  | r, Need.this d, ops => if r = d then crashM else pure (Pole.mov r d :: ops)
  | r, Need.pair p q, ops => do
      let rn ← re
      kernBoth r rn (fun x a => kernLoop x p a) (fun x a => kernLoop x q a) ops
  | r, Need.both d h t, ops => kernBoth r d (fun x a => kernLoop x h a) (fun x a => kernLoop x t a) ops
  | r, Need.lax g d h t, ops => if r = d then crashM else pure (laxWholeOps r g d h t ++ ops)

/-- `+kern-need`: ops that fill the registers of `ned` from the noun in `r`,
checking each cell the need takes apart. -/
def kernNeed (r : Nat) (ned : Need) : CM Map (List Pole) := kernLoop r ned []

/-- The keys of a map, in the order `~(rep by m)` visits them. -/
class HoonMapKeys (Map : Type → Type) [HoonMap Map] where
  keys : {ν : Type} → Map ν → List Nat
  mem_keys {ν : Type} (m : Map ν) (k : Nat) : k ∈ keys m ↔ (HoonMap.get m k).isSome

/-- `+map-regs` on one op. -/
def renPole (ren : Nat → Nat) : Pole → Pole
  | Pole.imm n d => Pole.imm n (ren d)
  | Pole.mov s d => Pole.mov (ren s) (ren d)
  | Pole.inc s d => Pole.inc (ren s) (ren d)
  | Pole.con h t d => Pole.con (ren h) (ren t) (ren d)
  | Pole.hed s d => Pole.hed (ren s) (ren d)
  | Pole.tal s d => Pole.tal (ren s) (ren d)
  | Pole.cel p => Pole.cel (ren p)
  | Pole.lob p => Pole.lob (ren p)
  | Pole.equ l r => Pole.equ (ren l) (ren r)
  | Pole.hsp n f => Pole.hsp n f
  | Pole.hse n f => Pole.hse n f
  | Pole.hdp n p f => Pole.hdp n (ren p) f
  | Pole.hde n p f => Pole.hde n (ren p) f
  | Pole.hmp a v f => Pole.hmp a (v.map ren) f
  | Pole.hme a v f => Pole.hme a (v.map ren) f
  | Pole.hcp n f => Pole.hcp n f
  | Pole.hce n f => Pole.hce n f
  | Pole.spy e p d => Pole.spy (ren e) (ren p) (ren d)
  | Pole.nok u f d => Pole.nok (ren u) (ren f) (ren d)
  | Pole.cal a v d => Pole.cal a (v.map ren) (ren d)
  | Pole.caf a v d n => Pole.caf a (v.map ren) (ren d) n
  | Pole.cam a v d k => Pole.cam a (v.map ren) (ren d) k
  | Pole.csl a s d => Pole.csl a (ren s) (ren d)
  | Pole.csf a s d n => Pole.csf a (ren s) (ren d) n
  | Pole.csm a s d k => Pole.csm a (ren s) (ren d) k

/-- The renaming of a jump's arguments. -/
def renJmp (ren : Nat → Nat) (j : Jmp) : Jmp := ⟨j.args.map (Option.map ren), j.there⟩

/-- `+rewrite-input` on the renaming path: the need without its registers. -/
def needToOrd : Need → NeedOrd
  | Need.none => NeedOrd.none
  | Need.this _ => NeedOrd.this
  | Need.pair p q => NeedOrd.pair (needToOrd p) (needToOrd q)
  | Need.both _ h t => NeedOrd.both (needToOrd h) (needToOrd t)
  | Need.lax _ _ h t => NeedOrd.lax (needToOrd h) (needToOrd t)

/-- The initial state of `+comp` in the final pass: `*line-short` with mode
`%run`. -/
def gen0 : Gen Map := ⟨0, 1, 0, false, HoonMap.empty, HoonMap.empty, HoonMap.empty⟩

end Comp
end SkaModel
end Formalization

import proofs.Sound.Interpreter.Types
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.AxeIn
import proofs.Model.Ska.Lore

/-! # The collapse of a lazy need to a shape

The model of the arms of `desk/lib/nock-compilation.hoon` that turn a lazy need into the shape of the subject:
`+meet-sure`, `+hed-lore`, `+tel-lore` (through `Lore.lean`), `+msg-need-ord`,
`+msg-need-ord-kept`, `+msg-need-ord-fix-aware`, `+ways-to-inter1`, `+lazy-to-inter1`,
`+inter1-to-inter2`, `+lax-out`, `+sure-of`, `+inter2-fix-round`, `+inter2-orig`,
`+inter2-collapse`, `+full-ord`, `+held-out` and `+shape-collapse`.  `+uni-need-ord`, `+look-ord`, `+hed-need-ord`,
`+tel-need-ord` and `+cons-need` are the models of `CompTop.lean`.

The loops that are not structural, with their NAMED FUEL (`none` when it runs out, which it does not on a tree of
forks; for `fixFuel` see `proofs/Total/ColFix.lean`):
* `+ways-to-inter1` goes into each side of a fork with the entries less one step of their ways: `waysFuel`, the
  longest way and one.
* the fixed point of `+inter2-collapse` repeats `+inter2-fix-round` until a round gives its input back: `fixFuel`,
  the size of the tree times the most weight of a shape at its depth, and one.  `shapeColT` is `+shape-collapse` at
  that fuel; `shapeCol` takes the fuel.

Crash sites (each is `none` here, at the same place):
* `+ways-to-inter1`: `(~(got by kid) f)`: every `f` of `ord` was put into `kid`, so `kidGut` reads it.
* `+inter1-to-inter2`: `+axe-in-less-cape` at the axis 0, in `lokLess`; `+look-ord` at the axis 0 (the `+cap`
  of 7811), in `lookOrd`.
* `+inter2-orig`: `?>  ?=(^ fixes)`: `origLoop`.
* `+msg-need-ord-kept`, `+full-ord`, `+held-out`: `%lax-in-a-shape`: `msgOrdKept`, `fullOrd`, `heldOut`.
* `+msg-need-ord`: `?>  ?=(^ -.double)` holds where it is read (`double` is a cell or a `%both` there).
* `+inter2-collapse`: the assertion at 8242 is compiled out (`collapse-check` is commented at 2907, so `!@` takes its
  first branch). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

variable {S : Type} [HoonSet S]

/-! ## Shapes -/

/-- The end of `+meet-sure` on two cells: `[%this ~]` when `+cons-need` of the halves is
`[%none ~]` (a cell in both whose parts have nothing in common: the noun is there), else the
cell `x`, under a `%both` when both sides were one (`both`). -/
def meetEnd (both : Bool) (h t : NeedOrd) : NeedOrd :=
  match consOrd h t with
  | NeedOrd.pair p q => if both then NeedOrd.both p q else NeedOrd.pair p q
  | _ => NeedOrd.this

/-- **`+meet-sure`**: what two shapes of first thing reads (`+sure-of`) have in common.  Equal
shapes give that shape; a `%none` on either side gives `%none`; else a `%this` on either side
gives `%this`; else the halves are met (`meetEnd`). -/
def meetSure : NeedOrd → NeedOrd → NeedOrd
  | NeedOrd.none, _ => NeedOrd.none
  | NeedOrd.this, b => if b = NeedOrd.none then NeedOrd.none else NeedOrd.this
  | NeedOrd.pair p q, b =>
    if NeedOrd.pair p q = b then b else
    match b with
    | NeedOrd.none => NeedOrd.none
    | NeedOrd.this => NeedOrd.this
    | NeedOrd.pair p' q' => meetEnd false (meetSure p p') (meetSure q q')
    | NeedOrd.both h' t' => meetEnd false (meetSure p h') (meetSure q t')
    | NeedOrd.lax h' t' => meetEnd false (meetSure p h') (meetSure q t')
  | NeedOrd.both h t, b =>
    if NeedOrd.both h t = b then b else
    match b with
    | NeedOrd.none => NeedOrd.none
    | NeedOrd.this => NeedOrd.this
    | NeedOrd.pair p' q' => meetEnd false (meetSure h p') (meetSure t q')
    | NeedOrd.both h' t' => meetEnd true (meetSure h h') (meetSure t t')
    | NeedOrd.lax h' t' => meetEnd false (meetSure h h') (meetSure t t')
  | NeedOrd.lax h t, b =>
    if NeedOrd.lax h t = b then b else
    match b with
    | NeedOrd.none => NeedOrd.none
    | NeedOrd.this => NeedOrd.this
    | NeedOrd.pair p' q' => meetEnd false (meetSure h p') (meetSure t q')
    | NeedOrd.both h' t' => meetEnd false (meetSure h h') (meetSure t t')
    | NeedOrd.lax h' t' => meetEnd false (meetSure h h') (meetSure t t')

/-- The shape is a `%both`. -/
def ordBoth : NeedOrd → Bool
  | NeedOrd.both _ _ => true
  | _ => false

/-- `meetSure` as the Hoon reads: the test `=(a b)`, a `%none` on either side, a `%this` on either
side, then the two calls on the `+hed-need-ord`s and on the `+tel-need-ord`s. -/
theorem meetSure_eq (a b : NeedOrd) : meetSure a b =
    if a = b then a
    else if a = NeedOrd.none ∨ b = NeedOrd.none then NeedOrd.none
    else if a = NeedOrd.this ∨ b = NeedOrd.this then NeedOrd.this
    else meetEnd (ordBoth a && ordBoth b) (meetSure (ordHed a) (ordHed b))
      (meetSure (ordTel a) (ordTel b)) := by
  cases a <;> cases b <;> simp only [meetSure, ordHed, ordTel, ordBoth] <;> (try split) <;> simp_all

/-! `capeHed`, `capeTel` (`hed:ca`, `tel:ca`) and `Lore` (`$lore`, with `+hed-lore` and `+tel-lore`) stand in
`proofs/Model/Ska/Lore.lean`. -/

/-! `uniBoth` and `uniOrd` (`+uni-need-ord`) stand in `proofs/Model/Ska/CompTop.lean`: `+lax-ord` reads them. -/

/-- The end of the case of `+msg-need-ord` where one side is `%this` or `%none`, so that only one branch takes the
noun apart (`?:  |(?=(^ hel.less) ?=(%none -.res))  res  this+~`): where every call site holds the parts
(`hel.less` is a cell) the split stands; where the callers hold the noun whole it is passed whole, unless the
split asks for nothing. -/
def msgCapL (less : Lore) (res : NeedOrd) : NeedOrd :=
  if capeAtom less.hel then
    match res with
    | NeedOrd.none => NeedOrd.none
    | _ => NeedOrd.this
  else res

/-- **`(msg-need-ord [%none ~] d less)`**.  On a `%lax` it is the `%lax`
(`(uni-need-ord (msg none+~ none+~ less) d)`).  A cell or a `%both` is `[%this ~]` where neither the bell nor the
call sites have a cell (`Lore.flat`), else it is split part by part. -/
def msgNone : NeedOrd → Lore → NeedOrd
  | NeedOrd.none, _ => NeedOrd.none
  | NeedOrd.this, _ => NeedOrd.this
  | NeedOrd.lax h t, _ => NeedOrd.lax h t
  | NeedOrd.pair p q, l =>
    if l.flat then NeedOrd.this else msgCapL l (consOrd (msgNone p l.hed) (msgNone q l.tel))
  | NeedOrd.both h t, l =>
    if l.flat then NeedOrd.this else msgCapL l (NeedOrd.both (msgNone h l.hed) (msgNone t l.tel))

/-- The case of `+msg-need-ord` where `s` (`single`) is `%this` or `%none`
and `d` (`double`) is a cell or a `%both`.  `[%this ~]` where neither the bell nor the call sites have a cell.
Elsewhere, where `s` is `%this` the split is a `%both`: the noun whole for the one branch and its parts for the
other, until `+held-out` has the shape. -/
def msgOne (s d : NeedOrd) (less : Lore) : NeedOrd :=
  if less.flat then NeedOrd.this
  else
    let l := msgNone (ordHed d) less.hed
    let r := msgNone (ordTel d) less.tel
    let both := match d with | NeedOrd.both _ _ => true | _ => false
    msgCapL less (if s = NeedOrd.this || both then NeedOrd.both l r else consOrd l r)

/-- **`+msg-need-ord`**.  `%lax` asks for nothing by itself: two of them meet part by part,
and one gives way to what the other branch needs for sure (`(uni-need-ord (msg none+~ b less) a)`, the inner
call being `msgNone`). -/
def msgOrd (a b : NeedOrd) (less : Lore) : NeedOrd :=
  if a = b then a else
  match a, b with
  | NeedOrd.lax h t, NeedOrd.lax h' t' =>
    NeedOrd.lax (msgOrd h h' less.hed) (msgOrd t t' less.tel)
  | NeedOrd.lax h t, b => uniOrd (msgNone b less) (NeedOrd.lax h t)
  | a, NeedOrd.lax h t => uniOrd (msgNone a less) (NeedOrd.lax h t)
  | NeedOrd.this, NeedOrd.this => NeedOrd.this
  | NeedOrd.this, NeedOrd.none => NeedOrd.this
  | NeedOrd.none, NeedOrd.this => NeedOrd.this
  | NeedOrd.none, NeedOrd.none => NeedOrd.none
  | NeedOrd.this, d => msgOne NeedOrd.this d less
  | NeedOrd.none, d => msgOne NeedOrd.none d less
  | d, NeedOrd.this => msgOne NeedOrd.this d less
  | d, NeedOrd.none => msgOne NeedOrd.none d less
  | NeedOrd.both h t, NeedOrd.both h' t' =>
    NeedOrd.both (msgOrd h h' less.hed) (msgOrd t t' less.tel)
  | NeedOrd.both h t, NeedOrd.pair p q =>
    NeedOrd.both (msgOrd h p less.hed) (msgOrd t q less.tel)
  | NeedOrd.pair p q, NeedOrd.both h t =>
    NeedOrd.both (msgOrd p h less.hed) (msgOrd q t less.tel)
  | NeedOrd.pair p q, NeedOrd.pair p' q' =>
    consOrd (msgOrd p p' less.hed) (msgOrd q q' less.tel)

/-- Whether a shape is `%this` or `%both` (a part of `need-here`). -/
def ordWhole : NeedOrd → Bool
  | NeedOrd.this => true
  | NeedOrd.both _ _ => true
  | _ => false

/-- The end of `+msg-need-ord-fix-aware` given the `+cons-need` `x` of the
halves. -/
def fixEnd (here : Bool) (x : NeedOrd) : NeedOrd :=
  match x with
  | NeedOrd.pair p q => if here then NeedOrd.both p q else x
  | _ => if here then NeedOrd.this else NeedOrd.none

/-- A weight of a shape for the recursion of `msgFix`: the number of its cells, `%both`s and `%lax`es. -/
def ordWt : NeedOrd → Nat
  | NeedOrd.none => 0
  | NeedOrd.this => 0
  | NeedOrd.pair p q => ordWt p + ordWt q + 1
  | NeedOrd.both h t => ordWt h + ordWt t + 1
  | NeedOrd.lax h t => ordWt h + ordWt t + 1

theorem ordHed_wt_le (a : NeedOrd) : ordWt (ordHed a) ≤ ordWt a := by
  cases a <;> simp only [ordHed, ordWt] <;> omega

theorem ordTel_wt_le (a : NeedOrd) : ordWt (ordTel a) ≤ ordWt a := by
  cases a <;> simp only [ordTel, ordWt] <;> omega

/-- **`+msg-need-ord-fix-aware`**: the MSG of `a` and `b` knowing that the
axes of `fix` exist.  The cases of a `%lax` come first, as in `+msg-need-ord`, then a `fix` that is `%this`,
`%none` or `%lax` gives the plain MSG. -/
def msgFix (a b fix : NeedOrd) (less : Lore) : NeedOrd :=
  if a = b then a else
  match a, b with
  | NeedOrd.lax h t, NeedOrd.lax h' t' =>
    NeedOrd.lax (msgFix h h' (ordHed fix) less.hed) (msgFix t t' (ordTel fix) less.tel)
  | NeedOrd.lax h t, b => uniOrd (msgFix NeedOrd.none b fix less) (NeedOrd.lax h t)
  | a, NeedOrd.lax h t => uniOrd (msgFix NeedOrd.none a fix less) (NeedOrd.lax h t)
  | a, b =>
  match fix with
  | NeedOrd.this => msgOrd a b less
  | NeedOrd.none => msgOrd a b less
  | NeedOrd.lax _ _ => msgOrd a b less
  | NeedOrd.pair fh ft =>
    if a = NeedOrd.none ∧ b = NeedOrd.pair fh ft then b else
    if b = NeedOrd.none ∧ a = NeedOrd.pair fh ft then a else
    fixEnd (ordWhole a || ordWhole b)
      (consOrd (msgFix (ordHed a) (ordHed b) fh less.hed)
        (msgFix (ordTel a) (ordTel b) ft less.tel))
  | NeedOrd.both fh ft =>
    if a = NeedOrd.none ∧ b = NeedOrd.both fh ft then b else
    if b = NeedOrd.none ∧ a = NeedOrd.both fh ft then a else
    fixEnd (ordWhole a || ordWhole b)
      (consOrd (msgFix (ordHed a) (ordHed b) fh less.hed)
        (msgFix (ordTel a) (ordTel b) ft less.tel))
termination_by ordWt fix + ordWt a + ordWt b
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [ordWt]; omega)
    | (refine Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (ordHed_wt_le _))
        (ordHed_wt_le _)) ?_
       simp only [ordWt]; omega)
    | (refine Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (ordTel_wt_le _))
        (ordTel_wt_le _)) ?_
       simp only [ordWt]; omega)
    | (refine Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (ordHed_wt_le _) (Nat.le_refl _))
        (Nat.le_refl _)) ?_
       simp only [ordWt]; omega)
    | (refine Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (ordTel_wt_le _) (Nat.le_refl _))
        (Nat.le_refl _)) ?_
       simp only [ordWt]; omega)

/-- **`+msg-need-ord-kept`**: the MSG of a member's new shape with its previous one, for the sweep
loop of `+compile-scc-in`: what the previous shape takes whole stays whole.  `none` is the crash `%lax-in-a-shape`
(two equal shapes are answered before it, as in the Hoon). -/
def msgOrdKept (new old : NeedOrd) (less : Lore) : Option NeedOrd :=
  if new = old then some new else
  match new, old with
  | NeedOrd.lax _ _, _ => Option.none
  | _, NeedOrd.lax _ _ => Option.none
  | _, NeedOrd.this => some NeedOrd.this
  | n, NeedOrd.none => some (msgOrd n NeedOrd.none less)
  | NeedOrd.none, o => some (msgOrd NeedOrd.none o less)
  | NeedOrd.this, o => some (msgOrd NeedOrd.this o less)
  | NeedOrd.both h t, NeedOrd.both h' t' =>
    (msgOrdKept h h' less.hed).bind fun a => (msgOrdKept t t' less.tel).map fun b => NeedOrd.both a b
  | NeedOrd.both h t, NeedOrd.pair p q =>
    (msgOrdKept h p less.hed).bind fun a => (msgOrdKept t q less.tel).map fun b => NeedOrd.both a b
  | NeedOrd.pair p q, NeedOrd.both h t =>
    (msgOrdKept p h less.hed).bind fun a => (msgOrdKept q t less.tel).map fun b => NeedOrd.both a b
  | NeedOrd.pair p q, NeedOrd.pair p' q' =>
    (msgOrdKept p p' less.hed).bind fun a => (msgOrdKept q q' less.tel).map fun b => consOrd a b

/-! ## `+full-ord`, `+held-out` -/

/-- **`+full-ord`**: a shape with nothing left out, what its noun is consed back from.  A part that the shape did
not go into is asked for whole.  A cell is consed back as well where every call site makes that cell anew for the
call (`fre` is a cell there); any other cell is asked for whole beside its parts (`[%both a]`).  `none` is the
crash `%lax-in-a-shape`. -/
def fullOrd : NeedOrd → Cape → Option NeedOrd
  | NeedOrd.none, _ => some NeedOrd.this
  | NeedOrd.this, _ => some NeedOrd.this
  | NeedOrd.both h t, _ => some (NeedOrd.both h t)
  | NeedOrd.lax _ _, _ => Option.none
  | NeedOrd.pair p q, Cape.cell fh ft => (fullOrd p fh).bind fun a => (fullOrd q ft).map fun b => NeedOrd.pair a b
  | NeedOrd.pair p q, _ => some (NeedOrd.both p q)

/-- **`+held-out`**: the shape a function takes its subject in, from the shape of what it reads.  Where `fre` is
no cell the shape stands.  Under a cell of `fre`, a noun wanted whole and in parts (`%both`) comes in all of its
parts and no register for the whole (`+full-ord` of its halves).  `none` is the crash `%lax-in-a-shape`, which is
under a cell of `fre` only. -/
def heldOut : NeedOrd → Cape → Option NeedOrd
  | n, Cape.yes => some n
  | n, Cape.no => some n
  | NeedOrd.none, Cape.cell _ _ => some NeedOrd.none
  | NeedOrd.this, Cape.cell _ _ => some NeedOrd.this
  | NeedOrd.lax _ _, Cape.cell _ _ => Option.none
  | NeedOrd.pair p q, Cape.cell fh ft =>
    (heldOut p fh).bind fun a => (heldOut q ft).map fun b => NeedOrd.pair a b
  | NeedOrd.both h t, Cape.cell fh ft =>
    (heldOut h fh).bind fun a => (fullOrd a fh).bind fun a' =>
      (heldOut t ft).bind fun b => (fullOrd b ft).map fun b' => NeedOrd.pair a' b'

/-! ## The intermediate needs -/

/-- `$need-inter1`: a sure need with its looks, and forks. -/
inductive I1 (S : Type) where
  | mk (ned : NeedOrd) (lok : S) (fork : List (I1 S × I1 S))

/-- `$need-inter2`: a shape, and forks. -/
inductive I2 where
  | mk (sure : NeedOrd) (fork : List (I2 × I2))

namespace I1
def ned : I1 S → NeedOrd | mk n _ _ => n
def lok : I1 S → S | mk _ l _ => l
def fork : I1 S → List (I1 S × I1 S) | mk _ _ f => f
end I1

namespace I2
def sure : I2 → NeedOrd | mk s _ => s
def fork : I2 → List (I2 × I2) | mk _ f => f

mutual
/-- The noun of a `need-inter2`. -/
def toNoun : I2 → Noun
  | mk s f => C s.toNoun (forksNoun f)
/-- The noun of its forks. -/
def forksNoun : List (I2 × I2) → Noun
  | [] => A 0
  | (y, n) :: r => C (C (toNoun y) (toNoun n)) (forksNoun r)
end
end I2

/-! ## `+ways-to-inter1`, `+lazy-to-inter1` -/

/-- An entry of `+ways-to-inter1`: `[way sur]`, the sure need ordered. -/
abbrev WayEnt (S : Type) := LazyWay × NeedOrd × S

/-- The map `kid` of `+ways-to-inter1`, as an association list: the map is read by key only (`+gut`, `+has`,
`+got`, `+put`), the order of the forks is that of `ord`. -/
abbrev WayKid (S : Type) := List (Nat × List (WayEnt S) × List (WayEnt S))

/-- `(~(gut by kid) f [~ ~])`. -/
def kidGut (kid : WayKid S) (f : Nat) : List (WayEnt S) × List (WayEnt S) :=
  match kid.find? (fun x => x.1 == f) with
  | some x => x.2
  | Option.none => ([], [])

/-- `(~(has by kid) f)`. -/
def kidHas (kid : WayKid S) (f : Nat) : Bool := kid.any (fun x => x.1 == f)

/-- `(~(put by kid) f v)`. -/
def kidPut (kid : WayKid S) (f : Nat) (v : List (WayEnt S) × List (WayEnt S)) : WayKid S :=
  if kidHas kid f then kid.map (fun x => if x.1 == f then (f, v) else x) else (f, v) :: kid

/-- The trap of `+ways-to-inter1` over the entries: an entry with no way left is united into the sure need,
the others go to the fork that their way begins with, less that step. -/
def waysScan : List (WayEnt S) → NeedOrd → S → List Nat → WayKid S → NeedOrd × S × List Nat × WayKid S
  | [], ned, lok, ord, kid => (ned, lok, ord, kid)
  | (way, eNed, eLok) :: rest, ned, lok, ord, kid =>
    match way with
    | [] => waysScan rest (uniOrd eNed ned) (HoonSet.uni lok eLok) ord kid
    | (f, y) :: tw =>
      let k := kidGut kid f
      let new : WayEnt S := (tw, eNed, eLok)
      waysScan rest ned lok (if kidHas kid f then ord else f :: ord)
        (kidPut kid f (if y then (new :: k.1, k.2) else (k.1, new :: k.2)))

/-- **`+ways-to-inter1`**: the tree of forks of a lazy need, from the ways of its entries.
The forks stand in the order in which they first occur, and each side of a fork is built in the same way
from its entries less that step, from the bunt of the sure need.  The model has fuel for the depth of the
tree (`waysFuel`: the longest way and one), `none` when it runs out. -/
def waysToI1 : Nat → NeedOrd → S → List (WayEnt S) → Option (I1 S)
  | 0, _, _, _ => Option.none
  | fuel + 1, ned, lok, ents =>
    let r := waysScan ents ned lok [] []
    (r.2.2.1.reverse.mapM fun f =>
      let k := kidGut r.2.2.2 f
      (waysToI1 fuel NeedOrd.none HoonSet.empty k.1.reverse).bind fun y =>
        (waysToI1 fuel NeedOrd.none HoonSet.empty k.2.reverse).map fun n => (y, n)).map fun fk =>
      I1.mk r.1 r.2.1 fk

/-- The fuel of `waysToI1`: the longest way, and one. -/
def waysFuel (ents : List (WayEnt S)) : Nat :=
  (ents.map fun e => e.1.length).foldl max 0 + 1

/-- **`+lazy-to-inter1`**. -/
def l2i (laz : Lazy S) : Option (I1 S) :=
  let ents : List (WayEnt S) := laz.ents.map fun e => (e.way, needToOrd e.sure.ned, e.sure.lok)
  waysToI1 (waysFuel ents) (needToOrd laz.sure.ned) laz.sure.lok ents

/-! ## `+inter1-to-inter2`, `+sure-of`, `+lax-out` -/

/-- `(silt (skip ~(tap in lok) |=(axe=@ (axe-in-less-cape axe less))))`: the looks that the bell's cape does
not know to be there.  `none` is the crash of `+axe-in-less-cape` on the axis 0. -/
def lokLess (lok : S) (less : Cape) : Option S :=
  (HoonSet.toList lok).foldl (fun acc axe => acc.bind fun s =>
    (axeInLessCape axe less).map fun inLess => if inLess then s else HoonSet.put s axe) (some HoonSet.empty)

mutual
/-- **`+inter1-to-inter2`**: `+look-ord` at every node, of the looks that the cape does not
know. -/
def i12 (less : Cape) : I1 S → Option I2
  | I1.mk ned lok fk =>
    (lokLess lok less).bind fun l => (lookOrd ned l).bind fun s => (i12Forks less fk).map fun f => I2.mk s f
/-- Its `+turn` over the forks. -/
def i12Forks (less : Cape) : List (I1 S × I1 S) → Option (List (I2 × I2))
  | [] => some []
  | (y, n) :: r =>
    (i12 less y).bind fun y' => (i12 less n).bind fun n' => (i12Forks less r).map fun r' => (y', n') :: r'
end

/-- **`+lax-out`**: a shape with its `%lax` parts decided: the noun whole at `w`, nothing
otherwise. -/
def laxOut (w : Bool) : NeedOrd → NeedOrd
  | NeedOrd.none => NeedOrd.none
  | NeedOrd.this => NeedOrd.this
  | NeedOrd.lax _ _ => if w then NeedOrd.this else NeedOrd.none
  | NeedOrd.pair p q => consOrd (laxOut w p) (laxOut w q)
  | NeedOrd.both h t => uniBoth (laxOut w h) (laxOut w t)

/-- **`+sure-of`** over any set: `(lax-out sure:(inter1-to-inter2 [sur ~] less) |)`. -/
def sureOfS (ned : NeedOrd) (lok : S) (less : Cape) : Option NeedOrd :=
  (i12 less (I1.mk ned lok [])).map fun i => laxOut false i.sure

/-! ## `+inter2-collapse` -/

/-- The `+roll` of `+inter2-fix-round` over the new kids, from `p`. -/
def rollMsg (less : Lore) (kids : List (I2 × I2)) (p : NeedOrd) : NeedOrd :=
  kids.foldl (fun acc yn => uniOrd acc (msgOrd yn.1.sure yn.2.sure less)) p

mutual
/-- **`+inter2-fix-round`** at a node, the parent's shape coming in as
`parent`. -/
def fixRound (less : Lore) : I2 → NeedOrd → I2
  | I2.mk s fk, parent =>
    I2.mk (rollMsg less (fixKids less fk (uniOrd parent s)) (uniOrd parent s))
      (fixKids less fk (uniOrd parent s))
/-- Its `+turn` over the forks. -/
def fixKids (less : Lore) : List (I2 × I2) → NeedOrd → List (I2 × I2)
  | [], _ => []
  | (y, n) :: r, p => (fixRound less y p, fixRound less n p) :: fixKids less r p
end

/-- **The fixed point of `+inter2-collapse`** with fuel: rounds from the
parent `[%none ~]` until a round gives its input back. -/
def fixLoop (less : Lore) : Nat → I2 → Option I2
  | 0, _ => Option.none
  | k + 1, fix =>
    if (fixRound less fix NeedOrd.none).toNoun = fix.toNoun then some (fixRound less fix NeedOrd.none)
    else fixLoop less k (fixRound less fix NeedOrd.none)

mutual
/-- **`+inter2-orig`**. -/
def orig (less : Lore) : I2 → I2 → Option NeedOrd
  | I2.mk s fk, I2.mk fs ffk => origLoop less fs fk ffk s
/-- Its trap over the forks of `intr` and of `fix`. -/
def origLoop (less : Lore) (fs : NeedOrd) : List (I2 × I2) → List (I2 × I2) → NeedOrd → Option NeedOrd
  | [], _, acc => some acc
  | _ :: _, [], _ => Option.none
  | (y, n) :: r, (fy, fn) :: fr, acc =>
    (orig less y fy).bind fun oy => (orig less n fn).bind fun on =>
      origLoop less fs r fr (uniOrd acc (msgFix oy on fs less))
end

/-- **`+inter2-collapse`** with fuel. -/
def inter2Collapse (fuel : Nat) (intr : I2) (less : Lore) : Option NeedOrd :=
  (fixLoop less fuel intr).bind fun fix => orig less intr fix

/-- **`+shape-collapse`** before its `+held-out`, with fuel for the fixed point: `(lax-out (inter2-collapse ..) &)`. -/
def shapeCol (fuel : Nat) (laz : Lazy S) (less : Lore) : Option NeedOrd :=
  (l2i laz).bind fun i1 => (i12 less.les i1).bind fun intr => (inter2Collapse fuel intr less).map (laxOut true)

/-! ## The named fuel of the fixed point -/

/-- The depth of a shape. -/
def ordDepth : NeedOrd → Nat
  | NeedOrd.pair p q => max (ordDepth p) (ordDepth q) + 1
  | NeedOrd.both h t => max (ordDepth h) (ordDepth t) + 1
  | NeedOrd.lax h t => max (ordDepth h) (ordDepth t) + 1
  | _ => 0

/-- The most rank of a shape of depth at most `d`, for the rank that `+uni-need-ord` raises whenever it changes a
shape (`rk`, `proofs/Total/ColRank.lean`: a `%lax` gives way to `%this`, and `%this` to a `%both`, so at depth 1 the
longest chain has 7 steps).  With it `fixFuel` is a PROVEN bound of the rounds (`fixLoop_fuel`,
`proofs/Total/ColFix.lean`).  This was `2 + 2 * wB d`, the bound of the order without `%lax`. -/
def wB : Nat → Nat
  | 0 => 1
  | d + 1 => 3 + 4 * wB d

mutual
/-- The number of nodes. -/
def I2.size : I2 → Nat
  | I2.mk _ f => 1 + I2.sizeF f
def I2.sizeF : List (I2 × I2) → Nat
  | [] => 0
  | (y, n) :: r => I2.size y + I2.size n + I2.sizeF r
end

mutual
/-- The greatest depth of a sure. -/
def I2.depth : I2 → Nat
  | I2.mk s f => max (ordDepth s) (I2.depthF f)
def I2.depthF : List (I2 × I2) → Nat
  | [] => 0
  | (y, n) :: r => max (max (I2.depth y) (I2.depth n)) (I2.depthF r)
end

/-- The fuel: the size of the tree times the most weight of a shape at its depth, plus one. -/
def fixFuel (t : I2) : Nat := I2.size t * wB (I2.depth t) + 1

/-- **The rounds the loop of `+inter2-collapse` is given**: `fixFuel` of the first tree, `0` where
`+inter1-to-inter2` crashes (the collapse crashes there at every fuel). -/
def colFuel : Option I2 → Nat
  | some t => fixFuel t
  | Option.none => 0

/-- **`+shape-collapse` before its `+held-out`, to its fixed point**: `shapeCol` at `fixFuel` of its first tree. -/
def shapeColT (laz : Lazy S) (less : Lore) : Option NeedOrd :=
  shapeCol (colFuel ((l2i laz).bind (i12 less.les))) laz less

/-- **`+shape-collapse`**: the shape of `shapeColT`, through `+held-out` under what every call site makes anew
(`fre`). -/
def shapeColH (laz : Lazy S) (less : Lore) (fre : Cape) : Option NeedOrd :=
  (shapeColT laz less).bind fun n => heldOut n fre

end Comp
end SkaModel
end Formalization

import lemmas.Compiler.CompSureOf
import lemmas.Run.Model.Ska.ShapeCol

/-!
# A model of `+shape-collapse` on lazy needs with forks

```hoon
++  shape-collapse
  |=  [laz=need-lazy less=cape]
  ^-  need-ordered
  (inter2-collapse (inter1-to-inter2 (lazy-to-inter1 laz) less) less)
```

The `ord` of the final pass of `+compile-scc-in` (`+collapse-shape`,
`need-ord-alloc-regs (shape-collapse laz.nex less)`).  The Hoon, arm by arm,
and the function of the model that stands for it:

* `+uni-need-ord` (`uniOrd`), `+msg-need-ord` (`msgOrd`, with `msgNone` for
  its calls `(msg none+~ h-double ..)`), `+need-ord-regs` (`ordRegs`),
  `+msg-need-ord-fix-aware` (`msgFix`), `+hed-need-ord`, `+tel-need-ord`
  (`ordHed`, `ordTel`), `hed:ca`, `tel:ca` (`capeHed`, `capeTel`);
* `+meet-sure` (`meetSure`, `meetEnd`): not an arm of `+shape-collapse`; the sweep loop of
  `+compile-scc-in` meets a member's `sur` with the entry of `sure.cache` (`Ska/SccLoop.lean`);
* `$need-inter1`, `$need-inter2`: `I1 S`, `I2`;
* `+lazy-to-inter1` (`l2i`, `l2iForks`, `l2iBonds`): the sure need made
  ordered, each fork's branches converted, then a `+roll` over the bonds
  that unites each bond's sure need into the sure need (`uniOrd` of the
  bond's first), its looks into the looks, and puts its forks before the
  forks so far.  The Hoon's first test (no fork and no bond: `[[ned lok] ~]`)
  gives what the roll gives on no bond, so the model has no such case;
* `+inter1-to-inter2` (`i12`): `+sure-of`'s fold at every node
  (`sureOfS`, the fold of `sureOfStep` over the looks in the order of the
  set's `toList`), its crash on a look at `0` as `none`;
* `+inter2-fix-round` (`fixRound`, `fixKids`, `rollMsg`): the parent's shape
  (`uniOrd` of the parent's and the node's sure) pushed down to the kids,
  then the `+roll` over the new kids of the `msgOrd` of their two sures,
  from that shape;
* the fixed point of `+inter2-collapse` (`fixLoop`): rounds from `intr`
  with the parent `[%none ~]` until a round gives its input back (the
  test `=(new fix)` on nouns, `I2.toNoun`); the model has fuel, `none`
  when it runs out;
* `+inter2-orig` (`orig`, `origLoop`): from `sure.intr`, for each fork and
  the fork of `fix` at the same place, `uniOrd` of the accumulator and
  `msgFix` of the two branches' results with the sure of `fix` at this
  node; the `?>  ?=(^ fixes)` is a `none`;
* the `!@  collapse-check` of `+inter2-collapse` takes `res`: the wing is
  commented out (the check against `+inter2-collapse-nested` does not run);
* `shapeCol fuel laz less`: the whole arm.

On a fork-free, bond-free lazy need it is `+sure-of` of the sure part
(`shapeCol_ofSure`), which is what the model used so far (`sccSur`).  The
`#guard`s at the end check it on the dumps of `tools/hoon/shapecoldump.hoon`.
-/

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

/-- `hed:ca`. -/
def capeHed : Cape → Cape
  | Cape.cell h _ => h
  | c => c

/-- `tel:ca`. -/
def capeTel : Cape → Cape
  | Cape.cell _ t => t
  | c => c

/-! `uniBoth` and `uniOrd` (`+uni-need-ord`) stand in `lemmas/Run/Model/Ska/CompTop.lean` since the relink of
2026-12-15: `+lax-ord` reads them. -/

/-- **`+need-ord-regs`** from the accumulator `acc`: the registers of a
shape, counted until there are more than `max`. -/
def ordRegs (max : Nat) : NeedOrd → Nat → Nat
  | n, acc => if acc > max then acc else
    match n with
    | NeedOrd.none => acc
    | NeedOrd.this => acc + 1
    | NeedOrd.both h t => ordRegs max t (ordRegs max h (acc + 1))
    | NeedOrd.pair p q => ordRegs max q (ordRegs max p acc)
    | NeedOrd.lax h t => ordRegs max t (ordRegs max h (acc + 1))

/-- `+split-max`. -/
def splitMax : Nat := 6

/-- The end of the case of `+msg-need-ord` where one side is `%this` or
`%none` and `less` is a cell: `[%this ~]` when the split has more than
`split-max` registers. -/
def msgCap (res : NeedOrd) : NeedOrd :=
  if ordRegs splitMax res 0 > splitMax then NeedOrd.this else res

/-- **`(msg-need-ord [%none ~] d less)`**.  On a `%lax` it is the `%lax`
(`(uni-need-ord (msg none+~ none+~ less) d)`). -/
def msgNone : NeedOrd → Cape → NeedOrd
  | NeedOrd.none, _ => NeedOrd.none
  | NeedOrd.this, _ => NeedOrd.this
  | NeedOrd.pair p q, Cape.cell lh lt => msgCap (consOrd (msgNone p lh) (msgNone q lt))
  | NeedOrd.lax h t, _ => NeedOrd.lax h t
  | NeedOrd.both h t, Cape.cell lh lt => msgCap (NeedOrd.both (msgNone h lh) (msgNone t lt))
  | _, _ => NeedOrd.this

/-- The case of `+msg-need-ord` where `s` (`single`) is `%this` or `%none`
and `d` (`double`) is a cell or a `%both`. -/
def msgOne (s d : NeedOrd) (less : Cape) : NeedOrd :=
  match less with
  | Cape.cell lh lt =>
    let l := msgNone (ordHed d) lh
    let r := msgNone (ordTel d) lt
    let both := match d with | NeedOrd.both _ _ => true | _ => false
    msgCap (if s = NeedOrd.this || both then NeedOrd.both l r else consOrd l r)
  | _ => NeedOrd.this

/-- **`+msg-need-ord`** (Hoon line 7426).  `%lax` asks for nothing by itself: two of them meet part by part,
and one gives way to what the other branch needs for sure (`(uni-need-ord (msg none+~ b less) a)`, the inner
call being `msgNone`). -/
def msgOrd (a b : NeedOrd) (less : Cape) : NeedOrd :=
  if a = b then a else
  match a, b with
  | NeedOrd.lax h t, NeedOrd.lax h' t' =>
    NeedOrd.lax (msgOrd h h' (capeHed less)) (msgOrd t t' (capeTel less))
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
    NeedOrd.both (msgOrd h h' (capeHed less)) (msgOrd t t' (capeTel less))
  | NeedOrd.both h t, NeedOrd.pair p q =>
    NeedOrd.both (msgOrd h p (capeHed less)) (msgOrd t q (capeTel less))
  | NeedOrd.pair p q, NeedOrd.both h t =>
    NeedOrd.both (msgOrd p h (capeHed less)) (msgOrd q t (capeTel less))
  | NeedOrd.pair p q, NeedOrd.pair p' q' =>
    consOrd (msgOrd p p' (capeHed less)) (msgOrd q q' (capeTel less))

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

/-- **`+msg-need-ord-fix-aware`** (Hoon line 8246): the MSG of `a` and `b` knowing that the
axes of `fix` exist.  The cases of a `%lax` come first, as in `+msg-need-ord`, then a `fix` that is `%this`,
`%none` or `%lax` gives the plain MSG. -/
def msgFix (a b fix : NeedOrd) (less : Cape) : NeedOrd :=
  if a = b then a else
  match a, b with
  | NeedOrd.lax h t, NeedOrd.lax h' t' =>
    NeedOrd.lax (msgFix h h' (ordHed fix) (capeHed less)) (msgFix t t' (ordTel fix) (capeTel less))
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
      (consOrd (msgFix (ordHed a) (ordHed b) fh (capeHed less))
        (msgFix (ordTel a) (ordTel b) ft (capeTel less)))
  | NeedOrd.both fh ft =>
    if a = NeedOrd.none ∧ b = NeedOrd.both fh ft then b else
    if b = NeedOrd.none ∧ a = NeedOrd.both fh ft then a else
    fixEnd (ordWhole a || ordWhole b)
      (consOrd (msgFix (ordHed a) (ordHed b) fh (capeHed less))
        (msgFix (ordTel a) (ordTel b) ft (capeTel less)))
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

/-- **`+ways-to-inter1`** (Hoon line 7821): the tree of forks of a lazy need, from the ways of its entries.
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

/-- **`+lazy-to-inter1`** (Hoon line 7854). -/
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
/-- **`+inter1-to-inter2`** (Hoon line 7888): `+look-ord` at every node, of the looks that the cape does not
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

/-- **`+lax-out`** (Hoon line 7947): a shape with its `%lax` parts decided: the noun whole at `w`, nothing
otherwise. -/
def laxOut (w : Bool) : NeedOrd → NeedOrd
  | NeedOrd.none => NeedOrd.none
  | NeedOrd.this => NeedOrd.this
  | NeedOrd.lax _ _ => if w then NeedOrd.this else NeedOrd.none
  | NeedOrd.pair p q => consOrd (laxOut w p) (laxOut w q)
  | NeedOrd.both h t => uniBoth (laxOut w h) (laxOut w t)

/-- **`+sure-of`** (Hoon line 7939) over any set: `(lax-out sure:(inter1-to-inter2 [sur ~] less) |)`. -/
def sureOfS (ned : NeedOrd) (lok : S) (less : Cape) : Option NeedOrd :=
  (i12 less (I1.mk ned lok [])).map fun i => laxOut false i.sure

/-! ## `+inter2-collapse` -/

/-- The `+roll` of `+inter2-fix-round` over the new kids, from `p`. -/
def rollMsg (less : Cape) (kids : List (I2 × I2)) (p : NeedOrd) : NeedOrd :=
  kids.foldl (fun acc yn => uniOrd acc (msgOrd yn.1.sure yn.2.sure less)) p

mutual
/-- **`+inter2-fix-round`** at a node, the parent's shape coming in as
`parent`. -/
def fixRound (less : Cape) : I2 → NeedOrd → I2
  | I2.mk s fk, parent =>
    I2.mk (rollMsg less (fixKids less fk (uniOrd parent s)) (uniOrd parent s))
      (fixKids less fk (uniOrd parent s))
/-- Its `+turn` over the forks. -/
def fixKids (less : Cape) : List (I2 × I2) → NeedOrd → List (I2 × I2)
  | [], _ => []
  | (y, n) :: r, p => (fixRound less y p, fixRound less n p) :: fixKids less r p
end

/-- **The fixed point of `+inter2-collapse`** with fuel: rounds from the
parent `[%none ~]` until a round gives its input back. -/
def fixLoop (less : Cape) : Nat → I2 → Option I2
  | 0, _ => Option.none
  | k + 1, fix =>
    if (fixRound less fix NeedOrd.none).toNoun = fix.toNoun then some (fixRound less fix NeedOrd.none)
    else fixLoop less k (fixRound less fix NeedOrd.none)

mutual
/-- **`+inter2-orig`**. -/
def orig (less : Cape) : I2 → I2 → Option NeedOrd
  | I2.mk s fk, I2.mk fs ffk => origLoop less fs fk ffk s
/-- Its trap over the forks of `intr` and of `fix`. -/
def origLoop (less : Cape) (fs : NeedOrd) : List (I2 × I2) → List (I2 × I2) → NeedOrd → Option NeedOrd
  | [], _, acc => some acc
  | _ :: _, [], _ => Option.none
  | (y, n) :: r, (fy, fn) :: fr, acc =>
    (orig less y fy).bind fun oy => (orig less n fn).bind fun on =>
      origLoop less fs r fr (uniOrd acc (msgFix oy on fs less))
end

/-- **`+inter2-collapse`** with fuel. -/
def inter2Collapse (fuel : Nat) (intr : I2) (less : Cape) : Option NeedOrd :=
  (fixLoop less fuel intr).bind fun fix => orig less intr fix

/-- **`+shape-collapse`** (Hoon line 8111) with fuel for its fixed point. -/
def shapeCol (fuel : Nat) (laz : Lazy S) (less : Cape) : Option NeedOrd :=
  (l2i laz).bind fun i1 => (i12 less i1).bind fun intr => (inter2Collapse fuel intr less).map (laxOut true)

end Comp
end SkaModel
end Formalization

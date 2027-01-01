import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.AxeIn

/-! # `+coerce-lazy` and `+coerce-sure`

The model of the arms `+coerce-lazy`, `+coerce-sure`, `+whole-pre`, `+whole-need`, `+lax-open` and `+uses-up`
of `desk/lib/nock-compilation.hoon`, on the base of the tree that builds: the state is `GenSf` (the blocks with
`soft.gen` and `sofp.gen`), the lazy need is `Lazy`, `+sure-require-look`, `+kern-need`, `+add-ops`, `+soft-sane` and
`+soft-ask` are the models of `CompModel.lean`, `CompTop.lean` and `CollapseSpecSoft.lean`.

Three points of the Hoon to know:
* variant A: the `%lax` needs of the entry that a kept look goes into, at a place down to which the function's
  need is plain cells, are opened by `+lax-open` BEFORE `+sure-require-look` (`laxOpen`; the look then goes into
  the part, and `sure-loop` does not meet a cell with no whole register above it, the old crash at
  `?>  ?=(^ up)`);
* variant 2: at a soft label a `%both` part of the function's need against a cell or a `%both` asks ONCE from its
  whole register when a part below would read `.up` (`usesUp`): two parts asked through one register made two
  nouns for one node of the callee's subject, the old crash of `+soft-emit`;
* a noun that came in parts alone (`+held-out`) and that the target wants whole is consed first (`+whole-pre`,
  `wholePre`): each cell of it gets a new register and one `%con`, inner cells first (`+whole-need`,
  `wholeNeed`), and `sure-loop` then runs on the need with those registers (`bot`).  The conses (`kon`) go in
  front of all that is emitted for this need.  At a soft label `+coerce-sure` puts them to the front of the
  head block of its call.  At a block it hands them back with the need that has the consed registers, and
  `+coerce-lazy` puts them to the front of the block (`konAdd`): those of an entry at once, those of the block
  of the sure need AFTER the walk over the entries, so that they are in front of whatever an entry put into
  that block.  `+coerce-lazy` hands the need that the block of the sure need produced to every entry.

Crash sites (each is `none` here, at the same place):
* `+axe-in-less-cape` and `+axe-in-need` (`AxeIn.lean`): the axis 0, read by `coerceLok`; `%lax-in-a-shape`.
* `+whole-need`: `%whole-need-none`, `%lax-in-a-shape`, and `%whole-need-top` (the two halves of a consed cell
  each have a register for their noun).  `+whole-pre` has no crash site of its own.
* `+coerce-sure`: `?>  |(?=(~ sof) (soft-sane o sur))`; `?>  |(?=(~ sof) =(~ lop))`;
  `%lax-in-a-shape`; `?>  ?=(^ up)`; `?<  =(r.ned r.ned-target)` (twice); the `got:by` of
  `+add-ops` at each `add-ops`; `head:(~(got by soft.gen) o.u.sof)` where the conses go to the head of a soft
  call; and the sites of the arms it calls (`+sure-require-look`, `+kern-need`,
  `+soft-ask`, `+soft-sane`, `+lax-parts`, `+lax-whole`), which are in their models.  `+lax-open` and `+uses-up`
  have no crash site. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## `+coerce-sure`, `+coerce-lazy` -/

/-- The looks of `+coerce-sure` (`%+  roll  (looks lok.sur)`): those not known to be there from the
bell's cape, nor from the input need. -/
def coerceLok (lok : S) (less : Cape) (ned : Need) : Option S :=
  (looks lok).foldl (fun acc axe => acc.bind fun s =>
    (axeInLessCape axe less).bind fun inLess =>
      if inLess then some s else
      if axe = 0 then Option.none else
      (axeInNeedL axe ned).map fun inNed => if inNed then s else HoonSet.put s axe) (some HoonSet.empty)

/-- One look of `+lax-open` (its trap): on the way of the look `axe`, the `%lax` needs of the
target `t` are met by their parts (`+lax-parts`, the ops in front of `lop`) while the function's need is plain
cells.  A `%lax` that is opened is the cell of its halves (`[h.t t.t]`, not `+cons-need`), which the same trap
then goes into. -/
def laxOpenPath : Need → Need → Nat → List Pole → Need × List Pole
  | Need.pair p q, Need.lax g r h t, axe, lop =>
      if axe ≤ 1 then (Need.lax g r h t, lop) else
      if cap axe = 2 then
        let kl := laxOpenPath p h (mas axe) (laxPartsOps g r ++ lop)
        (consNeed kl.1 t, kl.2)
      else
        let kl := laxOpenPath q t (mas axe) (laxPartsOps g r ++ lop)
        (consNeed h kl.1, kl.2)
  | Need.pair p q, Need.pair tp tq, axe, lop =>
      if axe ≤ 1 then (Need.pair tp tq, lop) else
      if cap axe = 2 then
        let kl := laxOpenPath p tp (mas axe) lop
        (consNeed kl.1 tq, kl.2)
      else
        let kl := laxOpenPath q tq (mas axe) lop
        (consNeed tp kl.1, kl.2)
  | _, tgt, _, lop => (tgt, lop)

/-- **`+lax-open`**: the fold `%+  roll  (looks lok)` over the kept looks (the caller hands `looks lok`), from the need `tgt` of the
entry and no op. -/
def laxOpen (ned tgt : Need) (lok : List Nat) : Need × List Pole :=
  lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) (tgt, [])

/-- **`+uses-up`**: `sure-loop` on the part `ned` of the function's need, against the target,
reads the `.up` it is entered with: a part with nothing against a need, or cells against a noun that
is wanted whole. -/
def usesUp : Need → Need → Bool
  | Need.none, tgt => if tgt = Need.none then false else true
  | Need.pair p q, tgt =>
      match tgt with
      | Need.none => false
      | Need.lax _ _ th tt => usesUp p th || usesUp q tt
      | Need.pair tp tq => usesUp p tp || usesUp q tq
      | _ => true
  | _, _ => false

/-- The test of the two `%both` branches of `sure-loop`: a soft label, and a half that would
read `.up`. -/
def askWhole (sof : Option SoftPart) (h t tp tq : Need) : Bool :=
  sof.isSome && (usesUp h tp || usesUp t tq)

/-- `down` of `sure-loop` with the axis `pos` of the register in the subject. -/
def upDownS (up : Option (Nat × Nat × Nat)) (a : Nat) : Option (Nat × Nat × Nat) :=
  up.map fun u => (u.1, Hoon.pegF u.2.1 a, u.2.2)

/-- `x ?~(sof 1 (peg x a))` of `sure-loop`: the axis in the subject of the part of the input need, kept only
at a soft label. -/
def xDown (sof : Option SoftPart) (x a : Nat) : Nat :=
  match sof with
  | Option.none => 1
  | some _ => Hoon.pegF x a

/-- `sure-loop` at a `%none` part of the input need: at a soft label `+soft-ask` of the register of `.up` with
its axis `pos`. -/
def sureNoneS (o : Nat) (sof : Option SoftPart) (up : Option (Nat × Nat × Nat)) (tgt : Need) : CMS Map Unit :=
  if tgt = Need.none then pure () else
  match up with
  | Option.none => crashS
  | some (r, a, pos) =>
    match sof with
    | some _ => softAsk o r (fromPath tgt a) pos
    | Option.none => liftS (do let ops ← kernNeed r (fromPath tgt a); addOps o ops)

/-- The loop `sure-loop` of `+coerce-sure`: `o` the block of the need, `blk` the block the moves go
to (the block of the call at a soft label), `sof` the part of the label.  `.up` is `[r axe pos]`, `x` the axis of the
input need in the subject.  In the two `%both` branches against a cell and against a `%both` the whole register is
asked for once when `askWhole`; against a `%both` the assertion on the registers comes first and the move of the whole
is left to the ask (`+soft-cut`). -/
def sureLoopS (o blk : Nat) (sof : Option SoftPart) :
    Option (Nat × Nat × Nat) → Nat → Need → Need → CMS Map Unit
  | up, _, Need.none, tgt => sureNoneS o sof up tgt
  | _, _, Need.lax _ _ _ _, _ => crashS
  | _, x, Need.this r, tgt =>
      match sof with
      | some _ => softAsk o r tgt x
      | Option.none => liftS (do let ops ← kernNeed r tgt; addOps o ops)
  | up, x, Need.pair p q, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.lax g r th tt => do
          liftS (addOps blk (laxPartsOps g r))
          sureLoopS o blk sof (upDownS up 2) (xDown sof x 2) p th
          sureLoopS o blk sof (upDownS up 3) (xDown sof x 3) q tt
      | Need.pair tp tq => do
          sureLoopS o blk sof (upDownS up 2) (xDown sof x 2) p tp
          sureLoopS o blk sof (upDownS up 3) (xDown sof x 3) q tq
      | _ => sureNoneS o sof up tgt
  | _, x, Need.both r h t, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.this d => if r = d then crashS else liftS (addOps blk [Pole.mov r d])
      | Need.lax g d th tt => liftS (addOps blk (laxWholeOps r g d th tt))
      | Need.pair tp tq =>
          if askWhole sof h t tp tq then softAsk o r (Need.pair tp tq) x else do
          sureLoopS o blk sof (some (r, 2, x)) (xDown sof x 2) h tp
          sureLoopS o blk sof (some (r, 3, x)) (xDown sof x 3) t tq
      | Need.both d th tt =>
          if r = d then crashS else
          if askWhole sof h t th tt then softAsk o r (Need.both d th tt) x else do
            liftS (addOps blk [Pole.mov r d])
            sureLoopS o blk sof (some (r, 2, x)) (xDown sof x 2) h th
            sureLoopS o blk sof (some (r, 3, x)) (xDown sof x 3) t tt

/-- `top` of `+whole-need`: the register of a need that has its noun whole (`%whole-need-top` is `none`). -/
def needTop : Need → Option Nat
  | Need.this r => some r
  | Need.both r _ _ => some r
  | _ => Option.none

/-- **`+whole-need`**: a need that has its noun in parts alone, with a register for the noun and for each cell
of it, and the conses that fill them, inner first.  A part with nothing can't be consed (`%whole-need-none`),
and a shape holds no `%lax`. -/
def wholeNeed : Need → CM Map (Need × List Pole)
  | Need.none => crashM
  | Need.lax _ _ _ _ => crashM
  | Need.this r => pure (Need.this r, [])
  | Need.both r h t => pure (Need.both r h t, [])
  | Need.pair p q => do
      let (h, a) ← wholeNeed p
      let (t, b) ← wholeNeed q
      let w ← re
      match needTop h, needTop t with
      | some rh, some rt => pure (Need.both w h t, a ++ b ++ [Pole.con rh rt w])
      | _, _ => crashM

/-- **`+whole-pre`**: the need `ned` of the subject, for a block whose target is `tar`: where the target wants
whole a noun that `ned` has in parts alone, with no whole register above, the noun is consed of its parts (the
conses are put behind `kon`) and is there whole and in parts.  Follows `sure-loop` as far as that loop has no
register above: below a `%both` (and at a `%this`, a `%none`, a `%lax`) the need stays as it is. -/
def wholePre : Need → Need → List Pole → CM Map (Need × List Pole)
  | Need.pair p q, tar, kon =>
      match tar with
      | Need.none => pure (Need.pair p q, kon)
      | Need.lax _ _ th tt => do
          let (h, kon1) ← wholePre p th kon
          let (t, kon2) ← wholePre q tt kon1
          pure (Need.pair h t, kon2)
      | Need.pair tp tq => do
          let (h, kon1) ← wholePre p tp kon
          let (t, kon2) ← wholePre q tq kon1
          pure (Need.pair h t, kon2)
      | _ => do
          let (bot, ops) ← wholeNeed (Need.pair p q)
          pure (bot, kon ++ ops)
  | ned, _, kon => pure (ned, kon)

/-- The end of `+coerce-sure`: where the conses `kon` of `+whole-pre` go, and what is produced.  With no cons,
or dropping, nothing is emitted and the need is the one the arm was given (`top`), with no cons to place.  At
a block the need with the consed registers (`bot`) and the conses are produced, for `+coerce-lazy` to place;
at a soft label the conses go to the front of the head block of its call
(`head:(~(got by soft.gen) o.u.sof)`) and the need is `top`. -/
def coerceKon (sof : Option SoftPart) (top bot : Need) (kon : List Pole) : CMS Map (Need × List Pole) := do
  let s ← get
  if kon.isEmpty || s.g.drop then pure (top, []) else
  match sof with
  | Option.none => pure (bot, kon)
  | some p => do
      let h ← softHead p.o
      liftS (addOps h kon)
      pure (top, [])

/-- `?~(kon gen (add-ops o kon))` of `+coerce-lazy`: the conses that `+coerce-sure` handed back go to the front
of the block.  With no cons the block is not read (a soft label has none). -/
def konAdd (o : Nat) (kon : List Pole) : CMS Map Unit :=
  if kon.isEmpty then pure () else liftS (addOps o kon)

/-- **`+coerce-sure`** reading `sofp.gen`: the sure need `sur` of the subject in block `o`,
met from the registers `ned` that the function is entered with.  The kept looks first (`coerceLok`), then the
`%lax` needs they go into are opened (`laxOpen`), then `+sure-require-look` on the opened need; the ops of the
opening come before those of the looks.  Then `+whole-pre` conses what the target wants whole and the function
has in parts alone, `sure-loop` runs on the need with the consed registers, and the conses are placed or handed
back (`coerceKon`).  At a soft label the entry is sane (`+soft-sane`), there is no op (no
look is fetched and nothing is opened), the moves go to the block of the call and each register is asked for
(`+soft-ask`) at its axis in the subject.  Produces the need with the nouns that were consed and the conses, if
they are to be put into `o`. -/
def coerceLazyS (ned : Need) (o : Nat) (sur : Sure S) (less : Cape) : CMS Map (Need × List Pole) := do
  let sof ← sofpGet o
  let sane ← (match sof with
    | Option.none => pure true
    | some _ => softSane o sur : CMS Map Bool)
  if !sane then crashS else do
  let blk := match sof with
    | Option.none => o
    | some p => p.o
  let lok ← liftS (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM Map S)
  let (opn, pre) := laxOpen ned sur.ned (looks lok)
  let (tgt, lop) ← liftS (sureRequireLook ⟨opn, lok⟩)
  let lop := pre ++ lop
  if sof.isSome && !lop.isEmpty then crashS else do
  liftS (addOps blk lop)
  let (bot, kon) ← liftS (wholePre ned tgt [])
  sureLoopS o blk sof Option.none 1 bot tgt
  coerceKon sof ned bot kon

/-- The gate of the walk of `+coerce-lazy` over the entries: `+coerce-sure`, and the conses it handed back
to the front of the block of the entry; the need it produced is dropped. -/
def coerceEntS (ned : Need) (less : Cape) (o : Nat) (sur : Sure S) : CMS Map Unit := do
  let (_, kon) ← coerceLazyS ned o sur less
  konAdd o kon

/-- **`+coerce-lazy`** reading `sofp.gen`: the sure need at the block of the `next`, then
each entry at its block, in the order of the list, from the need that the block of the sure need produced
(what that block conses is there for every entry; what an entry conses is its own), and last the conses of the
block of the sure need to its front. -/
def coerceLazyLS (ned : Need) (less : Cape) (o : Nat) (laz : Lazy S) : CMS Map Unit := do
  let (ned1, kon) ← coerceLazyS ned o laz.sure less
  walkEntsS (coerceEntS ned1 less) laz.ents
  konAdd o kon

end Comp
end SkaModel
end Formalization

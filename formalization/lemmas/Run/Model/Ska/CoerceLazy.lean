import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.AxeIn

/-! # `+coerce-lazy` and `+coerce-sure` (track MOD, 2026-12-17; the Hoon round of 2026-12-20, track RL2)

The model of the arms `+coerce-lazy` (Hoon line 6879), `+coerce-sure` (6891), `+lax-open` (6225) and `+uses-up`
(7062) of `desk/lib/nock-compilation.hoon`, on the base of the tree that builds: the state is
`GenSf` (the blocks with `soft.gen` and `sofp.gen`), the lazy need is `Lazy`, `+sure-require-look`, `+kern-need`,
`+add-ops`, `+soft-sane` and `+soft-ask` are the models of `CompModel.lean`, `CompTop.lean` and
`CollapseSpecSoft.lean`.  The text was `lemmas/Ska/CompTop.lean` and `lemmas/Ska/SccLoopSoftFin.lean` (behind the old
chain, which does not build); it was read against the Hoon again, arm by arm.

The round of 2026-12-20 changed two things here (both approved by the author):
* variant A: the `%lax` needs of the entry that a kept look goes into, at a place down to which the function's
  need is plain cells, are opened by `+lax-open` BEFORE `+sure-require-look` (`laxOpen`; the look then goes into
  the part, and `sure-loop` does not meet a cell with no whole register above it, the old crash at
  `?>  ?=(^ up)`);
* variant 2: at a soft label a `%both` part of the function's need against a cell or a `%both` asks ONCE from its
  whole register when a part below would read `.up` (`usesUp`): two parts asked through one register made two
  nouns for one node of the callee's subject, the old crash of `+soft-emit`.

Crash sites (each is `none` here, at the same place):
* `+axe-in-less-cape` and `+axe-in-need` (`AxeIn.lean`): the axis 0, read by `coerceLok`; `%lax-in-a-shape`.
* `+coerce-sure`: `?>  |(?=(~ sof) (soft-sane o sur))` (6898); `?>  |(?=(~ sof) =(~ lop))` (6925);
  `%lax-in-a-shape` (6936); `?>  ?=(^ up)` (6939); `?<  =(r.ned r.ned-target)` (6997, 7030); the `got:by` of
  `+add-ops` at each `add-ops`; and the sites of the arms it calls (`+sure-require-look`, `+kern-need`,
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

/-- The looks of `+coerce-sure` (Hoon line 6905, `%+  roll  (looks lok.sur)`): those not known to be there from the
bell's cape, nor from the input need. -/
def coerceLok (lok : S) (less : Cape) (ned : Need) : Option S :=
  (looks lok).foldl (fun acc axe => acc.bind fun s =>
    (axeInLessCape axe less).bind fun inLess =>
      if inLess then some s else
      if axe = 0 then Option.none else
      (axeInNeedL axe ned).map fun inNed => if inNed then s else HoonSet.put s axe) (some HoonSet.empty)

/-- One look of `+lax-open` (the trap of Hoon line 6230): on the way of the look `axe`, the `%lax` needs of the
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

/-- **`+lax-open`** (Hoon line 6225): the fold `%+  roll  (looks lok)` over the kept looks (the caller hands `looks lok`), from the need `tgt` of the
entry and no op. -/
def laxOpen (ned tgt : Need) (lok : List Nat) : Need × List Pole :=
  lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) (tgt, [])

/-- **`+uses-up`** (Hoon line 7062): `sure-loop` on the part `ned` of the function's need, against the target,
reads the `.up` it is entered with: a part with nothing against a need (Hoon 6938), or cells against a noun that
is wanted whole (6978). -/
def usesUp : Need → Need → Bool
  | Need.none, tgt => if tgt = Need.none then false else true
  | Need.pair p q, tgt =>
      match tgt with
      | Need.none => false
      | Need.lax _ _ th tt => usesUp p th || usesUp q tt
      | Need.pair tp tq => usesUp p tp || usesUp q tq
      | _ => true
  | _, _ => false

/-- The test of the two `%both` branches of `sure-loop` (Hoon 7009, 7035): a soft label, and a half that would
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

/-- The loop `sure-loop` of `+coerce-sure` (Hoon line 6927): `o` the block of the need, `blk` the block the
moves go to (the block of the call at a soft label), `sof` the part of the label.  `.up` is
`[r axe pos]`, `x` the axis of the input need in the subject.  In the two `%both` branches against a cell and
against a `%both` the whole register is asked for once when `askWhole` (the round of 2026-12-20); against a
`%both` the assertion on the registers comes first and the move of the whole is left to the ask (`+soft-cut`). -/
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

/-- **`+coerce-sure`** (Hoon line 6891) reading `sofp.gen`: the sure need `sur` of the subject in block `o`,
met from the registers `ned` that the function is entered with.  The kept looks first (`coerceLok`), then the
`%lax` needs they go into are opened (`laxOpen`), then `+sure-require-look` on the opened need; the ops of the
opening come before those of the looks.  At a soft label the entry is sane (`+soft-sane`), there is no op (no
look is fetched and nothing is opened), the moves go to the block of the call and each register is asked for
(`+soft-ask`) at its axis in the subject. -/
def coerceLazyS (ned : Need) (o : Nat) (sur : Sure S) (less : Cape) : CMS Map Unit := do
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
  sureLoopS o blk sof Option.none 1 ned tgt

/-- **`+coerce-lazy`** (Hoon line 6879) reading `sofp.gen`: the sure need at the block of the `next`, then
each entry at its block, in the order of the list. -/
def coerceLazyLS (ned : Need) (less : Cape) (o : Nat) (laz : Lazy S) : CMS Map Unit := do
  coerceLazyS ned o laz.sure less
  walkEntsS (fun o s => coerceLazyS ned o s less) laz.ents

end Comp
end SkaModel
end Formalization

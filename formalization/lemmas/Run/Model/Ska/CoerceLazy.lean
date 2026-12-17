import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.AxeIn

/-! # `+coerce-lazy` and `+coerce-sure` (track MOD, 2026-12-17)

The model of the arms `+coerce-lazy` (Hoon line 6778) and `+coerce-sure` (6790) of `desk/lib/nock-compilation.hoon`,
on the base of the tree that builds: the state is
`GenSf` (the blocks with `soft.gen` and `sofp.gen`), the lazy need is `Lazy`, `+sure-require-look`, `+kern-need`,
`+add-ops`, `+soft-sane` and `+soft-ask` are the models of `CompModel.lean`, `CompTop.lean` and
`CollapseSpecSoft.lean`.  The text was `lemmas/Ska/CompTop.lean` and `lemmas/Ska/SccLoopSoftFin.lean` (behind the old
chain, which does not build); it was read against the Hoon again, arm by arm.

Crash sites (each is `none` here, at the same place):
* `+axe-in-less-cape` and `+axe-in-need` (`AxeIn.lean`): the axis 0, read by `coerceLok`; `%lax-in-a-shape`.
* `+coerce-sure`: `?>  |(?=(~ sof) (soft-sane o sur))` (6797); `?>  |(?=(~ sof) =(~ lop))` (6820); `%lax-in-a-shape`
  (6831); `?>  ?=(^ up)` (6834); `?<  =(r.ned r.ned-target)` (6892, 6914); the `got:by` of `+add-ops` (6531) at each
  `add-ops`; and the sites of the arms it calls (`+sure-require-look`, `+kern-need`, `+soft-ask`, `+soft-sane`,
  `+lax-parts`, `+lax-whole`), which are in their models. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## `+coerce-sure`, `+coerce-lazy` -/

/-- The looks of `+coerce-sure` (Hoon line 6804): those not known to be there from the
bell's cape, nor from the input need. -/
def coerceLok (lok : S) (less : Cape) (ned : Need) : Option S :=
  (HoonSet.toList lok).foldl (fun acc axe => acc.bind fun s =>
    (axeInLessCape axe less).bind fun inLess =>
      if inLess then some s else
      if axe = 0 then Option.none else
      (axeInNeedL axe ned).map fun inNed => if inNed then s else HoonSet.put s axe) (some HoonSet.empty)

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

/-- The loop `sure-loop` of `+coerce-sure` (Hoon line 6822): `o` the block of the need, `blk` the block the
moves go to (the block of the call at a soft label), `sof` the part of the label.  `.up` is
`[r axe pos]`, `x` the axis of the input need in the subject. -/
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
      | Need.pair tp tq => do
          sureLoopS o blk sof (some (r, 2, x)) (xDown sof x 2) h tp
          sureLoopS o blk sof (some (r, 3, x)) (xDown sof x 3) t tq
      | Need.both d th tt =>
          if r = d then crashS else do
            liftS (addOps blk [Pole.mov r d])
            sureLoopS o blk sof (some (r, 2, x)) (xDown sof x 2) h th
            sureLoopS o blk sof (some (r, 3, x)) (xDown sof x 3) t tt

/-- **`+coerce-sure`** (Hoon line 6790) reading `sofp.gen`: the sure need `sur` of the subject in block `o`,
met from the registers `ned` that the function is entered with.  At a soft label the entry is sane
(`+soft-sane`), no look is fetched, the moves go to the block of the call and each register is asked for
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
  let (tgt, lop) ← liftS (sureRequireLook ⟨sur.ned, lok⟩)
  if sof.isSome && !lop.isEmpty then crashS else do
  liftS (addOps blk lop)
  sureLoopS o blk sof Option.none 1 ned tgt

/-- **`+coerce-lazy`** (Hoon line 6778) reading `sofp.gen`: the sure need at the block of the `next`, then
each entry at its block, in the order of the list. -/
def coerceLazyLS (ned : Need) (less : Cape) (o : Nat) (laz : Lazy S) : CMS Map Unit := do
  coerceLazyS ned o laz.sure less
  walkEntsS (fun o s => coerceLazyS ned o s less) laz.ents

end Comp
end SkaModel
end Formalization

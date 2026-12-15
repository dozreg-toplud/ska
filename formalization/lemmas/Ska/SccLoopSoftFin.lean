import lemmas.Ska.SccLoopSoft
import lemmas.Ska.CompLazyFinal
import lemmas.Run.Model.Ska.SccLoopSoftFin

/-! # `finish` with soft calls (README Gaps 21.16)

`finish` (line 3560) runs `+coerce-lazy`, then `+soft-done`, `+add-ops` of the baked registers
and `+to-straight`.  With soft calls two of these read `soft.gen`:

* `+coerce-lazy` (line 6805): at a `%this` of the input need in a soft block (the bond block
  `o'` of `+soft-bond`) it calls `+soft-ask`, which records `[src ned]` in `req` instead of
  emitting the ops of `+kern-need`.  On the corpus this is what fills `req`: after the run
  `req` is empty in all 6 soft compiles, after `+coerce-lazy` it has 3 entries in each.
* `+soft-done` (line 5292) folds `+soft-emit` over `~(tap by soft.gen)` (`?: dropping gen`).

`+soft-emit` (line 5317) returns `gen` on an empty `req`.  Otherwise it cuts each requirement
`[src ned]` (`+soft-cut`, under the places `+soft-axes` gives the registers of the callee's
need): a part of the callee's subject is handed on (`tops`), a fetch that is the function's own
or that the callee reads first thing is emitted with a crash (`ops`); the parts under a `tops`
entry whose need is a cell or `%both` are tried at run time (`tries`).

**What the code of a soft call does at run time.**  The fetches of the subject formula's own
parts, and of the parts the callee reads first thing (`+sure-at`), are emitted in the head
block of the bond with `%cel`/`%hed`/`%tal` and crash on an atom, as the callee itself would.
The other parts are tried: if one is not a cell where the callee takes it apart, the callee's
subject is rebuilt from what there is (`+soft-cons`) and its subject version is called
(`%jsp`/`%csl`), else the call goes on to the n-ary version.  A part the callee takes whole
(need `%this`) is only moved into the callee's register, so neither crashes nor is tried.

**The model here covers `+soft-emit` without tries** (`softEmitT`): every requirement has a
need `%none` or `%this` (no `+soft-cut` of a cell, so no `+sure-at`, no `+soft-try`, no
`+soft-cons`, no `+soft-free`); then the code is `(emir head.s ~ ops fin.hed)`: the head block
of the bond gets the moves.  Any other requirement gives `none` (not modelled).  This is the
case of all 6 soft compiles of the corpus (`SccLoopSoftFinCheck.lean`). -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## `+coerce-lazy` with soft calls -/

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

/-- The loop `sure-loop` of `+coerce-sure` (Hoon line 6821): `o` the block of the need, `blk` the block the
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

/-- **`+coerce-sure`** (Hoon line 6789) reading `sofp.gen`: the sure need `sur` of the subject in block `o`,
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

/-- **`+coerce-lazy`** (Hoon line 6777) reading `sofp.gen`: the sure need at the block of the `next`, then
each entry at its block, in the order of the list. -/
def coerceLazyLS (ned : Need) (less : Cape) (o : Nat) (laz : Lazy S) : CMS Map Unit := do
  coerceLazyS ned o laz.sure less
  walkEntsS (fun o s => coerceLazyS ned o s less) laz.ents

end Comp
end SkaModel
end Formalization

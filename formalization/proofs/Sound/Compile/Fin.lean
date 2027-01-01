import proofs.Sound.Run.RunSoftEmit
import proofs.Model.Ska.Member
import proofs.Sound.Interpreter.Interp

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (FIN): the code that a compiled function really gets

The laws of `proofs/Sound/Run` speak of the code of `+run` closed by `+soft-done`, run as
BLOCK code by `Run` (`runFrom`, `proofs/Sound/Run/Run.lean`) under the requests of the need that `+run` hands back.  The
function in the code table is not that code.  `member` of `+compile-scc-in` (the model `memberDone`,
`proofs/Model/Ska/Member.lean`) goes on: `+coerce-lazy` (BEFORE `+soft-done`), `+soft-done`, the load of the baked
registers, `+coerce-soft` at a pessimized shape, `+to-straight` with `+chase`.  And the code table is run by another
definition: `execEntry` / `execBlob` (`proofs/Sound/Interpreter/Interp.lean`), which is what `ContractFwdAt`, `ContractBwd`, `callBody`
and `topBody` (`proofs/Sound/Interpreter/Contract.lean`), hence `Sound` and `Ska.Full`, read.  (FIN) is stated on
THAT one.

This file holds statements only:

1. `FinAt`: (FIN) at one straight.  The straight code, entered at its block 0 on the split of a subject by its need,
   gives what Nock gives on that subject, up to the content of mean frames.
2. The laws of the pieces, each a predicate of the states it is about, in the Hoon's order backwards from the
   straight: `StraightLaw` (`+to-straight` with `+chase`), `BakeLaw` (the `%imm` ops of the baked registers with
   `+bake-need`), and `SoftLaw` (`+coerce-soft`).

The composition is `FinCompose.lean`. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- The world of a function that is entered from outside: an oracle with its state and the caller's trace, an
empty store, no other frame. -/
def World.enter (O : Oracle σ) (st : σ) (trace : Trace) : World σ := ⟨O, st, HoonMap.empty, [], trace⟩

/-- **(FIN) at one straight, the oracle by fuel.**  The hypothesis on the oracle is
`OracleAt O code need fuel 1`: the oracle is asked to be right only on the calls by arguments that the reference runs with less than
`fuel`, and on the calls by subject that it runs with `fuel` or less (the fall of `+coerce-soft` calls the bell itself
by subject on the subject of the run: `slackOf false` = 1).  The second hypothesis on the oracle is
`OracleRetsAt O gul rets`: behind a call of a callee that the table `rets` gives a shape, the oracle's reader of
shapes gives that shape (the code takes the product of such a call apart). -/
def FinAt (need : Bell → Option NeedOrd) (rets : Bell → Option Rets) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun) (fuel : Nat),
    OracleAt (gul := gul) O code need fuel 1 → OracleRetsAt O gul rets →
    Fits (gul := gul) code nm subj → SkaModel.Fits b.less subj →
    (nommF libT gul code fuel trace subj nm).isSome = true →
    split str.need subj = some vals →
    blur ((execEntry libT O st str vals trace gul).map (·.1)) = blur (nommF libT gul code fuel trace subj nm)

/-- **(STRAIGHT), the law of `+to-straight` with `+chase`**: the straight `str` made of the blocks of `g` for the
entry need `ned` and the block `o` has the shape of `ned` as its need, and, entered at block 0 on the split of a
subject, does what the block code of `g` (every proxy read as its `def`) does from the block `o` on the store that
holds the parts of the subject in the registers of `ned`.  An EQUALITY: results, traces and oracle states. -/
def StraightLaw (g : Gen TM) (ned : Need) (o : Nat) (str : Straight TM) : Prop :=
  str.need = needToOrd ned ∧
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (scry subj : Noun) (vals : List Noun) (m : Regs),
    split (needToOrd ned) subj = some vals → fillNeed whole ned subj HoonMap.empty = some m →
    execEntry libT O st str vals trace scry = runFrom O (unpM g) [] scry st m trace (jmp0 o)

/-- **(BAKE), the law of the `%imm` ops of the baked registers**: `nedF` is `ned-final`, `bak` what `+bake-need`
makes of it under the sock `less`, `g` the blocks before the load and `g'` after it.  On a subject that the sock
fits and that has the parts of `ned.bak`: it has the parts of `ned-final` too (what was baked is in every subject
that fits), and the code with the loads, from the store of the parts by `ned.bak`, does what the code without
them does from the store of the parts by `ned-final`. -/
def BakeLaw (less : Sock) (nedF : Need) (bak : Need × List (Nat × Noun)) (o : Nat) (g g' : Gen TM) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (scry subj : Noun) (mB : Regs),
    SkaModel.Fits less subj → fillNeed whole bak.1 subj HoonMap.empty = some mB →
    ∃ mF, fillNeed whole nedF subj HoonMap.empty = some mF ∧
      runFrom O (unpM g') [] scry st mB trace (jmp0 o) = runFrom O (unpM g) [] scry st mF trace (jmp0 o)

/-- **(SOFT), the law of `+coerce-soft`** at a pessimized shape: `g` the blocks and `ned` the entry need of the code
(`ned.bak`) at its block `o`, `nd` the entry need by the pessimized shape and `first` its block in `g'`.  On a subject
with the parts of `nd` and an oracle that answers a call of the bell itself by subject as `fall` says: the code of
`g'` from `first` on the store of the parts by `nd` does what the code of `g` does from `o` on the store of the parts
by `ned` when the subject has them, and is the fall (the bell called by subject on a subject with the same parts at
the pessimized shape) when it has not.  The subject of the fall is said to be a `Reb` of the subject of the run (what
`+soft-cons` rebuilds of it: `Reb.sameOn`, `Reb.fits`), which is what the clause `soft` of `OracleAt` asks; before,
`sameOn` only.

`mine` is the shape by which the function returns its product (`mine.gen`).  The subject version returns one noun, so
at a shape with a pair the block of `+soft-back` calls it, takes its product apart (`+conv`) and returns the parts:
the fall is the answer of that call through `fitRet mine` (`Sound/Run/RunSoft.lean`), which is the answer itself
unless the product has not the pairs of `mine`, and then a crash with the trace there.  At the shape `~` the block
jumps to the subject version and `fitRet` is the identity (`fitRet_one`, by `rfl`).  The law is over EVERY oracle,
so it cannot say that the product has the pairs; a reader whose oracle answers as the reference drops `fitRet` by
`fitRet_some`, from the truth of `mine` at the products of the bell (`RetsAt`). -/
def SoftLaw (mine : Rets) (b : Bell) (g : Gen TM) (ned : Need) (o : Nat) (g' : Gen TM) (nd : Need) (first : Nat) :
    Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (scry subj : Noun) (m' : Regs),
    SkaModel.Fits b.less subj → fillNeed whole nd subj HoonMap.empty = some m' →
    match fillNeed whole ned subj HoonMap.empty with
    | some m => runFrom O (unpM g') [] scry st m' trace (jmp0 first) = runFrom O (unpM g) [] scry st m trace (jmp0 o)
    | Option.none => ∃ x, Reb (needToOrd nd) b.less subj x ∧
        runFrom O (unpM g') [] scry st m' trace (jmp0 first) =
          (O.call st b true [x] trace scry).map (fitRet mine trace)

/-- **The fall of a pessimized straight, as a fact of the subject** (the text of `proofs/Sound/Backward`): `str` is
the entry by arguments of the bell `b`, `vals` the split of `subj` by its need.  The need of the bell in the table is
the need of the straight, and for EVERY oracle, state, trace and scry gate the run of the straight is the call of the
bell itself by subject on a noun rebuilt from the subject (`Reb`, per oracle as `softCons_sem` is stated), through
`fitRet mine` (the product of the call is taken apart by the shape `mine` of the function: see `SoftLaw`).  Decided
by the subject and the baked need of the code alone (`SoftLaw`, the case `none`), before any oracle is asked. -/
def IsFall (mine : Rets) (need : Bell → Option NeedOrd) (b : Bell) (str : Straight TM) (subj : Noun)
    (vals : List Noun) : Prop :=
  need b = some str.need ∧
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (t : Trace) (g : Noun),
    ∃ y, Reb str.need b.less subj y ∧
      execEntry libT O st str vals t g = (O.call st b true [y] t g).map (fitRet mine t)

end Formalization.SkaModel.RunSpec

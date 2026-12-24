import lemmas.RunS.RunSoftEmit
import lemmas.Run.Model.Ska.Member
import lemmas.Ska.Interp

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (FIN): the code that a compiled function really gets (track FIN, item B2 of the plan, 2026-12-17)

`cls_lawRUNP_closed_done` (`RunS/RunSoftEmit.lean`) speaks of the code of `+run` closed by `+soft-done`, run as
BLOCK code by `Run` (`runFrom`, `Run/Run.lean`) under the requests of the need that `+run` hands back.  The
function in the code table is not that code.  `member` of `+compile-scc-in` (the model `memberDone`,
`Run/Model/Ska/Member.lean`) goes on: `+coerce-lazy` (BEFORE `+soft-done`), `+soft-done`, the load of the baked
registers, `+coerce-soft` at a pessimized shape, `+to-straight` with `+chase`.  And the code table is run by another
definition: `execEntry` / `execBlob` (`Ska/Interp.lean`), which is what `ContractFwdAt`, `ContractBwd`, `callBody`
and `topBody` (`Ska/Contract.lean`, `Ska/Interp.lean`), hence `Sound` and `Ska.Full`, read.  (FIN) is stated on
THAT one.

This file holds statements only:

1. `Fin`: (FIN) at one straight.  The straight code, entered at its block 0 on the split of a subject by its need,
   gives what Nock gives on that subject, up to the content of mean frames.
2. The laws of the pieces, each a predicate of the states it is about, in the Hoon's order backwards from the
   straight: `StraightLaw` (`+to-straight` with `+chase`), `BakeLaw` (the `%imm` ops of the baked registers with
   `+bake-need`), `CoerceLaw` (`+coerce-lazy`), `SoftLaw` (`+coerce-soft`).

Each of the five is EXECUTED at the recorded nomms of the RN1 harness (7,768 nomms, 939,928 compiles over the test
socks, 1,665,950 runs; rows `finDone`, `finStraight`, `finBakeRun`, `finBakeStore`, `finCoerce`, `finCloses`,
`finPessDone`, `finPessFall` of `fin/hf/full2.sum`): no difference.  The composition is `FinCompose.lean`. -/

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

/-- **(FIN) at one straight.**  `str` is the code of the function `b` whose (inlined) nomm is `nm`.  For every
oracle that answers the calls as Nock does (`OracleOK`, the hypothesis of (RUN)), every subject that the
annotation of `nm` fits (`Fits`, the hypothesis of (RUN)) and that the sock of the bell fits (`SkaModel.Fits
b.less`: the quantifier of `SlackContract`; `+bake-need` loads what the sock knows), on which Nock returns with
`fuel`, and that splits by the need of the straight: the code, entered at block 0 with the split in the registers
`0 ..` (`execEntry`), gives what Nock gives, up to the content of mean frames.

The five readings of (RUN) at a function: (1) the right side is Nock itself (the goal is `%done`); (2) it holds for
every subject, oracle state and trace; (3) no register is old: the store is the split, nothing else; (4) a crash
keeps its place: the trace of a crash is the trace of Nock's crash up to the content of mean frames; (5) the code
is entered at block 0 only. -/
def Fin (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun) (fuel : Nat),
    OracleOK O code env.need → Fits (gul := gul) code nm subj → SkaModel.Fits b.less subj →
    (nommF libT gul code fuel trace subj nm).isSome = true →
    split str.need subj = some vals →
    blur ((execEntry libT O st str vals trace gul).map (·.1)) = blur (nommF libT gul code fuel trace subj nm)

/-- **(FIN) at one straight, the oracle by fuel.**  `Fin` with `OracleAt O code need fuel 1` in place
of `OracleOK O code env.need`: the oracle is asked to be right only on the calls by arguments that the reference
runs with less than `fuel`, and on the calls by subject that it runs with `fuel` or less (the fall of
`+coerce-soft` calls the bell itself by subject on the subject of the run: `slackOf false` = 1).  (Moved here from
`FinProgDef.lean` in run seven, the same text, so that the tops of the track can conclude it.) -/
def FinAt (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) :
    Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun) (fuel : Nat),
    OracleAt (gul := gul) O code need fuel 1 → Fits (gul := gul) code nm subj → SkaModel.Fits b.less subj →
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

/-- **(COERCE), the law of `+coerce-lazy`**: `s1` is the state after `+run` toward `%done` and `nex` what it
hands back, `nedF` is `ned-final`, `s3` the state after `+coerce-lazy`, `less` the sock of the bell.  When
`+soft-done` closes `s3`, then for every subject THAT THE SOCK FITS with the parts of `ned-final`, in every form: `+soft-done` closes `s1` under the requests of the
need about that subject, and the closed code of `s3`, from the store of the parts by `ned-final` and with NO
request, does what the closed code of `s1` does under those requests.

The crash order: a request of the need that the subject cannot honour is, in `Run`, a crash on entry to the block
of the request with the trace there; the deconsing code of `+coerce-sure` is put in front of the body of that
same block, so its crash has the same trace.  Executed: the two sides are EQUAL (row `finCoerce`, no difference
even in the content of mean frames); the law asks for no more than (RUN) gives.

`SkaModel.Fits less subj` is NEEDED (added 2026-12-17, run two): `+coerce-sure` drops a look that the cape of the
bell knows (`coerceLok`, Hoon 6804 to 6810), so on a subject that does not fit the sock the code returns where the
request crashes.  Executed on the hand-built nomm `[7 [0 6] [1 0]]` with the sock `[| [& |]]` and the subject `0`
(`fin/laxrow/look2.out`).  Every point of the row `finCoerce` fits its sock. -/
def CoerceLaw (less : Sock) (s1 : GenSf TM) (nex : NextL LS) (nedF : Need) (s3 : GenSf TM) (gul : Noun := A 0) : Prop :=
  (softDone softEmit TreapMap.tap s3).isSome = true →
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (mF : Regs) (f : Form),
    SkaModel.Fits less subj → fillNeed whole nedF subj HoonMap.empty = some mF →
    Closes (World.enter O st trace) s1 (about subj nex.th.there nex.laz f) = true ∧
    blur (Run (gul := gul) ⟨O, st, mF, [], trace⟩ s3 (jmp0 nex.th.there) []) =
      blur (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f))

/-- **(SOFT), the law of `+coerce-soft`** at a pessimized shape: `g` the blocks and `ned` the entry need of the
code (`ned.bak`) at its block `o`, `nd` the entry need by the pessimized shape and `first` its block in `g'`.  On a
subject with the parts of `nd` and an oracle that answers a call of the bell itself by subject as `fall` says: the
code of `g'` from `first` on the store of the parts by `nd` does what the code of `g` does from `o` on the store
of the parts by `ned` when the subject has them, and is the fall (the bell called by subject on a subject with
the same parts at the pessimized shape) when it has not.  Since run seven the subject of the fall is said to be a
`Reb` of the subject of the run (what `+soft-cons` rebuilds of it: `Reb.sameOn`, `Reb.fits`), which is what the
clause `soft` of `OracleAt` asks; before, `sameOn` only.  Executed: rows `fallReb`, `fallFit` (run six). -/
def SoftLaw (b : Bell) (g : Gen TM) (ned : Need) (o : Nat) (g' : Gen TM) (nd : Need) (first : Nat) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (scry subj : Noun) (m' : Regs),
    SkaModel.Fits b.less subj → fillNeed whole nd subj HoonMap.empty = some m' →
    match fillNeed whole ned subj HoonMap.empty with
    | some m => runFrom O (unpM g') [] scry st m' trace (jmp0 first) = runFrom O (unpM g) [] scry st m trace (jmp0 o)
    | Option.none => ∃ x, Reb (needToOrd nd) b.less subj x ∧
        runFrom O (unpM g') [] scry st m' trace (jmp0 first) = O.call st b true [x] trace scry

/-- **The fall of a pessimized straight, as a fact of the subject** (run nineteen; the text of the backward
track): `str` is the entry by arguments of the bell `b`, `vals` the split of `subj` by its need.  The need of the
bell in the table is the need of the straight, and for EVERY oracle, state, trace and scry gate the run of the
straight is the call of the bell itself by subject on a noun rebuilt from the subject (`Reb`, per oracle as
`softCons_sem` is stated).  Decided by the subject and the baked need of the code alone (`SoftLaw`, the case
`none`), before any oracle is asked. -/
def IsFall (need : Bell → Option NeedOrd) (b : Bell) (str : Straight TM) (subj : Noun) (vals : List Noun) : Prop :=
  need b = some str.need ∧
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (t : Trace) (g : Noun),
    ∃ y, Reb str.need b.less subj y ∧ execEntry libT O st str vals t g = O.call st b true [y] t g

/-- **(FIN) at one straight, disjunctive** (run nineteen, the ruling of 2026-12-23): on a subject that fits the
sock of the bell and splits by the need of the straight, EITHER the straight falls (`IsFall`: the law is silent,
the reader of the contract answers the call by subject itself), OR the law of `FinAt` holds against an oracle
with NO slack (`OracleAt O code need fuel 0`).  The nomm `nm` need not be the nomm of the code table.  `FinAt`
follows where it is (`FinAtF.toAt`, `FinFall.lean`). -/
def FinAtF (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ (subj : Noun) (vals : List Noun), SkaModel.Fits b.less subj → split str.need subj = some vals →
    IsFall need b str subj vals ∨
    ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (fuel : Nat),
      OracleAt (gul := gul) O code need fuel 0 → Fits (gul := gul) code nm subj →
      (nommF libT gul code fuel trace subj nm).isSome = true →
      blur ((execEntry libT O st str vals trace gul).map (·.1)) = blur (nommF libT gul code fuel trace subj nm)

end Formalization.SkaModel.RunSpec

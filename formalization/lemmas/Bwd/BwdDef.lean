import lemmas.Bwd.BwdMono
import lemmas.Ska.NommAgree

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part two: the statement (track BWD, run one, 2026-12-22)

**The converse of (FIN)**: when the compiled code of a function RETURNS, the reference (`nommF`, and so `+mink`,
`nomm_agree`) returns.  `Ska.Full` needs it twice: the second conjunct of `NockEquivalence` and `MockEquivalence`
(`core/Statement.lean`).  The forward laws (`FinAt`, `FinMonoAt`, `Fin/Fin.lean`) are silent where the reference
does not return, and a code that returned `0` there would satisfy them: (BWD) is NOT a corollary of (FIN).

* `OracleBwd O code need`: **the backward oracle**.  Where `O` answers a call, on a subject that fits the bell,
  the reference of the callee returns, and the answer is the reference's (up to the content of mean frames, the
  state of the oracle unchanged).  Clause by clause the converse of `OracleAt` (`Run/OracleAt.lean`); no fuel.
* `FinBwd need code b nm str`: **(BWD) at one straight by arguments**, at the level of `FinAt`: for every
  backward oracle that does not read the content of mean frames, on every subject that fits, the code entered on
  the split of the subject returns only if the reference returns.
* `FinMonoBwd`: the same at `mono` `&`, the level of `FinMonoAt`.
* `FinBwdX`, `FinMonoBwdX`: the same for the oracles that are EXACT (right at every fuel and backward): a weaker
  statement, the one a walk over the nomm can reach with the forward laws of the parts (`BwdHyb.lean` brings it to
  `FinBwd`).

**Named premises** (statements about the reference alone; NOT results):

* `NeedDetT code need`: (NEED-DET) backward, the termination half.  Where the reference returns on the subject
  `y` that `+soft-cons` rebuilds of `x` (`Reb`), it returns on `x`.  The forward (NEED-DET) (`NeedDet`,
  `Fin/FinProg.lean`) goes from `x` to `y`.
* `ArgsDet code need`: two subjects that fit the bell and split alike by its need: where the reference returns
  on one it returns on the other, the same up to the content of mean frames.  (Asked by `BwdHyb.lean` only.) -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **The backward oracle**: what `O` answers, the reference returns.  `args`, `subj`, `soft`, `nok` are the
converses of the clauses of `OracleAt`, with no bound of fuel: (i) on the subjects that fit the bell; (ii) at the
scry gate `0`.

* `args`: a call by arguments that is answered, on the split of ANY subject that fits and splits so.
* `subj`: a call by subject that is answered, on a subject that fits.
* `soft`: a call by subject that is answered, on the subject `y` that `+soft-cons` rebuilds of a subject `x` that
  fits: the reference returns ON `x`.
* `nok`: an indirect call that is answered. -/
structure OracleBwd (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (gul : Noun := A 0) : Prop where
  args : ∀ st b nm x vals t a, code b = some nm → SkaModel.Fits b.less x →
    (need b).bind (fun nd => split nd x) = some vals → O.call st b false vals t gul = some a →
    ∃ m r, nommF libT gul code m t x nm = some r ∧ sameAnswer (some a) (some (r, st))
  subj : ∀ st b nm x t a, code b = some nm → SkaModel.Fits b.less x →
    O.call st b true [x] t gul = some a →
    ∃ m r, nommF libT gul code m t x nm = some r ∧ sameAnswer (some a) (some (r, st))
  soft : ∀ st b nm nd x y t a, code b = some nm → need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y → O.call st b true [y] t gul = some a →
    ∃ m r, nommF libT gul code m t x nm = some r ∧ sameAnswer (some a) (some (r, st))
  nok : ∀ st u f a, O.nok st u f gul = some a → ∃ m r, minkF libT gul m [] u f = some r ∧ a = (r, st)

/-- **(BWD) at one straight by arguments.**  `str` is the code of the function `b` whose nomm is `nm`.  For every
backward oracle that does not read the content of mean frames, every subject that the annotation of `nm` fits
(`Fits`), that the sock of the bell fits and that splits by the need of the straight: if the code, entered at
block 0 with the split in the registers, returns (a product, a block or a crash), then the reference returns on
the subject, with some fuel.

That the two outcomes are then the same is (FIN), the forward law, at that fuel (`prog_bwd`, `BwdProg.lean`). -/
def FinBwd (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) :
    Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun),
    OracleBwd (gul := gul) O code need → TraceBlind O → Fits (gul := gul) code nm subj → SkaModel.Fits b.less subj →
    split str.need subj = some vals →
    (execEntry libT O st str vals trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(BWD) at `mono` `&`**: the code by subject, entered with the subject in register 0. -/
def FinMonoBwd (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleBwd (gul := gul) O code need → TraceBlind O → Fits (gul := gul) code nm subj →
    (execEntry libT O st str [subj] trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **An exact oracle**: right at every fuel (`OracleAt`), and backward. -/
structure OracleX (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (gul : Noun := A 0) : Prop where
  fwd : ∀ n, OracleAt (gul := gul) O code need n 0
  bwd : OracleBwd (gul := gul) O code need

/-- **(BWD) at one straight by arguments, for the exact oracles.**  Weaker than `FinBwd`. -/
def FinBwdX (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) :
    Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun),
    OracleX (gul := gul) O code need → Fits (gul := gul) code nm subj → SkaModel.Fits b.less subj →
    split str.need subj = some vals →
    (execEntry libT O st str vals trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(BWD) at `mono` `&`, for the exact oracles.** -/
def FinMonoBwdX (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) :
    Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleX (gul := gul) O code need → Fits (gul := gul) code nm subj →
    (execEntry libT O st str [subj] trace gul).isSome = true →
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true

/-- **(NEED-DET) backward, the termination half** (a NAMED PREMISE, a statement about the reference and the need
alone): where the reference returns on the subject `y` that `+soft-cons` rebuilds of a subject `x` that fits the
bell, it returns on `x`. -/
def NeedDetT (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ b nm nd x y t m, code b = some nm → need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    (nommF libT gul code m t y nm).isSome = true → ∃ m', (nommF libT gul code m' t x nm).isSome = true

/-- **The reference does not see what the need leaves out** (a NAMED PREMISE, a statement about the reference and
the need alone): of two subjects that fit the bell and split alike by its need, where the reference returns on
one it returns on the other, the same up to the content of mean frames.  (The value half follows from the forward
recursion where the bell has a straight by arguments, `prog_args`: both outcomes are the outcome of the one run of
the code on the one split.  The termination half is new.) -/
def ArgsDet (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ b nm x y vals t m r, code b = some nm → SkaModel.Fits b.less x → SkaModel.Fits b.less y →
    (need b).bind (fun nd => split nd x) = some vals → (need b).bind (fun nd => split nd y) = some vals →
    nommF libT gul code m t x nm = some r →
    ∃ m' r', nommF libT gul code m' t y nm = some r' ∧ blur (some r') = blur (some r)

theorem FinBwd.toX {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinBwd (gul := gul) need code b nm str) : FinBwdX (gul := gul) need code b nm str :=
  fun O st trace subj vals hO => h O st trace subj vals hO.bwd (hO.fwd 0).trace

theorem FinMonoBwd.toX {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : FinMonoBwd (gul := gul) need code nm str) : FinMonoBwdX (gul := gul) need code nm str :=
  fun O st trace subj hO => h O st trace subj hO.bwd (hO.fwd 0).trace

/-- Two returns of the reference, at any two fuels, are the same. -/
theorem nommF_det (code : Bell → Option Nomm) (gul : Noun) {m m' : Nat} {t : Trace} {x : Noun} {nm : Nomm}
    {r r' : Tone} (h : nommF libT gul code m t x nm = some r) (h' : nommF libT gul code m' t x nm = some r') :
    r = r' := by
  have e := nommF_le libT gul code (Nat.le_max_left m m') t x nm r h
  have e' := nommF_le libT gul code (Nat.le_max_right m m') t x nm r' h'
  rw [e] at e'
  exact Option.some.inj e'

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms nommF_det

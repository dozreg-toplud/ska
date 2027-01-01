import proofs.Sound.Compile.Fin
import proofs.Sound.Interpreter.ToneSame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The reader of the fall: the forward clause of the contract where a pessimized straight falls

The law of a finished straight by arguments is a disjunction: on a subject that fits the bell and splits by the need of the straight,
EITHER the straight falls (`IsFall`: the run of the straight IS the call of the bell by subject on a subject `y`
that `+soft-cons` rebuilds, `Reb`), OR the law holds at slack 0.  The law is silent at the fall; this file answers
it at the contract (`proofs/Sound/Interpreter/Contract.lean`).

* `NeedDetM lib need b`: a statement here, proved at the pokes by `needDetMJ` (`FinNeedDetMJ.lean`).
  `+mink` on the rebuilt subject `y` ends within the fuel it took on `x`, with an outcome that is the
  same up to the traps of `%mean` frames, which have the same `+mack` (`ToneSame`, `proofs/Sound/Interpreter/ToneSame.lean`).
  The coarse relation of the law (`blur`, which erases the content of mean frames) is not enough here: the
  contract's `ToneRel` reads the traps (`FrameRel.meaf`, `.meac`, `.mear`).
* The relation of the contract is kept when its reference side is replaced by one that is `ToneSame` to it:
  `ToneRel.same_right`, in the neutral file `proofs/Sound/Interpreter/ToneSame.lean`.
* `fall_fwd`, `contractFwd_of_fall`: **the forward clause at slack 1 of a straight that falls**: `OracleFwdAt.call`
  at `m = true` on the rebuilt subject, at the fuel (NEED-DET-M) gives (`j ≤ n < n + 1`).  The fall answers through
  `fitRet mine` (`IsFall mine ..`: the closed block takes the product apart by the shape of the function); the
  premise `hmine` (the shape is true of the function's own products) makes it the identity, so nothing of
  `fitRet` stands in the conclusion.

The other branch, from the law at slack 0 to `ContractFwdAt`, is in `proofs/Sound/Compile/FwdContract.lean`.
-/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(NEED-DET-M)**, proved at the pokes by `needDetMJ` (`FinNeedDetMJ.lean`).  On a subject `x` that fits the bell
and the subject
`y` that `+soft-cons` rebuilds of it for the need of the bell, `+mink` of the bell's formula on `y` ends within
the fuel it took on `x`, with a tone that is `ToneSame` to the tone on `x`. -/
def NeedDetM (lib : Lib) (need : Bell → Option NeedOrd) (b : Bell) : Prop :=
  ∀ nd gul n tm x y r, need b = some nd → SkaModel.Fits b.less x → Reb nd b.less x y →
    minkF lib gul n tm x b.fol = some r →
    ∃ j r', j ≤ n ∧ minkF lib gul j tm y b.fol = some r' ∧ ToneSame lib r' r

/-- **The run of a straight that falls, against `+mink`, at one scry gate**: the run of the straight is the call of
the bell by subject on the rebuilt subject through `fitRet mine` (`IsFall`); (NEED-DET-M) puts `+mink` on that
subject within the fuel of the run, and the oracle answers the call (`OracleFwdAt.call` at `m = true`).  `hmine`:
the shape `mine` of the function is true of its own products at this gate.  With it the `fitRet` of the fall is
the identity: a product of the call is the product of `+mink` on the subject, which has the parts of `mine`. -/
theorem fall_fwd {N : Needs} {mine : Rets} {need : Bell → Option NeedOrd} {b : Bell} {str : Straight TM}
    {subj : Noun} {vals : List Noun} (gul : Noun) (hf : IsFall mine need b str subj vals)
    (hNm : ∃ nd, N b true = some nd) (hdet : NeedDetM libT need b) (hfit : SkaModel.Fits b.less subj)
    (hmine : ∀ n tm v, minkF libT gul n tm subj b.fol = some (Tone.zero v) → (mine.parts v).isSome = true)
    {σ : Type} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {n : Nat} {ti tm : Trace} {r : Tone}
    (hN : ∀ st, Inv st → N ≤ ν st) (hO : OracleFwdAt libT Inv ν O n 1)
    (hm : minkF libT gul n tm subj b.fol = some r) {st : σ} (hI : Inv st)
    (hfr : Forall2 (FrameRel libT (ν st)) ti tm) :
    ∃ ton st', execEntry libT O st str vals ti gul = some (ton, st') ∧ ToneRel libT (ν st') ton r := by
  obtain ⟨y, hreb, hex⟩ := hf.2 O st ti gul
  obtain ⟨j, r', hj, hmy, hts⟩ := hdet str.need gul n tm subj y r hf.1 hfit hreb hm
  obtain ⟨nd, hnd⟩ := hNm
  have hle : Needs.le N (ν st) := hN st hI
  have ha : argsFor (ν st) b true y = some [y] := by
    unfold argsFor
    rw [hle b true nd hnd]
    rfl
  obtain ⟨ton, st', hc, htr⟩ :=
    hO.call st b true [y] ti tm gul y j r' hI (Nat.lt_succ_of_le hj) (Reb.fits hfit hreb) ha hfr hmy
  refine ⟨ton, st', ?_, htr.same_right hts⟩
  rw [hex, hc]
  show some (fitRet mine ti (ton, st')) = some (ton, st')
  congr 1
  cases htr with
  | zero p =>
    cases hts
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 (hmine n tm p hm)
    exact fitRet_some hvs ti st'
  | one p => exact fitRet_oneT mine ti p st'
  | two h => exact fitRet_two mine ti _ st'

/-- **The forward clause of the contract of a straight that falls**, at slack 1: `fall_fwd` at every scry gate.
`hNm`: the needs of the contract answer by subject at the bell.  `hmine`: the shape `mine` of the function is true
of its own products on this subject, at every gate (O4).  At any table of shapes `P`: the fall is a call by subject,
whose product the closed block takes apart by `mine`, and `hmine` says that it has those parts. -/
theorem contractFwd_of_fall {N : Needs} {P : RetsOf} {mine : Rets} {need : Bell → Option NeedOrd} {b : Bell}
    {str : Straight TM} {subj : Noun} {vals : List Noun} (hf : IsFall mine need b str subj vals)
    (hNm : ∃ nd, N b true = some nd) (hdet : NeedDetM libT need b) (hfit : SkaModel.Fits b.less subj)
    (hmine : ∀ gul n tm v, minkF libT gul n tm subj b.fol = some (Tone.zero v) → (mine.parts v).isSome = true) :
    ContractFwdAt libT N P 1 subj b.fol vals str :=
  fun _ _ _ _ _ gul _ _ _ hN _ _ hO hm _ hI hfr => fall_fwd gul hf hNm hdet hfit (hmine gul) hN hO hm hI hfr

end Formalization.SkaModel.RunSpec

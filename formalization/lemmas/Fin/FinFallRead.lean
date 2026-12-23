import lemmas.Fin.Fin
import lemmas.Ska.ToneSame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The reader of the fall: the forward clause of the contract where a pessimized straight falls (track FIN, run twenty)

`FinAtF` (`Fin.lean`) is a disjunction: on a subject that fits the bell and splits by the need of the straight,
EITHER the straight falls (`IsFall`: the run of the straight IS the call of the bell by subject on a subject `y`
that `+soft-cons` rebuilds, `Reb`), OR the law holds at slack 0.  The law is silent at the fall; this file answers
it at the contract (`lemmas/Ska/Contract.lean`).

* `NeedDetM lib need b`: **(NEED-DET-M), a NAMED HYPOTHESIS** (owner: track FIN, task 4 of run twenty; not proved
  here).  `+mink` on the rebuilt subject `y` ends within the fuel it took on `x`, with an outcome that is the
  same up to the traps of `%mean` frames, which have the same `+mack` (`ToneSame`, `lemmas/Ska/ToneSame.lean`).
  The coarse relation of the law (`blur`, which erases the content of mean frames) is not enough here: the
  contract's `ToneRel` reads the traps (`FrameRel.meaf`, `.meac`, `.mear`).
* The relation of the contract is kept when its reference side is replaced by one that is `ToneSame` to it:
  `ToneRel.same_right`, the backward track's, in the neutral file `lemmas/Ska/ToneSame.lean`.
* `contractFwd_of_fall`: **the forward clause at slack 1 of a straight that falls**: `OracleFwdAt.call` at
  `m = true` on the rebuilt subject, at the fuel (NEED-DET-M) gives (`j ≤ n < n + 1`).

The other branch of `FinAtF` (the law at slack 0 to `ContractFwdAt`) is the plan's item (a), not here.
-/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(NEED-DET-M)**, named hypothesis (owner: track FIN).  On a subject `x` that fits the bell and the subject
`y` that `+soft-cons` rebuilds of it for the need of the bell, `+mink` of the bell's formula on `y` ends within
the fuel it took on `x`, with a tone that is `ToneSame` to the tone on `x`. -/
def NeedDetM (lib : Lib) (need : Bell → Option NeedOrd) (b : Bell) : Prop :=
  ∀ nd gul n tm x y r, need b = some nd → SkaModel.Fits b.less x → Reb nd b.less x y →
    minkF lib gul n tm x b.fol = some r →
    ∃ j r', j ≤ n ∧ minkF lib gul j tm y b.fol = some r' ∧ ToneSame lib r' r

/-- **The forward clause of the contract of a straight that falls**, at slack 1: the run of the straight is the
call of the bell by subject on the rebuilt subject, (NEED-DET-M) puts `+mink` on that subject within the fuel of
the run, and the oracle answers the call (`OracleFwdAt.call` at `m = true`).  `hNm`: the needs of the contract
answer by subject at the bell (the backward track's hypothesis of `contract_simE`). -/
theorem contractFwd_of_fall {N : Needs} {need : Bell → Option NeedOrd} {b : Bell} {str : Straight TM}
    {subj : Noun} {vals : List Noun} (hf : IsFall need b str subj vals) (hNm : ∃ nd, N b true = some nd)
    (hdet : NeedDetM libT need b) (hfit : SkaModel.Fits b.less subj) :
    ContractFwdAt libT N 1 subj b.fol vals str := by
  intro σ Inv ν O n gul ti tm r hN _hSt hO hm st hI hfr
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
  exact ⟨ton, st', by rw [hex]; exact hc, htr.same_right hts⟩

#print axioms NeedDetM
#print axioms contractFwd_of_fall

end Formalization.SkaModel.RunSpec

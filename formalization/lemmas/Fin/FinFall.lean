import lemmas.Fin.FinProgTop
import lemmas.Bwd.BwdFinA
import lemmas.RunS.RunRef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (FIN) in the disjunctive shape: the fall is a fact of the subject (track FIN, run nineteen)

`FinAt` (`Fin.lean`) is the forward law of an entry by arguments against an oracle that is right on the calls by
subject at the fuel of the run itself (`OracleAt .. fuel 1`): the slack is there for ONE line, the fall of a
pessimized shape, where the code calls the bell itself by subject on a rebuilt subject and the law reads
`OracleAt.soft` at the nomm of the code table (`hcb`).  That line is what ties the fuel of the birth nomm to the
fuel of `+mink` in the contract, and the tie is false for an inlined birth (`FinInlineW.lean`, `inl_fuel_gap`) and
for any static offset (the backward track's `Tie.lean`).

The ruling (2026-12-23): the law does not answer the fall.  Whether a pessimized straight falls is decided by the
subject and the baked need alone, before any oracle is asked (`fillNeed whole ned.bak subj` in `SoftLaw`), and in
that case the run IS the oracle call.  So the law exports the fall as a static fact (`IsFall`, `Fin.lean`) and is
stated where the straight does not fall, at slack 0 (`FinAtF`, `Fin.lean`).  The reader of the contract answers the
fall by itself: `OracleFwdAt.call` at `m = true` on the rebuilt subject, after (NEED-DET-M) at the same fuel.

This file proves `FinAtF` of an entry by arguments that is the model's compile (`finAtF_of_nary`), with NO reading
of the code table (`hcb` is gone, so the birth at an inlined nomm needs no law of its own), and gives the old law
back (`FinAtF.toAt`).  Since run twenty-two (2026-12-23) the proof is the backward track's law over answers
(`FinAtA`, `finAtA_of_member`, `lemmas/Bwd/BwdFinA.lean`, generic in the answers and in the class `BlurAt`) at the
answers of the reference and the coarse instance (`FinAtA.toF`); the chain of this file that repeated
`FinOpen.lean`, `FinPre.lean`, `FinAdapt.lean` for both shapes is deleted (the import of `BwdFinA` makes no
cycle: its closure does not hold this file, and `lemmas/Fin/All.lean` had it already).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The two forms of the law -/

/-- The fall at the needs of a smaller table is the fall at the needs of the table. -/
theorem IsFall.need_le {need need' : Bell → Option NeedOrd} {b : Bell} {str : Straight TM} {subj : Noun}
    {vals : List Noun} (h : IsFall need' b str subj vals) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    IsFall need b str subj vals :=
  ⟨hle _ _ h.1, h.2⟩

theorem FinAtF.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinAtF (gul := gul) need' code b nm str)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : FinAtF (gul := gul) need code b nm str :=
  fun subj vals hB hsp => (h subj vals hB hsp).imp (fun hf => hf.need_le hle)
    (fun hl _ O st trace fuel hO => hl O st trace fuel (hO.need_le hle))

/-- **The old law from the disjunctive one**, where the birth nomm is the nomm of the code table: at the fall the
run is the call of the bell by subject on a rebuilt subject, and an oracle with the slack 1 answers it as the
reference (`OracleAt.soft`); elsewhere the law at slack 0. -/
theorem FinAtF.toAt {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinAtF (gul := gul) need code b nm str) (hcb : code b = some nm) :
    FinAt (gul := gul) need code b nm str := by
  intro σ O st trace subj vals fuel hO hF hB hs hsp
  rcases h subj vals hB hsp with hfall | hlaw
  · obtain ⟨hnb, hf⟩ := hfall
    obtain ⟨y, hy, hrun⟩ := hf O st trace gul
    rw [hrun]
    cases hr : nommF libT gul code fuel trace subj nm with
    | none => rw [hr] at hs; cases hs
    | some r => exact (hO.soft st b nm str.need subj y trace r fuel (by omega) hcb hnb hB hy hr).1
  · exact hlaw O st trace fuel (hO.weaken (Nat.le_refl _) (by omega)) hF hs

/-! ## 2. From the law over answers, and the entry that is the model's compile -/

/-- **(FIN) disjunctive is the law over answers at the answers of the reference**, at the coarse instance of the
class: `nommA` at `CallAns.ref` is `nommF` (`nommA_ref`), the oracle of the reference is right for its answers
(`OracleAtA.ofRef`), and every trace is in the set. -/
theorem FinAtA.toF {env : CallEnv} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm} {str : Straight TM}
    (h : FinAtA (CallAns.ref code gul) env code b nm str gul) : FinAtF (gul := gul) env.need code b nm str := by
  intro subj vals hB hsp
  refine (h subj vals hB hsp).imp id (fun hl σ O st trace fuel hO hF hs => ?_)
  have := hl O st trace fuel trivial (OracleAtA.ofRef hO) hF (by rw [nommA_ref]; exact hs)
  rw [nommA_ref] at this
  exact this

/-- **(FIN), disjunctive, of an entry by arguments that is the model's compile**: from the facts of `NaryOK`
alone.  No reading of the code table: the nomm may be the inlined nomm of the birth.  Since run twenty-two it is
the backward track's law over answers (`finAtA_of_member`, `lemmas/Bwd/BwdFinA.lean`: the port of this track's
chain, for every answers) at the answers of the reference; the chain that stood here (`finF_of_leaves1`,
`finF_of_leaves_pes1`, `finF_of_leaves`, `finF_of_cls`) was its duplicate and is deleted. -/
theorem finAtF_of_nary {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (h : NaryOK (gul := gul) need code b nm str) :
    FinAtF (gul := gul) need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw⟩ := h
  subst hstr
  exact FinAtF.need_le (gul := gul)
    (FinAtA.toF (finAtA_of_member (ans := CallAns.ref code gul) env snd code b nm hc hen hsr hcl hm hOw)) hle

/-- `finAt_of_nary` (`FinProgTop.lean`) again, through the disjunctive law. -/
theorem finAt_of_naryF {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (hcb : code b = some nm)
    (h : NaryOK (gul := gul) need code b nm str) : FinAt (gul := gul) need code b nm str :=
  (finAtF_of_nary (gul := gul) hc h).toAt hcb

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.FinAtF.toAt
#print axioms Formalization.SkaModel.RunSpec.FinAtA.toF
#print axioms Formalization.SkaModel.RunSpec.finAtF_of_nary
#print axioms Formalization.SkaModel.RunSpec.finAt_of_naryF

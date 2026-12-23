import lemmas.Fin.FinOracleCapM
import lemmas.Fin.FinDetMink

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The state-free oracle of `+mink` with a cap (track FIN, run twenty-one)

The law over answers (`FinAtA`, `FinMonoAtA`, `lemmas/Bwd/BwdFinA.lean`) is stated against an oracle that returns
its state as it was (`OracleAtA`); at the answers `CallAns.capM code gul c` it asks the five facts `OracleMink`
of the oracle (`OracleAtA.ofMink`, `FinOracleCapM.lean`).  The oracle of the contract (`OracleFwdAt`,
`lemmas/Ska/Contract.lean`) has a state.  The forward half of the contract goes through ONE oracle between the
two, defined here:

* **`minkO need c`**: the oracle that keeps no state and answers as `+mink` with the fuel `c`:
  a call by subject on `[x]` is `minkF libT gul c t x b.fol`; a call by arguments on `vals` is `+mink` on the
  formula of the bell on A CHOSEN subject that fits the bell and whose split by the need of the bell is `vals`
  (no answer when there is none); an indirect call is `minkF libT gul c [] u f`, and
  `minkF libT gul (c + 1) [] u f` on a formula under `%bare` at the root ((NOK-BARE), main's ruling of
  2026-12-23: the code by subject of a bell with such a formula is `%nok` of the same formula at the same fuel).
* `minkO_nok`, `minkO_nok_le`, `minkO_nok_bare`, `minkO_subj`, `minkO_args_some`, `minkO_args_of`, `minkO_state`: the definition unfolded.
* **`MinkOOK code env`**: THE STATEMENT (ORACLE-M): `OracleMink` of `minkO env.need c`, at every state type,
  gate, cap and bounds.  A THEOREM from `BellMAll code env.need` (`minkOOK_of_bellM`, `FinOracleMOK.lean`), and
  with no premise at the states of the pokes (`QRet.minkOOK_J`, `FinNeedDetMJ.lean`).  Its clauses `args` and
  `soft` are the law of `+mink` at the same fuel on two subjects that agree at the need of the bell
  (`Drv.BellM`, `FinDetMink.lean`); `subj`, `nok`, `trace` are facts of `minkF` alone.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {σ : Type}

open Classical in
/-- **The state-free oracle of `+mink` with the cap `c`**, at the needs `need` of the bells. -/
noncomputable def minkO (need : Bell → Option NeedOrd) (c : Nat) : Oracle σ where
  call := fun st b m vals t gul =>
    if m = true then
      match vals with
      | [x] => (minkF libT gul c t x b.fol).map fun r => (r, st)
      | _ => none
    else if h : ∃ x, SkaModel.Fits b.less x ∧ (need b).bind (fun nd => split nd x) = some vals then
      (minkF libT gul c t (Classical.choose h) b.fol).map fun r => (r, st)
    else none
  nok := fun st u f gul => (minkF libT gul (if isBare f = true then c + 1 else c) [] u f).map fun r => (r, st)

variable {need : Bell → Option NeedOrd} {c : Nat}

/-- An indirect call: `+mink` with the fuel `c`, and with one more on a formula under `%bare` at the root. -/
theorem minkO_nok (st : σ) (u f gul : Noun) :
    (minkO need c).nok st u f gul =
      (minkF libT gul (if isBare f = true then c + 1 else c) [] u f).map fun r => (r, st) := rfl

/-- An indirect call answers what `+mink` answers with any fuel up to `c`. -/
theorem minkO_nok_le (st : σ) {u f gul : Noun} {j : Nat} {r : Tone} (hj : j ≤ c)
    (h : minkF libT gul j [] u f = some r) : (minkO need c).nok st u f gul = some (r, st) := by
  have hle : j ≤ (if isBare f = true then c + 1 else c) := by split <;> omega
  rw [minkO_nok, minkF_le libT gul hle [] u f r h]
  rfl

/-- **(NOK-BARE) of the oracle**: an indirect call of a formula under `%bare` at the root answers what `+mink`
answers with any fuel up to `c + 1`.  (By the reading of the BWD track, checked by the coordinator against the
Hoon: the code by subject of a bell whose formula is under `%bare` is `%nok` of THE SAME formula, asked at the
same fuel.) -/
theorem minkO_nok_bare (st : σ) {u f gul : Noun} {j : Nat} {r : Tone} (hb : isBare f = true) (hj : j ≤ c + 1)
    (h : minkF libT gul j [] u f = some r) : (minkO need c).nok st u f gul = some (r, st) := by
  rw [minkO_nok, if_pos hb, minkF_le libT gul hj [] u f r h]
  rfl

/-- A call by subject. -/
theorem minkO_subj (st : σ) (b : Bell) (x : Noun) (t : Trace) (gul : Noun) :
    (minkO need c).call st b true [x] t gul = (minkF libT gul c t x b.fol).map fun r => (r, st) := by
  simp [minkO]

/-- An answer at a call by arguments is the answer of `+mink` on a subject that fits the bell and splits so. -/
theorem minkO_args_some {st st' : σ} {b : Bell} {vals : List Noun} {t : Trace} {gul : Noun} {ton : Tone}
    (h : (minkO need c).call st b false vals t gul = some (ton, st')) :
    ∃ x, SkaModel.Fits b.less x ∧ (need b).bind (fun nd => split nd x) = some vals ∧
      minkF libT gul c t x b.fol = some ton ∧ st' = st := by
  simp only [minkO, Bool.false_eq_true, if_false] at h
  split at h
  · rename_i hex
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, hr, rfl⟩
  · cases h

/-- At a call by arguments on the split of a fitting subject, the oracle answers `+mink` on SOME fitting subject
with that split. -/
theorem minkO_args_of {b : Bell} {vals : List Noun} {x : Noun} (hx : SkaModel.Fits b.less x)
    (hv : (need b).bind (fun nd => split nd x) = some vals) (st : σ) (t : Trace) (gul : Noun) :
    ∃ x', SkaModel.Fits b.less x' ∧ (need b).bind (fun nd => split nd x') = some vals ∧
      (minkO need c).call st b false vals t gul = (minkF libT gul c t x' b.fol).map fun r => (r, st) := by
  have hex : ∃ x, SkaModel.Fits b.less x ∧ (need b).bind (fun nd => split nd x) = some vals := ⟨x, hx, hv⟩
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
  simp only [minkO, Bool.false_eq_true, if_false]
  rw [dif_pos hex]

/-- The oracle keeps no state. -/
theorem minkO_state {st st' : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {gul : Noun} {ton : Tone}
    (h : (minkO need c).call st b m vals t gul = some (ton, st')) : st' = st := by
  cases m with
  | false => exact (minkO_args_some h).choose_spec.2.2.2
  | true =>
    simp only [minkO, if_true] at h
    split at h
    · obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      rfl
    · cases h

/-- **(ORACLE-M), the statement**: the state-free oracle of `+mink` with the cap `c` has the five facts
`OracleMink`, at the needs of the environment.  Proved in `FinOracleMOK.lean` (`minkOOK_of_bellM`). -/
def MinkOOK (code : Bell → Option Nomm) (env : CallEnv) : Prop :=
  ∀ (σ : Type) (gul : Noun) (c n k : Nat), OracleMink (minkO (σ := σ) env.need c) gul code env c n k

/-- The law (ORACLE-M) reads: `+mink` at the same fuel on two subjects that fit a bell and agree at its need
(`agO`), at every gate and fuel (`Drv.BellM`; `Drv.bellM_all`; at the pokes `QRet.bellMJ`, no premise). -/
def BellMAll (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) : Prop :=
  ∀ (gul : Noun) (n : Nat), Drv.BellM (gul := gul) code need n

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.minkO_args_some
#print axioms Formalization.SkaModel.RunSpec.minkO_args_of
#print axioms Formalization.SkaModel.RunSpec.minkO_state
#print axioms Formalization.SkaModel.RunSpec.minkO_nok_bare

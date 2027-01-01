import proofs.Sound.Backward.BwdArgs
import proofs.Sound.Backward.BwdExecSim

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD): the state-free oracle of the converse, with an escape

The contract (`proofs/Sound/Interpreter/Contract.lean`: `ContractBwd`) is asked against an oracle WITH A STATE (the
compiler's core) that is backward only at the legitimate calls: on a subject that fits the bell, with the arguments
that the need of the bell splits of it.  The converse of `proofs/Sound/Backward` (`FinBwdL`, `FinBwdXL`, `BwdLiftFin.lean`)
is about oracles that return their state unchanged.  The bridge is the simulation with an escape (`execEntry_simE`,
`BwdExecSim.lean`) into the oracle defined here:

* `LegitCall code need b m vals`: a call the reference knows: of a bell that has a nomm; by subject, on a subject
  that fits the bell; by arguments, the split of SOME subject that fits.
* `escO need P e`: the oracle that answers nothing at a legitimate call and the ESCAPE `e` at any other.  It is a
  backward oracle (`escO_bwd`: every clause of `OracleBwd` is asked at a legitimate call, and a subject that
  `+soft-cons` rebuilds of one that fits, fits: `Reb.fits`), and it does not read its trace (`escO_trace`).
* `escH code need P e` = `hybL code need (escO need P e)`: THE REFERENCE AT A LEGITIMATE CALL, THE ESCAPE AT ANY
  OTHER (`escH_call_legit`, `escH_call_esc`, `escH_nok`).  State unchanged.
* `escH_exact`: it is an EXACT oracle (`OracleX`: right at every fuel, and backward), by `hybL_exact`, under the two
  directions of (NEED-DET) (`NeedDet`, `NeedDetT`; `ArgsDet` follows from them, `argsDet_of_needDet`, `BwdArgs.lean`).
  Both are theorems of `proofs/Sound/Compile` at the table of a state of the pokes (`needDet_real`, `needDetT_real`,
  `proofs/Sound/Compile/FinDetPoke.lean`: the same statements).  So (FIN) and (BWD) both speak of a run under it: such
  a run returns exactly when the reference returns, the same up to the content of mean frames.


A run under the oracle of the contract is simulated by the run under `escH` (`execEntry_simE`): it returns, and
its answer is related to the first one or is `e`.  Two escapes tell the two apart, because their two blocks differ
after `blur` (`blur_one_ne`).

The simulation itself, from `Contract.OracleBwd`, is `contract_simES` of `BwdToneContract.lean`, at the traces that
stand for a trace of `+mink`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **A call the reference knows**: of a bell that has a nomm in the table; by subject, on a subject that fits the
bell; by arguments, the split of some subject that fits.  (The first conjunct: the oracle of the contract may answer
anything at a bell the table does not have, and the reference answers nothing there.) -/
def LegitCall (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (b : Bell) (m : Bool)
    (vals : List Noun) : Prop :=
  (code b).isSome = true ∧
  if m = true then ∃ y, vals = [y] ∧ SkaModel.Fits b.less y
  else ∃ x, SkaModel.Fits b.less x ∧ (need b).bind (fun nd => split nd x) = some vals

theorem LegitCall.subj {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {b : Bell} {nm : Nomm}
    {y : Noun} (hb : code b = some nm) (h : SkaModel.Fits b.less y) : LegitCall code need b true [y] := by
  unfold LegitCall
  rw [ite_eq_left rfl, hb]
  exact ⟨rfl, y, rfl, h⟩

theorem LegitCall.args {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {b : Bell} {nm : Nomm}
    {x : Noun} {vals : List Noun} (hb : code b = some nm)
    (h : SkaModel.Fits b.less x) (hs : (need b).bind (fun nd => split nd x) = some vals) :
    LegitCall code need b false vals := by
  unfold LegitCall
  rw [ite_eq_right (by decide), hb]
  exact ⟨rfl, x, h, hs⟩

/-- **The escape**: nothing at a legitimate call, the tone `e` at any other; no indirect call.  The shapes behind
a call are those of the table `P`. -/
noncomputable def escO (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (P : RetsOf) (e : Tone) : Oracle σ :=
  ⟨fun st b m vals _ _ => open Classical in if LegitCall code need b m vals then none else some (e, st),
   fun _ _ _ _ => none, fun _ => P⟩

theorem escO_call_legit {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {P : RetsOf} {e : Tone} {st : σ}
    {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun} (h : LegitCall code need b m vals) :
    (escO code need P e).call st b m vals t g = none :=
  ite_eq_left h

theorem escO_call_esc {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {P : RetsOf} {e : Tone} {st : σ}
    {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun} (h : ¬ LegitCall code need b m vals) :
    (escO code need P e).call st b m vals t g = some (e, st) :=
  ite_eq_right h

/-- **The escape is a backward oracle**: it answers at no call that `OracleBwd` asks about. -/
theorem escO_bwd (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (P : RetsOf) (e : Tone) :
    OracleBwd (gul := gul) (escO (σ := σ) code need P e) code need P where
  rets := fun _ _ _ h => h
  args := by
    intro st b nm x vals t a hb hx hs h
    rw [escO_call_legit (LegitCall.args hb hx hs)] at h
    cases h
  subj := by
    intro st b nm x t a hb hx h
    rw [escO_call_legit (LegitCall.subj hb hx)] at h
    cases h
  soft := by
    intro st b nm nd x y t a hb _ hx hreb h
    rw [escO_call_legit (LegitCall.subj hb (Reb.fits hx hreb))] at h
    cases h
  nok := by
    intro st u f a h
    cases h

/-- The escape does not read its trace. -/
theorem escO_trace (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (P : RetsOf) (e : Tone) :
    TraceBlind (escO (σ := σ) code need P e) :=
  fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-- **The oracle of the converse**: the reference at a legitimate call, the escape at any other. -/
noncomputable def escH (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (P : RetsOf) (e : Tone)
    (gul : Noun := A 0) : Oracle σ :=
  hybL (gul := gul) code need (escO code need P e)

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {P : RetsOf} {e : Tone}

theorem escH_call_esc {st : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun}
    (h : ¬ LegitCall code need b m vals) : (escH (gul := gul) code need P e).call st b m vals t g = some (e, st) :=
  hybL_call_some (gul := gul) (escO_call_esc h)

theorem escH_call_legit {st : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace}
    (h : LegitCall code need b m vals) :
    (escH (gul := gul) code need P e).call st b m vals t gul = (fallL (gul := gul) code need b m vals t).map fun r => (r, st) := by
  rw [escH, hybL_call_none (escO_call_legit h), ite_eq_left rfl]

theorem escH_nok {st : σ} {u f : Noun} :
    (escH (gul := gul) code need P e).nok st u f gul = (refN (gul := gul) u f).map fun r => (r, st) := by
  rw [escH, hybL_nok_none (O := escO code need P e) rfl, ite_eq_left rfl]

/-- **The oracle of the converse reads the shapes of its table `P`**, at every state. -/
theorem escH_rets (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (P : RetsOf) (e : Tone) :
    OracleRetsLe (escH (gul := gul) (σ := σ) code need P e) P :=
  fun _ _ _ h => h

/-- **The oracle of the converse is exact**: right at every fuel, and backward. -/
theorem escH_exact (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need) (P : RetsOf)
    (e : Tone) :
    OracleX (gul := gul) (escH (gul := gul) (σ := σ) code need P e) code need P :=
  hybL_exact (gul := gul) (escO_bwd need code P e) (escO_trace code need P e) hdet hdetT (argsDet_of_needDet hdet hdetT)

/-- Two blocks that differ, differ after `blur`: two escapes that tell an answer of the code from an
escape. -/
theorem blur_one_ne : blur (some (Tone.one (A 0))) ≠ blur (some (Tone.one (A 1))) := by
  intro h
  cases h

end

end Formalization.SkaModel.RunSpec

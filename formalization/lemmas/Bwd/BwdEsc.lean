import lemmas.Bwd.BwdArgs
import lemmas.Bwd.BwdExecSim

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD): the state-free oracle of the converse, with an escape (track BWD, run three, 2026-12-23)

The contract (`lemmas/Ska/Contract.lean`: `ContractBwd`) is asked against an oracle WITH A STATE (the compiler's
core) that is backward only at the legitimate calls: on a subject that fits the bell, with the arguments that the
need of the bell splits of it.  The converse of track BWD (`FinBwd`, `FinBwdX`, `BwdDef.lean`) is about oracles
that return their state unchanged.  The bridge is the simulation with an escape (`execEntry_simE`,
`BwdExecSim.lean`) into the oracle defined here:

* `LegitCall code need b m vals`: a call the reference knows: of a bell that has a nomm; by subject, on a subject
  that fits the bell; by arguments, the split of SOME subject that fits.
* `escO need e`: the oracle that answers nothing at a legitimate call and the ESCAPE `e` at any other.  It is a
  backward oracle (`escO_bwd`: every clause of `OracleBwd` is asked at a legitimate call, and a subject that
  `+soft-cons` rebuilds of one that fits, fits: `Reb.fits`), and it does not read its trace (`escO_trace`).
* `escH code need e` = `hybL code need (escO need e)`: THE REFERENCE AT A LEGITIMATE CALL, THE ESCAPE AT ANY
  OTHER (`escH_call_legit`, `escH_call_esc`, `escH_nok`).  State unchanged.
* `escH_exact`: it is an EXACT oracle (`OracleX`: right at every fuel, and backward), by `hybL_exact`, under the
  two directions of (NEED-DET) (`NeedDet`, `NeedDetT`; `ArgsDet` follows from them, `argsDet_of_needDet`,
  `BwdArgs.lean`).  Both are theorems of track FIN at the table of a state of the pokes (`needDet_real`,
  `needDetT_real`, `lemmas/Fin/FinDetPoke.lean`: the same statements).  So (FIN) and (BWD) both speak
  of a run under it: such a run returns exactly when the reference returns, the same up to the content of mean
  frames.

* `ret_of_simE`, `ret_of_simE_mono`: **(BWD) against an oracle with a state, the part "returns"**: an oracle
  that `escH` simulates up to the escape (`OracleSimE`), with (BWD) for the exact oracles (`FinBwdX`): where the
  code returns under it, the reference returns.

A run under the oracle of the contract is simulated by the run under `escH` (`execEntry_simE`): it returns, and
its answer is related to the first one or is `e`.  Two escapes tell the two apart:

* `out_of_simE`, `out_of_simE_mono`: **the same with the outcome**, from the simulation at two escapes that differ after `blur`
  (`blur_one_ne`: two blocks), (BWD) for the exact oracles and (FIN) (`FinAt`): the reference returns `r`, and
  the answer under the oracle with a state is `T`-related to a tone that is `r` up to the content of mean frames.

The simulation itself, from `Contract.OracleBwd`, is `contract_simE` of `BwdSimC.lean` (run four), at the scry
gate `A 0` and at the traces that stand for a trace of `+mink`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **A call the reference knows**: of a bell that has a nomm in the table; by subject, on a subject that fits
the bell; by arguments, the split of some subject that fits.  (The first conjunct since run four: the oracle of
the contract may answer anything at a bell the table does not have, and the reference answers nothing there.) -/
def LegitCall (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (b : Bell) (m : Bool)
    (vals : List Noun) : Prop :=
  (code b).isSome = true ∧
  if m = true then ∃ y, vals = [y] ∧ SkaModel.Fits b.less y
  else ∃ x, SkaModel.Fits b.less x ∧ (need b).bind (fun nd => split nd x) = some vals

theorem LegitCall.subj {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {b : Bell} {nm : Nomm}
    {y : Noun} (hb : code b = some nm) (h : SkaModel.Fits b.less y) : LegitCall code need b true [y] := by
  unfold LegitCall
  rw [if_pos rfl, hb]
  exact ⟨rfl, y, rfl, h⟩

theorem LegitCall.args {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {b : Bell} {nm : Nomm}
    {x : Noun} {vals : List Noun} (hb : code b = some nm)
    (h : SkaModel.Fits b.less x) (hs : (need b).bind (fun nd => split nd x) = some vals) :
    LegitCall code need b false vals := by
  unfold LegitCall
  rw [if_neg (by decide), hb]
  exact ⟨rfl, x, h, hs⟩

/-- **The escape**: nothing at a legitimate call, the tone `e` at any other; no indirect call. -/
noncomputable def escO (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (e : Tone) : Oracle σ :=
  ⟨fun st b m vals _ _ => open Classical in if LegitCall code need b m vals then none else some (e, st),
   fun _ _ _ _ => none⟩

theorem escO_call_legit {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {e : Tone} {st : σ}
    {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun} (h : LegitCall code need b m vals) :
    (escO code need e).call st b m vals t g = none :=
  if_pos h

theorem escO_call_esc {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {e : Tone} {st : σ}
    {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun} (h : ¬ LegitCall code need b m vals) :
    (escO code need e).call st b m vals t g = some (e, st) :=
  if_neg h

/-- **The escape is a backward oracle**: it answers at no call that `OracleBwd` asks about. -/
theorem escO_bwd (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (e : Tone) :
    OracleBwd (gul := gul) (escO (σ := σ) code need e) code need where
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
theorem escO_trace (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (e : Tone) :
    TraceBlind (escO (σ := σ) code need e) :=
  fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-- **The oracle of the converse**: the reference at a legitimate call, the escape at any other. -/
noncomputable def escH (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (e : Tone) (gul : Noun := A 0) : Oracle σ :=
  hybL (gul := gul) code need (escO code need e)

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {e : Tone}

theorem escH_call_esc {st : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun}
    (h : ¬ LegitCall code need b m vals) : (escH (gul := gul) code need e).call st b m vals t g = some (e, st) :=
  hybL_call_some (gul := gul) (escO_call_esc h)

theorem escH_call_legit {st : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace}
    (h : LegitCall code need b m vals) :
    (escH (gul := gul) code need e).call st b m vals t gul = (fallL (gul := gul) code need b m vals t).map fun r => (r, st) := by
  rw [escH, hybL_call_none (escO_call_legit h), if_pos rfl]

theorem escH_nok {st : σ} {u f : Noun} :
    (escH (gul := gul) code need e).nok st u f gul = (refN (gul := gul) u f).map fun r => (r, st) := by
  rw [escH, hybL_nok_none (O := escO code need e) rfl, if_pos rfl]

/-- **The oracle of the converse is exact**: right at every fuel, and backward. -/
theorem escH_exact (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need) (e : Tone) :
    OracleX (gul := gul) (escH (gul := gul) (σ := σ) code need e) code need :=
  hybL_exact (gul := gul) (escO_bwd need code e) (escO_trace code need e) hdet hdetT (argsDet_of_needDet hdet hdetT)

/-- The oracle of the converse does not read the content of mean frames. -/
theorem escH_trace (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need) (e : Tone) :
    TraceBlind (escH (gul := gul) (σ := σ) code need e) :=
  hybL_trace (gul := gul) (escO_trace code need e) (argsDet_of_needDet hdet hdetT)

/-- **(BWD) against an oracle with a state, the part "returns"**: if the oracle `O` (any state type, any
invariant `I`, any relation `T` on tones) is simulated by the oracle of the converse up to the escape
(`OracleSimE`), then where the code returns under `O`, the reference returns.  What is left of the bridge to
`ContractBwd` is that simulation: it is `Contract.OracleBwd` read at the legitimate calls. -/
theorem ret_of_simE {τ : Type} {T : Tone → Tone → Prop} {P : Trace → Prop} {I : τ → σ → Prop} {E : Prop}
    (hT : ToneSim T) (hpush : ∀ t f, P t → P (f :: t)) (hpop : ∀ t f, P (f :: t) → P t)
    (he : ∀ p, e ≠ Tone.zero p) {O : Oracle τ} (hsim : OracleSimE T P I E e gul O (escH (gul := gul) (σ := σ) code need e))
    {b : Bell} {nm : Nomm} {str : Straight TM} (hX : FinBwdX (gul := gul) need code b nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    {s : τ} {q : σ} (hI : I s q) {trace : Trace} (hP : P trace) {subj : Noun} {vals : List Noun}
    (hf : Fits (gul := gul) code nm subj) (hb : SkaModel.Fits b.less subj) (hs : split str.need subj = some vals)
    (h : (execEntry libT O s str vals trace gul).isSome = true) :
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true := by
  obtain ⟨⟨ton, s'⟩, hrun⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨ton', q', hB, -⟩ := execEntry_simE hT hpush hpop he hsim libT str vals trace hI hP hrun
  exact hX _ q trace subj vals (escH_exact hdet hdetT e) hf hb hs (by rw [hB]; rfl)

/-- The same at `mono` `&`. -/
theorem ret_of_simE_mono {τ : Type} {T : Tone → Tone → Prop} {P : Trace → Prop} {I : τ → σ → Prop} {E : Prop}
    (hT : ToneSim T) (hpush : ∀ t f, P t → P (f :: t)) (hpop : ∀ t f, P (f :: t) → P t)
    (he : ∀ p, e ≠ Tone.zero p) {O : Oracle τ} (hsim : OracleSimE T P I E e gul O (escH (gul := gul) (σ := σ) code need e))
    {nm : Nomm} {str : Straight TM} (hX : FinMonoBwdX (gul := gul) need code nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    {s : τ} {q : σ} (hI : I s q) {trace : Trace} (hP : P trace) {subj : Noun}
    (hf : Fits (gul := gul) code nm subj)
    (h : (execEntry libT O s str [subj] trace gul).isSome = true) :
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true := by
  obtain ⟨⟨ton, s'⟩, hrun⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨ton', q', hB, -⟩ := execEntry_simE hT hpush hpop he hsim libT str [subj] trace hI hP hrun
  exact hX _ q trace subj (escH_exact hdet hdetT e) hf (by rw [hB]; rfl)

/-- **(BWD) against an oracle with a state, with the outcome**: the oracle `O` is simulated by the oracle of the
converse at TWO escapes that differ after `blur`.  Where the code returns `ton` under `O`, the reference returns
some `r`, and `ton` is related by `T` to a tone that is `r` up to the content of mean frames.

Nothing is asked of the escapes but that they differ: (FIN) at the two exact oracles makes the two runs equal up
to `blur`, so they did not both end in their escape, and the one that did not is `T`-related to the run under
`O`. -/
theorem out_of_simE {τ : Type} {T : Tone → Tone → Prop} {P : Trace → Prop} {I : τ → σ → Prop} {E0 E1 : Prop}
    (hT : ToneSim T) (hpush : ∀ t f, P t → P (f :: t)) (hpop : ∀ t f, P (f :: t) → P t)
    {e0 e1 : Tone} (he0 : ∀ p, e0 ≠ Tone.zero p) (he1 : ∀ p, e1 ≠ Tone.zero p)
    (hne : blur (some e0) ≠ blur (some e1)) {O : Oracle τ}
    (h0 : OracleSimE T P I E0 e0 gul O (escH (gul := gul) (σ := σ) code need e0))
    (h1 : OracleSimE T P I E1 e1 gul O (escH (gul := gul) (σ := σ) code need e1))
    {b : Bell} {nm : Nomm} {str : Straight TM} (hX : FinBwdX (gul := gul) need code b nm str) (hF : FinAt (gul := gul) need code b nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    {s : τ} {q : σ} (hI : I s q) {trace : Trace} (hP : P trace) {subj : Noun} {vals : List Noun}
    (hf : Fits (gul := gul) code nm subj) (hb : SkaModel.Fits b.less subj) (hs : split str.need subj = some vals)
    {ton : Tone} {s' : τ} (hrun : execEntry libT O s str vals trace gul = some (ton, s')) :
    ∃ fuel r x, nommF libT gul code fuel trace subj nm = some r ∧ T ton x ∧ blur (some x) = blur (some r) := by
  obtain ⟨x0, q0, hB0, c0⟩ := execEntry_simE hT hpush hpop he0 h0 libT str vals trace hI hP hrun
  obtain ⟨x1, q1, hB1, c1⟩ := execEntry_simE hT hpush hpop he1 h1 libT str vals trace hI hP hrun
  have X0 := escH_exact (gul := gul) (σ := σ) hdet hdetT e0
  have X1 := escH_exact (gul := gul) (σ := σ) hdet hdetT e1
  obtain ⟨fuel, hfu⟩ := hX _ q trace subj vals X0 hf hb hs (by rw [hB0]; rfl)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
  have F0 := hF _ q trace subj vals fuel ((X0.fwd (fuel + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf hb hfu hs
  have F1 := hF _ q trace subj vals fuel ((X1.fwd (fuel + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf hb hfu hs
  rw [hB0, hr] at F0
  rw [hB1, hr] at F1
  rcases c0 with ⟨t0, -⟩ | ⟨-, rfl⟩
  · exact ⟨fuel, r, x0, hr, t0, F0⟩
  · rcases c1 with ⟨t1, -⟩ | ⟨-, rfl⟩
    · exact ⟨fuel, r, x1, hr, t1, F1⟩
    · exact absurd (F0.trans F1.symm) hne

/-- The same at `mono` `&`. -/
theorem out_of_simE_mono {τ : Type} {T : Tone → Tone → Prop} {P : Trace → Prop} {I : τ → σ → Prop} {E0 E1 : Prop}
    (hT : ToneSim T) (hpush : ∀ t f, P t → P (f :: t)) (hpop : ∀ t f, P (f :: t) → P t)
    {e0 e1 : Tone} (he0 : ∀ p, e0 ≠ Tone.zero p) (he1 : ∀ p, e1 ≠ Tone.zero p)
    (hne : blur (some e0) ≠ blur (some e1)) {O : Oracle τ}
    (h0 : OracleSimE T P I E0 e0 gul O (escH (gul := gul) (σ := σ) code need e0))
    (h1 : OracleSimE T P I E1 e1 gul O (escH (gul := gul) (σ := σ) code need e1))
    {nm : Nomm} {str : Straight TM} (hX : FinMonoBwdX (gul := gul) need code nm str) (hF : FinMonoAt (gul := gul) need code nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    {s : τ} {q : σ} (hI : I s q) {trace : Trace} (hP : P trace) {subj : Noun}
    (hf : Fits (gul := gul) code nm subj)
    {ton : Tone} {s' : τ} (hrun : execEntry libT O s str [subj] trace gul = some (ton, s')) :
    ∃ fuel r x, nommF libT gul code fuel trace subj nm = some r ∧ T ton x ∧ blur (some x) = blur (some r) := by
  obtain ⟨x0, q0, hB0, c0⟩ := execEntry_simE hT hpush hpop he0 h0 libT str [subj] trace hI hP hrun
  obtain ⟨x1, q1, hB1, c1⟩ := execEntry_simE hT hpush hpop he1 h1 libT str [subj] trace hI hP hrun
  have X0 := escH_exact (gul := gul) (σ := σ) hdet hdetT e0
  have X1 := escH_exact (gul := gul) (σ := σ) hdet hdetT e1
  obtain ⟨fuel, hfu⟩ := hX _ q trace subj X0 hf (by rw [hB0]; rfl)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
  have F0 := hF.2 _ q trace subj fuel (X0.fwd fuel) hf hfu
  have F1 := hF.2 _ q trace subj fuel (X1.fwd fuel) hf hfu
  rw [hB0, hr] at F0
  rw [hB1, hr] at F1
  rcases c0 with ⟨t0, -⟩ | ⟨-, rfl⟩
  · exact ⟨fuel, r, x0, hr, t0, F0⟩
  · rcases c1 with ⟨t1, -⟩ | ⟨-, rfl⟩
    · exact ⟨fuel, r, x1, hr, t1, F1⟩
    · exact absurd (F0.trans F1.symm) hne

/-- Two blocks that differ, differ after `blur`: the escapes of `out_of_simE`. -/
theorem blur_one_ne : blur (some (Tone.one (A 0))) ≠ blur (some (Tone.one (A 1))) := by
  intro h
  cases h

end

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.escO_bwd
#print axioms Formalization.SkaModel.RunSpec.escH_exact
#print axioms Formalization.SkaModel.RunSpec.ret_of_simE
#print axioms Formalization.SkaModel.RunSpec.ret_of_simE_mono
#print axioms Formalization.SkaModel.RunSpec.out_of_simE
#print axioms Formalization.SkaModel.RunSpec.out_of_simE_mono

import lemmas.Bwd.BwdSimC
import lemmas.Bwd.BwdProgTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD): the backward clause of the contract, at the scry gate `A 0` and up to the content of mean frames (track BWD, run four, 2026-12-23)

`ContractBwd lib N s f args c` (`lemmas/Ska/Contract.lean`) is the backward clause of `Sound`: for every oracle
with a state that is backward (`SkaModel.OracleBwd`) and keeps its invariant (`OracleSteps`), what the code `c`
returns, entered on `args` with a trace that stands for a trace `tm` of `+mink`, `+mink` returns on `[s f]` from
`tm`, and the tone of the code stands for the tone of `+mink` (`ToneRel`).

* `ContractBwdB lib N s f args c`: the same text AT THE SCRY GATE `A 0` with the conclusion UP TO THE CONTENT OF
  MEAN FRAMES (`blur`).  `ContractBwd.toB`: it is a weakening of `ContractBwd`.
* `TraceIn N need code b nm str`, `TraceInMono`: **THE NAMED HYPOTHESIS ON THE TRACES AT A CALL** (not a result;
  owner: the frame relation of track RN1 with the node facts of track FIN).  The simulation of `BwdSimC.lean`
  holds at the code traces that stand for a trace of `+mink` (`Stands`), and those are not closed under the push
  of a frame, so the run under the oracle of the contract is followed by a run under the oracle of the converse
  WITH THE ESCAPE ALSO AT A TRACE THAT STANDS FOR NONE (`(escH code need e).escAt (Stands libT N') e`).
  `TraceIn` says that this escape is not taken: a run of the code that returns under that oracle, entered at a
  trace that stands, returns under `escH code need e` itself, the same up to the content of mean frames.  It is
  a statement about the code under STATE-FREE oracles that are the reference at every legitimate call: "the code
  makes its calls at traces that stand for a trace of `+mink`".
* `out_of_simT`, `out_of_simT_mono`: `out_of_simE` of `BwdEsc.lean` for a simulation at the traces of a set `G`
  only, under that hypothesis.
* `contractBwdB_nary`, `contractBwdB_mono`: **`ContractBwdB` of the code of a bell**, by arguments and by
  subject, from (BWD) for the exact oracles (`FinBwdX`, `FinMonoBwdX`), (FIN) (`FinAt`, `FinMonoAt`), `TraceIn`,
  `CodeOK`, (NEED-DET) in its two directions, and the two facts of the needs (`hNa`, `hNm`).
* `contractBwdB_naryB`, `contractBwdB_monoB`: the same at an entry of the table that is the model's compile
  (`NaryOKB`, `MonoOKB` of `BwdProgTop.lean`), with (BWD) and (FIN) discharged.

Why the hypothesis is at the run and not at the oracle: `SkaModel.OracleBwd.call` says nothing of an answer at a
trace that stands for no trace of `+mink`, and the interpreter's oracle answers at every trace; that a call is
made at a trace that stands is a fact of the CODE (every frame it pushes is right), which only a law knows.  The
forward clause needs the same fact in the scope of the forward law (`OracleFwdAt.call` asks `Forall2 (FrameRel
..) ti tm`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The statement -/

/-- **`ContractBwd` at the scry gate `A 0`, the outcome up to the content of mean frames.** -/
def ContractBwdB (lib : Lib) (N : Needs) (s f : Noun) (args : List Noun) (c : Straight TM) : Prop :=
  ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (ti tm : Trace),
    (∀ st, Inv st → N ≤ ν st) → OracleSteps Inv ν O → SkaModel.OracleBwd lib Inv ν O →
    ∀ st ton st', Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
    execEntry lib O st c args ti (A 0) = some (ton, st') →
    ∃ r, Mink lib (A 0) tm s f r ∧ blur (some ton) = blur (some r)

/-- `ContractBwdB` is a weakening of `ContractBwd`: one gate, and related tones are the same up to the content
of mean frames. -/
theorem ContractBwd.toB {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c : Straight TM}
    (h : ContractBwd lib N s f args c) : ContractBwdB lib N s f args c := by
  intro σ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  obtain ⟨r, hM, hTR⟩ := h σ Inv ν O (A 0) ti tm hle hS hB st ton st' hI htm hrun
  exact ⟨r, hM, hTR.blur⟩

/-! ## 2. The named hypothesis on the traces at a call -/

/-- **(CALL-TRACE), by arguments: the code makes its calls at traces that stand for a trace of `+mink`.**  A
NAMED HYPOTHESIS.  `N` is what the code was compiled against.  For every needs `N'` above `N`, every tone `e`
that is not a product, every subject that fits and its split: if the code, entered at a trace that stands
(`Stands libT N'`), returns under the oracle of the converse with the escape `e` also at every call at a trace
that stands for none, then it returns under the oracle of the converse itself, the same up to the content of
mean frames. -/
def TraceIn (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (N' : Needs) (e : Tone) (q : σ) (t : Trace) (subj : Noun) (vals : List Noun) (a : Tone × σ),
    N ≤ N' → (∀ p, e ≠ Tone.zero p) → Stands libT N' t → Fits (gul := gul) code nm subj → SkaModel.Fits b.less subj →
    split str.need subj = some vals →
    execEntry libT ((escH (gul := gul) code need e).escAt (Stands libT N') e) q str vals t gul = some a →
    ∃ a', execEntry libT (escH (gul := gul) code need e) q str vals t gul = some a' ∧ blur (some a.1) = blur (some a'.1)

/-- **(CALL-TRACE) at `mono` `&`.**  A NAMED HYPOTHESIS. -/
def TraceInMono (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (N' : Needs) (e : Tone) (q : σ) (t : Trace) (subj : Noun) (a : Tone × σ),
    N ≤ N' → (∀ p, e ≠ Tone.zero p) → Stands libT N' t → Fits (gul := gul) code nm subj →
    execEntry libT ((escH (gul := gul) code need e).escAt (Stands libT N') e) q str [subj] t gul = some a →
    ∃ a', execEntry libT (escH (gul := gul) code need e) q str [subj] t gul = some a' ∧ blur (some a.1) = blur (some a'.1)

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-! ## 3. The outcome, for a simulation at the traces of a set -/

/-- **(BWD) against an oracle with a state, with the outcome, for a simulation at the traces of `G` only**:
`out_of_simE` where the simulation is asked at the traces of a set `G` that need not be closed under a push.
`htr`: at this entry, the escape for a trace is not taken (the instance of `TraceIn`). -/
theorem out_of_simT {τ : Type} {T : Tone → Tone → Prop} {G : Trace → Prop} {I : τ → σ → Prop} {E0 E1 : Prop}
    (hT : ToneSim T) {e0 e1 : Tone} (he0 : ∀ p, e0 ≠ Tone.zero p) (he1 : ∀ p, e1 ≠ Tone.zero p)
    (hne : blur (some e0) ≠ blur (some e1)) {O : Oracle τ}
    (h0 : OracleSimE T G I E0 e0 gul O (escH (gul := gul) (σ := σ) code need e0))
    (h1 : OracleSimE T G I E1 e1 gul O (escH (gul := gul) (σ := σ) code need e1))
    {b : Bell} {nm : Nomm} {str : Straight TM} (hX : FinBwdX (gul := gul) need code b nm str) (hF : FinAt (gul := gul) need code b nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    {s : τ} {q : σ} (hI : I s q) {trace : Trace} {subj : Noun} {vals : List Noun}
    (htr : ∀ (e : Tone) (a : Tone × σ), (∀ p, e ≠ Tone.zero p) →
      execEntry libT ((escH (gul := gul) code need e).escAt G e) q str vals trace gul = some a →
      ∃ a', execEntry libT (escH (gul := gul) code need e) q str vals trace gul = some a' ∧
        blur (some a.1) = blur (some a'.1))
    (hf : Fits (gul := gul) code nm subj) (hb : SkaModel.Fits b.less subj) (hs : split str.need subj = some vals)
    {ton : Tone} {s' : τ} (hrun : execEntry libT O s str vals trace gul = some (ton, s')) :
    ∃ fuel r x, nommF libT gul code fuel trace subj nm = some r ∧ T ton x ∧ blur (some x) = blur (some r) := by
  obtain ⟨x0, q0, hB0, c0⟩ := execEntry_simE (P := fun _ => True) hT (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) he0 h0.escAt libT str vals trace hI trivial hrun
  obtain ⟨x1, q1, hB1, c1⟩ := execEntry_simE (P := fun _ => True) hT (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) he1 h1.escAt libT str vals trace hI trivial hrun
  obtain ⟨a0, hA0, hbl0⟩ := htr e0 (x0, q0) he0 hB0
  obtain ⟨a1, hA1, hbl1⟩ := htr e1 (x1, q1) he1 hB1
  have X0 := escH_exact (gul := gul) (σ := σ) hdet hdetT e0
  have X1 := escH_exact (gul := gul) (σ := σ) hdet hdetT e1
  obtain ⟨fuel, hfu⟩ := hX _ q trace subj vals X0 hf hb hs (by rw [hA0]; rfl)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
  have F0 := hF _ q trace subj vals fuel ((X0.fwd (fuel + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf hb hfu hs
  have F1 := hF _ q trace subj vals fuel ((X1.fwd (fuel + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf hb hfu hs
  rw [hA0, hr] at F0
  rw [hA1, hr] at F1
  have G0 : blur (some x0) = blur (some r) := hbl0.trans F0
  have G1 : blur (some x1) = blur (some r) := hbl1.trans F1
  rcases c0 with ⟨t0, -⟩ | ⟨-, rfl⟩
  · exact ⟨fuel, r, x0, hr, t0, G0⟩
  · rcases c1 with ⟨t1, -⟩ | ⟨-, rfl⟩
    · exact ⟨fuel, r, x1, hr, t1, G1⟩
    · exact absurd (G0.trans G1.symm) hne

/-- The same at `mono` `&`. -/
theorem out_of_simT_mono {τ : Type} {T : Tone → Tone → Prop} {G : Trace → Prop} {I : τ → σ → Prop}
    {E0 E1 : Prop}
    (hT : ToneSim T) {e0 e1 : Tone} (he0 : ∀ p, e0 ≠ Tone.zero p) (he1 : ∀ p, e1 ≠ Tone.zero p)
    (hne : blur (some e0) ≠ blur (some e1)) {O : Oracle τ}
    (h0 : OracleSimE T G I E0 e0 gul O (escH (gul := gul) (σ := σ) code need e0))
    (h1 : OracleSimE T G I E1 e1 gul O (escH (gul := gul) (σ := σ) code need e1))
    {nm : Nomm} {str : Straight TM} (hX : FinMonoBwdX (gul := gul) need code nm str) (hF : FinMonoAt (gul := gul) need code nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    {s : τ} {q : σ} (hI : I s q) {trace : Trace} {subj : Noun}
    (htr : ∀ (e : Tone) (a : Tone × σ), (∀ p, e ≠ Tone.zero p) →
      execEntry libT ((escH (gul := gul) code need e).escAt G e) q str [subj] trace gul = some a →
      ∃ a', execEntry libT (escH (gul := gul) code need e) q str [subj] trace gul = some a' ∧
        blur (some a.1) = blur (some a'.1))
    (hf : Fits (gul := gul) code nm subj)
    {ton : Tone} {s' : τ} (hrun : execEntry libT O s str [subj] trace gul = some (ton, s')) :
    ∃ fuel r x, nommF libT gul code fuel trace subj nm = some r ∧ T ton x ∧ blur (some x) = blur (some r) := by
  obtain ⟨x0, q0, hB0, c0⟩ := execEntry_simE (P := fun _ => True) hT (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) he0 h0.escAt libT str [subj] trace hI trivial hrun
  obtain ⟨x1, q1, hB1, c1⟩ := execEntry_simE (P := fun _ => True) hT (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) he1 h1.escAt libT str [subj] trace hI trivial hrun
  obtain ⟨a0, hA0, hbl0⟩ := htr e0 (x0, q0) he0 hB0
  obtain ⟨a1, hA1, hbl1⟩ := htr e1 (x1, q1) he1 hB1
  have X0 := escH_exact (gul := gul) (σ := σ) hdet hdetT e0
  have X1 := escH_exact (gul := gul) (σ := σ) hdet hdetT e1
  obtain ⟨fuel, hfu⟩ := hX _ q trace subj X0 hf (by rw [hA0]; rfl)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
  have F0 := hF.2 _ q trace subj fuel (X0.fwd fuel) hf hfu
  have F1 := hF.2 _ q trace subj fuel (X1.fwd fuel) hf hfu
  rw [hA0, hr] at F0
  rw [hA1, hr] at F1
  have G0 : blur (some x0) = blur (some r) := hbl0.trans F0
  have G1 : blur (some x1) = blur (some r) := hbl1.trans F1
  rcases c0 with ⟨t0, -⟩ | ⟨-, rfl⟩
  · exact ⟨fuel, r, x0, hr, t0, G0⟩
  · rcases c1 with ⟨t1, -⟩ | ⟨-, rfl⟩
    · exact ⟨fuel, r, x1, hr, t1, G1⟩
    · exact absurd (G0.trans G1.symm) hne

/-! ## 4. The backward clause of the contract -/

/-- **The backward clause of the contract of the code by arguments of a bell, at the scry gate `A 0`, the
outcome up to the content of mean frames.**  `str` is the code by arguments of the bell `b`, compiled of the
nomm `nm`, which stands for the formula `f` on the subjects of `P` (`hA`; at the nomm of the table it is `hc b
nm hcb` with `P` = the sock of the bell and `f` = its formula; at the inlined nomm it is (INLINE)); `N` is what
it was compiled against.  The hypotheses, with their owners in the header of the file and in the report:

* `hc`: `CodeOK` of the table; `hdet`, `hdetT`: (NEED-DET) in its two directions;
* `hNa`: the needs by arguments of the table are in `N`; `hNm`: `N` answers by subject at every bell that has a
  nomm;
* `hX`: (BWD) for the exact oracles; `hF`: (FIN);
* `htr`: (CALL-TRACE), the named hypothesis on the traces. -/
theorem contractBwdB_nary {N : Needs} (hc : CodeOK libT code) (hdet : NeedDet (gul := (A 0)) code need)
    (hdetT : NeedDetT (gul := (A 0)) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} {P : Noun → Prop} {f : Noun} (hA : Annot libT code P f nm)
    (hX : FinBwdX (gul := (A 0)) need code b nm str) (hF : FinAt (gul := (A 0)) need code b nm str) (htr : TraceIn (gul := (A 0)) N need code b nm str)
    {s : Noun} {vals : List Noun} (hP : P s) (hf : Fits (gul := (A 0)) code nm s) (hb : SkaModel.Fits b.less s)
    (hs : split str.need s = some vals) :
    ContractBwdB libT N s f vals str := by
  intro τ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  have hN : N ≤ ν st := hle st hI
  have hN' : Needs.le N (ν st) := hN
  have sim : ∀ e : Tone, OracleSimE (fun a b : Tone => blur (some a) = blur (some b)) (Stands libT (ν st))
      (fun (x : τ) (_ : Unit) => Inv x ∧ ν st ≤ ν x) True e (A 0) O (escH (gul := (A 0)) (σ := Unit) code need e) :=
    fun e => contract_simE (gul := A 0) hc hdet hdetT (fun b nd h => hN' b false nd (hNa b nd h))
      (fun b nm h => let ⟨nd, hnd⟩ := hNm b nm h; ⟨nd, hN' b true nd hnd⟩) (fun _ hx => hx.2)
      (hS.from (ν st)) (hB.weaken fun _ hx => hx.1) e
  obtain ⟨fuel, r, x, hr, hT, hbl⟩ := out_of_simT (gul := A 0) (q := ()) toneSim_blur (e0 := Tone.one (A 0))
    (e1 := Tone.one (A 1)) (fun p h => by cases h) (fun p h => by cases h) blur_one_ne (sim _) (sim _) hX hF
    hdet hdetT ⟨hI, Needs.le_refl _⟩
    (fun e a he h => htr (ν st) e () ti s vals a hN he ⟨tm, htm⟩ hf hb hs h) hf hb hs hrun
  obtain ⟨r2, hr2, hb2⟩ :=
    isSome_of_blur (nommF_blur code (A 0) fuel ti tm s nm (forall2_frameRel_blur htm)) hr
  exact ⟨r2, (nomm_agree libT (A 0) code hc hA hP tm r2).2 ⟨fuel, hr2⟩, (hT.trans hbl).trans hb2⟩

/-- **The same for a code by subject** (a `%dire` at `mono` `&`, and the code of a `%full` poke), compiled of
the nomm `nm`, which stands for the formula `f` on the subjects of `P`. -/
theorem contractBwdB_mono {N : Needs} (hc : CodeOK libT code) (hdet : NeedDet (gul := (A 0)) code need)
    (hdetT : NeedDetT (gul := (A 0)) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {nm : Nomm} {str : Straight TM} {P : Noun → Prop} {f : Noun} (hA : Annot libT code P f nm)
    (hX : FinMonoBwdX (gul := (A 0)) need code nm str) (hF : FinMonoAt (gul := (A 0)) need code nm str) (htr : TraceInMono (gul := (A 0)) N need code nm str)
    {s : Noun} (hP : P s) (hf : Fits (gul := (A 0)) code nm s) :
    ContractBwdB libT N s f [s] str := by
  intro τ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  have hN : N ≤ ν st := hle st hI
  have hN' : Needs.le N (ν st) := hN
  have sim : ∀ e : Tone, OracleSimE (fun a b : Tone => blur (some a) = blur (some b)) (Stands libT (ν st))
      (fun (x : τ) (_ : Unit) => Inv x ∧ ν st ≤ ν x) True e (A 0) O (escH (gul := (A 0)) (σ := Unit) code need e) :=
    fun e => contract_simE (gul := A 0) hc hdet hdetT (fun b nd h => hN' b false nd (hNa b nd h))
      (fun b nm h => let ⟨nd, hnd⟩ := hNm b nm h; ⟨nd, hN' b true nd hnd⟩) (fun _ hx => hx.2)
      (hS.from (ν st)) (hB.weaken fun _ hx => hx.1) e
  obtain ⟨fuel, r, x, hr, hT, hbl⟩ := out_of_simT_mono (gul := A 0) (q := ()) toneSim_blur (e0 := Tone.one (A 0))
    (e1 := Tone.one (A 1)) (fun p h => by cases h) (fun p h => by cases h) blur_one_ne (sim _) (sim _) hX hF
    hdet hdetT ⟨hI, Needs.le_refl _⟩
    (fun e a he h => htr (ν st) e () ti s a hN he ⟨tm, htm⟩ hf h) hf hrun
  obtain ⟨r2, hr2, hb2⟩ :=
    isSome_of_blur (nommF_blur code (A 0) fuel ti tm s nm (forall2_frameRel_blur htm)) hr
  exact ⟨r2, (nomm_agree libT (A 0) code hc hA hP tm r2).2 ⟨fuel, hr2⟩, (hT.trans hbl).trans hb2⟩

/-! ## 5. At an entry of the table that is the model's compile -/

/-- **The backward clause of the contract of an entry by arguments that is the model's compile** (`NaryOKB`:
track FIN's `NaryOK` with (PURE-T) and (SURE-READ-T) of the environment), at a bell of the table: (BWD) is
`finBwd_of_naryB`, (FIN) is `finAt_of_nary`, `Fits` is `fits_of_table`.  Left: `CodeOK`, (FOL), (NEED-DET) in
its two directions, the two facts of the needs, and (CALL-TRACE). -/
theorem contractBwdB_naryB {N : Needs} (hc : CodeOK libT code) (hfol : FolOK (gul := (A 0)) code) (hdet : NeedDet (gul := (A 0)) code need)
    (hdetT : NeedDetT (gul := (A 0)) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} (hcb : code b = some nm) (h : NaryOKB (gul := (A 0)) need code b nm str)
    (htr : TraceIn (gul := (A 0)) N need code b nm str)
    {s : Noun} {vals : List Noun} (hb : SkaModel.Fits b.less s) (hs : split str.need s = some vals) :
    ContractBwdB libT N s b.fol vals str :=
  contractBwdB_nary hc hdet hdetT hNa hNm (hc b nm hcb) (FinBwd.toX (finBwd_of_naryB hc hcb hdet hdetT h))
    (finAt_of_nary hc hcb h.toNaryOK) htr hb (fits_of_table hc hfol hcb hb) hb hs

/-- **The same for an entry by subject that is the model's compile** (`MonoOKB`). -/
theorem contractBwdB_monoB {N : Needs} (hc : CodeOK libT code) (hfol : FolOK (gul := (A 0)) code) (hdet : NeedDet (gul := (A 0)) code need)
    (hdetT : NeedDetT (gul := (A 0)) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} (hcb : code b = some nm) (h : MonoOKB (gul := (A 0)) need code nm str)
    (htr : TraceInMono (gul := (A 0)) N need code nm str) {s : Noun} (hb : SkaModel.Fits b.less s) :
    ContractBwdB libT N s b.fol [s] str :=
  contractBwdB_mono hc hdet hdetT hNa hNm (hc b nm hcb) (FinMonoBwd.toX (finMonoBwd_of_monoB hc hdet hdetT h))
    (finMonoAt_of_mono hc h.toMonoOK) htr hb (fits_of_table hc hfol hcb hb)

end

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.ContractBwd.toB
#print axioms Formalization.SkaModel.RunSpec.out_of_simT
#print axioms Formalization.SkaModel.RunSpec.out_of_simT_mono
#print axioms Formalization.SkaModel.RunSpec.contractBwdB_nary
#print axioms Formalization.SkaModel.RunSpec.contractBwdB_mono
#print axioms Formalization.SkaModel.RunSpec.contractBwdB_naryB
#print axioms Formalization.SkaModel.RunSpec.contractBwdB_monoB

import lemmas.Bwd.BwdLiftTop
import lemmas.Bwd.BwdLiftTrace
import lemmas.Fin.FinInlineW

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), the lift of route (B), part four: the backward clause of the contract at every scry gate
(track BWD, run four)

`ContractBwdB` (`BwdContractB.lean`) is the backward clause of the contract AT the scry gate `A 0`, because
route (B) held at that gate only.  With the `L` forms of `BwdLiftFin.lean` and `BwdLiftTop.lean` the same proof
gives the clause at every gate:

* `ContractBwdAt gul lib N s f args c`: the text of `ContractBwdB` at the scry gate `gul` (`contractBwdB_iff_at`:
  `ContractBwdB` is its instance at `A 0`, by definition); `ContractBwdG`: at every gate.
  `ContractBwd.toAt`, `ContractBwd.toG`: both are weakenings of `ContractBwd` (related tones are the same up to
  the content of mean frames).
* `out_of_simTL`, `out_of_simTL_mono`: `out_of_simT` for a subject that fits at every library.
* `contractBwdAt_nary`, `contractBwdAt_mono`: the clause of the code of a bell at the gate, from (BWD) for the
  exact oracles in its `L` form.
* `contractBwdAt_naryB`, `contractBwdAt_monoB`, `contractBwdG_naryB`, `contractBwdG_monoB`: the clause at an
  entry of the table that is the model's compile in an environment that is right at every library (`NaryOKBL`,
  `MonoOKBL`), with (BWD) and (FIN) discharged.

WHAT IS TAKEN AT EVERY LIBRARY (plain `∀ lib' : Lib`): `CodeOK`, (FOL), and inside `NaryOKBL` / `MonoOKBL` the
`EnvOK` and `SureRead` of the environment.  At the section's library only: (NEED-DET) in its two directions, the
total facts (PURE-T), (SURE-READ-T) of the environment, and (CALL-TRACE) in its `L` form (`TraceInL`, the named
hypothesis; `TraceIn.toL` gives it, and from (LAW-IN) at every library it is `traceInL_of_law`,
`BwdLiftTrace.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The statement -/

/-- **The backward clause of the contract at the scry gate `gul`, the outcome up to the content of mean
frames**: the text of `ContractBwdB` with the gate free. -/
def ContractBwdAt (gul : Noun) (lib : Lib) (N : Needs) (s f : Noun) (args : List Noun) (c : Straight TM) : Prop :=
  ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (ti tm : Trace),
    (∀ st, Inv st → N ≤ ν st) → OracleSteps Inv ν O → SkaModel.OracleBwd lib Inv ν O →
    ∀ st ton st', Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
    execEntry lib O st c args ti gul = some (ton, st') →
    ∃ r, Mink lib gul tm s f r ∧ blur (some ton) = blur (some r)

/-- **The backward clause of the contract at every scry gate, the outcome up to the content of mean frames.** -/
def ContractBwdG (lib : Lib) (N : Needs) (s f : Noun) (args : List Noun) (c : Straight TM) : Prop :=
  ∀ gul : Noun, ContractBwdAt gul lib N s f args c

/-- `ContractBwdB` is `ContractBwdAt` at the gate `A 0`, by definition. -/
theorem contractBwdB_iff_at {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c : Straight TM} :
    ContractBwdB lib N s f args c ↔ ContractBwdAt (A 0) lib N s f args c := Iff.rfl

theorem ContractBwdG.toB {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c : Straight TM}
    (h : ContractBwdG lib N s f args c) : ContractBwdB lib N s f args c := h (A 0)

/-- `ContractBwdAt` is a weakening of `ContractBwd`: related tones are the same up to the content of mean
frames. -/
theorem ContractBwd.toAt {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c : Straight TM}
    (h : ContractBwd lib N s f args c) (gul : Noun) : ContractBwdAt gul lib N s f args c := by
  intro σ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  obtain ⟨r, hM, hTR⟩ := h σ Inv ν O gul ti tm hle hS hB st ton st' hI htm hrun
  exact ⟨r, hM, hTR.blur⟩

theorem ContractBwd.toG {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c : Straight TM}
    (h : ContractBwd lib N s f args c) : ContractBwdG lib N s f args c := fun gul => ContractBwd.toAt h gul

theorem FinBwdL.toX {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinBwdL (gul := gul) need code b nm str) : FinBwdXL (gul := gul) need code b nm str :=
  fun O st trace subj vals hO => h O st trace subj vals hO.bwd (hO.fwd 0).trace

theorem FinMonoBwdL.toX {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : FinMonoBwdL (gul := gul) need code nm str) :
    FinMonoBwdXL (gul := gul) need code nm str :=
  fun O st trace subj hO => h O st trace subj hO.bwd (hO.fwd 0).trace

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-! ## 2. The outcome, for a simulation at the traces of a set, `L` form -/

/-- **(BWD) against an oracle with a state, with the outcome, for a simulation at the traces of `G` only**:
`out_of_simE` where the simulation is asked at the traces of a set `G` that need not be closed under a push.
`htr`: at this entry, the escape for a trace is not taken (the instance of `TraceIn`). -/
theorem out_of_simTL {τ : Type} {T : Tone → Tone → Prop} {G : Trace → Prop} {I : τ → σ → Prop} {E0 E1 : Prop}
    (hT : ToneSim T) {e0 e1 : Tone} (he0 : ∀ p, e0 ≠ Tone.zero p) (he1 : ∀ p, e1 ≠ Tone.zero p)
    (hne : blur (some e0) ≠ blur (some e1)) {O : Oracle τ}
    (h0 : OracleSimE T G I E0 e0 gul O (escH (gul := gul) (σ := σ) code need e0))
    (h1 : OracleSimE T G I E1 e1 gul O (escH (gul := gul) (σ := σ) code need e1))
    {b : Bell} {nm : Nomm} {str : Straight TM} (hX : FinBwdXL (gul := gul) need code b nm str) (hF : FinAtW (gul := gul) need code b nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    {s : τ} {q : σ} (hI : I s q) {trace : Trace} {subj : Noun} {vals : List Noun}
    (htr : ∀ (e : Tone) (a : Tone × σ), (∀ p, e ≠ Tone.zero p) →
      execEntry libT ((escH (gul := gul) code need e).escAt G e) q str vals trace gul = some a →
      ∃ a', execEntry libT (escH (gul := gul) code need e) q str vals trace gul = some a' ∧
        blur (some a.1) = blur (some a'.1))
    (hf : FitsL (gul := gul) code nm subj) (hb : SkaModel.Fits b.less subj) (hs : split str.need subj = some vals)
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
  have F0 := hF _ q trace subj vals fuel (fun n => (X0.fwd (n + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf.here hb hfu hs
  have F1 := hF _ q trace subj vals fuel (fun n => (X1.fwd (n + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf.here hb hfu hs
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
theorem out_of_simTL_mono {τ : Type} {T : Tone → Tone → Prop} {G : Trace → Prop} {I : τ → σ → Prop}
    {E0 E1 : Prop}
    (hT : ToneSim T) {e0 e1 : Tone} (he0 : ∀ p, e0 ≠ Tone.zero p) (he1 : ∀ p, e1 ≠ Tone.zero p)
    (hne : blur (some e0) ≠ blur (some e1)) {O : Oracle τ}
    (h0 : OracleSimE T G I E0 e0 gul O (escH (gul := gul) (σ := σ) code need e0))
    (h1 : OracleSimE T G I E1 e1 gul O (escH (gul := gul) (σ := σ) code need e1))
    {nm : Nomm} {str : Straight TM} (hX : FinMonoBwdXL (gul := gul) need code nm str) (hF : FinMonoAt (gul := gul) need code nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    {s : τ} {q : σ} (hI : I s q) {trace : Trace} {subj : Noun}
    (htr : ∀ (e : Tone) (a : Tone × σ), (∀ p, e ≠ Tone.zero p) →
      execEntry libT ((escH (gul := gul) code need e).escAt G e) q str [subj] trace gul = some a →
      ∃ a', execEntry libT (escH (gul := gul) code need e) q str [subj] trace gul = some a' ∧
        blur (some a.1) = blur (some a'.1))
    (hf : FitsL (gul := gul) code nm subj)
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
  have F0 := hF.2 _ q trace subj fuel (X0.fwd fuel) hf.here hfu
  have F1 := hF.2 _ q trace subj fuel (X1.fwd fuel) hf.here hfu
  rw [hA0, hr] at F0
  rw [hA1, hr] at F1
  have G0 : blur (some x0) = blur (some r) := hbl0.trans F0
  have G1 : blur (some x1) = blur (some r) := hbl1.trans F1
  rcases c0 with ⟨t0, -⟩ | ⟨-, rfl⟩
  · exact ⟨fuel, r, x0, hr, t0, G0⟩
  · rcases c1 with ⟨t1, -⟩ | ⟨-, rfl⟩
    · exact ⟨fuel, r, x1, hr, t1, G1⟩
    · exact absurd (G0.trans G1.symm) hne

/-! ## 3. The backward clause of the contract, at every scry gate -/

/-- **The backward clause of the contract of the code by arguments of a bell, at every scry gate, the outcome up
to the content of mean frames** (`contractBwdB_nary` at the section gate, for a subject that fits at every
library).  `str` is the code by arguments of the bell `b`, compiled of the
nomm `nm`, which stands for the formula `f` on the subjects of `P` (`hA`; at the nomm of the table it is `hc b
nm hcb` with `P` = the sock of the bell and `f` = its formula; at the inlined nomm it is (INLINE)); `N` is what
it was compiled against.  The hypotheses, with their owners in the header of the file and in the report:

* `hc`: `CodeOK` of the table; `hdet`, `hdetT`: (NEED-DET) in its two directions;
* `hNa`: the needs by arguments of the table are in `N`; `hNm`: `N` answers by subject at every bell that has a
  nomm;
* `hX`: (BWD) for the exact oracles; `hF`: (FIN);
* `htr`: (CALL-TRACE), the named hypothesis on the traces. -/
theorem contractBwdAt_nary {N : Needs} (hc : CodeOK libT code) (hdet : NeedDet (gul := gul) code need)
    (hdetT : NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} {P : Noun → Prop} {f : Noun} (hA : Annot libT code P f nm)
    (hX : FinBwdXL (gul := gul) need code b nm str) (hF : FinAtW (gul := gul) need code b nm str) (htr : TraceInL (gul := gul) N need code b nm str)
    {s : Noun} {vals : List Noun} (hP : P s) (hf : FitsL (gul := gul) code nm s) (hb : SkaModel.Fits b.less s)
    (hs : split str.need s = some vals) :
    ContractBwdAt gul libT N s f vals str := by
  intro τ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  have hN : N ≤ ν st := hle st hI
  have hN' : Needs.le N (ν st) := hN
  have sim : ∀ e : Tone, OracleSimE (fun a b : Tone => blur (some a) = blur (some b)) (Stands libT (ν st))
      (fun (x : τ) (_ : Unit) => Inv x ∧ ν st ≤ ν x) True e gul O (escH (gul := gul) (σ := Unit) code need e) :=
    fun e => contract_simE (gul := gul) hc hdet hdetT (fun b nd h => hN' b false nd (hNa b nd h))
      (fun b nm h => let ⟨nd, hnd⟩ := hNm b nm h; ⟨nd, hN' b true nd hnd⟩) (fun _ hx => hx.2)
      (hS.from (ν st)) (hB.weaken fun _ hx => hx.1) e
  obtain ⟨fuel, r, x, hr, hT, hbl⟩ := out_of_simTL (gul := gul) (q := ()) toneSim_blur (e0 := Tone.one (A 0))
    (e1 := Tone.one (A 1)) (fun p h => by cases h) (fun p h => by cases h) blur_one_ne (sim _) (sim _) hX hF
    hdet hdetT ⟨hI, Needs.le_refl _⟩
    (fun e a he h => htr (ν st) e () ti s vals a hN he ⟨tm, htm⟩ hf hb hs h) hf hb hs hrun
  obtain ⟨r2, hr2, hb2⟩ :=
    isSome_of_blur (nommF_blur code gul fuel ti tm s nm (forall2_frameRel_blur htm)) hr
  exact ⟨r2, (nomm_agree libT gul code hc hA hP tm r2).2 ⟨fuel, hr2⟩, (hT.trans hbl).trans hb2⟩

/-- **The same for a code by subject** (a `%dire` at `mono` `&`, and the code of a `%full` poke), compiled of
the nomm `nm`, which stands for the formula `f` on the subjects of `P`. -/
theorem contractBwdAt_mono {N : Needs} (hc : CodeOK libT code) (hdet : NeedDet (gul := gul) code need)
    (hdetT : NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {nm : Nomm} {str : Straight TM} {P : Noun → Prop} {f : Noun} (hA : Annot libT code P f nm)
    (hX : FinMonoBwdXL (gul := gul) need code nm str) (hF : FinMonoAt (gul := gul) need code nm str) (htr : TraceInMonoL (gul := gul) N need code nm str)
    {s : Noun} (hP : P s) (hf : FitsL (gul := gul) code nm s) :
    ContractBwdAt gul libT N s f [s] str := by
  intro τ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  have hN : N ≤ ν st := hle st hI
  have hN' : Needs.le N (ν st) := hN
  have sim : ∀ e : Tone, OracleSimE (fun a b : Tone => blur (some a) = blur (some b)) (Stands libT (ν st))
      (fun (x : τ) (_ : Unit) => Inv x ∧ ν st ≤ ν x) True e gul O (escH (gul := gul) (σ := Unit) code need e) :=
    fun e => contract_simE (gul := gul) hc hdet hdetT (fun b nd h => hN' b false nd (hNa b nd h))
      (fun b nm h => let ⟨nd, hnd⟩ := hNm b nm h; ⟨nd, hN' b true nd hnd⟩) (fun _ hx => hx.2)
      (hS.from (ν st)) (hB.weaken fun _ hx => hx.1) e
  obtain ⟨fuel, r, x, hr, hT, hbl⟩ := out_of_simTL_mono (gul := gul) (q := ()) toneSim_blur (e0 := Tone.one (A 0))
    (e1 := Tone.one (A 1)) (fun p h => by cases h) (fun p h => by cases h) blur_one_ne (sim _) (sim _) hX hF
    hdet hdetT ⟨hI, Needs.le_refl _⟩
    (fun e a he h => htr (ν st) e () ti s a hN he ⟨tm, htm⟩ hf h) hf hrun
  obtain ⟨r2, hr2, hb2⟩ :=
    isSome_of_blur (nommF_blur code gul fuel ti tm s nm (forall2_frameRel_blur htm)) hr
  exact ⟨r2, (nomm_agree libT gul code hc hA hP tm r2).2 ⟨fuel, hr2⟩, (hT.trans hbl).trans hb2⟩

/-! ## 4. At an entry of the table that is the model's compile, every gate -/

/-- **The backward clause of the contract of an entry by arguments that is the model's compile, at the scry gate
`gul`** (`NaryOKBL`: the environment is right at every library): (BWD) is `finBwdL_of_naryB`, (FIN) is
`finAt_of_nary`, the subject's `Fits` at every library is `fits_of_table` there.  Left: `CodeOK` and (FOL) at
every library, (NEED-DET) in its two directions, the two facts of the needs, and (CALL-TRACE). -/
theorem contractBwdAt_naryB {N : Needs} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hfol : ∀ lib' : Lib, @FolOK lib' ⟨⟩ code gul) (hdet : NeedDet (gul := gul) code need)
    (hdetT : NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} (hcb : code b = some nm)
    (h : NaryOKBL (gul := gul) need code b nm str)
    (htr : TraceInL (gul := gul) N need code b nm str)
    {s : Noun} {vals : List Noun} (hb : SkaModel.Fits b.less s) (hs : split str.need s = some vals) :
    ContractBwdAt gul libT N s b.fol vals str :=
  contractBwdAt_nary (hc libS) hdet hdetT hNa hNm (hc libS b nm hcb)
    (FinBwdL.toX (finBwdL_of_naryB hc hcb (hc libS b nm hcb) hdet hdetT h))
    (FinAt.toW (gul := gul) (finAt_of_nary (hc libS) hcb h.toNaryOKB.toNaryOK)) htr hb
    (fun lib' => @fits_of_table lib' ⟨⟩ gul code (hc lib') (hfol lib') b nm s hcb hb) hb hs

/-- **The same for an entry by subject that is the model's compile** (`MonoOKBL`). -/
theorem contractBwdAt_monoB {N : Needs} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hfol : ∀ lib' : Lib, @FolOK lib' ⟨⟩ code gul) (hdet : NeedDet (gul := gul) code need)
    (hdetT : NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} (hcb : code b = some nm)
    (h : MonoOKBL (gul := gul) need code nm str)
    (htr : TraceInMonoL (gul := gul) N need code nm str) {s : Noun} (hb : SkaModel.Fits b.less s) :
    ContractBwdAt gul libT N s b.fol [s] str :=
  contractBwdAt_mono (hc libS) hdet hdetT hNa hNm (hc libS b nm hcb)
    (FinMonoBwdL.toX (finMonoBwdL_of_monoB hc hdet hdetT h))
    (finMonoAt_of_mono (hc libS) h.toMonoOKB.toMonoOK) htr hb
    (fun lib' => @fits_of_table lib' ⟨⟩ gul code (hc lib') (hfol lib') b nm s hcb hb)

/-- **The backward clause of the contract of an entry by arguments that is the model's compile, at EVERY scry
gate**: every hypothesis that names a gate is taken at every gate. -/
theorem contractBwdG_naryB {N : Needs} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hfol : ∀ (lib' : Lib) (gul : Noun), @FolOK lib' ⟨⟩ code gul)
    (hdet : ∀ gul : Noun, NeedDet (gul := gul) code need)
    (hdetT : ∀ gul : Noun, NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} (hcb : code b = some nm)
    (h : ∀ gul : Noun, NaryOKBL (gul := gul) need code b nm str)
    (htr : ∀ gul : Noun, TraceInL (gul := gul) N need code b nm str)
    {s : Noun} {vals : List Noun} (hb : SkaModel.Fits b.less s) (hs : split str.need s = some vals) :
    ContractBwdG libT N s b.fol vals str :=
  fun gul => contractBwdAt_naryB hc (fun lib' => hfol lib' gul) (hdet gul) (hdetT gul) hNa hNm hcb (h gul)
    (htr gul) hb hs

/-- **The backward clause of an entry by arguments compiled from an INLINED nomm, at one gate.**  `nm` is any
annotation of the formula of the bell at its sock (`hin`; (INLINE)), `nmc` is the nomm of the code table; at a
pessimized shape the fall runs `nmc` and `inl_same` (`lemmas/Ska/AnnotSame.lean`) carries the answer over to
`nm`.  (FIN) at the inlined nomm is FIN's `finAtW_of_naryI` (`lemmas/Fin/FinInlineW.lean`): the law against an
oracle that is right at every fuel (`FinAtW`), which is what `out_of_simTL` applies it to; the law by fuel
(`FinAt`) does not follow at a pessimized shape.  One input that `contractBwdAt_naryB` derives from
`code b = some nm` is taken as given here: the subject's `Fits` of the inlined nomm at every library (`hf`). -/
theorem contractBwdAt_naryI {N : Needs} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm nmc : Nomm} {str : Straight TM} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (h : NaryOKBL (gul := gul) need code b nm str)
    (htr : TraceInL (gul := gul) N need code b nm str)
    {s : Noun} {vals : List Noun} (hb : SkaModel.Fits b.less s) (hf : FitsL (gul := gul) code nm s)
    (hs : split str.need s = some vals) :
    ContractBwdAt gul libT N s b.fol vals str :=
  contractBwdAt_nary (hc libS) hdet hdetT hNa hNm hin
    (FinBwdL.toX (finBwdL_of_naryB hc hcb hin hdet hdetT h))
    (finAtW_of_naryI (gul := gul) (hc libS) hcb hin h.toNaryOKB.toNaryOK) htr hb hf hb hs

/-- **The backward clause of an entry by arguments compiled from an inlined nomm, at every scry gate.** -/
theorem contractBwdG_naryI {N : Needs} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hdet : ∀ gul : Noun, NeedDet (gul := gul) code need)
    (hdetT : ∀ gul : Noun, NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm nmc : Nomm} {str : Straight TM} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (h : ∀ gul : Noun, NaryOKBL (gul := gul) need code b nm str)
    (htr : ∀ gul : Noun, TraceInL (gul := gul) N need code b nm str)
    {s : Noun} {vals : List Noun} (hb : SkaModel.Fits b.less s)
    (hf : ∀ gul : Noun, FitsL (gul := gul) code nm s) (hs : split str.need s = some vals) :
    ContractBwdG libT N s b.fol vals str :=
  fun gul => contractBwdAt_naryI hc (hdet gul) (hdetT gul) hNa hNm hcb hin (h gul) (htr gul) hb
    (hf gul) hs

/-- **The same for an entry by subject.** -/
theorem contractBwdG_monoB {N : Needs} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hfol : ∀ (lib' : Lib) (gul : Noun), @FolOK lib' ⟨⟩ code gul)
    (hdet : ∀ gul : Noun, NeedDet (gul := gul) code need)
    (hdetT : ∀ gul : Noun, NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} (hcb : code b = some nm)
    (h : ∀ gul : Noun, MonoOKBL (gul := gul) need code nm str)
    (htr : ∀ gul : Noun, TraceInMonoL (gul := gul) N need code nm str) {s : Noun}
    (hb : SkaModel.Fits b.less s) :
    ContractBwdG libT N s b.fol [s] str :=
  fun gul => contractBwdAt_monoB hc (fun lib' => hfol lib' gul) (hdet gul) (hdetT gul) hNa hNm hcb (h gul)
    (htr gul) hb

end

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.ContractBwd.toG
#print axioms Formalization.SkaModel.RunSpec.out_of_simTL
#print axioms Formalization.SkaModel.RunSpec.contractBwdAt_nary
#print axioms Formalization.SkaModel.RunSpec.contractBwdAt_mono
#print axioms Formalization.SkaModel.RunSpec.contractBwdG_naryB
#print axioms Formalization.SkaModel.RunSpec.contractBwdAt_naryI
#print axioms Formalization.SkaModel.RunSpec.contractBwdG_naryI
#print axioms Formalization.SkaModel.RunSpec.contractBwdG_monoB

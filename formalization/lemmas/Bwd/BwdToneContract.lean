import lemmas.Bwd.BwdLiftContract
import lemmas.Bwd.BwdStandRel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The backward clause of the contract with `ToneRel` (track BWD, run seven)

`ContractBwdAt` (`BwdLiftContract.lean`) ends in the coarse likeness.  Here the clause ends in `ToneRel lib (ν st')
ton r`, the text of `ContractBwd` at one scry gate (`ContractBwdTAt`; at every gate it IS `ContractBwd`:
`contractBwd_of_at`).

* `contract_simES`, `contract_simTS`: **the simulation at the relation `StandsFor`**: the oracle of the contract
  is simulated by the oracle of the converse, the relation indexed by the state behind the answer.  (NEED-DET)
  is not used: `OracleBwd.call` holds at every subject with the split, so it is read at the subject `refA`
  chose.
* `escAt_run`: a run under an oracle with the escape outside a set of traces is the run under the oracle, or
  ends with the escape.  So the coarse (CALL-TRACE) (`TraceInMonoL`) gives the two outcomes EQUAL when the
  escape is a block.
* `toneRel_app`: the outcome of `+mink` from the code trace stands for its outcome from the trace of `+mink`.
* `FinMonoAtS`: **the forward law by subject at the hybrid instance, under the oracle of the converse** (a
  statement; `BwdToneFin.lean` proves it from the law over answers and `NeedDetS`).
* **`contractBwdT_mono`**: the backward clause with `ToneRel` of a code by subject, from the inputs of
  `contractBwdAt_mono` and `FinMonoAtS`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The statement -/

/-- **The backward clause of the contract at the scry gate `gul`**: the text of `ContractBwd` with the gate
fixed. -/
def ContractBwdTAt (gul : Noun) (lib : Lib) (N : Needs) (s f : Noun) (args : List Noun) (c : Straight TM) : Prop :=
  ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (ti tm : Trace),
    (∀ st, Inv st → N ≤ ν st) → OracleSteps Inv ν O → SkaModel.OracleBwd lib Inv ν O →
    ∀ st ton st', Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
    execEntry lib O st c args ti gul = some (ton, st') →
    ∃ r, Mink lib gul tm s f r ∧ ToneRel lib (ν st') ton r

/-- **At every gate it is the backward half of the contract.** -/
theorem contractBwd_of_at {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c : Straight TM}
    (h : ∀ gul, ContractBwdTAt gul lib N s f args c) : ContractBwd lib N s f args c :=
  fun σ Inv ν O gul ti tm => h gul σ Inv ν O ti tm

/-- It gives the clause up to the content of mean frames. -/
theorem ContractBwdTAt.toAt {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c : Straight TM}
    (h : ContractBwdTAt gul lib N s f args c) : ContractBwdAt gul lib N s f args c := by
  intro σ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  obtain ⟨r, hM, hTR⟩ := h σ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  exact ⟨r, hM, hTR.blur⟩

/-! ## 2. The simulation at `StandsFor` -/

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **The oracle of the contract is simulated by the oracle of the converse, at the relation `StandsFor`**
(indexed by the state behind the answer), at the traces that stand for a trace of `+mink` at `N`. -/
theorem contract_simES {τ : Type} {Inv : τ → Prop} {ν : τ → Needs} {O : Oracle τ} {N : Needs}
    (hc : CodeOK libT code)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    (hle : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O) (hB : SkaModel.OracleBwd libT Inv ν O)
    (e : Tone) :
    OracleSimES (StandsFor libT N ν) (Stands libT N) (fun s (_ : σ) => Inv s) True e
      gul O (escH (gul := gul) (σ := σ) code need e) where
  call := by
    intro s q b m vals t ton s' hI hst hA
    have hI' := (hS.call s b m vals t gul ton s' hI hA).1
    by_cases hL : LegitCall code need b m vals
    · refine Or.inl ?_
      rw [escH_call_legit hL]
      unfold LegitCall at hL
      obtain ⟨hcb, hl⟩ := hL
      obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hcb
      -- the answer stands for the answer of the reference on ANY subject with the arguments
      have key : ∀ (z : Noun) (r0 : Tone) (m0 : Nat), SkaModel.Fits b.less z → argsFor (ν s) b m z = some vals →
          nommF libT gul code m0 t z nm = some r0 → StandsFor libT N ν s' ton r0 := by
        intro z r0 m0 hz ha hr0
        have hM : Mink libT gul t z b.fol r0 := (mink_ref hc hnm hz gul t r0).2 ⟨m0, hr0⟩
        obtain ⟨rr, hrr, rfl⟩ := mink_app.1 hM
        refine standsFor_call hst fun tmc htmc => ?_
        obtain ⟨r, hMr, hTR⟩ := hB.call s b m vals t gul ton s' hI hA z tmc hz ha
          (htmc.imp fun _ _ => FrameRel.mono (hle s hI))
        obtain ⟨rr', hrr', rfl⟩ := mink_app.1 hMr
        cases Mink.det hrr hrr'
        exact hTR
      -- the reference returns on a subject with the arguments on which `+mink` returns
      have ret : ∀ (z : Noun), SkaModel.Fits b.less z → argsFor (ν s) b m z = some vals →
          ∃ m1 r1, nommF libT gul code m1 t z nm = some r1 := by
        intro z hz ha
        obtain ⟨tm0, htm0⟩ := hst
        obtain ⟨r, hM, -⟩ := hB.call s b m vals t gul ton s' hI hA z tm0 hz ha
          (htm0.imp fun _ _ => FrameRel.mono (hle s hI))
        obtain ⟨rr, hrr, -⟩ := mink_app.1 hM
        obtain ⟨m1, hr1⟩ := (mink_ref hc hnm hz gul t _).1 (mink_app.2 ⟨rr, hrr, rfl⟩)
        exact ⟨m1, _, hr1⟩
      cases m with
      | false =>
        rw [if_neg (by decide)] at hl
        obtain ⟨x, hx, hv⟩ := hl
        obtain ⟨m1, r1, hr1⟩ := ret x hx (argsFor_args hNa (hle s hI) hv)
        obtain ⟨r0, h0⟩ := refA_of (gul := gul) hnm hx hv hr1
        obtain ⟨nm0, x0, m0, hb0, hx0, hv0, hr0⟩ := refA_some (gul := gul) h0
        rw [hnm] at hb0
        cases hb0
        have e3 : fallL (gul := gul) code need b false vals t = some r0 := h0
        rw [e3]
        exact ⟨r0, q, rfl, key x0 r0 m0 hx0 (argsFor_args hNa (hle s hI) hv0) hr0, hI'⟩
      | true =>
        rw [if_pos rfl] at hl
        obtain ⟨y, rfl, hy⟩ := hl
        obtain ⟨nd, hnd⟩ := hNm b nm hnm
        have ha : argsFor (ν s) b true y = some [y] := argsFor_subj (hle s hI) hnd y
        obtain ⟨m1, r1, hr1⟩ := ret y hy ha
        have e3 : fallL (gul := gul) code need b true [y] t = some r1 := refS_eq (gul := gul) hnm hr1
        rw [e3]
        exact ⟨r1, q, rfl, key y r1 m1 hy ha hr1, hI'⟩
    · exact Or.inr ⟨trivial, q, escH_call_esc hL⟩
  nok := by
    intro s q u f ton s' hI hA
    obtain ⟨r, ⟨n, hn⟩, hTR⟩ := hB.nok s u f gul ton s' hI hA
    refine ⟨r, q, ?_, standsFor_of_toneRel hTR, (hS.nok s u f gul ton s' hI hA).1⟩
    rw [escH_nok, refN_eq hn]
    rfl

/-- **The same at every trace**, into the oracle of the converse with the escape also at a trace that stands for
no trace of `+mink`. -/
theorem contract_simTS {τ : Type} {Inv : τ → Prop} {ν : τ → Needs} {O : Oracle τ} {N : Needs}
    (hc : CodeOK libT code)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    (hle : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O) (hB : SkaModel.OracleBwd libT Inv ν O)
    (e : Tone) :
    OracleSimES (StandsFor libT N ν) (fun _ => True) (fun s (_ : σ) => Inv s) True e
      gul O ((escH (gul := gul) (σ := σ) code need e).escAt (Stands libT N) e) :=
  (contract_simES (gul := gul) hc hNa hNm hle hS hB e).escAt

end

/-! ## 3. A run under an oracle with the escape outside a set -/

/-- **A run under `B.escAt G e` is the run under `B`, or ends with the escape.** -/
theorem escAt_run {Map : Type → Type} [HoonMap Map] {τ : Type} {B : Oracle τ} {G : Trace → Prop} {e : Tone}
    (he : ∀ p, e ≠ Tone.zero p) (lib : Lib) (c : Straight Map) (args : List Noun) (t : Trace) {g : Noun}
    {q : τ} {a a' : Tone × τ} (h : execEntry lib B q c args t g = some a')
    (h' : execEntry lib (B.escAt G e) q c args t g = some a) : a.1 = a'.1 ∨ a.1 = e := by
  have idsim : OracleSimE (fun x y : Tone => x = y) G (fun (s : τ) (q : τ) => s = q) False e g B B :=
    { call := fun s q b m vals t ton s' hI _ hA => Or.inl ⟨ton, s', by subst hI; exact hA, rfl, rfl⟩
      nok := fun s q u f ton s' hI hA => ⟨ton, s', by subst hI; exact hA, rfl, rfl⟩ }
  obtain ⟨ton', q', hB, hc⟩ := execEntry_simE (P := fun _ => True) toneSim_eq (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) he idsim.escAt lib c args t (s := q) (q := q) (ton := a'.1) (s' := a'.2) rfl trivial h
  rw [h'] at hB
  cases hB
  rcases hc with ⟨e1, -⟩ | ⟨-, e1⟩
  · exact Or.inl e1.symm
  · exact Or.inr e1

/-! ## 4. `+mink` from the code trace and from the trace of `+mink` -/

theorem forall2_self_of_stop {lib : Lib} {N : Needs} : ∀ {l : Trace}, (∀ fr ∈ l, stopTag fr.1 = true) →
    Forall2 (FrameRel lib N) l l
  | [], _ => Forall2.nil
  | a :: _, h => Forall2.cons (frameRel_self (h a List.mem_cons_self))
      (forall2_self_of_stop fun fr hfr => h fr (List.mem_cons_of_mem _ hfr))

/-- **The outcome of `+mink` from a trace that stands for `tm` stands for its outcome from `tm`.** -/
theorem toneRel_app {lib : Lib} {N : Needs} {g s f : Noun} {rr : Tone} {ti tm : Trace}
    (hM : Mink lib g [] s f rr) (h : Forall2 (FrameRel lib N) ti tm) : ToneRel lib N (rr.app ti) (rr.app tm) := by
  cases rr with
  | zero p => exact ToneRel.zero p
  | one p => exact ToneRel.one p
  | two q =>
    obtain ⟨pre, e, hs⟩ := mink_stop lib g [] s f q hM
    rw [List.append_nil] at e
    subst e
    exact ToneRel.two (Forall2.append (forall2_self_of_stop hs) h)

/-! ## 5. The backward clause by subject -/

/-- **The forward law by subject at the hybrid instance, under the oracle of the converse**: where the reference
returns, the run of the code under `escH`, entered at a trace that stands at a table `N0` above `N`, is alike to
it as an outcome of the instance `blurStandH libT N0`. -/
def FinMonoAtS (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (N0 : Needs) (e : Tone) (q : σ) (trace : Trace) (subj : Noun) (fuel : Nat),
    N ≤ N0 → (∀ p, e ≠ Tone.zero p) → Stands libT N0 trace → Fits (gul := gul) code nm subj →
    (nommF libT gul code fuel trace subj nm).isSome = true →
    blurO (standHO libT N0) ((execEntry libT (escH (gul := gul) code need e) q str [subj] trace gul).map (·.1)) =
      blurO (standHO libT N0) (nommF libT gul code fuel trace subj nm)

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **The backward clause of the contract, with `ToneRel`, of a code by subject** compiled of the nomm `nm`,
which stands for the formula `f` on the subjects of `P`.  The inputs of `contractBwdAt_mono`, and `hFS`: the
forward law at the hybrid instance under the oracle of the converse. -/
theorem contractBwdT_mono {N : Needs} (hc : CodeOK libT code) (hdet : NeedDet (gul := gul) code need)
    (hdetT : NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {nm : Nomm} {str : Straight TM} {P : Noun → Prop} {f : Noun} (hA : Annot libT code P f nm)
    (hX : FinMonoBwdXL (gul := gul) need code nm str) (hF : FinMonoAt (gul := gul) need code nm str)
    (htr : TraceInMonoL (gul := gul) N need code nm str)
    (hFS : FinMonoAtS (gul := gul) N need code nm str)
    {s : Noun} (hP : P s) (hf : FitsL (gul := gul) code nm s) :
    ContractBwdTAt gul libT N s f [s] str := by
  intro τ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  have hN : N ≤ ν st := hle st hI
  have hN' : Needs.le N (ν st) := hN
  have sim : ∀ e : Tone, OracleSimES (StandsFor libT (ν st) ν) (Stands libT (ν st))
      (fun (x : τ) (_ : Unit) => Inv x ∧ ν st ≤ ν x) True e gul O (escH (gul := gul) (σ := Unit) code need e) :=
    fun e => contract_simES (gul := gul) hc (fun b nd h => hN' b false nd (hNa b nd h))
      (fun b nm h => let ⟨nd, hnd⟩ := hNm b nm h; ⟨nd, hN' b true nd hnd⟩) (fun _ hx => hx.2)
      (hS.from (ν st)) (hB.weaken fun _ hx => hx.1) e
  have he0 : ∀ p, Tone.one (A 0) ≠ Tone.zero p := fun p h => by cases h
  have he1 : ∀ p, Tone.one (A 1) ≠ Tone.zero p := fun p h => by cases h
  obtain ⟨x0, q0, hB0, c0⟩ := execEntry_simES (P := fun _ => True) (toneSimS_standsFor libT (ν st) ν)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) he0 (sim _).escAt libT str [s] ti
    (q := ()) ⟨hI, Needs.le_refl _⟩ trivial hrun
  obtain ⟨x1, q1, hB1, c1⟩ := execEntry_simES (P := fun _ => True) (toneSimS_standsFor libT (ν st) ν)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) he1 (sim _).escAt libT str [s] ti
    (q := ()) ⟨hI, Needs.le_refl _⟩ trivial hrun
  obtain ⟨a0, hA0, hbl0⟩ := htr (ν st) _ () ti s (x0, q0) hN he0 ⟨tm, htm⟩ hf hB0
  obtain ⟨a1, hA1, hbl1⟩ := htr (ν st) _ () ti s (x1, q1) hN he1 ⟨tm, htm⟩ hf hB1
  have X0 := escH_exact (gul := gul) (σ := Unit) hdet hdetT (Tone.one (A 0))
  have X1 := escH_exact (gul := gul) (σ := Unit) hdet hdetT (Tone.one (A 1))
  obtain ⟨fuel, hfu⟩ := hX _ () ti s X0 hf (by rw [hA0]; rfl)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
  have F0 := hF.2 _ () ti s fuel (X0.fwd fuel) hf.here hfu
  have F1 := hF.2 _ () ti s fuel (X1.fwd fuel) hf.here hfu
  rw [hA0, hr] at F0
  rw [hA1, hr] at F1
  have G0 : blur (some x0) = blur (some r) := hbl0.trans F0
  have G1 : blur (some x1) = blur (some r) := hbl1.trans F1
  -- the end, at an escape that is a block and was not taken by the simulation
  have fin : ∀ (v : Noun) (x : Tone) (q' : Unit) (a' : Tone × Unit),
      execEntry libT ((escH (gul := gul) code need (Tone.one v)).escAt (Stands libT (ν st)) (Tone.one v)) () str [s]
        ti gul = some (x, q') →
      execEntry libT (escH (gul := gul) code need (Tone.one v)) () str [s] ti gul = some a' →
      blur (some x) = blur (some a'.1) →
      StandsFor libT (ν st) ν st' ton x → ν st ≤ ν st' →
      ∃ r, Mink libT gul tm s f r ∧ ToneRel libT (ν st') ton r := by
    intro v x q' a' hBe hAe hbl hT hst'
    have exa : x = a'.1 := by
      rcases escAt_run (fun p h => by cases h) libT str [s] ti hAe hBe with h | h
      · exact h
      · have h2 : x = Tone.one v := h
        rw [h2] at hbl ⊢
        exact (blur_one_inv hbl).symm
    have FS := hFS (ν st) (Tone.one v) () ti s fuel hN (fun p h => by cases h) ⟨tm, htm⟩ hf.here hfu
    rw [hAe, hr] at FS
    have hM : Mink libT gul ti s f r := (nomm_agree libT gul code hc hA hP ti r).2 ⟨fuel, hr⟩
    obtain ⟨rr, hrr, rfl⟩ := mink_app.1 hM
    have h3 : ToneRel libT (ν st) a'.1 (rr.app tm) := toneRel_of_alike FS (toneRel_app hrr htm)
    rw [← exa] at h3
    exact ⟨rr.app tm, mink_app.2 ⟨rr, hrr, rfl⟩, hT.2 hst' _ h3⟩
  rcases c0 with ⟨t0, i0⟩ | ⟨-, rfl⟩
  · exact fin _ x0 q0 a0 hB0 hA0 hbl0 t0 i0.2
  · rcases c1 with ⟨t1, i1⟩ | ⟨-, rfl⟩
    · exact fin _ x1 q1 a1 hB1 hA1 hbl1 t1 i1.2
    · exact absurd (G0.trans G1.symm) blur_one_ne

end

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.contract_simES
#print axioms Formalization.SkaModel.RunSpec.contract_simTS
#print axioms Formalization.SkaModel.RunSpec.escAt_run
#print axioms Formalization.SkaModel.RunSpec.toneRel_app
#print axioms Formalization.SkaModel.RunSpec.contractBwdT_mono

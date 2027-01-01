import proofs.Sound.Backward.BwdToneContract
import proofs.Sound.Compile.FinOracleM
import proofs.Sound.Run.RunGate
import proofs.Sound.Interpreter.NokBare

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SIM-FWD): the state-free oracle of `+mink` is simulated by the oracle of the contract

The forward counterpart of `contract_simES` (`BwdToneContract.lean`).  Backward, the run under the oracle `O` of the
contract was given, and the oracle of the converse followed it.  Forward, the run is produced by the law over answers
under a STATE-FREE oracle (`minkO need P c`, `proofs/Sound/Compile/FinOracleM.lean`: `+mink` with the cap `c`), and `O`
follows it: where the state-free oracle answers, `OracleFwdAt.call` / `.nok` give an answer of `O` that stands for it,
into a state with the invariant and the needs above.

* `legitCut code need A`: an oracle cut to the calls the reference knows (`LegitCall`, `BwdEsc.lean`: a bell
  with code; by subject, a subject that fits).  `minkO` answers a call by subject of EVERY bell on EVERY subject;
  `OracleFwdAt.call` says nothing at a bell the table of needs does not know, nor at a subject that does not fit.
* `srcO code need P N0 c`: **the source of the simulation**: `minkO need P c`, cut to the calls the reference knows and to
  the traces that stand at `N0` (`gate`).  The law over answers holds under it (an oracle with no answer outside the
  set is an oracle of the law, `OracleAtA.gate`), so the run it produces asks every call at a trace that stands, and
  NO law on the traces of the run is needed (the forward counterpart of `TraceInL` is not a statement).
* `Follows lib N0 Inv ν g A O`: `O` answers where `A` answers, a tone that stands (`StandsFor`, the relation of
  the converse, read the other way) for the answer of `A`, into a state with the invariant and the needs above.
* `follow A O`: the oracle between the two, on the states of `O`: the answer of `A`, the state moved as `O`
  moves it.  The relation of `execEntry_simES` is indexed by the state of the SOURCE; here the state that counts
  is that of the target, so the simulation is run twice: `A` into `follow A O` at equality, `follow A O` into `O`
  at `StandsFor` with equal states.
* **`follows_run`**: a run under `A` is followed by a run under `O`, from every state with the invariant.
* **`follows_minkO`**: `Follows` of `srcO` and an oracle of the contract: `OracleFwdAt .. n k`, the cap `c < n`.
  The bare disjunct of `OracleFwdAt.nok` (`nokBare_of_fwd`, `proofs/Sound/Interpreter/NokBare.lean`) is read only where the
  oracle of `+mink` answers an indirect call of a formula under `%bare` at one more fuel.
* **`fwd_sim`**: (SIM-FWD), the two together.

`minkO_nok_some` is the ONE lemma that reads the clause `nok` of the definition of `minkO`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

variable {σ τ : Type}
variable {gul : Noun}

/-! ## 1. The cut to the calls the reference knows, the source -/

/-- **An oracle cut to the calls the reference knows**: any other call has no answer. -/
noncomputable def legitCut (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (A : Oracle σ) :
    Oracle σ where
  call := fun st b m vals t g =>
    open Classical in if LegitCall code need b m vals then A.call st b m vals t g else none
  nok := A.nok
  rets := A.rets

theorem legitCut_call_in {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} (A : Oracle σ) {b : Bell}
    {m : Bool} {vals : List Noun} (hL : LegitCall code need b m vals) (st : σ) (t : Trace) (g : Noun) :
    (legitCut code need A).call st b m vals t g = A.call st b m vals t g := by
  show (open Classical in if LegitCall code need b m vals then A.call st b m vals t g else none) = _
  rw [ite_eq_left hL]

theorem legitCut_call_out {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} (A : Oracle σ) {b : Bell}
    {m : Bool} {vals : List Noun} (hL : ¬ LegitCall code need b m vals) (st : σ) (t : Trace) (g : Noun) :
    (legitCut code need A).call st b m vals t g = none := by
  show (open Classical in if LegitCall code need b m vals then A.call st b m vals t g else none) = _
  rw [ite_eq_right hL]

theorem legitCut_call_some {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {A : Oracle σ} {b : Bell}
    {st : σ} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun} {r : Tone × σ}
    (h : (legitCut code need A).call st b m vals t g = some r) :
    LegitCall code need b m vals ∧ A.call st b m vals t g = some r := by
  by_cases hL : LegitCall code need b m vals
  · rw [legitCut_call_in A hL] at h
    exact ⟨hL, h⟩
  · rw [legitCut_call_out A hL] at h
    cases h

/-- **The source of the simulation**: the state-free oracle of `+mink` with the cap `c`, cut to the calls the
reference knows and to the traces that stand at `N0`. -/
noncomputable def srcO (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (P : RetsOf) (N0 : Needs) (c : Nat) :
    Oracle σ :=
  gate (Stands libT N0) (legitCut code need (minkO need P c))

/-! ## 2. `Follows`, the oracle between the two, the run -/

/-- **`O` answers where `A` answers**, a tone that stands, at the table of the state behind the answer, for all
that the answer of `A` stands for at `N0`; into a state with the invariant and the needs above `N0`, where a call by
arguments has the shape it has under `A`. -/
structure Follows (lib : Lib) (N0 : Needs) (Inv : τ → Prop) (ν : τ → Needs) (g : Noun) (A : Oracle Unit)
    (O : Oracle τ) : Prop where
  call : ∀ s b m vals t a w, Inv s → N0 ≤ ν s → A.call () b m vals t g = some (a, w) →
    ∃ ton s', O.call s b m vals t g = some (ton, s') ∧ StandsFor lib N0 ν s' ton a ∧
      (m = false → (A.rets () b).getD Rets.one = (O.rets s' b).getD Rets.one) ∧ Inv s' ∧ N0 ≤ ν s'
  nok : ∀ s u f a w, Inv s → N0 ≤ ν s → A.nok () u f g = some (a, w) →
    ∃ ton s', O.nok s u f g = some (ton, s') ∧ StandsFor lib N0 ν s' ton a ∧ Inv s' ∧ N0 ≤ ν s'

/-- **The oracle between the two**: the answer of `A`, the state moved as `O` moves it, and its
shapes. -/
def follow (A : Oracle Unit) (O : Oracle τ) : Oracle τ where
  call := fun s b m vals t g =>
    (A.call () b m vals t g).bind fun x => (O.call s b m vals t g).map fun y => (x.1, y.2)
  nok := fun s u f g => (A.nok () u f g).bind fun x => (O.nok s u f g).map fun y => (x.1, y.2)
  rets := O.rets

/-- The relation of the converse read the other way is a relation the simulation takes. -/
theorem toneSimS_standsFor_rev (lib : Lib) (N0 : Needs) (ν : τ → Needs) :
    ToneSimS (fun (s : τ) (a b : Tone) => StandsFor lib N0 ν s b a) :=
  ⟨fun s a => (toneSimS_standsFor lib N0 ν).refl s a,
   fun s p b h => (toneSimS_standsFor lib N0 ν).nz s b p h,
   fun s a p h => (toneSimS_standsFor lib N0 ν).zero s p a h,
   fun s t a b h => (toneSimS_standsFor lib N0 ν).app s t b a h⟩

/-- **A run under `A` is followed by a run under `O`**, from every state with the invariant and the needs above
`N0`: the outcome under `O` stands for all that the outcome under `A` stands for. -/
theorem follows_run {lib : Lib} {N0 : Needs} {Inv : τ → Prop} {ν : τ → Needs} {g : Noun} {A : Oracle Unit}
    {O : Oracle τ} (h : Follows lib N0 Inv ν g A O) (c : Straight TM) (args : List Noun) (t : Trace)
    {s : τ} {a : Tone} {w : Unit} (hI : Inv s) (hle : N0 ≤ ν s)
    (hrun : execEntry lib A () c args t g = some (a, w)) :
    ∃ ton s', execEntry lib O s c args t g = some (ton, s') ∧ StandsFor lib N0 ν s' ton a ∧ Inv s' ∧
      N0 ≤ ν s' := by
  have he : ∀ p, Tone.one (Noun.atom 0) ≠ Tone.zero p := fun p e => by cases e
  -- the first run: `A` into the oracle between the two, at equality of tones
  have sim1 : OracleSimES (fun (_ : Unit) (x y : Tone) => x = y) (fun _ => True)
      (fun (_ : Unit) (q : τ) => Inv q ∧ N0 ≤ ν q) False (Tone.one (Noun.atom 0)) g A (follow A O) :=
    { call := by
        intro u q b m vals t' ton u' hq _ hA
        obtain ⟨ton', q', hO, -, hsh, hI', hle'⟩ := h.call q b m vals t' ton u' hq.1 hq.2 hA
        refine Or.inl ⟨ton, q', ?_, rfl, hsh, hI', hle'⟩
        show ((A.call () b m vals t' g).bind fun x => (O.call q b m vals t' g).map fun y => (x.1, y.2)) = _
        rw [hA, hO]
        rfl
      nok := by
        intro u q x f ton u' hq hA
        obtain ⟨ton', q', hO, -, hI', hle'⟩ := h.nok q x f ton u' hq.1 hq.2 hA
        refine ⟨ton, q', ?_, rfl, hI', hle'⟩
        show ((A.nok () x f g).bind fun z => (O.nok q x f g).map fun y => (z.1, y.2)) = _
        rw [hA, hO]
        rfl }
  have hT1 : ToneSimS (fun (_ : Unit) (x y : Tone) => x = y) :=
    ⟨fun _ _ => rfl, fun _ _ _ e => e.symm, fun _ _ _ e => e, fun _ _ _ _ e => by rw [e]⟩
  obtain ⟨a1, q1, hB1, c1⟩ := execEntry_simES (P := fun _ => True) hT1 (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) he sim1 lib c args t (s := ()) (q := s) ⟨hI, hle⟩ trivial hrun
  have e1' : a = a1 := by
    rcases c1 with ⟨e1, -⟩ | ⟨hf, -⟩
    · exact e1
    · exact hf.elim
  subst e1'
  -- the second run: the oracle between the two into `O`, the two states equal
  have sim2 : OracleSimES (fun (s' : τ) (x y : Tone) => StandsFor lib N0 ν s' y x) (fun _ => True)
      (fun (p q : τ) => p = q ∧ Inv p ∧ N0 ≤ ν p) False (Tone.one (Noun.atom 0)) g (follow A O) O :=
    { call := by
        intro p q b m vals t' ton p' hq _ hA
        obtain ⟨rfl, hIp, hlep⟩ := hq
        have hA' : ((A.call () b m vals t' g).bind fun x => (O.call p b m vals t' g).map fun y => (x.1, y.2)) =
            some (ton, p') := hA
        obtain ⟨x, hx, hA''⟩ := Option.bind_eq_some_iff.1 hA'
        obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hA''
        obtain ⟨ton', q', hO, hSF, -, hI', hle'⟩ := h.call p b m vals t' x.1 x.2 hIp hlep hx
        rw [hO] at hy
        cases hy
        cases e
        exact Or.inl ⟨ton', q', hO, hSF, fun _ => rfl, rfl, hI', hle'⟩
      nok := by
        intro p q x f ton p' hq hA
        obtain ⟨rfl, hIp, hlep⟩ := hq
        have hA' : ((A.nok () x f g).bind fun z => (O.nok p x f g).map fun y => (z.1, y.2)) =
            some (ton, p') := hA
        obtain ⟨z, hz, hA''⟩ := Option.bind_eq_some_iff.1 hA'
        obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hA''
        obtain ⟨ton', q', hO, hSF, hI', hle'⟩ := h.nok p x f z.1 z.2 hIp hlep hz
        rw [hO] at hy
        cases hy
        cases e
        exact ⟨ton', q', hO, hSF, rfl, hI', hle'⟩ }
  obtain ⟨a2, q2, hB2, c2⟩ := execEntry_simES (P := fun _ => True) (toneSimS_standsFor_rev lib N0 ν)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) he sim2 lib c args t (s := s) (q := s) ⟨rfl, hI, hle⟩ trivial hB1
  rcases c2 with ⟨hSF, e2, hI2, hle2⟩ | ⟨hf, -⟩
  · subst e2
    exact ⟨a2, q1, hB2, hSF, hI2, hle2⟩
  · exact hf.elim

/-! ## 3. The oracle of `+mink` and an oracle of the contract -/

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **What an answer of `minkO` at an indirect call is**: `+mink` at a fuel below `n`, or, at a formula under
`%bare`, below `n + 1`.  (The one lemma that reads the clause `nok` of the definition.) -/
theorem minkO_nok_some {c n : Nat} (hc : c < n) {st st' : σ} {u f g : Noun} {a : Tone}
    (h : (minkO need P c).nok st u f g = some (a, st')) :
    ∃ j, (j < n ∨ (isBare f = true ∧ j < n + 1)) ∧ minkF libT g j [] u f = some a := by
  rw [minkO_nok] at h
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  by_cases hb : isBare f = true
  · rw [ite_eq_left hb] at hr
    exact ⟨c + 1, Or.inr ⟨hb, by omega⟩, hr⟩
  · rw [ite_eq_right hb] at hr
    exact ⟨c, Or.inl hc, hr⟩

/-- **(SIM-FWD), the answers**: an oracle of the contract follows the source.  `N0` is a table the needs of the
states stay above (the table of the entry state); `hNa`, `hNm`: it knows the needs by arguments of the table
`need` and a need by subject of every bell with code; `hPa`, `hR`: the table `P` of the shapes has every bell with
code and a need, and behind a call that `O` answers the state has the entry of `P`. -/
theorem follows_minkO {Inv : τ → Prop} {ν : τ → Needs} {O : Oracle τ} {N0 : Needs} {P : RetsOf} {n k c : Nat}
    (hNa : ∀ b nd, need b = some nd → N0 b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N0 b true = some nd)
    (hPa : ∀ b nm nd, code b = some nm → need b = some nd → ∃ x, P b = some x)
    (hR : OracleRets Inv O P)
    (hS : OracleSteps Inv ν O) (hF : SkaModel.OracleFwdAt libT Inv ν O n k)
    (hc : c < n) :
    Follows libT N0 Inv ν gul (srcO code need P N0 c) O where
  call := by
    intro s b m vals t a w hI hle hA
    have hG : Stands libT N0 t := by
      by_cases hG : Stands libT N0 t
      · exact hG
      · have hA' : (gate (Stands libT N0) (legitCut code need (minkO (σ := Unit) need P c))).call () b m vals t gul =
            some (a, w) := hA
        rw [gate_call_out _ hG] at hA'
        cases hA'
    have hA1 : (legitCut code need (minkO (σ := Unit) need P c)).call () b m vals t gul = some (a, w) :=
      gate_call_le _ () b m vals t gul (a, w) hA
    obtain ⟨hL, hA2⟩ := legitCut_call_some hA1
    obtain ⟨hcb, hl⟩ := hL
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hcb
    have hSt := hS.call s b m vals t gul
    -- the answer of `O` at one trace of `+mink` is its answer at every one
    have fin : ∀ (x : Noun) (rr : Tone), SkaModel.Fits b.less x → argsFor (ν s) b m x = some vals →
        minkF libT gul c [] x b.fol = some rr → a = rr.app t →
        ∃ ton s', O.call s b m vals t gul = some (ton, s') ∧ StandsFor libT N0 ν s' ton a ∧
          (m = false → (P b).getD Rets.one = (O.rets s' b).getD Rets.one) ∧ Inv s' ∧ N0 ≤ ν s' := by
      intro x rr hx ha h0 ea
      have hj : c < n + m.toNat * k := Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _)
      have ans : ∀ tmc, Forall2 (FrameRel libT N0) t tmc →
          ∃ ton s', O.call s b m vals t gul = some (ton, s') ∧ ToneRel libT (ν s') ton (rr.app tmc) := by
        intro tmc htmc
        refine hF.call s b m vals t tmc gul x c (rr.app tmc) hI hj hx ha
          (htmc.imp fun _ _ => FrameRel.mono hle) ?_
        rw [minkF_trace, h0]
        rfl
      obtain ⟨tm0, htm0⟩ := hG
      obtain ⟨ton, s', hO, -⟩ := ans tm0 htm0
      obtain ⟨hI', hle'⟩ := hSt ton s' hI hO
      refine ⟨ton, s', hO, ?_, fun em => ?_, hI', Needs.le_trans hle hle'⟩
      rotate_left
      · subst em
        rw [ite_eq_right (by decide)] at hl
        obtain ⟨x1, -, hv1⟩ := hl
        obtain ⟨nd, hnd, -⟩ := Option.bind_eq_some_iff.1 hv1
        obtain ⟨z, hz⟩ := hPa b nm nd hnm hnd
        rw [hR s b vals t gul ton s' hI hO z hz, hz]
      rw [ea]
      refine standsFor_call ⟨tm0, htm0⟩ fun tmc htmc => ?_
      obtain ⟨ton2, s2, hO2, hTR⟩ := ans tmc htmc
      rw [hO] at hO2
      cases hO2
      exact hTR
    cases m with
    | false =>
      obtain ⟨x, hx, hv, hr, -⟩ := minkO_args_some hA2
      rw [minkF_trace] at hr
      obtain ⟨rr, h0, e⟩ := Option.map_eq_some_iff.1 hr
      exact fin x rr hx (argsFor_args hNa hle hv) h0 e.symm
    | true =>
      rw [ite_eq_left rfl] at hl
      obtain ⟨y, rfl, hy⟩ := hl
      obtain ⟨nd, hnd⟩ := hNm b nm hnm
      rw [minkO_subj] at hA2
      obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 hA2
      cases e
      rw [minkF_trace] at hr
      obtain ⟨rr, h0, e⟩ := Option.map_eq_some_iff.1 hr
      exact fin y rr hy (argsFor_subj hle hnd y) h0 e.symm
  nok := by
    intro s u f a w hI hle hA
    have hA1 : (minkO (σ := Unit) need P c).nok () u f gul = some (a, w) := hA
    obtain ⟨j, hj, hr⟩ := minkO_nok_some hc hA1
    have ans : ∃ ton s', O.nok s u f gul = some (ton, s') ∧ ToneRel libT (ν s') ton a := by
      rcases hj with hj | ⟨hb, hj⟩
      · exact hF.nok s u f gul j a hI (Or.inl (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))) hr
      · exact nokBare_of_fwd hF s u f gul j a hI hb hj hr
    obtain ⟨ton, s', hO, hTR⟩ := ans
    obtain ⟨hI', hle'⟩ := hS.nok s u f gul ton s' hI hO
    exact ⟨ton, s', hO, standsFor_of_toneRel hTR, hI', Needs.le_trans hle hle'⟩

/-- **(SIM-FWD)**: where the code returns under the source (the state-free oracle of `+mink` with the cap `c`,
cut to the calls the reference knows and to the traces that stand at `N0`), it returns under every oracle of the
contract at `n > c`, from every state with the invariant and the needs above `N0`: a tone that stands, at the
table of the final state, for all that the outcome under the source stands for at `N0`. -/
theorem fwd_sim {Inv : τ → Prop} {ν : τ → Needs} {O : Oracle τ} {N0 : Needs} {P : RetsOf} {n k c : Nat}
    (hNa : ∀ b nd, need b = some nd → N0 b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N0 b true = some nd)
    (hPa : ∀ b nm nd, code b = some nm → need b = some nd → ∃ x, P b = some x)
    (hR : OracleRets Inv O P)
    (hS : OracleSteps Inv ν O) (hF : SkaModel.OracleFwdAt libT Inv ν O n k)
    (hc : c < n) (str : Straight TM) (args : List Noun) (t : Trace) {s : τ} {a : Tone} {w : Unit}
    (hI : Inv s) (hle : N0 ≤ ν s)
    (hrun : execEntry libT (srcO code need P N0 c) () str args t gul = some (a, w)) :
    ∃ ton s', execEntry libT O s str args t gul = some (ton, s') ∧ StandsFor libT N0 ν s' ton a ∧ Inv s' ∧
      N0 ≤ ν s' :=
  follows_run (follows_minkO (gul := gul) hNa hNm hPa hR hS hF hc) str args t hI hle hrun

end

end Formalization.SkaModel.RunSpec

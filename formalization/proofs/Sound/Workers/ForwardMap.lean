import proofs.Sound.Workers.Carries
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
open RunSpec
variable {l : Masks} {N M K : Needs} {lib : Lib} {τ : Type} {ν : τ → Needs} {st : τ}
  {a b r : Tone} {t tm : Trace} {F : Frame → Frame}
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Lazy
variable {libS : Lib} [LibAt libS] {gul : Noun} {σ : Type}
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}
set_option maxHeartbeats 650000

structure Tracks (lib : Lib) (l : Masks) (N M : Needs) (Inv : τ → Prop) (ν : τ → Needs)
    (gul : Noun) (A : Oracle Unit) (O : Oracle τ) : Prop where
  call : ∀ s b m vals t a w, Inv s → M ≤ ν s → A.call () b m vals t gul = some (a,w) →
    ∃ ton s', O.call s b m vals t gul = some (ton,s') ∧ Carries lib l N ν s' ton a ∧ Inv s' ∧ M ≤ ν s'
  nok : ∀ s u f a w, Inv s → M ≤ ν s → A.nok () u f gul = some (a,w) →
    ∃ ton s', O.nok s u f gul = some (ton,s') ∧ Carries lib l N ν s' ton a ∧ Inv s' ∧ M ≤ ν s'

theorem carries_rev (lib : Lib) (l : Masks) (N : Needs) (ν : τ → Needs) :
    ToneSimS (fun s a b => Carries lib l N ν s b a) :=
  ⟨(carries_sim lib l N ν).refl,fun s p b => (carries_sim lib l N ν).nz s b p,
   fun s a p => (carries_sim lib l N ν).zero s p a,fun s t a b => (carries_sim lib l N ν).app s t b a⟩

theorem Tracks.run {Inv : τ → Prop} {ν : τ → Needs} {g : Noun} {A : Oracle Unit}
    {O : Oracle τ} (h : Tracks lib l N M Inv ν g A O) (c : Straight TM) (args : List Noun) (t : Trace)
    {s : τ} {a : Tone} {w : Unit} (hI : Inv s) (hle : M ≤ ν s)
    (hrun : execEntry lib A () c args t g = some (a, w)) :
    ∃ ton s', execEntry lib O s c args t g = some (ton, s') ∧ Carries lib l N ν s' ton a ∧ Inv s' ∧
      M ≤ ν s' := by
  have he : ∀ p, Tone.one (Noun.atom 0) ≠ Tone.zero p := fun p e => by cases e
  -- the first run: `A` into the oracle between the two, at equality of tones
  have sim1 : OracleSimES (fun (_ : Unit) (x y : Tone) => x = y) (fun _ => True)
      (fun (_ : Unit) (q : τ) => Inv q ∧ M ≤ ν q) False (Tone.one (Noun.atom 0)) g A (follow A O) :=
    { call := by
        intro u q b m vals t' ton u' hq _ hA
        obtain ⟨ton', q', hO, -, hI', hle'⟩ := h.call q b m vals t' ton u' hq.1 hq.2 hA
        refine Or.inl ⟨ton, q', ?_, rfl, hI', hle'⟩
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
  have sim2 : OracleSimES (fun (s' : τ) (x y : Tone) => Carries lib l N ν s' y x) (fun _ => True)
      (fun (p q : τ) => p = q ∧ Inv p ∧ M ≤ ν p) False (Tone.one (Noun.atom 0)) g (follow A O) O :=
    { call := by
        intro p q b m vals t' ton p' hq _ hA
        obtain ⟨rfl, hIp, hlep⟩ := hq
        have hA' : ((A.call () b m vals t' g).bind fun x => (O.call p b m vals t' g).map fun y => (x.1, y.2)) =
            some (ton, p') := hA
        obtain ⟨x, hx, hA''⟩ := Option.bind_eq_some_iff.1 hA'
        obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hA''
        obtain ⟨ton', q', hO, hSF, hI', hle'⟩ := h.call p b m vals t' x.1 x.2 hIp hlep hx
        rw [hO] at hy
        cases hy
        cases e
        exact Or.inl ⟨ton', q', hO, hSF, rfl, hI', hle'⟩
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
  obtain ⟨a2, q2, hB2, c2⟩ := execEntry_simES (P := fun _ => True) (carries_rev lib l N ν)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) he sim2 lib c args t (s := s) (q := s) ⟨rfl, hI, hle⟩ trivial hB1
  rcases c2 with ⟨hSF, e2, hI2, hle2⟩ | ⟨hf, -⟩
  · subst e2
    exact ⟨a2, q1, hB2, hSF, hI2, hle2⟩
  · exact hf.elim

theorem Boundary.tracks {Inv : τ → Prop} {ν : τ → Needs} {O : Oracle τ} (h : Boundary l N M code need) {n k c : Nat}
    (hS : OracleSteps Inv ν O) (hF : SkaModel.OracleFwdAt libT Inv ν O n k)
    (hc : c < n) :
    Tracks libT l N M Inv ν gul (srcO code need N c) (pull l (projectFrame l) wrap O) where
  call := by
    intro s b m vals t a w hI hle hA
    have hG : Stands libT N t := by
      by_cases hG : Stands libT N t
      · exact hG
      · have hA' : (gate (Stands libT N) (legitCut code need (minkO (σ := Unit) need c))).call () b m vals t gul =
            some (a, w) := hA
        rw [gate_call_out _ hG] at hA'
        cases hA'
    have hA1 : (legitCut code need (minkO (σ := Unit) need c)).call () b m vals t gul = some (a, w) :=
      gate_call_le _ () b m vals t gul (a, w) hA
    obtain ⟨hL, hA2⟩ := legitCut_call_some hA1
    obtain ⟨hcb, hl⟩ := hL
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hcb
    have hSt := hS.call s b m (projected l b m vals) (t.map (projectFrame l)) gul
    -- the answer of `O` at one trace of `+mink` is its answer at every one
    have fin : ∀ (x : Noun) (rr : Tone), SkaModel.Fits b.less x → argsFor N b m x = some vals →
        minkF libT gul c [] x b.fol = some rr → a = rr.app t →
        ∃ ton s', (pull l (projectFrame l) wrap O).call s b m vals t gul = some (ton, s') ∧ Carries libT l N ν s' ton a ∧ Inv s' ∧
          M ≤ ν s' := by
      intro x rr hx ha h0 ea
      have hj : c < n + m.toNat * k := Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _)
      have ans : ∀ tmc, Forall2 (FrameRel libT N) t tmc →
          ∃ ton s', O.call s b m (projected l b m vals) (t.map (projectFrame l)) gul = some (ton, s') ∧ ToneRel libT (ν s') ton (rr.app tmc) := by
        intro tmc htmc
        refine hF.call s b m _ _ tmc gul x c (rr.app tmc) hI hj hx
          (h.argsFor_call hle ha) ((h.frames hle).trace htmc) ?_
        rw [minkF_trace, h0]
        rfl
      obtain ⟨tm0, htm0⟩ := hG
      obtain ⟨ton, s', hO, -⟩ := ans tm0 htm0
      obtain ⟨hI', hle'⟩ := hSt ton s' hI hO
      refine ⟨onTone wrap ton, s', by simp [pull,hO], ?_, hI', Needs.le_trans hle hle'⟩
      rw [ea]
      refine carries_call ⟨tm0, htm0⟩ fun tmc htmc => ?_
      obtain ⟨ton2, s2, hO2, hTR⟩ := ans tmc htmc
      rw [hO] at hO2
      cases hO2
      exact hTR
    cases m with
    | false =>
      obtain ⟨x, hx, hv, hr, -⟩ := minkO_args_some hA2
      rw [minkF_trace] at hr
      obtain ⟨rr, h0, e⟩ := Option.map_eq_some_iff.1 hr
      exact fin x rr hx (argsFor_args h.args (Needs.le_refl _) hv) h0 e.symm
    | true =>
      rw [ite_eq_left rfl] at hl
      obtain ⟨y, rfl, hy⟩ := hl
      obtain ⟨nd, hnd⟩ := h.mono b nm hnm
      rw [minkO_subj] at hA2
      obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 hA2
      cases e
      rw [minkF_trace] at hr
      obtain ⟨rr, h0, e⟩ := Option.map_eq_some_iff.1 hr
      exact fin y rr hy (argsFor_subj (Needs.le_refl _) hnd y) h0 e.symm
  nok := by
    intro s u f a w hI hle hA
    have hA1 : (minkO (σ := Unit) need c).nok () u f gul = some (a, w) := hA
    obtain ⟨j, hj, hr⟩ := minkO_nok_some hc hA1
    have ans : ∃ ton s', O.nok s u f gul = some (ton, s') ∧ ToneRel libT (ν s') ton a := by
      rcases hj with hj | ⟨hb, hj⟩
      · exact hF.nok s u f gul j a hI (Or.inl (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))) hr
      · exact nokBare_of_fwd hF s u f gul j a hI hb hj hr
    obtain ⟨ton, s', hO, hTR⟩ := ans
    obtain ⟨hI', hle'⟩ := hS.nok s u f gul ton s' hI hO
    exact ⟨onTone wrap ton, s', by simp [pull,hO], carries_rel hTR, hI', Needs.le_trans hle hle'⟩


structure Tables (l : Masks) (N M : Needs) (code : Bell → Option Nomm)
    (need : Bell → Option NeedOrd) extends Boundary l N M code need where
  dom : ∀ b m, M b m = none → N b m = none
  unused : ∀ b, M b false = none → l b = fun _ => true

theorem Tables.extend (h : Tables l N M code need) (sub : M ≤ K) :
    ∃ N', N ≤ N' ∧ Boundary l N' K code need := by
  obtain ⟨N',le,h'⟩ := h.table.extend h.dom h.unused sub
  refine ⟨N',le,h',fun b d hd => le _ _ _ (h.args _ _ hd),?_⟩
  intro b nm hn
  obtain ⟨d,hd⟩ := h.mono b nm hn
  exact ⟨d,le _ _ _ hd⟩

def Handles (env : CallEnv) (code : Bell → Option Nomm) (n : Nomm) (str : Straight TM)
    (x : Noun) (vs : List Noun) (gul : Noun) : Prop :=
  ∀ {Q : Type} {blT : Frame → Q} {blO : Frame → Frame} {blG : Trace → Prop}
    [_B : BlurAt blT blO blG] (ans : CallAns) {σ : Type} (O : Oracle σ) (st : σ) (tr : Trace) (fuel : Nat),
    traceG tr → OracleAtA O ans gul code env fuel 0 →
    (nommA libT gul ans fuel tr x n).isSome = true →
    RunSpec.blur ((execEntry libT O st str vs tr gul).map (·.1)) =
      RunSpec.blur (nommA libT gul ans fuel tr x n)

variable {z y : Straight TM} {vs ws : List Noun} {env : CallEnv} {n : Nomm} {x f : Noun}

theorem Tables.forward (h : Tables l N M code env.need) (hc : CodeOK libT code)
    (hB : BellMAll code env.need) {P : Noun → Prop}
    (hA : Annot libT code P f n) (hp : P x)
    (hmean : ∀ N0, N ≤ N0 →
      @MeanFrames _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0) env code)
    (law : Handles env code n y x vs gul) (ag : Agrees l y z vs ws) (k : Nat) :
    ContractFwdTAt gul libT M k x f ws z := by
  intro τ Inv ν O fuel ti tm r hle hS hO hmink st hI htm
  obtain ⟨N0,le,bound⟩ := h.extend (hle st hI)
  obtain ⟨tr,rfl,htr⟩ := bound.table.lift htm
  cases fuel with
  | zero => cases hmink
  | succ c =>
    obtain ⟨rr,hrr,rfl,hti⟩ := minkF_split hmink tr
    obtain ⟨m,hm⟩ := nommA_fwd_capB (c := c) hc (Nat.le_refl _) hA hp hti
    haveI I := blurStandH libT N0
    have he := law (capB code gul c) (srcO code env.need N0 c) () tr m ⟨tm,htr⟩
      (srcO_atA hc hB (fun _ _ e => e) (hmean N0 le) m 0) (by rw [hm]; rfl)
    rw [hm,blur_eq_blurO] at he
    cases e : execEntry libT (srcO code env.need N0 c) () y vs tr gul with
    | none =>
      rw [e] at he
      exact absurd he.symm blurO_some_ne_none
    | some aw =>
      obtain ⟨a,w⟩ := aw
      rw [e] at he
      have hm : Mink libT gul [] x f rr := ⟨_,hrr⟩
      have hr : ToneRel libT N0 a (rr.app tm) := toneRel_of_alike he (toneRel_app hm htr)
      obtain ⟨ton,s',hex,hs,_,hs'⟩ :=
        (bound.tracks hS hO (Nat.lt_succ_self c)).run y vs tr hI (Needs.le_refl _) e
      rw [(ag O st tr gul).2,hex]
      exact ⟨_,_,rfl,hs.2 (bound.frames hs') _ hr⟩

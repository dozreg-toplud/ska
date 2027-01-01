import proofs.Sound.Compile.FwdSim
import proofs.Sound.Backward.BwdToneFin
import proofs.Sound.Backward.BwdCap
import proofs.Sound.Compile.FinOracleMOK

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The source of (SIM-FWD) is the oracle of the law over answers

The forward half of the contract goes through the state-free oracle of `+mink` with a cap (`minkO need P c`, which
reads the shapes of the table `P` at every state), cut to the calls the reference knows and to the traces that
stand (`srcO`, `FwdSim.lean`).  The law over answers (`FinMonoAtA`,
`FinAtA`, `BwdFinA.lean`) is stated against an oracle with `OracleAtA` at some answers.  Here:

* **`nommA_fwd_ansB`**: `nommA_fwd_ans` WITHOUT its side condition at a formula under `%bare`, for answers that answer
  an indirect call of such a formula within `cp + 1` (`hNB`).  The side condition is there because the nomm of a
  formula under `%bare` at its root is one indirect call of the formula itself, at the fuel of the whole.  A formula
  under `%bare` has five annotations (`n11s`, `bare`, `bareLit`, `crash`, `fold`); each is the case of the walk, with
  `hNB` in the place of `hN` at `bare` and `bareLit`.
* **`capB code gul c`**: the answers of the forward half: a direct call as `CallAns.capM code gul c` (answered where
  `+mink` ends within `c`), an indirect call by `+mink` at the fuel handed or `c`, the lesser, and one more (`c + 1`)
  at a formula under `%bare` at its root.
* **`nommA_fwd_capB`**: what `+mink` returns with a fuel `n ≤ c + 1` on an annotated formula, bare or not, the
  reference over `capB` returns.
* **`minkO_atA`**: `OracleAtA` of `minkO need P c` cut to the calls the reference knows, at the answers `capB`, at
  EVERY instance of the class `BlurAt` at which two `ToneSame` tones are alike (`hsame`) and the node facts hold
  (`hmean`).  From `BellMAll code need` (`QRet.bellMJ` at the pokes, no premise).  Its clause `rets` (the oracle reads
  the shapes of the callees as the compile has them, `OracleRetsAt`) is `hrl`: the shapes of the environment are
  shapes of `P`, and the oracle reads `P` at every state.
* **`srcO_atA`**: the same of `srcO code need P N0 c` at the hybrid instance `blurStandH libT N0`
  (`alike_of_toneSame`; the cut to the traces that stand by `OracleAtA.gate`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel

open Nock Formalization.SkaModel.Comp

/-- **What `+mink` returns on a formula with a fuel `n ≤ cp + 1`, the reference over the answers `ans` returns**,
at every annotated formula: the answers answer an indirect call of a formula under `%bare` that `+mink` runs
within `cp + 1` (`hNB`), every other as `nommA_fwd_ans` asks. -/
theorem nommA_fwd_ansB (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (ans : CallAns) (cp : Nat)
    (hN : ∀ {n : Nat} {t : Trace} {s f : Noun} {r : Tone}, n ≤ cp → minkF lib gul n t s f = some r →
      Ev (fun m => ans.askN m t s f) r)
    (hNB : ∀ {n : Nat} {t : Trace} {s f : Noun} {r : Tone}, n ≤ cp + 1 → isBare f = true →
      minkF lib gul n t s f = some r → Ev (fun m => ans.askN m t s f) r)
    (hD : ∀ {n : Nat} {bl : Bell} {nb : Nomm} {t : Trace} {y : Noun} {r : Tone}, n ≤ cp → code bl = some nb →
      Fits bl.less y → minkF lib gul n t y bl.fol = some r → Ev (fun m => ans.ask m t y bl) r)
    (hfrm : ∀ b k trap, ans.frm b k trap = (Tag.mean, trap))
    {n : Nat} {P : Noun → Prop} {f : Noun} {nm : Nomm} {t : Trace} {x : Noun} {r : Tone} (hn1 : n ≤ cp + 1)
    (hA : Annot lib code P f nm) (hP : P x) (h : minkF lib gul n t x f = some r) :
    Ev (fun m => nommA lib gul ans m t x nm) r := by
  by_cases hb : isBare f = true
  · cases n with
    | zero => simp [minkF] at h
    | succ n =>
    have hn : n ≤ cp := by omega
    have IH : ∀ {P f nm t x r}, Annot lib code P f nm → P x → minkF lib gul n t x f = some r →
        Ev (fun m => nommA lib gul ans m t x nm) r :=
      fun hA hP h => nommA_fwd_ans lib gul code ans cp hN hD hfrm n _ _ _ _ _ _ (by omega) (fun _ => hn) hA hP h
    have h0 := h
    rw [minkF_succ_eq] at h
    apply Ev.succ
    simp only [nommAS_succ]
    cases hA with
    | n11s hA1 =>
      simp only [minkStep] at h
      simp only [nommStepA]
      exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => by cases h1; exact Ev.const _) h
    | bare hb' =>
      obtain ⟨N0, e0⟩ := hNB hn1 hb h0
      refine ⟨N0 + 2, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [nommStepA]
      rw [nommAS_n0]
      simp only [slot?_one, tbind_zero]
      rw [show nommA lib gul ans (k + 1) t x (Nomm.n1 f) = some (Tone.zero f) from rfl, tbind_zero]
      exact e0 (k + 1) (by omega)
    | bareLit hb' hd =>
      obtain rfl := hd x hP
      obtain ⟨N0, e0⟩ := hNB hn1 hb h0
      refine ⟨N0 + 2, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [nommStepA]
      rw [nommAS_n1, tbind_zero, nommAS_n1, tbind_zero]
      exact e0 (k + 1) (by omega)
    | crash hcr =>
      obtain ⟨k, hk⟩ := hcr gul t x
      have := minkF_det lib gul h0 hk
      subst this
      refine ⟨0, fun _ _ => ?_⟩
      simp only [nommStepA]
      rfl
    | fold hv =>
      cases mink_det_zero (hv x gul hP) h0
      exact ⟨0, fun _ _ => rfl⟩
    | _ => exact absurd hb (by simp [isBare])
  · exact nommA_fwd_ans lib gul code ans cp hN hD hfrm n P f nm t x r hn1 (fun e => absurd e hb) hA hP h

end SkaModel
end Formalization

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The answers of the forward half -/

/-- **The answers of the forward half**: a direct call as `CallAns.capM code gul c`; an indirect call by `+mink`
at the fuel handed or `c`, the lesser, and at the fuel handed or `c + 1` at a formula under `%bare` at its root
(the oracle `minkO need P c` answers such a call with the fuel `c + 1`). -/
def capB (code : Bell → Option Nomm) (gul : Noun) (c : Nat) : CallAns where
  ask := (CallAns.capM code gul c).ask
  askN := fun m t u f => minkF libT gul (if isBare f = true then min m (c + 1) else min m c) t u f

section
variable {code : Bell → Option Nomm} {c : Nat}

theorem capB_askN_bare {f : Noun} (hb : isBare f = true) (m : Nat) (t : Trace) (u : Noun) :
    (capB code gul c).askN m t u f = minkF libT gul (min m (c + 1)) t u f := by
  show minkF libT gul (if isBare f = true then min m (c + 1) else min m c) t u f = _
  rw [ite_eq_left hb]

theorem capB_askN_plain {f : Noun} (hb : ¬ isBare f = true) (m : Nat) (t : Trace) (u : Noun) :
    (capB code gul c).askN m t u f = minkF libT gul (min m c) t u f := by
  show minkF libT gul (if isBare f = true then min m (c + 1) else min m c) t u f = _
  rw [ite_eq_right hb]

/-- **What `+mink` returns with a fuel `n ≤ c + 1` on the formula of an annotated nomm, under `%bare` or not, the
reference over the answers of the forward half returns** at some fuel. -/
theorem nommA_fwd_capB (hc : CodeOK libT code) {n : Nat} {P : Noun → Prop} {f : Noun} {nm : Nomm} {t : Trace}
    {x : Noun} {r : Tone} (hn : n ≤ c + 1) (hA : Annot libT code P f nm) (hP : P x)
    (h : minkF libT gul n t x f = some r) : ∃ m, nommA libT gul (capB code gul c) m t x nm = some r := by
  refine (nommA_fwd_ansB libT gul code (capB code gul c) c ?_ ?_ ?_ (fun _ _ _ => rfl) hn hA hP h).exists
  · intro n' t' s' f' r' hn' h'
    refine ⟨n', fun m hm => ?_⟩
    show (capB code gul c).askN m t' s' f' = some r'
    by_cases hb' : isBare f' = true
    · rw [capB_askN_bare hb']
      exact minkF_le libT gul (Nat.le_min.2 ⟨hm, Nat.le_succ_of_le hn'⟩) _ _ _ _ h'
    · rw [capB_askN_plain hb']
      exact minkF_le libT gul (Nat.le_min.2 ⟨hm, hn'⟩) _ _ _ _ h'
  · intro n' t' s' f' r' hn' hb' h'
    refine ⟨n', fun m hm => ?_⟩
    show (capB code gul c).askN m t' s' f' = some r'
    rw [capB_askN_bare hb']
    exact minkF_le libT gul (Nat.le_min.2 ⟨hm, hn'⟩) _ _ _ _ h'
  · intro n' bl nb t' y r' hn' hcode hfit h'
    have hg : (minkF libT gul c t' y bl.fol).isSome = true := by
      rw [minkF_le libT gul hn' t' y bl.fol r' h']
      rfl
    obtain ⟨m0, e0⟩ := nomm_fwd_cap libT gul code hc c n' _ bl.fol nb t' y r' (by omega) (fun _ => hn')
      (hc bl nb hcode) hfit h'
    refine ⟨m0, fun m hm => ?_⟩
    show (CallAns.capM code gul c).ask m t' y bl = some r'
    rw [capM_ask_of hg]
    show (code bl).bind (fun nb => nommC libT gul code c m t' y nb) = some r'
    rw [hcode]
    exact e0 m hm

/-- **The capped answers do not tell apart two traces alike as trace registers, at every instance.** -/
theorem cap_traceDire (code : Bell → Option Nomm) (gul : Noun) (c : Nat) :
    ∀ (m : Nat) (b : Bell) (x : Noun) (t t' : Trace), t.map blurT = t'.map blurT →
      RunSpec.blur ((CallAns.cap code gul c).ask m t x b) = RunSpec.blur ((CallAns.cap code gul c).ask m t' x b) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro b x t t' h
    cases hb : code b with
    | none => rw [cap_ask_none hb, cap_ask_none hb]
    | some nb =>
      rw [cap_ask hb, cap_ask hb, ← nommA_cap code gul c m]
      exact nommA_blur_lt gul (CallAns.cap code gul c) m (fun m' hm => ih m' hm)
        (fun m' _ t u f => minkF_trace libT gul (min m' c) t u f) t t' x nb h

end

/-! ## 2. The oracle of `+mink`, cut to the calls the reference knows, at the answers of the forward half -/

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {P : RetsOf} {c : Nat}

/-- **`OracleAtA` of the state-free oracle of `+mink` with the cap `c`, cut to the calls the reference knows, at
the answers of the forward half**, at every instance of the class at which two `ToneSame` tones are alike and
the node facts hold.  `BellMAll` is read at the clauses `args` and `soft`; `hrl` (the shapes of the environment
are shapes of the table `P` that the oracle reads) is the clause `rets`. -/
theorem minkO_atA {env : CallEnv} (hc : CodeOK libT code) (hB : BellMAll code need)
    (hle : ∀ a nd, env.need a = some nd → need a = some nd)
    (hrl : ∀ a r, env.rets a = some r → P a = some r)
    (hsame : ∀ r r' : Tone, ToneSame libT r r' → RunSpec.blur (some r') = RunSpec.blur (some r))
    (hmean : MeanFrames env code) (n k : Nat) :
    OracleAtA (legitCut code need (minkO (σ := σ) need P c)) (capB code gul c) gul code env n k := by
  have up : ∀ {b : Bell} {x : Noun} {vals : List Noun}, (env.need b).bind (fun nd => split nd x) = some vals →
      (need b).bind (fun nd => split nd x) = some vals := by
    intro b x vals hv
    cases hn : env.need b with
    | none => rw [hn] at hv; cases hv
    | some nd => rw [hn] at hv; rw [hle b nd hn]; exact hv
  exact
    { args := fun st b nm x vals t r m _ hb hx hv hr _ => by
        have hr' : minkF libT gul c t x b.fol = some r := capM_ask_mink hc hb hx hr
        have hv' := up hv
        have hL : LegitCall code need b false vals :=
          ⟨by rw [hb]; rfl, by rw [ite_eq_right (by decide)]; exact ⟨x, hx, hv'⟩⟩
        rw [legitCut_call_in _ hL]
        cases hn : need b with
        | none => rw [hn] at hv'; cases hv'
        | some nd =>
          obtain ⟨x', hx', hv2, he⟩ := minkO_args_of (need := need) (P := P) (c := c) hx hv' st t gul
          rw [he]
          rw [hn] at hv' hv2
          have hv1 : split nd x = some vals := hv'
          have hv3 : split nd x' = some vals := hv2
          have ec := canon_split nd b.less x x' vals hx hx' hv1 hv3
          have hz : SkaModel.Fits b.less (canon nd b.less x) := Reb.fits hx (reb_canon nd b.less x)
          have a1 : Drv.agO nd x (canon nd b.less x) :=
            Drv.agO_of_sameOn nd _ _ (Reb.sameOn (reb_canon nd b.less x))
          have a2 : Drv.agO nd (canon nd b.less x) x' := by
            rw [ec]
            exact Drv.agO_symm nd _ _ (Drv.agO_of_sameOn nd _ _ (Reb.sameOn (reb_canon nd b.less x')))
          obtain ⟨r1, h1, s1⟩ := minkO_two hB hb hn hx hz a1 gul t hr'
          obtain ⟨r2, h2, s2⟩ := minkO_two hB hb hn hz hx' a2 gul t h1
          rw [h2]
          exact ⟨hsame r r2 (s1.trans s2), rfl⟩
      subj := fun st b nm x t r m _ hb hx hr _ => by
        have hr' : minkF libT gul c t x b.fol = some r := capM_ask_mink hc hb hx hr
        have hL : LegitCall code need b true [x] := ⟨by rw [hb]; rfl, by rw [ite_eq_left rfl]; exact ⟨x, rfl, hx⟩⟩
        rw [legitCut_call_in _ hL, minkO_subj, hr']
        exact ⟨rfl, rfl⟩
      soft := fun st b nm nd x y t r m _ hb hn hx hy hr _ => by
        have hr' : minkF libT gul c t x b.fol = some r := capM_ask_mink hc hb hx hr
        obtain ⟨r1, h1, s1⟩ := minkO_two hB hb (hle b nd hn) hx (Reb.fits hx hy)
          (Drv.agO_of_sameOn nd _ _ (Reb.sameOn hy)) gul t hr'
        have hL : LegitCall code need b true [y] :=
          ⟨by rw [hb]; rfl, by rw [ite_eq_left rfl]; exact ⟨y, rfl, Reb.fits hx hy⟩⟩
        rw [legitCut_call_in _ hL, minkO_subj, h1]
        exact ⟨hsame r r1 s1, rfl⟩
      nok := fun st u f r m _ hr => by
        show (minkO need P c).nok st u f gul = some (r, st)
        by_cases hb : isBare f = true
        · rw [capB_askN_bare hb] at hr
          exact minkO_nok_bare st hb (Nat.min_le_right m (c + 1)) hr
        · rw [capB_askN_plain hb] at hr
          exact minkO_nok_le st (Nat.min_le_right m c) hr
      trace := fun st b m vals t t' gul' ht => by
        by_cases hL : LegitCall code need b m vals
        · rw [legitCut_call_in _ hL, legitCut_call_in _ hL]
          have key : ∀ x : Noun, sameAnswer ((minkF libT gul' c t x b.fol).map fun r => (r, st))
              ((minkF libT gul' c t' x b.fol).map fun r => (r, st)) := by
            intro x
            rw [minkF_trace libT gul' c t, minkF_trace libT gul' c t']
            cases minkF libT gul' c [] x b.fol with
            | none => exact ⟨rfl, rfl⟩
            | some r0 => exact ⟨blur_app ht (some r0), rfl⟩
          cases m with
          | true =>
            cases vals with
            | nil => exact ⟨rfl, rfl⟩
            | cons x l =>
              cases l with
              | nil =>
                rw [minkO_subj, minkO_subj]
                exact key x
              | cons _ _ => exact ⟨rfl, rfl⟩
          | false =>
            simp only [minkO, Bool.false_eq_true, ite_false]
            split
            · exact key _
            · exact ⟨rfl, rfl⟩
        · rw [legitCut_call_out _ hL, legitCut_call_out _ hL]
          exact ⟨rfl, rfl⟩
      mean := hmean
      rets := fun st b vals t v st' ret _ hr => hrl b ret hr
      mono := fun m t x b r hr => by
        obtain ⟨hg, hcap⟩ := capM_ask_some hr
        show (CallAns.capM code gul c).ask (m + 1) t x b = some r
        rw [capM_ask_of hg]
        exact (CallAns.cap_mono code gul c).ask m t x b r hcap
      monoN := fun m t u f r hr => by
        by_cases hb : isBare f = true
        · rw [capB_askN_bare hb] at hr ⊢
          exact minkF_le libT gul
            (Nat.le_min.2 ⟨Nat.le_succ_of_le (Nat.min_le_left m (c + 1)), Nat.min_le_right m (c + 1)⟩) _ _ _ _ hr
        · rw [capB_askN_plain hb] at hr ⊢
          exact minkF_le libT gul
            (Nat.le_min.2 ⟨Nat.le_succ_of_le (Nat.min_le_left m c), Nat.min_le_right m c⟩) _ _ _ _ hr
      mkTr := fun m t u f => minkF_trace libT gul (if isBare f = true then min m (c + 1) else min m c) t u f
      prod := fun m t x b v hr => by
        obtain ⟨nb, hb, hr'⟩ := cap_ask_some (capM_ask_some hr).2
        exact ⟨nb, m, hb, nommC_le_nommF gul code c m t x nb _ hr'⟩
      prodN := fun m u f v hr => ⟨if isBare f = true then min m (c + 1) else min m c, hr⟩
      tr := fun m b x t t' ht => by
        show RunSpec.blur (if (minkF libT gul c t x b.fol).isSome then (CallAns.cap code gul c).ask m t x b
            else none) =
          RunSpec.blur (if (minkF libT gul c t' x b.fol).isSome then (CallAns.cap code gul c).ask m t' x b
            else none)
        rw [capM_guard gul c t t' x b.fol]
        split
        · exact cap_traceDire code gul c m b x t t' ht
        · rfl
      frm := fun b k trap => rfl
      pure := fun hp m b nb hpb hb x hx t r hr =>
        hp b nb hpb hb x hx m t r
          (nommC_le_nommF gul code c m t x nb _ (by rw [← cap_ask hb]; exact (capM_ask_some hr).2))
      sure := fun m b ned hn hns hs nb hb x hx hp t r hr =>
        hs nb hb x hx hp m t r
          (nommC_le_nommF gul code c m t x nb _ (by rw [← cap_ask hb]; exact (capM_ask_some hr).2))
      read := fun hrd m b nb hb x hx z a hz hza t r hr =>
        hrd b nb hb x hx z a hz hza m t r
          (nommC_le_nommF gul code c m t x nb _ (by rw [← cap_ask hb]; exact (capM_ask_some hr).2)) }

/-- **`OracleAtA` of the source of (SIM-FWD) at the hybrid instance**, at the answers of the forward half: two
`ToneSame` tones are alike there (`alike_of_toneSame`), and the cut to the traces that stand at `N0` is the cut
of the class (`OracleAtA.gate`). -/
theorem srcO_atA {N0 : Needs} {env : CallEnv} (hc : CodeOK libT code) (hB : BellMAll code need)
    (hle : ∀ a nd, env.need a = some nd → need a = some nd)
    (hrl : ∀ a r, env.rets a = some r → P a = some r)
    (hmean : @MeanFrames _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0) env code)
    (n k : Nat) :
    @OracleAtA libS _ σ _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0)
      (srcO code need P N0 c) (capB code gul c) gul code env n k := by
  haveI I := blurStandH libT N0
  have h0 : @OracleAtA libS _ σ _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0)
      (legitCut code need (minkO (σ := σ) need P c)) (capB code gul c) gul code env n k :=
    minkO_atA hc hB hle hrl (fun r r' h => by
      rw [blur_eq_blurO]
      exact (alike_of_toneSame h).symm) hmean n k
  exact h0.gate

end

end Formalization.SkaModel.RunSpec

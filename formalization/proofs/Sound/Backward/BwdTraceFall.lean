import proofs.Sound.Backward.BwdLiftTrace
import proofs.Sound.Analysis.AnnotSame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (CALL-TRACE) at one run where the straight FALLS to its bell by subject

The law over answers at a straight by arguments is not true at a pessimized shape without a case
distinction: on a subject whose baked split does not fill the registers of the body, the code is one call of the bell by
subject, on the subject `y` that `+soft-cons` rebuilds, and the reference over answers of the BIRTH nomm on the
subject is not that call's answer.  The statement of the law is a disjunction decided by the subject alone: the
straight falls, or the law holds.  This file has the reader of route (B) at one run for that disjunction, with the
fall spelled at the one oracle of the run.

* `traceIn_fall`: the run falls (at some library above the section's).  Then the run under the oracle of the
  converse with the escape outside `G` is the call of the bell by subject on `y`, at a trace of `G`, so it is the
  oracle of the converse's answer: the reference of the TABLE nomm on `y` (`refS`).  (NEED-DET-T) brings the
  return to the subject, (NEED-DET) the outcome, `inl_same` moves it to the birth nomm, and `hF`, the forward
  law of this run under the oracle of the converse, gives the run without the escape.  No law over answers and
  no fake is read.
* `traceIn_coreK`: `traceIn_coreL` (`BwdLiftTrace.lean`) with the law taken at the two total libraries only
  (`totL k libS`), which is all its proof reads.
* `traceIn_coreF`: the two together: at each of the two total libraries the run falls or the law over answers
  holds.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {P : RetsOf}

/-- **The escape for a trace is not taken at a run that falls to its bell by subject.**  `hfall`: at a library
above the section's the run under the oracle with the escape is the call of the bell by subject on `y`, its
product taken apart by the shape `mine` of the function and put together again (`fitRet`).  `nmc` is the nomm of
the code table, `nm` the nomm of the birth (`hin`: (INLINE)).  The `fitRet` goes away here: the answer of the
oracle is the reference of the bell at the section's library, and the shape is true of its products (`hRS`, P1
of the member's own shape). -/
theorem traceIn_fall {lib' : Lib} (hl : ScryLe libS lib') {G : Trace → Prop} {e : Tone} {q : σ}
    {str : Straight TM} {vals : List Noun} {t : Trace} {subj y : Noun} {a : Tone × σ} {b : Bell} {nm nmc : Nomm}
    {mine : Rets}
    (hc : CodeOK libT code) (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hnb : need b = some str.need) (hb : SkaModel.Fits b.less subj)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hG : G t) (hy : Reb str.need b.less subj y) (hRS : RetsSound libS b mine)
    (hfall : execEntry lib' ((escH (gul := gul) code need P e).escAt G e) q str vals t gul =
      (((escH (gul := gul) code need P e).escAt G e).call q b true [y] t gul).map (fitRet mine t))
    (hF : ∀ fuel, (nommF libT gul code fuel t subj nm).isSome = true →
      blur ((execEntry libT (escH (gul := gul) code need P e) q str vals t gul).map (·.1)) =
        blur (nommF libT gul code fuel t subj nm))
    (hrun : execEntry libT ((escH (gul := gul) code need P e).escAt G e) q str vals t gul = some a) :
    ∃ a', execEntry libT (escH (gul := gul) code need P e) q str vals t gul = some a' ∧
      blur (some a.1) = blur (some a'.1) := by
  have h1 := execEntry_lib_mono hl _ q str vals t gul a hrun
  rw [hfall, Oracle.escAt_in hG, escH_call_legit (LegitCall.subj hcb (Reb.fits hb hy))] at h1
  obtain ⟨a0, ha0, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨r0, hr0, rfl⟩ := Option.map_eq_some_iff.1 ha0
  have hr0' : refS (gul := gul) code b y t = some r0 := hr0
  obtain ⟨nm', m, hb', hm⟩ := refS_some hr0'
  rw [hcb] at hb'
  cases hb'
  have efit : ∀ st0 : σ, (fitRet mine t (r0, st0)).1 = r0 := by
    intro st0
    cases r0 with
    | zero v =>
      obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1
        (retsSound_nomm hc hRS hcb gul y (Reb.fits hb hy) m t v hm)
      rw [fitRet_some hvs t st0]
    | one p => rw [fitRet_oneT mine t p st0]
    | two x => rw [fitRet_two mine t x st0]
  obtain ⟨m', hm'⟩ := hdetT b nmc str.need subj y t m hcb hnb hb hy (by rw [hm]; rfl)
  obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.1 hm'
  obtain ⟨r', hr', hbl⟩ := hdet b nmc str.need subj y t m' r1 hcb hnb hb hy hr1
  have e0 : r' = r0 := nommF_det code gul hr' hm
  subst e0
  obtain ⟨m2, hm2⟩ := (inl_same libT gul hc hcb hin hb t r1).1 ⟨m', hr1⟩
  have e2 := hF m2 (by rw [hm2]; rfl)
  rw [hm2] at e2
  obtain ⟨r2, hr2, hb2⟩ := isSome_of_blur e2.symm rfl
  obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 hr2
  exact ⟨a', ha', (congrArg (fun x => blur (some x)) (efit _)).trans (hbl.trans hb2)⟩

/-- **`traceIn_coreL` with the law at the two total libraries only**: its proof reads the law over answers at
`totL k libS` and nowhere else. -/
theorem traceIn_coreK (env : CallEnv) (hle : ∀ a nd, env.need a = some nd → need a = some nd)
    (hrl : ∀ a r, env.rets a = some r → P a = some r) (nm : Nomm)
    {G : Trace → Prop} {e : Tone} {q : σ} {str : Straight TM} {vals : List Noun} {t : Trace} {subj : Noun}
    {a : Tone × σ} (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code)
    {Z : Noun → Prop} (hz : ∀ m v, nommF libT gul code m t subj nm = some (Tone.zero v) → Z v)
    (hL : ∀ (k : Bool) (O : Oracle σ) (ask : Trace → Noun → Bell → Option Tone)
      (mk0 : Noun → Noun → Option Tone),
      @AskOK (totL k libS) ⟨⟩ env code ask mk0 gul → OracleOAt (gul := gul) G O code env.need env.rets ask mk0 →
      (nommO (totL k libS) gul ask (mkOf mk0) t subj nm).isSome = true →
      (∀ v, nommO (totL k libS) gul ask (mkOf mk0) t subj nm = some (Tone.zero v) → Z v) →
      blur ((execEntry (totL k libS) O q str vals t gul).map (·.1)) =
        blur (nommO (totL k libS) gul ask (mkOf mk0) t subj nm))
    (hF : ∀ fuel, (nommF libT gul code fuel t subj nm).isSome = true →
      blur ((execEntry libT (escH (gul := gul) code need P e) q str vals t gul).map (·.1)) =
        blur (nommF libT gul code fuel t subj nm))
    (hrun : execEntry libT ((escH (gul := gul) code need P e).escAt G e) q str vals t gul = some a) :
    ∃ a', execEntry libT (escH (gul := gul) code need P e) q str vals t gul = some a' ∧
      blur (some a.1) = blur (some a'.1) := by
  have hX := escH_exact (gul := gul) (σ := σ) hdet hdetT P e
  have step : ∀ (k : Bool) (fk : Trace → Tone) (fk0 : Tone) (Bad : Tone → Prop), FakeOK fk fk0 Bad →
      (∀ x, scryAt (totL k libS) gul x = scryAt libS gul x ∨ (scryAt libS gul x = none ∧
        ((scryAt (totL k libS) gul x = some ScryRes.block ∧ ∀ p, Bad (Tone.one p)) ∨
          (scryAt (totL k libS) gul x = some ScryRes.hunk ∧ ∀ t, Bad (Tone.two t))))) →
      blur (some a.1) =
        blur (nommO (totL k libS) gul (askT (gul := gul) code fk) (mkOf (mkTAt gul fk0)) t subj nm) := by
    intro k fk fk0 Bad hf hl
    obtain ⟨r, hr⟩ := nommO_tot_retL (gul := gul) k code fk fk0 nm t subj
    have hOO : OracleOAt (gul := gul) G
        (totO (gul := gul) fk fk0 ((escH (gul := gul) code need P e).escAt G e)) code env.need env.rets
        (askT (gul := gul) code fk) (mkTAt gul fk0) :=
      ((((oracleO_tot (gul := gul) hX hf).at (G := G)).congr
        (fun st b m vals t g hG => totO_escAt_call (gul := gul) hG st b m vals g)
        (fun _ _ _ _ => rfl) (fun _ => rfl)).need_le hle).rets_le hrl
    have e1 := hL k _ _ _
      ((askOK_tot hf hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT).lib (scryLe_totL k libS))
      hOO (by rw [hr]; rfl)
      (fun v hv => by
        obtain ⟨m, hm⟩ := nommO_fakes_zeroL (gul := gul) code nm t subj hf hl hv
        exact hz m v hm)
    rw [execEntry_lib_mono (scryLe_totL k libS) _ q str vals t gul a
      (execEntry_mono (totO_le fk fk0 _) str q vals t gul a hrun)] at e1
    exact e1
  obtain ⟨fuel, hfu⟩ := ret_of_fakesL code nm t subj a.1 step
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
  have e1 := step true Tone.two (Tone.two []) _ fakeCrash
    (totL_fake_crash libS gul (Bad := fun r => ∃ x, r = Tone.two x) fun t => ⟨t, rfl⟩)
  rw [nommO_lib (scryLe_totL true libS) gul _ _ nm t subj r
    (nommO_tot_of_nommF code Tone.two (Tone.two []) hr)] at e1
  have e2 := hF fuel hfu
  rw [hr] at e2
  obtain ⟨r', hr', hb'⟩ := isSome_of_blur e2.symm rfl
  obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 hr'
  exact ⟨a', ha', e1.trans hb'⟩

/-- **The escape for a trace is not taken, at one run by arguments, the law as a disjunction**: at each of the two
total libraries, EITHER the run under the oracle with the escape is the call of the bell by subject on a subject `y`
that `+soft-cons` rebuilds, through the shape of the function (and the bell has the need of the straight), OR the
law over answers holds at this run when the products of its reference have the pairs of the shape of the function.
The fall is read by `traceIn_fall`, the law by `traceIn_coreK`; both take P1 of the shape `env.mine` (`hRS`). -/
theorem traceIn_coreF (env : CallEnv) (hle : ∀ a nd, env.need a = some nd → need a = some nd)
    (hrl : ∀ a r, env.rets a = some r → P a = some r) {b : Bell}
    {nm nmc : Nomm} {G : Trace → Prop} {e : Tone} {q : σ} {str : Straight TM} {vals : List Noun} {t : Trace}
    {subj : Noun} {a : Tone × σ}
    (hc : CodeOK libT code) (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hb : SkaModel.Fits b.less subj) (hG : G t)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code)
    (hRS : RetsSound libS b env.mine)
    (hL : ∀ k : Bool,
      (env.need b = some str.need ∧ ∃ y, Reb str.need b.less subj y ∧
        execEntry (totL k libS) ((escH (gul := gul) code need P e).escAt G e) q str vals t gul =
          (((escH (gul := gul) code need P e).escAt G e).call q b true [y] t gul).map (fitRet env.mine t)) ∨
      ∀ (O : Oracle σ) (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone),
        @AskOK (totL k libS) ⟨⟩ env code ask mk0 gul → OracleOAt (gul := gul) G O code env.need env.rets ask mk0 →
        (nommO (totL k libS) gul ask (mkOf mk0) t subj nm).isSome = true →
        (∀ v, nommO (totL k libS) gul ask (mkOf mk0) t subj nm = some (Tone.zero v) →
          (env.mine.parts v).isSome = true) →
        blur ((execEntry (totL k libS) O q str vals t gul).map (·.1)) =
          blur (nommO (totL k libS) gul ask (mkOf mk0) t subj nm))
    (hF : ∀ fuel, (nommF libT gul code fuel t subj nm).isSome = true →
      blur ((execEntry libT (escH (gul := gul) code need P e) q str vals t gul).map (·.1)) =
        blur (nommF libT gul code fuel t subj nm))
    (hrun : execEntry libT ((escH (gul := gul) code need P e).escAt G e) q str vals t gul = some a) :
    ∃ a', execEntry libT (escH (gul := gul) code need P e) q str vals t gul = some a' ∧
      blur (some a.1) = blur (some a'.1) := by
  have fall : ∀ k : Bool, (env.need b = some str.need ∧ ∃ y, Reb str.need b.less subj y ∧
        execEntry (totL k libS) ((escH (gul := gul) code need P e).escAt G e) q str vals t gul =
          (((escH (gul := gul) code need P e).escAt G e).call q b true [y] t gul).map (fitRet env.mine t)) →
      ∃ a', execEntry libT (escH (gul := gul) code need P e) q str vals t gul = some a' ∧
        blur (some a.1) = blur (some a'.1) := by
    rintro k ⟨hnb, y, hy, hfall⟩
    exact traceIn_fall (scryLe_totL k libS) hc hcb hin (hle b _ hnb) hb hdet hdetT hG hy hRS hfall hF hrun
  rcases hL true with h1 | h1
  · exact fall true h1
  rcases hL false with h0 | h0
  · exact fall false h0
  exact traceIn_coreK env hle hrl nm hdet hdetT hpT hrT
    (Z := fun v => (env.mine.parts v).isSome = true)
    (fun m v h => retsSound_annot hc hRS hin gul subj hb m t v h)
    (fun k => by cases k <;> assumption) hF hrun

end

end Formalization.SkaModel.RunSpec

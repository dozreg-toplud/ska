import lemmas.Bwd.BwdLiftFin
import lemmas.Bwd.BwdTraceIn

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), the lift of route (B), part three b: (CALL-TRACE) from (LAW-IN) at every scry gate
(track BWD, run four)

`traceIn_of_law` (`BwdTraceIn.lean`) is the second reader of route (B): the run of a straight under the oracle
of the converse with the escape outside the traces that stand is compared with the reference over totalized
answers.  Here it is at every scry gate, by the total library `totL k lib` as in `BwdLift.lean`.

* `nommO_lib`: the fuel-free reference over answers grows with the library.
* `TraceInL`, `TraceInMonoL`: (CALL-TRACE) for a subject that fits at every library (`TraceIn.toL`: the form of
  `BwdContractB.lean` gives it).
* `traceIn_coreL`: the argument at one run, the law taken at every library.
* `traceInL_of_law`, `traceInMonoL_of_law`: (CALL-TRACE) from (LAW-IN) at every library, at every scry gate.
  (LAW-IN) names `Stands lib N'`, which is the same set at every library (`stands_lib`, `BwdLib.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The reference over answers grows with the library -/

/-- **`nommO` grows with the library**: only `%12` reads it, by the scry call. -/
theorem nommO_lib {lib lib' : Lib} (hl : ScryLe lib lib') (gul : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk : Trace → Noun → Noun → Option Tone) :
    ∀ (nm : Nomm) (t : Trace) (s : Noun), OptLe (nommO lib gul ask mk t s nm) (nommO lib' gul ask mk t s nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _
  | n0 _ => intro t s; simp only [nommO]; exact OptLe.refl _
  | n1 _ => intro t s; simp only [nommO]; exact OptLe.refl _
  | n2 p q info ihp ihq =>
    intro t s
    cases info with
    | none =>
      simp only [nommO]
      exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _
    | some i =>
      obtain ⟨b, k⟩ := i
      simp only [nommO]
      exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _
  | n3 p ih => intro t s; simp only [nommO]; exact OptLe.tbind (ih _ _) fun _ => OptLe.refl _
  | n4 p ih => intro t s; simp only [nommO]; exact OptLe.tbind (ih _ _) fun _ => OptLe.refl _
  | n5 p q ihp ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _
  | n6 p q r ihp ihq ihr =>
    intro t s; simp only [nommO]
    refine OptLe.tbind (ihp _ _) fun v => ?_
    cases v with
    | cell a b => exact OptLe.refl _
    | atom n =>
      cases n with
      | zero => exact ihq _ _
      | succ n =>
        cases n with
        | zero => exact ihr _ _
        | succ n => exact OptLe.refl _
  | n7 p q ihp ihq => intro t s; simp only [nommO]; exact OptLe.tbind (ihp _ _) fun _ => ihq _ _
  | n10 a v q ihv ihq =>
    intro t s; simp only [nommO]
    split
    · exact OptLe.refl _
    · exact OptLe.tbind (ihq _ _) fun _ => OptLe.tbind (ihv _ _) fun _ => OptLe.refl _
  | n11s _ q _ ih => intro t s; simp only [nommO]; exact OptLe.tbind (ih _ _) fun _ => OptLe.refl _
  | n11d _ h q _ ihh ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihh _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _
  | n12 p q ihp ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => scryTail_le hl gul _ _ _
  | mean p _ q _ _ ihp ihq =>
    intro t s; simp only [nommO]
    exact OptLe.tbind (ihp _ _) fun _ => OptLe.tbind (ihq _ _) fun _ => OptLe.refl _

/-! ## 2. (CALL-TRACE) for a subject that fits at every library -/

/-- `TraceIn` (`BwdContractB.lean`) for a subject that fits at every library. -/
def TraceInL (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (N' : Needs) (e : Tone) (q : σ) (t : Trace) (subj : Noun) (vals : List Noun) (a : Tone × σ),
    N ≤ N' → (∀ p, e ≠ Tone.zero p) → Stands libT N' t → FitsL (gul := gul) code nm subj →
    SkaModel.Fits b.less subj → split str.need subj = some vals →
    execEntry libT ((escH (gul := gul) code need e).escAt (Stands libT N') e) q str vals t gul = some a →
    ∃ a', execEntry libT (escH (gul := gul) code need e) q str vals t gul = some a' ∧
      blur (some a.1) = blur (some a'.1)

/-- `TraceInMono` for a subject that fits at every library. -/
def TraceInMonoL (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (N' : Needs) (e : Tone) (q : σ) (t : Trace) (subj : Noun) (a : Tone × σ),
    N ≤ N' → (∀ p, e ≠ Tone.zero p) → Stands libT N' t → FitsL (gul := gul) code nm subj →
    execEntry libT ((escH (gul := gul) code need e).escAt (Stands libT N') e) q str [subj] t gul = some a →
    ∃ a', execEntry libT (escH (gul := gul) code need e) q str [subj] t gul = some a' ∧
      blur (some a.1) = blur (some a'.1)

theorem TraceIn.toL {N : Needs} {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : TraceIn (gul := gul) N need code b nm str) :
    TraceInL (gul := gul) N need code b nm str :=
  fun N' e q t subj vals a hN he hst hf hb hs hrun => h N' e q t subj vals a hN he hst hf.here hb hs hrun

theorem TraceInMono.toL {N : Needs} {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : TraceInMono (gul := gul) N need code nm str) :
    TraceInMonoL (gul := gul) N need code nm str :=
  fun N' e q t subj a hN he hst hf hrun => h N' e q t subj a hN he hst hf.here hrun

/-! ## 3. (CALL-TRACE) from (LAW-IN), every gate -/

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **The escape for a trace is not taken, at one run, at every scry gate**: `traceIn_core` with the law over
answers of this run taken at every library (`hL`).  `hF`: (FIN) of this run under the oracle of the converse, at
the section's library. -/
theorem traceIn_coreL (env : CallEnv) (hle : ∀ a nd, env.need a = some nd → need a = some nd) (nm : Nomm)
    {G : Trace → Prop} {e : Tone} {q : σ} {str : Straight TM} {vals : List Noun} {t : Trace} {subj : Noun}
    {a : Tone × σ} (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code)
    (hL : ∀ (lib' : Lib) (O : Oracle σ) (ask : Trace → Noun → Bell → Option Tone)
      (mk0 : Noun → Noun → Option Tone),
      @AskOK lib' ⟨⟩ env code ask mk0 gul → OracleOAt (gul := gul) G O code env.need ask mk0 →
      (nommO lib' gul ask (mkOf mk0) t subj nm).isSome = true →
      blur ((execEntry lib' O q str vals t gul).map (·.1)) = blur (nommO lib' gul ask (mkOf mk0) t subj nm))
    (hF : ∀ fuel, (nommF libT gul code fuel t subj nm).isSome = true →
      blur ((execEntry libT (escH (gul := gul) code need e) q str vals t gul).map (·.1)) =
        blur (nommF libT gul code fuel t subj nm))
    (hrun : execEntry libT ((escH (gul := gul) code need e).escAt G e) q str vals t gul = some a) :
    ∃ a', execEntry libT (escH (gul := gul) code need e) q str vals t gul = some a' ∧
      blur (some a.1) = blur (some a'.1) := by
  have hX := escH_exact (gul := gul) (σ := σ) hdet hdetT e
  have step : ∀ (k : Bool) (fk : Trace → Tone) (fk0 : Tone) (Bad : Tone → Prop), FakeOK fk fk0 Bad →
      blur (some a.1) =
        blur (nommO (totL k libS) gul (askT (gul := gul) code fk) (mkOf (mkTAt gul fk0)) t subj nm) := by
    intro k fk fk0 Bad hf
    obtain ⟨r, hr⟩ := nommO_tot_retL (gul := gul) k code fk fk0 nm t subj
    have hOO : OracleOAt (gul := gul) G
        (totO (gul := gul) fk fk0 ((escH (gul := gul) code need e).escAt G e)) code env.need
        (askT (gul := gul) code fk) (mkTAt gul fk0) :=
      (((oracleO_tot (gul := gul) hX hf).at (G := G)).congr
        (fun st b m vals t g hG => totO_escAt_call (gul := gul) hG st b m vals g)
        (fun _ _ _ _ => rfl)).need_le hle
    have e1 := hL (totL k libS) _ _ _
      ((askOK_tot hf hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT).lib (scryLe_totL k libS))
      hOO (by rw [hr]; rfl)
    rw [execEntry_lib_mono (scryLe_totL k libS) _ q str vals t gul a
      (execEntry_mono (totO_le fk fk0 _) str q vals t gul a hrun)] at e1
    exact e1
  obtain ⟨fuel, hfu⟩ := ret_of_fakesL code nm t subj a.1 step
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
  have e1 := step true Tone.two (Tone.two []) _ fakeCrash
  rw [nommO_lib (scryLe_totL true libS) gul _ _ nm t subj r
    (nommO_tot_of_nommF code Tone.two (Tone.two []) hr)] at e1
  have e2 := hF fuel hfu
  rw [hr] at e2
  obtain ⟨r', hr', hb'⟩ := isSome_of_blur e2.symm rfl
  obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 hr'
  exact ⟨a', ha', e1.trans hb'⟩

/-- **(CALL-TRACE) from (LAW-IN) at every library, by arguments, at every scry gate.** -/
theorem traceInL_of_law {env : CallEnv} (hle : ∀ a nd, env.need a = some nd → need a = some nd) {N : Needs}
    {b : Bell} {nm : Nomm} {str : Straight TM} (hL : ∀ lib' : Lib, @LawIn lib' ⟨⟩ env N code b nm str gul)
    (hF : FinAt (gul := gul) need code b nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code) :
    TraceInL (gul := gul) N need code b nm str := by
  intro σ N' e q t subj vals a hN _ hst hf hb hs hrun
  refine traceIn_coreL env hle nm hdet hdetT hpT hrT
    (fun lib' O ask mk0 hA hO hs' => ?_)
    (fun fuel hfu => hF _ q t subj vals fuel
      (((escH_exact hdet hdetT e).fwd (fuel + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf.here hb hfu hs) hrun
  have eG : Stands libS N' = Stands lib' N' := funext fun t => propext (stands_lib libS lib')
  rw [eG] at hO
  exact hL lib' N' O q t subj vals ask mk0 hN ((stands_lib libS lib').1 hst) hA hO (hf lib') hb hs hs'

/-- **(CALL-TRACE) from (LAW-IN) at every library, at `mono` `&`, at every scry gate.** -/
theorem traceInMonoL_of_law {env : CallEnv} (hle : ∀ a nd, env.need a = some nd → need a = some nd) {N : Needs}
    {nm : Nomm} {str : Straight TM} (hL : ∀ lib' : Lib, @LawInMono lib' ⟨⟩ env N code nm str gul)
    (hF : FinMonoAt (gul := gul) need code nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code) :
    TraceInMonoL (gul := gul) N need code nm str := by
  intro σ N' e q t subj a hN _ hst hf hrun
  refine traceIn_coreL env hle nm hdet hdetT hpT hrT
    (fun lib' O ask mk0 hA hO hs' => ?_)
    (fun fuel hfu => hF.2 _ q t subj fuel ((escH_exact hdet hdetT e).fwd fuel) hf.here hfu) hrun
  have eG : Stands libS N' = Stands lib' N' := funext fun t => propext (stands_lib libS lib')
  rw [eG] at hO
  exact hL lib' N' O q t subj ask mk0 hN ((stands_lib libS lib').1 hst) hA hO (hf lib') hs'

end

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.nommO_lib
#print axioms Formalization.SkaModel.RunSpec.traceIn_coreL
#print axioms Formalization.SkaModel.RunSpec.traceInL_of_law
#print axioms Formalization.SkaModel.RunSpec.traceInMonoL_of_law

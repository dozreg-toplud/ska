import lemmas.Bwd.BwdAbs
import lemmas.RunS.RunRef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part twenty: the bridge from the law over answers to the converse (track BWD, run two)

The walk of (RUN) over answers (`RunEqA ans ..`, `lemmas/RunS`, after the port) gives the abstract law of route
(B) (`RunEqO`, `BwdAbs.lean`), which the converse is read off at two totalizations:

* `depth`: a fuel that reaches every part of a nomm.
* `constAns ask mk`: the answers that do not depend on the fuel.
* `nommA_const`: over constant answers and with a fuel above the depth of the nomm, the reference over answers
  with fuel IS the fuel-free reference `nommO` (`BwdRet.lean`).
* `oracleAtA_const`: `AskOK` and `OracleO` of the abstract law give `OracleAtA` at the constant answers, at every
  fuel (the answers do not grow, so `mono` is trivial; the three guarded fields are the fields of `AskOK`, the
  guards are not used).
* `runEqO_of_runEqA`: the law over answers at every `ans` gives the abstract law.
* `finBwd_of_cls`, `finBwd_of_cls_pes`, `finMonoBwd_of_all`: (BWD) of a straight from the ROOTS of the walk over
  answers (`closesPA`, `closes_HA`) and the hypotheses that are listed in the report with their owners.
-/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- A fuel that reaches every part of the nomm (one more than `depth` does). -/
def depth : Nomm → Nat
  | Nomm.cons p q => depth p + depth q + 1
  | Nomm.n0 _ => 0
  | Nomm.n1 _ => 0
  | Nomm.n2 p q _ => depth p + depth q + 1
  | Nomm.n3 p => depth p + 1
  | Nomm.n4 p => depth p + 1
  | Nomm.n5 p q => depth p + depth q + 1
  | Nomm.n6 p q r => depth p + depth q + depth r + 1
  | Nomm.n7 p q => depth p + depth q + 1
  | Nomm.n10 _ v q => depth v + depth q + 1
  | Nomm.n11s _ q _ => depth q + 1
  | Nomm.n11d _ h q _ => depth h + depth q + 1
  | Nomm.n12 p q => depth p + depth q + 1
  | Nomm.mean p _ q _ _ => depth p + depth q + 1

/-- The answers that do not depend on the fuel. -/
def constAns (ask : Trace → Noun → Bell → Option Tone) (mk : Trace → Noun → Noun → Option Tone) : CallAns :=
  { ask := fun _ => ask, askN := fun _ => mk }

/-- **Over constant answers, with a fuel above the depth of the nomm, the reference with fuel is the fuel-free
reference.** -/
theorem nommA_const (lib : Lib) (gul : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk : Trace → Noun → Noun → Option Tone) :
    ∀ (nm : Nomm) (n : Nat), depth nm < n → ∀ t s,
      nommA lib gul (constAns ask mk) n t s nm = nommO lib gul ask mk t s nm := by
  intro nm
  induction nm with
  | n0 _ =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [nommA, nommStepA, nommO] <;> rfl
  | n1 _ =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [nommA, nommStepA, nommO] <;> rfl
  | cons p q ihp ihq =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hp := ihp n (by omega)
    have hq := ihq n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hp, hq] <;> rfl
  | n2 p q o ihp ihq =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hp := ihp n (by omega)
    have hq := ihq n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    cases o with
    | none => simp only [nommStepA, nommO, hp, hq] <;> rfl
    | some bb =>
      obtain ⟨b, x⟩ := bb
      simp only [nommStepA, nommO, hp, hq] <;> rfl
  | n3 p ihp =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hp := ihp n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hp] <;> rfl
  | n4 p ihp =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hp := ihp n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hp] <;> rfl
  | n5 p q ihp ihq =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hp := ihp n (by omega)
    have hq := ihq n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hp, hq] <;> rfl
  | n6 p q r ihp ihq ihr =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hp := ihp n (by omega)
    have hq := ihq n (by omega)
    have hr := ihr n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hp, hq, hr] <;> rfl
  | n7 p q ihp ihq =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hp := ihp n (by omega)
    have hq := ihq n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hp, hq] <;> rfl
  | n10 a v q ihv ihq =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hv := ihv n (by omega)
    have hq := ihq n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hv, hq] <;> rfl
  | n11s _ q _ ihq =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hq := ihq n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hq] <;> rfl
  | n11d _ c q _ ihc ihq =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hc := ihc n (by omega)
    have hq := ihq n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hc, hq] <;> rfl
  | n12 p q ihp ihq =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hp := ihp n (by omega)
    have hq := ihq n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hp, hq] <;> rfl
  | mean p _ q _ _ ihp ihq =>
    intro n hn t s
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [depth] at hn
    have hp := ihp n (by omega)
    have hq := ihq n (by omega)
    show nommStepA lib gul ask (nommA lib gul (constAns ask mk) n) mk _ t s _ = _
    simp only [nommStepA, nommO, hp, hq] <;> rfl

theorem tone_app_nil (r : Tone) : Tone.app [] r = r := by
  cases r <;> simp [Tone.app]

theorem mkOf_nil (mk0 : Noun → Noun → Option Tone) (u f : Noun) : mkOf mk0 [] u f = mk0 u f := by
  show (mk0 u f).map (Tone.app []) = _
  cases mk0 u f with
  | none => rfl
  | some r => simp [tone_app_nil]

/-- **The oracle of the abstract law is the oracle of the law over answers, at the constant answers and every
fuel.** -/
theorem oracleAtA_const {O : Oracle σ} {env : CallEnv} {code : Bell → Option Nomm}
    {ask : Trace → Noun → Bell → Option Tone} {mk0 : Noun → Noun → Option Tone}
    (hA : AskOK (gul := gul) env code ask mk0) (hO : OracleO (gul := gul) O code env.need ask mk0) (n k : Nat) :
    OracleAtA O (constAns ask (mkOf mk0)) gul code env n k where
  args := fun st b nm x vals t r m _ hb hx hv hr _ => hO.args st b nm x vals t r hb hx hv hr
  subj := fun st b nm x t r m _ hb hx hr _ => hO.subj st b nm x t r hb hx hr
  soft := fun st b nm nd x y t r m _ hb hn hx hy hr _ => hO.soft st b nm nd x y t r hb hn hx hy hr
  nok := fun st u f r m _ hr => hO.nok st u f r (by rw [← mkOf_nil mk0 u f]; exact hr)
  trace := hO.trace
  mean := MeanFrames.coarse env code
  mono := fun _ _ _ _ _ h => h
  monoN := fun _ _ _ _ _ h => h
  mkTr := fun m t u f => by
    show (mk0 u f).map (Tone.app t) = ((mk0 u f).map (Tone.app [])).map (Tone.app t)
    cases mk0 u f with
    | none => rfl
    | some r => simp [tone_app_nil]
  prod := fun m t x b v hr => hA.prod t x b v hr
  prodN := fun m u f v hr => hA.prodN u f v (by rw [← mkOf_nil mk0 u f]; exact hr)
  tr := fun m b x t t' ht => hA.tr b x t t' ht
  frm := fun b k trap => rfl
  pure := fun _ m b nb hpb hb x hx t r hr => hA.pure b nb hpb hb x hx t r hr
  sure := fun m b ned hn hns _ nb hb x hx hp t r hr => hA.sure b ned hn hns nb hb x hx hp t r hr
  read := fun _ m b nb hb x hx z a hz hza t r hr => hA.read b nb hb x hx z a hz hza t r hr

/-- **The law over answers, at every answers, gives the abstract law of route (B).** -/
theorem runEqO_of_runEqA {env : CallEnv} {code : Bell → Option Nomm} {sup : Option Nomm} {nm : Nomm}
    {goal : CGoalL LS} {sa sb : GenSf TM} {nex : NextL LS}
    (h : ∀ ans, RunEqA ans gul env code sup nm goal sa sb nex) : RunEqO (gul := gul) env code sup nm goal sa sb nex := by
  intro σ w subj rs ask mk0 f hW hN hRA hD hA hO hF hR hs
  have e := nommA_const libT gul ask (mkOf mk0) nm (depth nm + 1) (Nat.lt_succ_self _) w.trace subj
  obtain ⟨f', he⟩ := h (constAns ask (mkOf mk0)) w subj rs (depth nm + 1) f hW hN hRA hD
    (oracleAtA_const hA hO _ _) hF hR (by rw [e]; exact hs)
  refine ⟨f', ?_⟩
  unfold eqRUNSA at he
  rw [e] at he
  exact he

/-- The law over answers at the root call of `+run`, `mono` `|`, from the closure of the walk (`closesPA`). -/
theorem runEqA_root (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf Option.none nm) {nex : NextL LS} {s1 : GenSf TM}
    (h : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (ans : CallAns) : RunEqA ans gul env code Option.none nm CGoalL.done (GenSf.ofGen gen0) s1 nex := by
  have h' : runLCS2 env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (ans := ans) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done [] _ s1 nex h' trivial
    (EnvIf.any _) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  exact @And.left _ _ H.2.2

/-- The law over answers at the root call of `+run`, `mono` `&`, from the closure of the walk (`closes_HA`). -/
theorem runEqA_rootH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {nex : NextL LS} {s1 : GenSf TM}
    (h : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (ans : CallAns) : RunEqA ans gul env code Option.none nm CGoalL.done (GenSf.ofGen gen0) s1 nex := by
  have h' : runH env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    exact h
  have H := (closes_HA (ans := ans) env snd code hc hen EntClass.noSoft (Cls.all_H nm false Option.none) rfl).flat
    CGoalL.done [] _ s1 nex h' trivial (fun x => HoonMap.get_empty x) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  exact @And.left _ _ H.2.2

/-- **(BWD) of a function by arguments at a shape that is not pessimized, from the closure of the walk over
answers.**  Every hypothesis is listed with its owner in the report. -/
theorem finBwd_of_cls (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hc : CodeOK libT code) (hen : EnvOK (gul := (A 0)) env snd code) (hsr : SureRead (gul := (A 0)) env code) {sf : Bool}
    (hcl : Cls (gul := (A 0)) env snd code false sf Option.none nm)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hCo : CoerceLaw (gul := (A 0)) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str)
    (hE : SoftEmitAt (gul := (A 0)) env S.s1 S.nex)
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) :
    FinBwd (gul := (A 0)) env.need code b nm str :=
  finBwd_of_abs env snd code b nm S
    (runEqO_of_runEqA (runEqA_root env snd code nm hc hen hsr hcl S.run))
    hpT hsT hrT hCo hBa hSt hE h1 h2

/-- **(BWD) of a function by arguments at a pessimized shape, from the closure of the walk over answers.** -/
theorem finBwd_of_cls_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hc : CodeOK libT code) (hen : EnvOK (gul := (A 0)) env snd code) (hsr : SureRead (gul := (A 0)) env code) {sf : Bool}
    (hcl : Cls (gul := (A 0)) env snd code false sf Option.none nm)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hCo : CoerceLaw (gul := (A 0)) b.less S.s1 S.nex S.nedF S.s3) (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hE : SoftEmitAt (gul := (A 0)) env S.s1 S.nex)
    (hcb : code b = some nm) (hnb : env.need b = some str.need)
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) :
    FinBwd (gul := (A 0)) env.need code b nm str :=
  finBwd_of_abs_pes env snd code b nm S
    (runEqO_of_runEqA (runEqA_root env snd code nm hc hen hsr hcl S.run))
    hpT hsT hrT hCo hBa hSo hE hcb hnb h1 h2

/-- **(BWD) of the code by subject, from the closure of the walk over answers at `mono` `&`.** -/
theorem finMonoBwd_of_all (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := (A 0)) env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) :
    FinMonoBwd (gul := (A 0)) env.need code nm str :=
  finMonoBwd_of_abs env snd code nm hc hen h
    (fun nex s1 hr => runEqO_of_runEqA (gul := A 0) (runEqA_rootH env snd code nm hc hen hr))
    hpT hsT hrT h1 h2

#print axioms nommA_const
#print axioms oracleAtA_const
#print axioms runEqO_of_runEqA
#print axioms finBwd_of_cls
#print axioms finBwd_of_cls_pes
#print axioms finMonoBwd_of_all

end Formalization.SkaModel.RunSpec

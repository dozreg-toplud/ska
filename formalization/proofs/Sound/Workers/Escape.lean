import proofs.Sound.Workers.BackMap
import proofs.Sound.Backward.BwdLawInB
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
variable {str z : Straight TM} {vs ws : List Noun} {env : CallEnv} {n : Nomm} {x f : Noun}
  {P : Noun → Prop}

structure SoundCalls (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun) : Prop where
  det : NeedDet (gul := gul) code env.need
  detT : NeedDetT (gul := gul) code env.need
  detS : NeedDetS (gul := gul) code env.need
  pure : Drv.PureOKT (gul := gul) env code
  sure : Drv.SureReadT (gul := gul) env code
  bell : ∀ a nd, env.need a = some nd → a.less ≠ Sock.void

def AllRuns (env : CallEnv) (code : Bell → Option Nomm) (n : Nomm) (str : Straight TM)
    (x : Noun) (vs : List Noun) (gul : Noun) : Prop :=
  ∀ lib' : Lib, @Handles lib' ⟨⟩ env code n str x vs gul

theorem AllRuns.returns (law : AllRuns env code n str x vs gul)
    (ok : SoundCalls (gul := gul) env code) (hN : ∀ a nd, env.need a = some nd → N a false = some nd)
    (hst : Stands libT N t) {e : Tone}
    (hrun : execEntry libT ((escH (gul := gul) code env.need e).escAt (Stands libT N) e)
      () str vs t gul = some (a,())) :
    ∃ fuel r, nommF libT gul code fuel t x n = some r ∧ RunSpec.blur (some a) = RunSpec.blur (some r) := by
  refine trace_returnsL env (fun _ _ e => e) n ok.det ok.detT ok.pure ok.sure ?_ hrun
  intro lib' O ask mk0 hA hO hr
  have eG : Stands libS N = Stands lib' N := funext fun t => propext (stands_lib libS lib')
  rw [eG] at hO
  have hv := ok.bell
  haveI : LibAt lib' := ⟨⟩
  have hot : HotE lib' N env code := hotE_of_cell hN hv
  haveI I := blurStandE lib' N
  have e := nommA_const lib' gul ask (mkOf mk0) n (depth n + 1) (Nat.lt_succ_self _) t x
  have h1 := law lib' (constAns ask (mkOf mk0)) (gate (Stands lib' N) O) () t (depth n + 1)
    ((stands_lib libS lib').mp hst) (oracleAtA_constE hA hO hot _ _) (by rw [e]; exact hr)
  rw [e,blur_blurFrame,blur_blurFrame] at h1
  exact exec_ungate hr h1

theorem AllRuns.escape (law : AllRuns env code n str x vs gul)
    (ok : SoundCalls (gul := gul) env code) (hN : ∀ a nd, env.need a = some nd → N a false = some nd)
    (hc : CodeOK libT code) (hA : Annot libT code P f n) (hp : P x)
    (hm : @MeanFrames _ (standH libT N) (standHO libT N) (Stands libT N) (blurStandH libT N) env code)
    (ht : Forall2 (FrameRel libT N) t tm) {v : Noun}
    (hrun : execEntry libT ((escH (gul := gul) code env.need (.one v)).escAt (Stands libT N) (.one v))
      () str vs t gul = some (a,())) :
    ∃ r, Mink libT gul tm x f r ∧ ToneRel libT N a r := by
  have hst : Stands libT N t := ⟨_,ht⟩
  obtain ⟨fuel,r,hr,hbl⟩ := law.returns ok hN hst hrun
  have hM : Mink libT gul t x f r := (nomm_agree libT gul code hc hA hp t r).2 ⟨fuel,hr⟩
  obtain ⟨rr,hrr,rfl⟩ := mink_app.1 hM
  refine ⟨rr.app tm,mink_app.2 ⟨rr,hrr,rfl⟩,?_⟩
  have law' : Handles env code n str x vs gul := law libS
  have escapeEq : a = Tone.one v → rr.app t = Tone.one v := fun out => blur_one_inv (out ▸ hbl)
  have hS := ok.detS
  have hT := ok.detT
  haveI I := blurStandH libT N
  have e := law' (CallAns.ref code gul) (escH (gul := gul) code env.need (.one v)) () t fuel hst
    (escH_atA (fun _ _ e => e) hS hT hm fuel 0) (by rw [nommA_ref,hr];rfl)
  rw [nommA_ref,blur_eq_blurO,hr] at e
  obtain ⟨_,he,alike⟩ := isSome_of_blurO e.symm rfl
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp he
  apply toneRel_of_alike (b := rr.app t) _ (toneRel_app hrr ht)
  rcases escAt_run (fun _ h => by cases h) libT str vs t hu hrun with same|out
  · exact (congrArg (fun x => blurO (standHO libT N) (some x)) same).trans alike.symm
  · change a = Tone.one v at out
    rw [escapeEq out,out]

theorem Tables.backward (h : Tables l N M code env.need)
    (ok : SoundCalls (gul := gul) env code)
    (hc : CodeOK libT code) (hA : Annot libT code P f n) (hp : P x)
    (hmean : ∀ N0, N ≤ N0 →
      @MeanFrames _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0) env code)
    (law : AllRuns env code n str x vs gul) (ag : Agrees l str z vs ws) :
    ContractBwdTAt gul libT M x f ws z := by
  intro τ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  obtain ⟨N0,le,bound⟩ := h.extend (hle st hI)
  obtain ⟨tr,rfl,htr⟩ := bound.table.lift htm
  rw [(ag O st tr gul).2] at hrun
  obtain ⟨⟨a,q⟩,ha,e⟩ := Option.map_eq_some_iff.mp hrun
  cases e
  have either : ∀ v, (∃ r, Mink libT gul tm x f r ∧ ToneRel libT (ν st') (onTone (projectFrame l) a) r) ∨
      Mink libT gul tm x f (.one v) := by
    intro v
    have sim := bound.back_sim (σ := Unit) (gul := gul) hc
      (Inv := fun s => Inv s ∧ ν st ≤ ν s) (fun _ hs => hs.2)
      (hS.from (ν st)) (hB.weaken fun _ hx => hx.1) (.one v)
    obtain ⟨a',⟨⟩,h',cases'⟩ := execEntry_simES (P := fun _ => True) (carries_sim libT l N0 ν)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ e => by cases e) sim.escAt libT str vs tr
      (q := ()) ⟨hI,Needs.le_refl _⟩ trivial ha
    obtain ⟨r,hr,hrel⟩ := law.escape ok bound.args hc hA hp (hmean N0 le) htr h'
    rcases cases' with ⟨carry,_,hle'⟩|⟨_,rfl⟩
    · exact .inl ⟨_,hr,carry.2 (bound.frames hle') _ hrel⟩
    · cases hrel
      exact .inr hr
  rcases either (A 0) with done|h₀
  · exact done
  rcases either (A 1) with done|h₁
  · exact done
  cases Mink.det h₀ h₁

end Formalization.SkaModel.Worker

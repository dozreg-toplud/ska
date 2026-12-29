import proofs.Sound.Run.RunClose
import proofs.Total.RetRun
import proofs.Sound.Workers.EntryClass

namespace Formalization.SkaModel.RunSpec.AtLayout
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy
open Formalization.SkaModel.Total (RunFn stepS)
variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {ka : Sock} {Ev : Prop} {ans : CallAns} {gul : Noun}
variable {Dom : Type} {project : Dom → Noun} {subrun : RunFn}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem law_two_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) (p q : Nomm)
    (b : Bell) {bNed : NeedOrd} (hbn : env.need b = some bNed) (hsof : env.sof ka p q b bNed = true)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n2 p q (some (b, none, ka)))) env code
      (Nomm.n2 p q (some (b, none, ka))) := by
  have e : (stepS env snd subrun (Nomm.n2 p q (some (b, none, ka))) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      callLS env (subrun p) (subrun q) p q (some (b, none, ka)) := by
    funext goal region
    rw [stepS]
  rw [e]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hst => ?_⟩
  · cases goal with
    | next laz th => exact hflat.elim
    | done => exact two_callS_done_soft (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b hp.next hq.next hbn hsof hr hps hok
    | pick z o =>
      exact two_callS_pick_soft (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b hp.next hq.next hbn hsof hr hps hok hG hst
  · by_cases hd : (env.pure b && noneEquivalentL laz) = true
    · rw [Bool.and_eq_true] at hd
      exact two_dropS (gul := gul) env snd code hc hen hE _ _ p q b none hp.next hq.next hd.1 hd.2 hr hps hok hG
    · exact two_callS_soft (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b hp.next hq.next hbn hsof
        (Bool.not_eq_true _ ▸ hd) hr hps hok hG (hst.keys laz (List.mem_singleton.2 rfl)) hg
        (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))

theorem law_two_cam_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) (p q : Nomm)
    (b : Bell) (a : Nat) {bNed : NeedOrd} (hbn : env.need b = some bNed)
    (hsof : env.sof ka p q b bNed = true)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n2 p q (some (b, some (Noun.atom a), ka)))) env code
      (Nomm.n2 p q (some (b, some (Noun.atom a), ka))) := by
  have e : (stepS env snd subrun (Nomm.n2 p q (some (b, some (Noun.atom a), ka))) :
        CGoalL LS → List Nat → CMS TM (NextL LS)) =
      callLS env (subrun p) (subrun q) p q (some (b, some (Noun.atom a), ka)) := by
    funext goal region
    rw [stepS]
  rw [e]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hst => ?_⟩
  · exact two_camS_soft_flat (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b a hp.next hq.next hflat hbn hsof hr hps hok
      hG hst
  · by_cases hd : (env.pure b && noneEquivalentL laz) = true
    · rw [Bool.and_eq_true] at hd
      exact two_dropS (gul := gul) env snd code hc hen hE _ _ p q b _ hp.next hq.next hd.1 hd.2 hr hps hok hG
    · exact two_camS_soft (gul := gul) env snd code hc hen hsr hE hEB _ _ p q b a hp.next hq.next hbn hsof
        (Bool.not_eq_true _ ▸ hd) hr hps hok hG (hst.keys laz (List.mem_singleton.2 rfl)) hg
        (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))

end Formalization.SkaModel.RunSpec.AtLayout

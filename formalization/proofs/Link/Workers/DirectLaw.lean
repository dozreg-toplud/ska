import proofs.Sound.Workers.SoftLaw
import proofs.Link.Workers.Eager
namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 180000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {p q : Nomm}
  {key : Option Noun} {a : Sock} {offer v : Lay} {z : Worker.Entry} {t sur : NeedOrd} {sf : Bool}
variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {ans : CallAns} {gul : Noun} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
variable {Ev : Prop} {R : Lay → RunFn} {mode : Bool}

theorem soft_invoke (hk : plainKey key) (hn : (env L j).need b = some t)
    (hs : (env L j).sof a p q b t = true) (hr : (env L j).sure b = sur)
    (goal : CGoalL LS) (region : List Nat) (hd : unused ((env L j).pure b) goal = false) :
    invoke L j (R offer) p q b key goal region (.split t) sur true =
      callLS (env L j) (R offer p) (R offer q) p q (some (b,key,a)) goal region := by
  subst sur
  rcases hk with rfl | ⟨k,rfl⟩ <;> cases goal <;>
    simp only [unused] at hd <;>
    simp only [callLS,hd,hn,hs,memoNeed,Bool.false_eq_true,ite_false,ite_true] <;> rfl

theorem direct_law (hc : CodeOK libT code) (hen : EnvOK (gul := gul) (env L j) (sndOf (codeTabOf L.code).nomm) code)
    (hsr : SureRead (gul := gul) (env L j) code)
    (hp : LawOn (subject offer) ans gul (Ents (WorkerE (env L j).need))
      (EnvIf Ev (env L j).need) (R offer p) (env L j) code p)
    (hq : LawOn (subject offer) ans gul (Ents (WorkerE (env L j).need))
      (EnvIf Ev (env L j).need) (R offer q) (env L j) code q)
    (ha : prepareArgs L j p q offer b key a = some (z,sur,sf)) :
    LawOn (subject offer) ans gul (Ents (WorkerE (env L j).need))
      (EnvIf Ev (env L j).need) (step L j mode R offer (.n2 p q (some (b,key,a))))
      (env L j) code (.n2 p q (some (b,key,a))) := by
  have hE := EntClass.worker (env L j).need
  rcases supply (ans := ans) hen ha with ⟨rfl,hcn,hkey⟩ | ⟨rfl,he,hkey,hn,hr,hs⟩
  · have k := eager (sur := sur) hc hen hE hkey hcn hp.next hq.next
    constructor
    · intro goal region sa sb nex h hf
      cases goal with
      | next => cases hf
      | done | pick =>
        simp only [step,unused,ha,Bool.false_eq_true,ite_false] at h
        exact k.flat _ region sa sb nex h hf
    · intro laz th region sa sb nex h hps hok hG hg hst
      cases hd : ((env L j).pure b && noneEquivalentL laz)
      · simp only [step,unused,hd,ha,Bool.false_eq_true,ite_false] at h
        exact k.next laz th region sa sb nex h hps hok hG hg hst
      · simp only [step,unused,hd,ite_true,stepS] at h
        obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hd
        exact two_dropS _ _ _ hc hen hE _ _ p q b key hp.next hq.next hx hy h hps hok hG
  · have e : step L j mode R offer (.n2 p q (some (b,key,a))) =
        stepS (env L j) (sndOf (codeTabOf L.code).nomm) (R offer) (.n2 p q (some (b,key,a))) := by
      funext goal region
      simp only [step,stepS,ha]
      split
      · rfl
      · next hd =>
        rw [he]
        exact soft_invoke hkey hn hs hr goal region (Bool.eq_false_iff.mpr hd)
    rw [e]
    rcases hkey with rfl | ⟨k,rfl⟩
    · exact AtLayout.law_two_soft _ _ _ hc hen hsr p q b hn hs hE (born L j) hp hq
    · exact AtLayout.law_two_cam_soft _ _ _ hc hen hsr p q b k hn hs hE (born L j) hp hq

end
end Formalization.Link.Workers.Run

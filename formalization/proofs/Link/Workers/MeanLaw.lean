import proofs.Link.Workers.Supply
import proofs.Sound.Workers.Brackets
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

theorem mean_law (hc : CodeOK libT code)
    (hen : EnvOK (gul := gul) (env L j) (sndOf (codeTabOf L.code).nomm) code)
    (hN : Drv.sockNorm b.less = true) (hbn : (env L j).need b = some t)
    (body : Noun)
    (hp : LawOn (subject offer) ans gul (Ents (WorkerE (env L j).need))
      (EnvIf Ev (env L j).need) (R offer p) (env L j) code p)
    (hq : LawOn (subject offer) ans gul (Ents (WorkerE (env L j).need))
      (EnvIf Ev (env L j).need) (R offer q) (env L j) code q) :
    LawOn (subject offer) ans gul (Ents (WorkerE (env L j).need))
      (EnvIf Ev (env L j).need) (step L j mode R offer (.mean p b q body key))
      (env L j) code (.mean p b q body key) := by
  have hE := EntClass.worker (env L j).need
  by_cases hx : (mode && ((env L j).konst b).isNone) = true
  · have e : step L j mode R offer (.mean p b q body key) =
        stepS (env L j) (sndOf (codeTabOf L.code).nomm) (R offer) (.n11d Tag.mean p q body) := by
      funext goal region; simp only [step,hx,ite_true]
    rw [e]
    refine AtLayout.sameAs (gul := gul) (fun subj h => h.meanDyn) (fun h => by simp [hinted] at h)
      (fun O n _ hO t s _ => ⟨n, Nat.le_refl n, ?_⟩)
      (AtLayout.law_hintDyn _ _ code hen Tag.mean p q body hE rfl hp hq)
    cases n with
    | zero => rfl
    | succ n =>
      show RunSpec.blur (tbind (nommA libT gul ans n t s p) fun c =>
          tbind (nommA libT gul ans n ((Tag.mean, c) :: t) s q) fun x => some (Tone.zero x)) =
        RunSpec.blur (tbind (nommA libT gul ans n t s p) fun trap =>
          tbind (nommA libT gul ans n (ans.frm b key trap :: t) s q) fun x => some (Tone.zero x))
      exact blur_tbind rfl fun c => blur_tbind
        (nommA_blur_top hO n t s q _ _ (hO.frm b key c).symm) fun _ => rfl

  · have e : step L j mode R offer (.mean p b q body key) =
        stepS (env L j) (sndOf (codeTabOf L.code).nomm) (R offer) (.mean p b q body key) := by
      funext goal region; simp only [step,hx,Bool.false_eq_true,ite_false]
    rw [e]
    cases hk : Comp.meanKonst (env L j) b with
    | some n => exact AtLayout.law_meanKonst _ _ code hen hc p b q body key n hE hk hp hq
    | none =>
      cases hs : sndOf (codeTabOf L.code).nomm p t
      · exact AtLayout.law_meanDefer_soft _ _ code hen p b q body key t hE (born L j) hk hbn hs hc hN
          (hen.bell _ _ hbn) hp hq
      · exact AtLayout.law_meanDefer_sound _ _ code hen hc p b q body key t hE hk hbn hs hp hq

end
end Formalization.Link.Workers.Run

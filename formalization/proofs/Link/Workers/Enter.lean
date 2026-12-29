import proofs.Link.Workers.SoundEnv
import proofs.Sound.Backward.BwdInlFits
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
open SkaModel.QRet Drv PokeM
variable {n : Nomm}
variable {mode : Bool} {nx : NextL LS} {s : GenSf TM} {c : CacheX}

theorem inlined_fits (hP : InvP (gul := gul) L) (h : Cold.model L j b = some n)
    {x : Noun} (hx : SkaModel.Fits b.less x) :
    RunSpec.Fits (gul := gul) (codeTabOf L.code).nomm n x := by
  refine ⟨⟨_,_,inlined_annot hP h,hx⟩,?_⟩
  rw [Shape.codeTab_nomm]
  exact folAt_of_annotS hP.invK.codeOKS.toCodeOK
    (inlinedM_annotS (T := tab0X L j) (Cold.order L j) hP.invK.codeOKS (Cold.depth L) b n h) x hx

theorem input_fit {x : Noun} (ht : Complete t) (h : mode = false → hasPartsOrd t x = true) :
    fitsLay (input mode t) x = true := by
  cases mode
  · specialize h rfl
    change fitsLay (workerLay t) x = true
    induction ht generalizing x with
    | leaf => rfl
    | pair _ _ ih jh =>
      cases x with
      | atom => cases h
      | cell y z =>
        obtain ⟨hy,hz⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨ih hy,jh hz⟩
  · rfl

theorem Generated.enter (h : Generated L j b mode n t nx s) (hP : InvP (gul := gul) L)
    (hL : Valid L) (hm : Memo L j c)
    {σ : Type} (O : Oracle σ) (st : σ) (tr : Trace) (x : Noun) (fuel : Nat) (f : Form)
    (hG : traceG tr) (hO : OracleAtA O ans gul (codeTabOf L.code).nomm (env L j) fuel 0)
    (hx : SkaModel.Fits b.less x) (ht : mode = false → hasPartsOrd t x = true)
    (hs : (nommA libT gul ans fuel tr x n).isSome = true) :
    RunSpec.blur (RunS (gul := gul) (World.enter O st tr) s nx.th (about x nx.th.there nx.laz f)) =
      RunSpec.blur (nommA libT gul ans fuel tr x n) := by
  obtain ⟨_,_,eq,_⟩ := h.checked (ans := ans) hL hm (code_ok hP) (sound_env hL hP j) (sure_summary hP j)
  have hw : WOld (World.enter O st tr) start [] := by
    refine ⟨fun k y he => ?_,fun _ he => (by cases he),hG⟩
    rw [show HoonMap.get (World.enter O st tr).store k = none from HoonMap.get_empty k] at he
    cases he
  obtain ⟨f',he⟩ := eq (World.enter O st tr) ⟨x,input_fit h.complete ht⟩ [] fuel f hw
    (fun _ h => by cases h) List.Pairwise.nil (fun _ _ h => by cases h) hO
    (inlined_fits hP h.inlined hx) (fun _ h => by cases h) hs
  have he' : RunSpec.blur (RunS (gul := gul) (World.enter O st tr) s nx.th
      (about x nx.th.there nx.laz f ++ riders nx.th.there [])) =
      RunSpec.blur (match nommA libT gul ans fuel tr x n with
        | some (Tone.zero v) => KS (gul := gul) (World.enter O st tr) start .done v f' []
        | r => r) := he
  simp only [riders,List.flatMap_nil,List.append_nil] at he'
  rw [he']
  cases nommA libT gul ans fuel tr x n with
  | none => rfl
  | some r => cases r <;> rfl

end
end Formalization.Link.Workers.Run

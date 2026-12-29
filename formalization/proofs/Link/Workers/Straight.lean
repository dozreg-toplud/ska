import proofs.Sound.Workers.PullEntry
import proofs.Link.Workers.RunsBody
import proofs.Total.StraightMap
namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 1500000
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

variable {o : Nat} {d : Need} {y : Straight TM} {F : Comp.Gen TM}

theorem straight_of_mid (hp : StraightPre F o) (mid : MidN F o (flattenNeed d) (fun _ => []))
    (ht : toStraightF F.cond F.blocks d o = some y) :
    StraightLaw F d o y ∧ Starts y ∧ OptOK y := by
  have starts : Starts y := by
    obtain ⟨start,ρ,hs,_,_,_,ch⟩ := toStraightF_spec ht mid.given.1 (fun i hi => (mid.given.2.1 i hi).1)
    obtain ⟨b,hb,hpar⟩ := mid.ent
    rw [hs] at hb
    cases hb
    obtain ⟨_,_,e⟩ := ch 0 start (by rw [HoonMap.get_put,ite_eq_left rfl]) (.inl rfl)
    intro x hx
    rw [e] at hx
    cases hx
    simp [hpar]
  refine ⟨straight_law_of ht mid.given.1 (fun i hi => (mid.given.2.1 i hi).1)
    (fun k b hb h => ?_) (fun _ _ hb => back_free hp hb),starts,straightN _ _ _ _ hp mid ht⟩
  have := hp.chase.tgt k b hb 0 h
  rw [hp.zero] at this; cases this

def Signature (L : LongB FinMap) (j : JX FinMap Total.Regs) (b : Bell) (mode : Bool)
    (y : Straight TM) : Prop :=
  (mode = true → y.need = .this) ∧ (mode = false → bakedFor L j b = some y.need)

theorem Generated.straight (h : Generated L j b mode n t nx s) (hP : InvP (gul := gul) L)
    (hL : Valid L) (hm : Memo L j c) (hb : ∃ m, realOf L.code b = some m)
    (hf : Final b t s mode nx y) :
    Starts y ∧ OptOK y ∧ Signature L j b mode y ∧ Executes j L b n y gul ans := by
  obtain ⟨w,ht,_,_⟩ := h.checked (ans := ans) hL hm (code_ok hP) (sound_env hL hP j) (sure_summary hP j)
  cases hf with
  | @unary nex o r u G _ hk hs hy =>
    have graph := h.graph (.unary hk)
    have wu := w.unary (env := env L j) hk
    have ready := wu.ready (hL.stat j (sndOf (codeTabOf L.code).nomm)).nolax
    obtain ⟨_,he,mid,hp⟩ := graph.finishSoft ready (wu.unaryMid graph.term)
    rw [hs] at he; cases he
    obtain ⟨law,starts,opt⟩ := straight_of_mid (d := .this r) hp mid hy
    exact ⟨starts,opt,⟨fun _ => law.1,fun h => by cases h⟩,
      RunsBody.executes (h.unary_runs hP hL hm w hk hs) law⟩
  | @split cape dat laz o nd G d imm u H F _ he ha hd hl hs hop hy =>
    obtain ⟨m,hb⟩ := hb
    have hcn := norm_bell hP (b := b) (n := m) (by rw [Shape.codeTab_nomm]; exact hb)
    rw [he] at hcn
    obtain ⟨_,_,ha',ho,hnd,hr,_,_,ht'⟩ := allocRegs_ret t s.g (shape_complete h.complete)
    rw [ha] at ha'; cases ha'
    have hc : Complete (needToOrd nd) := ht'.symm ▸ h.complete
    have ready := w.splitReady ht (hL.stat j (sndOf (codeTabOf L.code).nomm)).nolax hc ho hr hl
    have mid := w.splitMid ht (h.cell w) h.post hc ho hnd hr hl ready
    have graph := h.graph (.split he ha hd hl)
    obtain ⟨_,he',mid',hp⟩ := graph.finishSoft ready mid
    rw [hs] at he'; cases he'
    have hp' := hp.keep (addOps_gkeep hop)
    obtain ⟨law,starts,opt⟩ := straight_of_mid (d := d) hp' (bakeMid _ _ _ _ _ _ mid' hd hop) hy
    have hn : bakedFor L j b = some y.need := by
      unfold bakedFor planFor
      rw [h.inlined,Option.bind_some,h.plan,Option.bind_some,← ht',law.1]
      exact bakeNeed_ord hd
    exact ⟨starts,opt,⟨fun h => (by cases h),fun _ => hn⟩,
      RunsBody.executes (h.split_runs hP hL hm w ht he hcn ha hd hl hs hop) law⟩

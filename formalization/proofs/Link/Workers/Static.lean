import proofs.Link.Workers.Straight
import proofs.Sound.Workers.WorkerFront
namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 350000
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
open SkaModel.Opt SkaModel.Opt.QRetO
variable {u : GenSf TM} {need : Bell → Option NeedOrd} {giv : List Nat}

theorem EntryGraph.annotated (h : EntryGraph u o) (hr : ReadySoft need u o)
    (hm : MidN u.g o giv (reqOps u.soft)) (hcel : CelBodyW u.g)
    (hsome : ∀ k b j, HoonMap.get u.g.blocks k = some b → j ∈ getJmps b.fin → Option.none ∉ j.args)
    (hs : softDone softEmit TreapMap.tap u = some F) :
    MidN F o giv (fun _ => []) ∧ StraightPre F o ∧ FlatMid F o giv (fun _ => []) ∧ CelFront F o := by
  have hE := h.entries (rk := False) (rank := fun _ => 0) (fun z => z.elim)
  let t : GenSf TM := ⟨u.g,u.soft,HoonMap.empty⟩
  have hn : ∀ x, HoonMap.get t.sofp x = none := fun x => HoonMap.get_empty x
  have hd : ((TreapMap.tap u.soft).map (·.1)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (TreapMap.tap_pairwise u.soft).imp fun h => h.1
  have hx := fun x e => (TreapMap.mem_tap u.soft x e).symm
  obtain ⟨G,hG⟩ := softDoneL_ret' o giv _ t hr.all hn hd hx h.term.loc hE hr.start hm
    (fun x h => hr.ret _ _ ((hx _ _).2 h))
  have hg : softDone softEmit TreapMap.tap u = some G := by
    change softDoneL softEmit (TreapMap.tap u.soft) u.g = some ((),G) at hG
    simp [Comp.softDone,h.live,hG]
  rw [hs] at hg; cases hg
  have hstep := softStepN_of_tries softStepTries01 softStepTries2
  refine ⟨softDoneL_mid hstep o giv _ t F hr.all hn hd hx h.term.loc hE hr.start hm hG,
    h.straight hs,?_,celFront_of_local (softDoneL_cel o giv o _ t F hr.all hn hd hx h.term.loc hE hr.start hm
      (h.term.loc.ltS h.block) (celLocal_of_walkN hcel _) hG)⟩
  have hR0 : RumRaw u.g u.g.re (fun _ => False) :=
    ⟨fun _ h => h.elim, fun k b j hb hj hn => absurd hn (hsome k b j hb hj), fun _ _ _ _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
  obtain ⟨R,hR,hcd⟩ := softDoneL_rum hstep softCensus o giv u.g.re _ t F (fun _ => False)
    hr.all hn hd hx h.term.loc hE hr.start hm (Nat.le_refl _)
    (fun x hx => by
      have hg : HoonMap.get u.soft x.1 = some x.2 := (TreapMap.mem_tap u.soft x.1 x.2).1 hx
      exact ⟨(hr.all.ok.soft.regs x.1 x.2 hg).1,(hr.all.ok.soft.regs x.1 x.2 hg).2,hr.all.ok.soft.req x.1 x.2 hg⟩)
    hR0 hG
  exact flatMid_of_rum (hR.view (fun k e hk => hm.regs.2.2 k e (by rw [← hcd]; exact hk)) _ _)

theorem static_of_mid (hm : MidN F o (flattenNeed d) (fun _ => [])) (hp : StraightPre F o)
    (hflat : FlatMid F o (flattenNeed d) (fun _ => [])) (hc : CelFront F o)
    (ht : toStraightF F.cond F.blocks d o = some y) : StaticAnn y := by
  obtain ⟨K,hB,hK⟩ := hc
  exact ⟨flatMid_straight hp hm hflat ht,celAnn_toStraightU (fun i hi => (hm.given.2.1 i hi).1) ht hB hK⟩

theorem Generated.static (h : Generated L j b mode n t nx s)
    (hL : Valid L) (w : WorkerWalk (env L j).need s nx)
    (ht : TreeEnts s.sofp nx.laz.ents) (hf : Final b t s mode nx y) : StaticAnn y := by
  cases hf with
  | @unary nex o r u G _ hk hs hy =>
    have graph := h.graph (.unary hk)
    letI : LibAt libP := ⟨⟩
    have wu := w.unary (env := env L j) hk
    have ready := wu.ready (hL.stat j (sndOf (codeTabOf L.code).nomm)).nolax
    have shape := wu.post.shape blkShape_gen0
    have hsome := (blkShape_preOptN shape).2.2.2
    have cells : CelBodyW u.g := WorkerCel.guarded shape.cel
      ((WorkerCel.ok_kerfS (S := LS) (Map := TM) nx trivial).keep s (o,r) u hk h.paired).1
    obtain ⟨mid,hp,flat,cel⟩ := graph.annotated ready (wu.unaryMid graph.term) cells hsome hs
    exact static_of_mid (d := .this r) mid hp flat cel hy
  | @split cape dat laz o nd G d imm u H F _ he ha hd hl hs hop hy =>
    obtain ⟨_,_,ha',ho,hnd,hr,_,_,ht'⟩ := allocRegs_ret t s.g (shape_complete h.complete)
    rw [ha] at ha'; cases ha'
    have hc : Complete (needToOrd nd) := ht'.symm ▸ h.complete
    have ready := w.splitReady ht (hL.stat j (sndOf (codeTabOf L.code).nomm)).nolax hc ho hr hl
    obtain ⟨St,X⟩ := w.splitCtx ht (h.cell w) h.post hc ho hnd hr hl ready
    have graph := h.graph (.split he ha hd hl)
    have hsome : ∀ k b j, HoonMap.get u.g.blocks k = some b → j ∈ getJmps b.fin → Option.none ∉ j.args := by
      intro k b j hb hj
      obtain ⟨b1,h1,rfl⟩ := X.blk3 hb
      exact X.hP.some k b1 j h1 hj
    obtain ⟨mid,hp,flat,cel⟩ := graph.annotated ready X.mid (workerBody_of_ctx X hl) hsome hs
    have m := bakeMid _ _ _ _ _ _ mid hd hop
    obtain ⟨be,hbe,_⟩ := mid.ent
    have flat' := flatMid_bake (giv' := flattenNeed d) mid.live hbe hop flat
    have cel' := (celFront_addOps (fun p hp => by obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp; rfl) hop cel).2
    exact static_of_mid m (hp.keep (addOps_gkeep hop)) flat' cel' hy

end
end Formalization.Link.Workers.Run

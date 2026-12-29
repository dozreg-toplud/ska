import proofs.Sound.Workers.Walk
import proofs.Sound.Run.RunViewTop
import proofs.Sound.Run.RunPreOptReadMore

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Total (needRegs reqOps)
open Lazy

variable {s1 : GenSf TM} {nex : NextL LS} {need : Bell → Option NeedOrd} {o r : Nat}

theorem WorkerWalk.view (w : WorkerWalk need s1 nex) (hTerm : Total.TermOK s1.g) :
    Total.GInv (fun _ => False) (Total.preViewN nex s1) 0 ∧
    ∀ k op r z bz, op ∈ reqOps s1.soft k → r ∈ Opt.aliasReads (renPole (unproxy s1.g.cond) op) →
      Total.GFrom (Total.preViewN nex s1) k z → Total.preViewN nex s1 z = some bz → r ∉ bz.par := by
  have P := w.post
  have hT : Total.VwTodo := ⟨⟩
  have h0 : SoftNone (GenSf.ofGen gen0 : GenSf TM) := fun x => HoonMap.get_empty x
  have V : Total.VwF (GenSf.ofGen gen0) s1 [] nex := P.vw hT stOK_gen0 trivial
  have hL := Total.LiveFieldFlat.liveEnd V.live
  have hA := Total.ArgFieldFlat.argND V.arg argND_gen0
  have hS := Total.SrcFieldFlat.srcND V.src h0
  obtain ⟨⟨hnd,_⟩,_,_,hnreq⟩ := preOptRead2_post P
  obtain ⟨hnodef,_,_⟩ := preOptRead_post P
  have shape := P.shape blkShape_gen0
  have hraw := (Total.rawOnceB_iff s1).1 shape.once
  have hH : FamHome s1 := (P.fam (FamHome.ofNone h0)).1.1
  have hU : Total.OnceAll (Total.preViewN nex s1) :=
    Total.onceAll_preViewN_preR hraw shape.cel.proxyText.1 hnd hnodef hnreq w.soft.pre hH
  have hb := P.th_some
  refine ⟨Total.preViewN_gInvA hL hU hA P.th_args hTerm hb, ?_⟩
  exact Total.preViewN_psrcA P.ok (Total.srcND_preViewN hS
    (Total.view_term (Total.preViewN_zero nex s1) (Total.preViewN_viewOf nex s1) hTerm hb).1
    (fun o c hc e => by have := (P.ok.dom.shape o c hc).pos; omega))

theorem unary_view (o r : Nat) (s : GenSf TM) :
    Total.preViewN (unaryArg o r) s = Total.midView s.g o [r] (reqOps s.soft) := by
  funext k
  simp [Total.preViewN,Total.midView,unaryArg,ofSure,Total.entOwn,Total.entSoft,flattenNeed,jmp0,Total.fillOps]

theorem WorkerWalk.unaryMid (w : WorkerWalk need s1 (unaryArg o r)) (ht : Total.TermOK s1.g) :
    Total.MidN s1.g o [r] (reqOps s1.soft) := by
  have P := w.post
  have shape := P.shape blkShape_gen0
  obtain ⟨par,two,arity,_⟩ := blkShape_preOptN shape
  obtain ⟨⟨nd,nc⟩,th,regs,hnreq⟩ := preOptRead2_post P
  obtain ⟨hnodef,_,_⟩ := preOptRead_post P
  obtain ⟨v,p⟩ := w.view ht
  rw [unary_view] at v p
  have h0 : FamHome (GenSf.ofGen gen0 : GenSf TM) := FamHome.ofNone (fun x => HoonMap.get_empty x)
  have er : needRegs (unaryArg o r) = [r] := by
    rw [needRegs_eq]
    simp [unaryArg,lazyRegs_ofSure,flattenNeed]
  rw [er] at nd nc hnreq hnodef
  refine ⟨par,two,arity,shape.cel.proxyText,⟨nd,fun i hi => ⟨nc i hi,?_⟩,hnodef⟩,?_,
    regs,P.ok.nodrop,fun k b j a hb hj ha k' => (args_post P h0 k b j a hb hj ha k').1,
    hnreq,v,p,rsrc_post P h0⟩
  · exact (P.regs i (by rw [← needRegs_eq,er]; exact hi)).2
  · obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp P.th_some
    exact ⟨b,hb,List.length_eq_zero_iff.mp ((th b hb).symm.trans rfl)⟩

end Formalization.SkaModel.RunSpec

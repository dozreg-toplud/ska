import proofs.Link.Workers.Environment
import proofs.Sound.Workers.View

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d : CacheX} {b : Bell}
    {mode : Bool} {n : Nomm} {t : NeedOrd} {nx : NextL LS} {s : GenSf TM}

variable {o r : Nat} {u : GenSf TM} {need : Bell → Option NeedOrd} {giv : List Nat}

theorem EntryGraph.finishSoft (h : EntryGraph u o) (hr : ReadySoft need u o)
    (hm : MidN u.g o giv (reqOps u.soft)) :
    ∃ G, softDone softEmit TreapMap.tap u = some G ∧ MidN G o giv (fun _ => []) ∧ StraightPre G o := by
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
  exact ⟨G,hg,softDoneL_mid (softStepN_of_tries softStepTries01 softStepTries2)
    o giv _ t G hr.all hn hd hx h.term.loc hE hr.start hm hG,h.straight hg⟩

theorem Generated.unary (hL : Valid L) (h : Generated L j b true n t nx s)
    (w : WorkerWalk (env L j).need s nx) :
    ∃ y, Final b t s true nx y ∧
      ∃ o r u G, kerfS nx s = some ((o,r),u) ∧ softDone softEmit TreapMap.tap u = some G ∧
        MidN G o [r] (fun _ => []) ∧ StraightPre G o ∧
        toStraightF G.cond G.blocks (.this r) o = some y := by
  obtain ⟨⟨o,r⟩,u,hk,_⟩ := kerfS_keeps h.post.fresh h.post.need h.post.th
  have graph := h.graph (.unary hk)
  letI : LibAt libP := ⟨⟩
  have wu := w.unary (env := env L j) hk
  have ready := wu.ready (hL.stat j (sndOf (codeTabOf L.code).nomm)).nolax
  obtain ⟨G,hG,mid,hp⟩ := graph.finishSoft ready (wu.unaryMid graph.term)
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (toStraightF_ret hp (ned := .this r) rfl)
  exact ⟨y,.unary hk hG hy,o,r,u,G,hk,hG,mid,hp,hy⟩

end
end Formalization.Link.Workers.Run

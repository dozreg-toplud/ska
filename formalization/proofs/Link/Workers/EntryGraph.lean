import proofs.Link.Workers.EntryFin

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

structure EntryGraph (u : GenSf TM) (o : Nat) : Prop where
  term : TermOK u.g
  live : u.g.drop = false
  block : (HoonMap.get u.g.blocks o).isSome = true
  soft : SoftBlkOK u
  first : ¬ Tgt u.g.blocks o

variable {o : Nat} {nd : Need} {imm : List (Nat × Noun)} {u : GenSf TM}

theorem Generated.graph (h : Generated L j b mode n t nx s)
    (he : AtEntry b t nx s mode o nd imm u) : EntryGraph u o := by
  have hs : SoftBlkOK start := by
    intro l c hc
    change HoonMap.get (HoonMap.empty : TM SoftCall) l = some c at hc
    rw [HoonMap.get_empty] at hc
    cases hc
  have ht : TermOK s.g := h.post.keeps.g.keep.term termOK_gen0
  have hb : SoftBlkOK s := hs.keep h.post.keeps.g.keep h.post.keeps.soft
  have finish (k : KeepsM s u) (ho : Total.Blk u.g o) (hn : ¬ Tgt u.g.blocks o) : EntryGraph u o := by
    have hd := k.g.keep.drop.trans h.drop
    exact ⟨k.g.keep.term ht,hd,ho.resolve_left (by simp [hd]),hb.keep k.g.keep k.soft,hn⟩
  cases he with
  | unary hk =>
    obtain ⟨z,w,hw,k,_,hb⟩ := kerfS_keeps h.post.fresh h.post.need h.post.th
    rw [hk] at hw
    cases hw
    exact finish k hb (kerfS_noTarget h.post.th ht hk)
  | @split cape dat arg G d imm u hl ha hd hw =>
    obtain ⟨_,_,e,ho,_,hr,_,hnl,ht⟩ := allocRegs_ret t s.g (shape_complete h.complete)
    rw [ha] at e
    cases e
    obtain ⟨_,_,e,k⟩ := coerce (cape := cape) h.post (ht.symm ▸ h.complete) ho hnl hr
    rw [hw] at e
    cases e
    have keep := (keepsL_onlyRe ho).trans k
    refine finish keep.keepsM (h.post.th.blk.keep keep.g.keep) fun htgt => h.noTarget ?_
    exact (FinC.of_nob (NoB.needOrdAllocRegs t) _ _ _ ha).tgt
      ((FinS.workerLazyS arg cape _ _ _ _ _ hw).tgt htgt)

theorem EntryGraph.entries (h : EntryGraph u o) {rk : Prop} {rank : Nat → Nat}
    (hr : rk → RankOK u.g.blocks rank) :
    ∀ x ∈ TreapMap.tap u.soft, SoftEnt rk u.g rank x.2 :=
  fun x hx => softEnt_of_blk h.live h.term.loc hr (h.soft x.1 x.2 ((TreapMap.mem_tap _ _ _).1 hx))

theorem EntryGraph.straight (h : EntryGraph u o) {G : Comp.Gen TM}
    (hs : softDone softEmit TreapMap.tap u = some G) : StraightPre G o := by
  obtain ⟨rank,hr⟩ := h.term.acyc
  obtain ⟨T,E⟩ := softDone_term hs h.term hr (h.entries (fun _ => hr))
  have hE := h.entries (rk := False) (rank := fun _ => 0) (fun z => z.elim)
  have key := softDone_tgt hs h.term.loc hE (fun x hx hk => by
    obtain ⟨l,c⟩ := x
    obtain ⟨b,t,hb,_,hf,ht⟩ := (h.soft l c ((TreapMap.mem_tap _ _ _).1 hx) h.live hk).plain
    exact ⟨c.plain,b,hb,Or.inl (by rw [hf,← ht]; exact hop_mem t)⟩)
  have hno : ¬ Tgt G.blocks o := fun z =>
    (key o z).elim h.first (fun hle => absurd (h.term.loc.ltS h.block) (Nat.not_lt.mpr hle))
  exact straightPre_of_term T (E.isSome h.block) fun k b hb =>
    ⟨fun t ht e => hno ⟨k,b,hb,Or.inl (e ▸ ht)⟩,fun e => hno ⟨k,b,hb,Or.inr e⟩⟩

theorem Generated.finish (h : Generated L j b mode n t nx s)
    (he : AtEntry b t nx s mode o nd imm u) (hn : noLax nd = true)
    {G : Comp.Gen TM} (hs : softDone softEmit TreapMap.tap u = some G) :
    ∃ y, Final b t s mode nx y := by
  have hp := (h.graph he).straight hs
  cases he with
  | unary hk =>
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (toStraightF_ret hp hn)
    exact ⟨y,.unary hk hs hy⟩
  | split hb ha hd hl =>
    obtain ⟨_,F,hf,_⟩ := addOps_retRR (Or.inr hp.blk) (loads imm)
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (toStraightF_ret (hp.keep (addOps_gkeep hf)) hn)
    rw [h.jump]
    exact ⟨y,.split hb ha hd hl hs hf hy⟩

end
end Formalization.Link.Workers.Run

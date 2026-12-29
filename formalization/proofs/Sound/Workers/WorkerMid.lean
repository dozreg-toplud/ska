import proofs.Sound.Workers.View
import proofs.Sound.Workers.RebuildShape
import proofs.Sound.Optimizer.CelWalk

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker Total

variable {need : Bell → Option NeedOrd} {s1 s3 : GenSf TM} {nex : NextL LS}

theorem WorkerWalk.preOpt (w : WorkerWalk need s1 nex) (hTerm : TermOK s1.g)
    (hcel : Opt.CelBodyW s1.g) : PreOptN nex s1 := by
  have P := w.post
  have shape := P.shape blkShape_gen0
  obtain ⟨par,two,arity,hsome⟩ := blkShape_preOptN shape
  obtain ⟨nd,th,regs,hnreq⟩ := preOptRead2_post P
  obtain ⟨hnodef,hbond,hqreg⟩ := preOptRead_post P
  obtain ⟨v,p⟩ := w.view hTerm
  have h0 : FamHome (GenSf.ofGen gen0 : GenSf TM) := FamHome.ofNone (fun x => HoonMap.get_empty x)
  exact ⟨par,two,arity,shape.cel.proxyText,nd,th,regs,args_post P h0,hnreq,v,p,rsrc_post P h0,
    hnodef,hbond,hqreg,qsrcSoft_post P h0,hcel,hsome⟩

theorem WorkerWalk.splitCtx (w : WorkerWalk need s1 nex) (ht : TreeEnts s1.sofp nex.laz.ents)
    (hcel : Opt.CelBodyW s1.g) (post : RunPost (GenSf.ofGen gen0) .done nex s1)
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM}
    (hcpl : Complete (needToOrd nedF)) (ho : OnlyRe s1.g g2) (hnd : (flattenNeed nedF).Nodup)
    (hfr : ∀ r ∈ flattenNeed nedF, s1.g.re ≤ r ∧ r < g2.re)
    (hco : workerLazyS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3))
    (ready : ReadySoft need s3 nex.th.there) :
    ∃ St, CoCtx nex s1 s3 nedF g2 St := by
  obtain ⟨n, hle, hg2⟩ := ho
  have g2e : g2 = { s1.g with re := g2.re } := by rw [hg2]
  have re2 : s1.g.re ≤ g2.re := by rw [hg2]; exact hle
  have hd1 : s1.g.drop = false := by rw [post.keeps.g.keep.drop]; rfl
  have T1 : TermOK s1.g := post.keeps.g.keep.term termOK_gen0
  -- `+coerce-lazy`
  have hd2 : ({ s1 with g := g2 } : GenSf TM).g.drop = false := by
    show g2.drop = false
    rw [hg2]
    exact hd1
  obtain ⟨St, hF, hm⟩ := workerLazyS_sh hco hd2 hcpl post.th.plain ht (fun i hi => (hfr i hi).2)
  have hP := w.preOpt T1 hcel
  have hA := ready.all
  have hinj3 : HeadInj s3.soft := headInj_of (s := ⟨s3.g, s3.soft, HoonMap.empty⟩) hA
  have soft3 : ∀ k, HoonMap.get s3.soft k = (HoonMap.get s1.soft k).map (addQ (coQ St k)) := hF.soft
  have cond3 : s3.g.cond = s1.g.cond := by
    have h1 : s3.g.cond = g2.cond := hF.cond
    rw [h1, hg2]
  have blkOf : ∀ o, Total.Blk s1.g o → (HoonMap.get s1.g.blocks o).isSome = true := fun o hb =>
    hb.resolve_left (by rw [hd1]; exact Bool.false_ne_true)
  have X : CoCtx nex s1 s3 nedF g2 St :=
    { hP := hP
      fold := hF
      steps := hm
      g2e := g2e
      re2 := re2
      gnd := hnd
      gfr := hfr
      live := hd1
      lab := fun k b h => (T1.loc.lab k b h).1
      thargs := post.th.args
      thblk := blkOf _ post.th.blk
      thplain := post.th.plain
      sureLt := post.need.regs.2
      entLt := fun e he => (post.need.ents.1 e he).regs.2
      entPlain := fun e he hp => blkOf _ ((post.need.ents.1 e he).loop.plain hp)
      entSoftL := fun e he p hp => by
        obtain ⟨c, hc', -, -⟩ := (post.need.ents.1 e he).loop.soft p hp
        exact ⟨⟨c, hc'⟩, blkOf _ ((post.need.ents.1 e he).soft p hp).2.2⟩
      hinj := fun x e x' e' h h' hh =>
        hinj3 x (addQ (coQ St x) e) x' (addQ (coQ St x') e') (by rw [soft3 x, h]; rfl) (by rw [soft3 x', h']; rfl) hh
      nprox := fun o c hc' q hq r hr => by
        have h3 : HoonMap.get s3.soft o = some (addQ (coQ St o) c) := by rw [soft3 o, hc']; rfl
        have hn := (hA.call o _ h3).req.nprox q (List.mem_append_right _ hq) r hr
        have hn' : HoonMap.get s3.g.cond r = none := hn
        rw [cond3] at hn'
        exact hn' }
  exact ⟨St,X⟩

theorem WorkerWalk.splitMid (w : WorkerWalk need s1 nex) (ht : TreeEnts s1.sofp nex.laz.ents)
    (hcel : Opt.CelBodyW s1.g) (post : RunPost (GenSf.ofGen gen0) .done nex s1)
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM}
    (hcpl : Complete (needToOrd nedF)) (ho : OnlyRe s1.g g2) (hnd : (flattenNeed nedF).Nodup)
    (hfr : ∀ r ∈ flattenNeed nedF, s1.g.re ≤ r ∧ r < g2.re)
    (hco : workerLazyS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3))
    (ready : ReadySoft need s3 nex.th.there) :
    MidN s3.g nex.th.there (flattenNeed nedF) (reqOps s3.soft) := by
  obtain ⟨_,X⟩ := w.splitCtx ht hcel post hcpl ho hnd hfr hco ready
  exact X.mid

end Formalization.SkaModel.RunSpec

import proofs.Sound.Compile.FinSoftPre
import proofs.Sound.Compile.FinRetPre

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {s0 s1 : GenSf TM} {nex : NextL LS} {region : List Nat} {need : Bell → Option NeedOrd}

/-- The invariants for deferred calls depend on the postcondition of the
walk. They do not inspect how a worker chose its calling convention. -/
theorem Post.workerPre (hP : Post s0 s1 .done region nex)
    (hE : Ents (PieceE need) s1 nex.laz) : PreStS s1 nex := by
  have hnew : s0.g.bo ≤ nex.th.there := hP.th_new.resolve_right (fun h => h)
  have hq : ∀ e ∈ nex.laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) nex.laz whole :=
    fun e he => List.mem_map.2 ⟨e, he, rfl⟩
  have hsoft : ∀ e ∈ nex.laz.ents, HoonMap.get s1.sofp e.o = none →
      (HoonMap.get (unpM s1.g) e.o).isSome = true ∧ HoonMap.get s1.soft e.o = none := by
    intro e he hn
    rcases (hP.ent _ (hq e he)).2 with h1 | h1
    · exact h1
    · have h2 : (HoonMap.get s1.sofp e.o).isSome = true := h1
      rw [hn] at h2; cases h2
  obtain ⟨bt, hbt, _⟩ := hP.th_blk
  obtain ⟨l1, l2⟩ := laxOK_iff.1 hP.lax
  refine ⟨hP.ok, fun e he hn => unpM_lt hP.ok (hsoft e he hn).1, fun e he hn o c hc => ?_,
    fun e he p hp => ?_, fun r hr => (hP.regs r hr).2, hP.ncond, hP.nodup, hP.keys, lazy_apart hP.nodup _,
    ⟨by rw [← laxIn_false_flat]; exact l1, fun e he => by rw [← laxIn_false_flat]; exact l2 e he⟩,
    unpM_lt hP.ok (by rw [hbt]; rfl), run_thNoLab hP, hP.th_args, fun o c hc => ?_⟩
  · have ho := hP.own.g.ent _ (hq e he) o c hc
    exact ⟨fun e' => (by have h2 := (hsoft e he hn).2; rw [e', hc] at h2; cases h2), ho.1, ho.2.1⟩
  · obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 (hP.ok.sofp e.o p hp)
    exact ((hE _ (hq e he)).1.1 p hp c hc').1
  · have ho := hP.own.th hnew o c hc
    exact ⟨fun e' => (by have h2 := hP.th_soft hnew; rw [e', hc] at h2; cases h2), ho.1, ho.2.1⟩

theorem Post.workerSoft (hP : Post s0 s1 .done region nex)
    (hE : Ents (PieceE need) s1 nex.laz) (hEnv : EnvSoft need s1)
    (hok : StOK s0) (h0 : SoftNone s0) : S1All need s1 nex := by
  have st := hP.workerPre hE
  have sh := hP.own.old.2.1.1 (ReqShAll.none h0)
  obtain ⟨pos,W⟩ := hP.own.old.2.2.2 bAlg (ReqN.ofNone h0) ⟨BondPos.none h0,RecW.ofNone h0⟩
  refine ⟨st,?_,hP.own.old.2.2.1 (ReqN.ofNone h0),reqFree_of_bondPos pos hP.ok sh,
    preStS_free st hP.once,?_,?_,?_,sh,pos,?_,
    hP.own.old.2.1.2 (fun o c hc => by rw [h0 o] at hc; cases hc),?_⟩
  · intro o c hc q hq
    have hs := sh o c hc q hq
    exact shape_reqCov hs.1 hs.2.1 (hP.ok.dom.shape o c hc).nodup
  · have hnew : s0.g.bo ≤ nex.th.there := hP.th_new.resolve_right (fun h => h)
    intro x sur hx o2 e2 he2 ep body hk ha
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      exact Ne.symm ((hP.own.th hnew o2 e2 he2).2.2 ep body hk ha)
    · obtain ⟨e, he, hx⟩ := List.mem_map.1 hx
      cases hx
      exact Ne.symm ((hP.own.g.ent _ (List.mem_map.2 ⟨e, he, rfl⟩) o2 e2 he2).2.2 ep body hk ha)
  · intro x e he hk epil body ha
    rcases Nat.lt_or_ge x s0.g.bo with hx | hx
    · rw [hP.soft_old x hx,h0 x] at he; cases he
    · exact (hP.born hok.softTop x e epil body he hk ha hx).1
  · obtain ⟨a1,a2,a3,a4⟩ := preStS_pend st hP.once
    have hC1 : Chain s1 := hP.chainAll hok (Chain.ofNone h0) (fun t ht _ => (ht : False).elim)
    have hS : ∀ o e, HoonMap.get s1.soft o = some e → CallS need s1 o e :=
      fun o e he => callS_of hP.ok hC1 he (hEnv o e he)
    obtain ⟨⟨hF,_,hPar⟩,_⟩ := hP.fam (FamHome.ofNone h0)
    obtain ⟨hnd,hRD⟩ := recW_iff.1 W
    exact preR_of_fam hP.ok hF hPar hS hnd hRD a1 a2 a3 a4
  · intro e he p hp c hc
    have hq : (⟨e.o,e.sure,A 0,whole⟩ : Req) ∈ entries (A 0) nex.laz whole :=
      List.mem_map.2 ⟨e,he,rfl⟩
    exact (hE _ hq).2 p hp c hc
  · intro e he p _
    exact (normT_iff _).2 ⟨normE_iff.1 hP.norm.2 e he,hP.normB.2 e he⟩

end Formalization.SkaModel.RunSpec

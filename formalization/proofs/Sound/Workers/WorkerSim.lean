import proofs.Sound.Workers.WorkerWalkC
import proofs.Sound.Workers.Walk
import proofs.Sound.Compile.FinAdapt

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem WorkerWalk.coerceSim {gul : Noun} {b : Bell} {need : Bell → Option NeedOrd}
    {s1 s3 : GenSf TM} {nex : NextL LS} {cape : Cape} {dat : Noun} {nedF : Need} {g2 : Comp.Gen TM}
    {t : NeedOrd} (w : WorkerWalk need s1 nex) (htree : TreeEnts s1.sofp nex.laz.ents)
    (hb : b.less = .mk cape dat) (ha : needOrdAllocRegs t s1.g = some (nedF,g2))
    (H : Complete (needToOrd nedF)) (hnd : (flattenNeed nedF).Nodup)
    (hco : workerLazyS nedF cape nex.th.there nex.laz {s1 with g := g2} = some ((),s3))
    (hcn : capeNorm cape = true) :
    CoerceSim (gul := gul) b.less s1 nex nedF s3 := by
  have hP := w.post
  have R := hP.workerPre w.entries
  have hl0 := R.laxFlat.1
  have hle := R.laxFlat.2
  simp only [laxFlatR_eq] at hl0 hle
  have hpc : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → ∀ c,
      HoonMap.get s1.soft p.o = some c → ∀ x ∈ c.req, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed x.2.1 := by
    intro e he p hp c hc
    have hq : (⟨e.o,e.sure,A 0,whole⟩ : Req) ∈ RunSpec.entries (A 0) nex.laz whole := List.mem_map.2 ⟨e,he,rfl⟩
    exact ((w.entries _ hq).1.1 p hp c hc).2
  obtain ⟨hg2, hre, hreg⟩ := allocRegs_fresh t _ _ _ ha
  have hok := hP.ok
  have hno := R.thNoLab
  have hso : HoonMap.get s1.soft nex.th.there = none := by
    cases h : HoonMap.get s1.soft nex.th.there with
    | none => rfl
    | some c => exact absurd rfl (R.thFree _ c h).1
  have hcond2 : g2.cond = s1.g.cond := congrArg (·.cond) hg2
  have hdrop2 : g2.drop = s1.g.drop := congrArg (·.drop) hg2
  have hu2 : unpM g2 = unpM s1.g := by rw [hg2]; rfl
  intro σ O st trace subj mF hfit hfill
  have hfit' : FitsCape cape dat subj := by
    have h := hfit
    rw [hb] at h
    exact h
  have hfitN : fits nedF subj = true := by
    rw [← fillNeed_isSome whole nedF subj HoonMap.empty, hfill]; rfl
  have hJ : CoJ s1.g.re nedF g2 := fun y hy =>
    ⟨(hreg y hy).1, (hreg y hy).2, by rw [hcond2]; exact cond_none_of_ge hok (hreg y hy).1⟩
  have hw : WalkPre s1.g.re g2 (about subj nex.th.there nex.laz whole) := by
    refine ⟨?_, hre, ?_, ?_, ?_, ?_⟩
    · rw [hdrop2]; exact hok.nodrop
    · rw [regsOf_about]; exact hP.nodup
    · intro r hr; rw [regsOf_about] at hr; exact (hP.regs r hr).2
    · intro k e hk; rw [hcond2] at hk; exact Nat.lt_of_lt_of_le (hok.cond k e hk).1 hre
    · intro r hr; rw [regsOf_about] at hr; rw [hcond2]; exact hP.ncond r hr
  -- the entries
  have hblk : ∀ e ∈ nex.laz.ents, HoonMap.get s1.sofp e.o = none → HoonMap.get s1.soft e.o = none := by
    intro e he hp
    cases h : HoonMap.get s1.soft e.o with
    | none => rfl
    | some c => exact absurd rfl (R.entFree e he hp _ c h).1
  have hlab : ∀ l sp, HoonMap.get s1.sofp l = some sp → HoonMap.get s1.soft l = none := by
    intro l sp hp
    cases h : HoonMap.get s1.soft l with
    | none => rfl
    | some c =>
      have h1 := hok.soft.key l c h
      rw [(hok.soft.lab l sp hp).2] at h1
      cases h1
  have h0 : EntC ({ s1 with g := g2 } : GenSf TM) nex.th.there nex.laz.sure := Or.inl ⟨hno, hso, hl0⟩
  have hEs : ∀ e ∈ nex.laz.ents, EntC ({ s1 with g := g2 } : GenSf TM) e.o e.sure := by
    intro e he
    cases hp : HoonMap.get s1.sofp e.o with
    | none => exact Or.inl ⟨hp, hblk e he hp, hle e he⟩
    | some sp =>
      have h1 := hok.sofp e.o sp hp
      cases hc' : HoonMap.get s1.soft sp.o with
      | none => rw [hc'] at h1; cases h1
      | some c => exact Or.inr ⟨sp, c, hp, hc', R.entNoLax e he sp hp⟩
  obtain ⟨Lw, K0, KB, RR, hRf, hwk⟩ := worker_walkC (N := s1.g.re) hcn hfit' hfitN H
    hco hJ hw ⟨h0,fun p he => by change HoonMap.get s1.sofp nex.th.there = some p at he; rw [hno] at he; cases he⟩
    (fun e he => ⟨hEs e he,htree e he⟩)
  -- the ops in the open code
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x = (K0 x).map (renPole (unproxy g2.cond)) :=
    ⟨_, fun _ => rfl⟩
  have hunp : ∀ x, HoonMap.get (unpM s3.g) x =
      (HoonMap.get (unpM s1.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x; rw [hKdef, ← hu2]; exact hwk.unpM x
  have hcond3 : ∀ k, HoonMap.get s3.g.cond k = HoonMap.get s1.g.cond k := by
    intro k
    have h3 : HoonMap.get s3.g.cond k = HoonMap.get g2.cond k := hwk.cond k
    rw [hcond2] at h3; exact h3
  have hsoft3 : ∀ x, HoonMap.get s3.soft x =
      (HoonMap.get s1.soft x).map fun e => { e with req := RR x ++ e.req } := fun x => hwk.soft x
  have hStable : Stable s1.g.re (fun a : Regs => Holds nedF subj a) := by
    intro a a' ha hab
    exact Holds.congr nedF subj a a' (fun x hx => hab x (hreg x hx).1) ha
  have hfr : (World.enter O st trace).frames = [] := rfl
  have hAg : Agree s1.g.re HoonMap.empty mF := fun x hx =>
    fillNeed_get whole nedF subj HoonMap.empty mF hfill x (fun hx' => by have := (hreg x hx').1; omega)
  have hHolds : Holds nedF subj mF := holds_fill whole nedF subj HoonMap.empty mF hfill hnd
  -- the requests
  have hLm := hRf.about_mem
  have hLreg : ∀ q ∈ Lw, ∀ r ∈ flattenNeed q.sur.ned, r ∈ lazyRegs nex.laz := by
    intro q hq r hr
    rw [← regsOf_about subj nex.th.there nex.laz whole, ← hRf.regsOf]
    exact mem_regsOf.2 ⟨q, hq, hr⟩
  have hQs : ∀ q ∈ Lw, HoonMap.get s1.soft q.o = none := by
    intro q hq
    rcases hLm q hq with ⟨h, _⟩ | ⟨e, he, h, _⟩
    · rw [h]; exact hso
    · rw [h]
      cases hp : HoonMap.get s1.sofp e.o with
      | none => exact hblk e he hp
      | some sp => exact hlab e.o sp hp
  have e0 : ∀ x, pend s3 (([] : List Req) ++ (World.enter O st trace).frames) x = some [] := fun _ => rfl
  have key : RunS (gul := gul) { World.enter O st trace with store := mF } s3 (jmp0 nex.th.there) [] =
      RunS (gul := gul) (World.enter O st trace) s1 (jmp0 nex.th.there) Lw := by
    refine RunS_prepK2 (s := s1) (s' := s3) hok hStable K hunp nex.th.there hP.th_blk hso
      (World.enter O st trace) mF Lw [] ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [hsoft3 x, hx]; rfl
    · intro x e he J hJ'
      obtain ⟨G, hG0, hkb, hcut⟩ := hwk.cut x e he
      have hG0' : pend s1 Lw x = some G := hG0
      have hGreg : ∀ y, TReg G y → y ∈ lazyRegs nex.laz := fun y hy => by
        obtain ⟨q, hq, hr⟩ := treg_pend hG0' hy; exact hLreg q hq y hr
      refine softX_respKRG (KB := KB x) (K := K x) (G := G) (R := RR x) hStable O gul he
        (by rw [hsoft3 x, he]; rfl) (fun y _ => unproxy_congr (hcond3 _)) ?hp
        (fun y hy => unproxy_lt hok (hok.soft.req x e he y hy).1)
        (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.regs x e he).2 hk)
        (fun y hy r hr => (hok.soft.req x e he y hy).2 r hr) ?hpend
        (fun y hy => (hP.regs y (hGreg y hy)).2) ?hR
        (fun q hq => (hkb q hq).imp id (fun h => Nat.le_trans hre h.1)) ?hK (hwk.kp x)
        (fun m y v hm hy => by obtain ⟨z, hz, hy⟩ := hy; exact hwk.rp x z hz y hy m v hm) ?hGr ?hGp J hJ'
      case hp =>
        show pend s1 (Lw ++ (World.enter O st trace).frames) x = _
        rw [e0 x, hfr, List.append_nil, hG0']
        simp
      case hpend =>
        intro ts hts t ht
        rw [e0 x] at hts; cases hts; cases ht
      case hR =>
        intro a' hPa
        obtain ⟨AR, h1, h2, h3⟩ := hcut (unproxy s3.g.cond) a' (fun r hr =>
          unproxy_fix (by rw [hcond3]; exact cond_none_of_ge hok (hreg r hr).1)) hPa
        exact ⟨AR, h1, fun y hy => (h2 y hy).imp id (fun h => Nat.le_trans hre h.1), h3⟩
      case hK =>
        intro m hm
        rw [hKdef]
        exact hwk.ksem x e he m hm
      case hGr =>
        rintro y ⟨t, ht, hy⟩ z hz
        obtain ⟨q, hq, p, hp, hpo, hn⟩ := pend_regsB hG0' t ht
        rw [hn] at hy
        rcases hLm q hq with ⟨ho, _⟩ | ⟨e', he', ho, hs⟩
        · rw [ho, hno] at hp; cases hp
        · exact hpc e' he' p (by rw [← ho]; exact hp) e (by rw [hpo]; exact he) z hz y (by rw [← hs]; exact hy)
      case hGp =>
        intro ts hts y _ hy
        obtain ⟨t, ht, _⟩ := hy
        rw [e0 x] at hts; cases hts; cases ht
    · intro x _ hxs hxb st' tr a a' hA hp
      have hsem : OpsSem s1.g.re (fun a => Holds nedF subj a) (K x) (Lw.filter (·.o == x)) := by
        rw [hKdef]; exact hwk.sem x hxs (hok.not_label hxb)
      refine entryRel_of_sem hsem O gul st' tr _ [] [] a a' hA (fun y hy => ?_) ?_
      · cases hy; exact hp
      · rw [hfr, List.append_nil]; rfl
    · intro x e he st' tr a a' hA hp
      have hf : Lw.filter (·.o == x) = [] := filter_o_nil (fun q hq e' => by
        rw [← e', hQs q hq] at he; cases he)
      refine entryRel_of_sem (@OpsSem.nil _ _ s1.g.re (fun a => Holds nedF subj a)) O gul st' tr _ [] [] a a' hA (fun y hy => ?_) ?_
      · cases hy; exact hp
      · rw [hfr, List.append_nil, hf]; rfl
    · have hsem : OpsSem s1.g.re (fun a => Holds nedF subj a) (K nex.th.there)
          (Lw.filter (·.o == nex.th.there)) := by
        rw [hKdef]; exact hwk.sem nex.th.there hso hno
      refine entryRel_of_sem hsem O gul st trace _ [] [] HoonMap.empty mF hAg (fun y hy => ?_) ?_
      · cases hy; exact hHolds
      · rw [hfr, List.append_nil]; rfl
  -- the requests in one form
  have hreq : RunS (gul := gul) (World.enter O st trace) s1 (jmp0 nex.th.there)
      (about subj nex.th.there nex.laz (glue Lw)) =
      RunS (gul := gul) (World.enter O st trace) s1 (jmp0 nex.th.there) Lw := by
    refine RunS_reqEqU _ _ (reqEq_glue hRf hP.nodup) ?_
    rw [labsU_unform, labsU_unform, about_unform, hRf.map_unform]
  refine ⟨glue Lw, fun r hr => ⟨r, ?_, rfl⟩⟩
  rw [jmp0_of_args nex.th R.thArgs] at hr
  rw [← hreq] at key
  exact key.trans hr

end Formalization.SkaModel.RunSpec

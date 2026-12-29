import proofs.Sound.Workers.RebuiltSem

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

variable {libS : Lib} [LibAt libS]
set_option maxHeartbeats 1500000

theorem workerLoopG_sem (o : Nat) (f : Form) (u : Nat → Nat) :
    ∀ (nd : Need) (x : Nat) (tgt : Need) (g g' : Comp.Gen TM),
      workerLoopG o x nd tgt g = some ((), g') → SureIn u g none nd tgt →
      Complete (needToOrd nd) → FormFor f (formSource nd tgt) tgt →
      ∃ K, OutK o g g' (· ∈ flattenNeed tgt) K ∧
        ∀ v, SDo g.re (K.map (renPole u)) (Pre nd none v) (fillNeed f tgt v)
  | .none, _, _, _, _, _, _, hc, _ => by cases hc
  | .lax _ _ _ _, _, _, _, _, _, _, hc, _ => by cases hc
  | .both _ _ _, _, _, _, _, _, _, hc, _ => by cases hc
  | .this r, x, tgt, g, g', h, hI, _, hF => by
    exact sureLoopG_sem o f u (.this r) none x tgt g g' h hI hF
  | .pair p q, x, tgt, g, g', h, hI, hc, hF => by
    have hc' := hc
    cases hc' with
    | pair hp hq =>
    have hup0 : ∀ u0 : Nat × Nat × Nat, Option.none = some u0 → 1 ≤ u0.2.1 := fun _ e => by cases e
    cases tgt with
    | none =>
      simp only [workerLoopG] at h
      have h' : some ((), g) = some ((), g') := h
      cases h'
      exact ⟨[], OutK.nil o g _, fun v => (SDo.nil g.re _).congr (fun m _ => (fillNeed_none f v m).symm)⟩
    | this d =>
      exact rebuilt_sem hc h hI (fun _ => hF)
    | both d th tt =>
      exact rebuilt_sem hc h hI (fun _ => hF)
    | pair tp tq =>
      simp only [workerLoopG] at h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      have hF' : FormFor f (formSource p tp) tp ∧ FormFor f (formSource q tq) tq := hF
      have hfl : laxFlat tp = true ∧ laxFlat tq = true := by simpa [laxFlat] using hI.flat
      obtain ⟨n1, n2, hap⟩ := nodup_parts (show (flattenNeed tp ++ flattenNeed tq).Nodup from hI.nodup)
      have hW1 : SureIn u g (upDownS Option.none 2) p (Need.pair tp tq) := hI.sub (Nat.le_refl _) hI.drop (fun y hy => hy)
        hI.nodup (fun y hy => by simp [flattenNeed, hy]) (upDown_hu (by decide) _ hup0) hI.flat
      have hI1 : SureIn u g (upDownS Option.none 2) p tp := hW1.sub (Nat.le_refl _) hI.drop
        (fun y hy => by simp [flattenNeed, hy]) n1 (fun y hy => hy)
        (fun u' hu' => ⟨(hW1.upr u' hu').2.2.1, Or.inl ⟨u', hu', rfl⟩⟩) hfl.1
      obtain ⟨K1, k1, s1⟩ := workerLoopG_sem o f u p 1 tp g g1 h1 hI1 hp hF'.1
      have hI2 : SureIn u g1 (upDownS Option.none 3) q tq := hI.sub k1.re_le (by rw [k1.drop]; exact hI.drop)
        (fun y hy => by simp [flattenNeed, hy]) n2 (fun y hy => by simp [flattenNeed, hy])
        (upDown_hu (by decide) _ hup0) hfl.2
      obtain ⟨K2, k2, s2⟩ := workerLoopG_sem o f u q 1 tq g1 g' h2 hI2 hq hF'.2
      obtain ⟨kk, ss⟩ := two_out k1 k2 s1 s2
        (fun y hy => ⟨(hW1.ndr y hy).1, fun e => (hW1.ndr y hy).2.1 (by simp [flattenNeed, e])⟩)
        (fun u' hu' => ⟨(hW1.upr u' hu').1, fun e => (hW1.upr u' hu').2.1 (by simp [flattenNeed, e])⟩) hap
      refine ⟨K2 ++ K1, kk.mono (fun d hd => by simpa [flattenNeed] using hd), fun v => ?_⟩
      cases v with
      | atom k => exact SDo.absurd (fun m hm => hm.1)
      | cell a b =>
        exact (ss a b).weaken (Nat.le_refl _) (fun m hm =>
          ⟨⟨hm.1.1, (upOK_down hm.2 hup0).1⟩, ⟨hm.1.2, (upOK_down hm.2 hup0).2⟩⟩)
    | lax gg rr th tt =>
      simp only [workerLoopG] at h
      obtain ⟨u0, g0, h0, h⟩ := bindC_some h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      obtain ⟨hwg, hrr, hF1, hF2⟩ :
        f.isWhole gg = false ∧ f.rest rr = A 0 ∧ FormFor f (formSource p th) th ∧ FormFor f (formSource q tt) tt := hF
      have hfl : flatN th = true ∧ flatN tt = true := by simpa [laxFlat] using hI.flat
      have hnd : (gg :: rr :: (flattenNeed th ++ flattenNeed tt)).Nodup := hI.nodup
      have hnd1 := List.nodup_cons.1 hnd
      have hnd2 := List.nodup_cons.1 hnd1.2
      obtain ⟨n1, n2, hap⟩ := nodup_parts hnd2.2
      have hgg : gg ∉ flattenNeed th ∧ gg ∉ flattenNeed tt :=
        ⟨fun e => hnd1.1 (by simp [e]), fun e => hnd1.1 (by simp [e])⟩
      have hrn : rr ∉ flattenNeed th ∧ rr ∉ flattenNeed tt :=
        ⟨fun e => hnd2.1 (by simp [e]), fun e => hnd2.1 (by simp [e])⟩
      have k0 : OutK o g g0 (· ∈ flattenNeed (Need.lax gg rr th tt)) (laxPartsOps gg rr) :=
        OutK.add hI.drop h0
          (fun p hp y hy => by
            simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · simp only [Opt.poleRegs, List.mem_singleton] at hy
              subst hy; exact hI.tlt _ (by simp [flattenNeed])
            · simp only [Opt.poleRegs, List.mem_singleton] at hy
              subst hy; exact hI.tlt _ (by simp [flattenNeed]))
          (fun p hp d hd => by
            simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · simp only [Opt.aliasDst, Option.some.injEq] at hd
              subst hd; exact Or.inl (by simp [flattenNeed])
            · simp only [Opt.aliasDst, Option.some.injEq] at hd
              subst hd; exact Or.inl (by simp [flattenNeed]))
      have hd0 : g0.drop = false := by rw [k0.drop]; exact hI.drop
      have hW1 : SureIn u g0 (upDownS Option.none 2) p (Need.lax gg rr th tt) := hI.sub k0.re_le hd0 (fun y hy => hy)
        hI.nodup (fun y hy => by simp [flattenNeed, hy]) (upDown_hu (by decide) _ hup0) hI.flat
      have hI1 : SureIn u g0 (upDownS Option.none 2) p th := hW1.sub (Nat.le_refl _) hd0
        (fun y hy => by simp [flattenNeed, hy]) n1 (fun y hy => hy)
        (fun u' hu' => ⟨(hW1.upr u' hu').2.2.1, Or.inl ⟨u', hu', rfl⟩⟩) (flatN_laxFlat th hfl.1)
      obtain ⟨K1, k1, s1⟩ := workerLoopG_sem o f u p 1 th g0 g1 h1 hI1 hp hF1
      have hI2 : SureIn u g1 (upDownS Option.none 3) q tt := hI.sub (Nat.le_trans k0.re_le k1.re_le)
        (by rw [k1.drop]; exact hd0) (fun y hy => by simp [flattenNeed, hy]) n2
        (fun y hy => by simp [flattenNeed, hy]) (upDown_hu (by decide) _ hup0) (flatN_laxFlat tt hfl.2)
      obtain ⟨K2, k2, s2⟩ := workerLoopG_sem o f u q 1 tt g1 g' h2 hI2 hq hF2
      obtain ⟨kk, ss⟩ := two_out k1 k2 s1 s2
        (fun y hy => ⟨(hW1.ndr y hy).1, fun e => (hW1.ndr y hy).2.1 (by simp [flattenNeed, e])⟩)
        (fun u' hu' => ⟨(hW1.upr u' hu').1, fun e => (hW1.upr u' hu').2.1 (by simp [flattenNeed, e])⟩) hap
      refine ⟨(K2 ++ K1) ++ laxPartsOps gg rr,
        k0.seq (kk.mono (fun d hd => by
          simp only [flattenNeed, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hd))),
        fun v => ?_⟩
      cases v with
      | atom k => exact SDo.absurd (fun m hm => hm.1)
      | cell a b =>
        have hid : (laxPartsOps gg rr).map (renPole u) = laxPartsOps gg rr := map_ren_id (fun p hp y hy => by
          simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp only [Opt.poleRegs, List.mem_singleton] at hy
            subst hy; exact hI.ut _ (by simp [flattenNeed])
          · simp only [Opt.poleRegs, List.mem_singleton] at hy
            subst hy; exact hI.ut _ (by simp [flattenNeed]))
        rw [List.map_append, hid]
        have s3 := SDo.seq ((ss a b).weaken k0.re_le (fun m hm => hm)) (SDo.laxParts g.re gg rr)
          (fun _ _ _ _ _ _ _ => trivial) (fun m m' hA => (hA.put gg _).put rr _)
        refine (s3.weaken (Nat.le_refl _) (fun m hm =>
          ⟨⟨⟨hm.1.1, (upOK_down hm.2 hup0).1⟩, ⟨hm.1.2, (upOK_down hm.2 hup0).2⟩⟩, trivial⟩)).congr
          (fun m _ => ?_)
        exact (fill_laxParts f gg rr th tt a b m hwg hrr hfl.1 hfl.2 hgg hrn).symm

end Formalization.SkaModel.RunSpec

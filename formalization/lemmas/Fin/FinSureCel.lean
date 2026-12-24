import lemmas.Fin.FinSure
import lemmas.RunS.RunBlkCelOps
import lemmas.RunS.RunUse
import lemmas.RunS.LaxOpen

/-!
# The ops of `+coerce-sure` at a block are guarded (clause (CEL) of a law of the walk), track W, 2026-12-23

`sureLoopG` (`FinCoSim.lean`) puts ops in front of the block of the entry: those of `+kern-need` (the only ones
with a `%hed` / `%tal`, each behind its `%cel`: `kernNeed_cel`), one `%mov`, those of `+lax-whole` and of
`+lax-parts`.  So every old block has guarded ops in front of its old body (`FrontCel`).  The gate of `FinGate.lean`
reads the clause `cel` of `Wk` from it.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The ops of `+kern-need` in front of a block: guarded, and `re-gen` does not go down. -/
theorem frontCel_kernAdd {o r : Nat} {ned : Need} {ops : List Pole} {g g1 g' : Gen TM}
    (hk : kernNeed r ned g = some (ops, g1)) (hadd : addOps o ops g1 = some ((), g'))
    (hnd : (flattenNeed ned).Nodup) (hlt : ∀ y ∈ flattenNeed ned, y < g.re) : FrontCel g g' ∧ g.re ≤ g'.re := by
  obtain ⟨hg1, hre1, _⟩ := kernNeed_regs hk
  exact ⟨(FrontCel.ofBlocks (g := g) (g' := g1) (by rw [hg1])).trans (frontCel_addOps hadd (kernNeed_cel hk hnd hlt).1),
    by rw [addOps_re hadd]; exact hre1⟩

theorem sureNoneG_front {o : Nat} {up : Option (Nat × Nat × Nat)} {tgt : Need} {g g' : Gen TM}
    (h : sureNoneG o up tgt g = some ((), g')) (hnd : (flattenNeed tgt).Nodup)
    (hlt : ∀ y ∈ flattenNeed tgt, y < g.re) : FrontCel g g' ∧ g.re ≤ g'.re := by
  unfold sureNoneG at h
  by_cases ht : tgt = Need.none
  · rw [if_pos ht] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact ⟨FrontCel.refl g, Nat.le_refl _⟩
  · rw [if_neg ht] at h
    cases up with
    | none => simp [crashM] at h
    | some u' =>
      obtain ⟨r, a, pos⟩ := u'
      obtain ⟨ops, g1, hk, hadd⟩ := bindC_some h
      have hfl := flatten_fromPath0 tgt a
      exact frontCel_kernAdd hk hadd (by rw [hfl]; exact hnd) (fun x hx => hlt x (by rw [hfl] at hx; exact hx))

/-- **The ops of `sure-loop` at a block are guarded**: every old block has guarded ops in front of its old
body. -/
theorem sureLoopG_front (o : Nat) :
    ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need) (g g' : Gen TM),
      sureLoopG o up x nd tgt g = some ((), g') → (flattenNeed tgt).Nodup → (∀ y ∈ flattenNeed tgt, y < g.re) →
      FrontCel g g' ∧ g.re ≤ g'.re
  | Need.none, up, x, tgt, g, g', h, hnd, hlt => by
    simp only [sureLoopG] at h
    exact sureNoneG_front h hnd hlt
  | Need.lax _ _ _ _, up, x, tgt, g, g', h, hnd, hlt => by
    simp only [sureLoopG] at h
    simp [crashM] at h
  | Need.this r, up, x, tgt, g, g', h, hnd, hlt => by
    simp only [sureLoopG] at h
    obtain ⟨ops, g1, hk, hadd⟩ := bindC_some h
    exact frontCel_kernAdd hk hadd hnd hlt
  | Need.pair p q, up, x, tgt, g, g', h, hnd, hlt => by
    cases tgt with
    | none =>
      simp only [sureLoopG] at h
      have h' : some ((), g) = some ((), g') := h
      cases h'
      exact ⟨FrontCel.refl g, Nat.le_refl _⟩
    | this d =>
      simp only [sureLoopG] at h
      exact sureNoneG_front h hnd hlt
    | both d th tt =>
      simp only [sureLoopG] at h
      exact sureNoneG_front h hnd hlt
    | pair tp tq =>
      simp only [sureLoopG] at h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      obtain ⟨f1, r1⟩ := sureLoopG_front o p _ _ tp g g1 h1 (List.nodup_append.1 hnd').1
        (fun y hy => hlt y (by simp [flattenNeed, hy]))
      obtain ⟨f2, r2⟩ := sureLoopG_front o q _ _ tq g1 g' h2 (List.nodup_append.1 hnd').2.1
        (fun y hy => Nat.lt_of_lt_of_le (hlt y (by simp [flattenNeed, hy])) r1)
      exact ⟨f1.trans f2, Nat.le_trans r1 r2⟩
    | lax gg rr th tt =>
      simp only [sureLoopG] at h
      obtain ⟨u0, g0, h0, h⟩ := bindC_some h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      have hnd' : (gg :: rr :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
      have hnd2 := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).2
      have f0 : FrontCel g g0 := frontCel_addOps h0 (OpsCel.of_noSplit (fun p hp => by
        simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rfl))
      have r0 : g0.re = g.re := addOps_re h0
      obtain ⟨f1, r1⟩ := sureLoopG_front o p _ _ th g0 g1 h1 (List.nodup_append.1 hnd2).1
        (fun y hy => by rw [r0]; exact hlt y (by simp [flattenNeed, hy]))
      obtain ⟨f2, r2⟩ := sureLoopG_front o q _ _ tt g1 g' h2 (List.nodup_append.1 hnd2).2.1
        (fun y hy => Nat.lt_of_lt_of_le (hlt y (by simp [flattenNeed, hy])) (by omega))
      exact ⟨(f0.trans f1).trans f2, by omega⟩
  | Need.both r hh t, up, x, tgt, g, g', h, hnd, hlt => by
    cases tgt with
    | none =>
      simp only [sureLoopG] at h
      have h' : some ((), g) = some ((), g') := h
      cases h'
      exact ⟨FrontCel.refl g, Nat.le_refl _⟩
    | this d =>
      simp only [sureLoopG] at h
      by_cases hrd : r = d
      · rw [if_pos hrd] at h; simp [crashM] at h
      · rw [if_neg hrd] at h
        exact ⟨frontCel_addOps h (OpsCel.of_noSplit (fun p hp => by
          simp only [List.mem_singleton] at hp; subst hp; rfl)), by rw [addOps_re h]; exact Nat.le_refl _⟩
    | lax gg d th tt =>
      simp only [sureLoopG] at h
      exact ⟨frontCel_addOps h (OpsCel.of_noSplit (laxWholeOps_noSplit _ _ _ _ _)),
        by rw [addOps_re h]; exact Nat.le_refl _⟩
    | pair tp tq =>
      simp only [sureLoopG] at h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      obtain ⟨f1, r1⟩ := sureLoopG_front o hh _ _ tp g g1 h1 (List.nodup_append.1 hnd').1
        (fun y hy => hlt y (by simp [flattenNeed, hy]))
      obtain ⟨f2, r2⟩ := sureLoopG_front o t _ _ tq g1 g' h2 (List.nodup_append.1 hnd').2.1
        (fun y hy => Nat.lt_of_lt_of_le (hlt y (by simp [flattenNeed, hy])) r1)
      exact ⟨f1.trans f2, Nat.le_trans r1 r2⟩
    | both d th tt =>
      simp only [sureLoopG] at h
      by_cases hrd : r = d
      · rw [if_pos hrd] at h; simp [crashM] at h
      · rw [if_neg hrd] at h
        obtain ⟨u0, g0, h0, h⟩ := bindC_some h
        obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
        have hnd' : (d :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
        have hnd2 := (List.nodup_cons.1 hnd').2
        have f0 : FrontCel g g0 := frontCel_addOps h0 (OpsCel.of_noSplit (fun p hp => by
          simp only [List.mem_singleton] at hp; subst hp; rfl))
        have r0 : g0.re = g.re := addOps_re h0
        obtain ⟨f1, r1⟩ := sureLoopG_front o hh _ _ th g0 g1 h1 (List.nodup_append.1 hnd2).1
          (fun y hy => by rw [r0]; exact hlt y (by simp [flattenNeed, hy]))
        obtain ⟨f2, r2⟩ := sureLoopG_front o t _ _ tt g1 g' h2 (List.nodup_append.1 hnd2).2.1
          (fun y hy => Nat.lt_of_lt_of_le (hlt y (by simp [flattenNeed, hy])) (by omega))
        exact ⟨(f0.trans f1).trans f2, by omega⟩

#print axioms sureLoopG_front

/-! ## (ONCE): the destinations of the ops of `+coerce-sure` at a block are distinct (track W, run two)

The ops of `+lax-open` write the two registers of each `%lax` that it opens, which the opened need holds no more
(`laxOpen_once`); those of `sure-loop` write registers of the target or new ones, each once (`sureLoopG_once`,
`FrontO` of `RunOnceOps.lean`).  The gate of `FinGate.lean` reads the clause `once` of `Wk` from them. -/

theorem opDsts_laxParts (g r : Nat) : opDsts (laxPartsOps g r) = [g, r] := rfl

/-- One look of `+lax-open`: the registers that its ops write and those of the need it leaves are the registers
of the need it is given. -/
theorem laxOpenPath_once (ned tgt : Need) (axe : Nat) (lop : List Pole) :
    ∃ P, (laxOpenPath ned tgt axe lop).2 = P ++ lop ∧
      (opDsts P ++ flattenNeed (laxOpenPath ned tgt axe lop).1).Perm (flattenNeed tgt) := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact ⟨[], rfl, List.Perm.refl _⟩
  | case2 p q g r h t axe lop _ _ kl ih =>
    obtain ⟨P, e, hp⟩ := ih
    refine ⟨P ++ laxPartsOps g r, by show kl.2 = _; rw [e, List.append_assoc], ?_⟩
    show (opDsts (P ++ laxPartsOps g r) ++
      flattenNeed (consNeed (laxOpenPath p h (mas axe) (laxPartsOps g r ++ lop)).1 t)).Perm
      (g :: r :: (flattenNeed h ++ flattenNeed t))
    rw [flatten_consNeedL, opDsts_append, opDsts_laxParts]
    rw [List.perm_iff_count] at hp ⊢
    intro a
    have := hp a
    simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega
  | case3 p q g r h t axe lop _ _ kl ih =>
    obtain ⟨P, e, hp⟩ := ih
    refine ⟨P ++ laxPartsOps g r, by show kl.2 = _; rw [e, List.append_assoc], ?_⟩
    show (opDsts (P ++ laxPartsOps g r) ++
      flattenNeed (consNeed h (laxOpenPath q t (mas axe) (laxPartsOps g r ++ lop)).1)).Perm
      (g :: r :: (flattenNeed h ++ flattenNeed t))
    rw [flatten_consNeedL, opDsts_append, opDsts_laxParts]
    rw [List.perm_iff_count] at hp ⊢
    intro a
    have := hp a
    simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega
  | case4 => exact ⟨[], rfl, List.Perm.refl _⟩
  | case5 p q tp tq axe lop _ _ kl ih =>
    obtain ⟨P, e, hp⟩ := ih
    refine ⟨P, e, ?_⟩
    show (opDsts P ++ flattenNeed (consNeed (laxOpenPath p tp (mas axe) lop).1 tq)).Perm
      (flattenNeed tp ++ flattenNeed tq)
    rw [flatten_consNeedL]
    rw [List.perm_iff_count] at hp ⊢
    intro a
    have := hp a
    simp only [List.count_append] at this ⊢
    omega
  | case6 p q tp tq axe lop _ _ kl ih =>
    obtain ⟨P, e, hp⟩ := ih
    refine ⟨P, e, ?_⟩
    show (opDsts P ++ flattenNeed (consNeed tp (laxOpenPath q tq (mas axe) lop).1)).Perm
      (flattenNeed tp ++ flattenNeed tq)
    rw [flatten_consNeedL]
    rw [List.perm_iff_count] at hp ⊢
    intro a
    have := hp a
    simp only [List.count_append] at this ⊢
    omega
  | case7 => exact ⟨[], rfl, List.Perm.refl _⟩

theorem laxOpenFold_once (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole),
    ∃ P, (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).2 = P ++ acc.2 ∧
      (opDsts P ++ flattenNeed (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1).Perm
        (flattenNeed acc.1)
  | [], acc => ⟨[], rfl, List.Perm.refl _⟩
  | a :: l, acc => by
    rw [List.foldl_cons]
    obtain ⟨P1, e1, p1⟩ := laxOpenPath_once ned acc.1 a acc.2
    obtain ⟨P2, e2, p2⟩ := laxOpenFold_once ned l (laxOpenPath ned acc.1 a acc.2)
    refine ⟨P2 ++ P1, by rw [e2, e1, List.append_assoc], ?_⟩
    rw [opDsts_append]
    rw [List.perm_iff_count] at p1 p2 ⊢
    intro x
    have := p1 x
    have := p2 x
    simp only [List.count_append] at *
    omega

/-- **The ops of `+lax-open`**: their destinations are distinct registers of the need of the entry that the
opened need holds no more. -/
theorem laxOpen_once (ned tgt : Need) (lok : List Nat) (hnd : (flattenNeed tgt).Nodup) :
    (opDsts (laxOpen ned tgt lok).2).Nodup ∧
      ∀ d ∈ opDsts (laxOpen ned tgt lok).2, d ∈ flattenNeed tgt ∧ d ∉ flattenNeed (laxOpen ned tgt lok).1 := by
  obtain ⟨P, e, hp⟩ := laxOpenFold_once ned lok (tgt, [])
  have e' : (laxOpen ned tgt lok).2 = P := by rw [← List.append_nil P]; exact e
  rw [e']
  have hn : (opDsts P ++ flattenNeed (laxOpen ned tgt lok).1).Nodup := hp.nodup_iff.2 hnd
  obtain ⟨n1, _, n3⟩ := List.nodup_append.1 hn
  exact ⟨n1, fun d hd => ⟨hp.mem_iff.1 (List.mem_append_left _ hd), fun hm => n3 d hd d hm rfl⟩⟩

/-- The ops of `+kern-need` in front of a block: each destination once, a register of the need or a new one. -/
theorem frontO_kernAdd {o r : Nat} {ned : Need} {ops : List Pole} {g g1 g' : Gen TM}
    (hk : kernNeed r ned g = some (ops, g1)) (hadd : addOps o ops g1 = some ((), g'))
    (hnd : (flattenNeed ned).Nodup) (hlt : ∀ y ∈ flattenNeed ned, y < g.re) :
    FrontO (fun d => d ∈ flattenNeed ned ∨ (g.re ≤ d ∧ d < g'.re)) g g' ∧ g.re ≤ g'.re := by
  obtain ⟨hg1, _, _⟩ := kernNeed_regs hk
  obtain ⟨nK, leK, dK⟩ := kernNeed_once hk hnd hlt
  have e : g'.re = g1.re := addOps_re hadd
  exact ⟨(frontO_addOps (D := fun d => d ∈ flattenNeed ned ∨ (g.re ≤ d ∧ d < g'.re)) hadd nK
    (fun d hd => (dK d hd).imp id (fun h' => ⟨h'.1, by omega⟩))).congr (by rw [hg1]) rfl, by omega⟩

theorem sureNoneG_once {o : Nat} {up : Option (Nat × Nat × Nat)} {tgt : Need} {g g' : Gen TM}
    (h : sureNoneG o up tgt g = some ((), g')) (hnd : (flattenNeed tgt).Nodup)
    (hlt : ∀ y ∈ flattenNeed tgt, y < g.re) :
    FrontO (fun d => d ∈ flattenNeed tgt ∨ (g.re ≤ d ∧ d < g'.re)) g g' ∧ g.re ≤ g'.re := by
  unfold sureNoneG at h
  by_cases ht : tgt = Need.none
  · rw [if_pos ht] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact ⟨FrontO.refl _ g, Nat.le_refl _⟩
  · rw [if_neg ht] at h
    cases up with
    | none => simp [crashM] at h
    | some u' =>
      obtain ⟨r, a, pos⟩ := u'
      obtain ⟨ops, g1, hk, hadd⟩ := bindC_some h
      have hfl := flatten_fromPath0 tgt a
      have key := frontO_kernAdd hk hadd (by rw [hfl]; exact hnd) (fun x hx => hlt x (by rw [hfl] at hx; exact hx))
      rw [hfl] at key
      exact key

/-- **The ops of `sure-loop` at a block**: each destination once, a register of the target or a new one. -/
theorem sureLoopG_once (o : Nat) :
    ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need) (g g' : Gen TM),
      sureLoopG o up x nd tgt g = some ((), g') → (flattenNeed tgt).Nodup → (∀ y ∈ flattenNeed tgt, y < g.re) →
      FrontO (fun d => d ∈ flattenNeed tgt ∨ (g.re ≤ d ∧ d < g'.re)) g g' ∧ g.re ≤ g'.re
  | Need.none, up, x, tgt, g, g', h, hnd, hlt => by
    simp only [sureLoopG] at h
    exact sureNoneG_once h hnd hlt
  | Need.lax _ _ _ _, up, x, tgt, g, g', h, hnd, hlt => by
    simp only [sureLoopG] at h
    simp [crashM] at h
  | Need.this r, up, x, tgt, g, g', h, hnd, hlt => by
    simp only [sureLoopG] at h
    obtain ⟨ops, g1, hk, hadd⟩ := bindC_some h
    exact frontO_kernAdd hk hadd hnd hlt
  | Need.pair p q, up, x, tgt, g, g', h, hnd, hlt => by
    cases tgt with
    | none =>
      simp only [sureLoopG] at h
      have h' : some ((), g) = some ((), g') := h
      cases h'
      exact ⟨FrontO.refl _ g, Nat.le_refl _⟩
    | this d =>
      simp only [sureLoopG] at h
      exact sureNoneG_once h hnd hlt
    | both d th tt =>
      simp only [sureLoopG] at h
      exact sureNoneG_once h hnd hlt
    | pair tp tq =>
      simp only [sureLoopG] at h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      have hlt' : ∀ y ∈ flattenNeed tp ++ flattenNeed tq, y < g.re := hlt
      obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hnd'
      obtain ⟨f1, r1⟩ := sureLoopG_once o p _ _ tp g g1 h1 np (fun y hy => hlt' y (List.mem_append_left _ hy))
      obtain ⟨f2, r2⟩ := sureLoopG_once o q _ _ tq g1 g' h2 nq
        (fun y hy => Nat.lt_of_lt_of_le (hlt' y (List.mem_append_right _ hy)) r1)
      show FrontO (fun d => d ∈ flattenNeed tp ++ flattenNeed tq ∨ (g.re ≤ d ∧ d < g'.re)) g g' ∧ g.re ≤ g'.re
      exact ⟨f1.seq f2 (fun y hy hy' => dpq y hy y hy' rfl)
        (fun y hy => Nat.lt_of_lt_of_le (hlt' y (List.mem_append_left _ hy)) r1)
        (fun y hy => hlt' y (List.mem_append_right _ hy)) r1 r2, Nat.le_trans r1 r2⟩
    | lax gg rr th tt =>
      simp only [sureLoopG] at h
      obtain ⟨u0, g0, h0, h⟩ := bindC_some h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      have hnd' : (gg :: rr :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
      have hlt' : ∀ y ∈ gg :: rr :: (flattenNeed th ++ flattenNeed tt), y < g.re := hlt
      simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd'
      obtain ⟨⟨hgr, hgh, hgt⟩, ⟨hrh, hrt⟩, hnd2⟩ := hnd'
      obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hnd2
      have r0 : g0.re = g.re := addOps_re h0
      have f0 : FrontO (fun d => d ∈ [gg, rr] ∨ (g.re ≤ d ∧ d < g0.re)) g g0 :=
        frontO_addOps_in h0 (by
          show [gg, rr].Nodup
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
            and_true]
          exact hgr) (fun d hd => hd)
      obtain ⟨f1, r1⟩ := sureLoopG_once o p _ _ th g0 g1 h1 np
        (fun y hy => by rw [r0]; exact hlt' y (by simp [hy]))
      obtain ⟨f2, r2⟩ := sureLoopG_once o q _ _ tt g1 g' h2 nq
        (fun y hy => Nat.lt_of_lt_of_le (hlt' y (by simp [hy])) (by omega))
      have f01 := f0.seq f1 (fun y hy hy' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact hgh hy'
          · exact hrh hy')
        (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          have := hlt' y (by simp only [List.mem_cons]; rcases hy with e | e <;> simp [e])
          omega)
        (fun y hy => hlt' y (by simp [hy])) (by omega) r1
      have f012 := f01.seq f2 (fun y hy hy' => by
          rcases List.mem_append.1 hy with hy | hy
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hgt hy'
            · exact hrt hy'
          · exact dpq y hy y hy' rfl)
        (fun y hy => by
          have : y < g.re := hlt' y (by
            rcases List.mem_append.1 hy with hy | hy
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with e | e <;> simp [e]
            · simp [hy])
          omega)
        (fun y hy => hlt' y (by simp [hy])) (by omega) r2
      exact ⟨f012.mono (fun d hd => hd.imp (fun h' => by
        simp only [flattenNeed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at h' ⊢
        exact h') id), by omega⟩
  | Need.both r hh t, up, x, tgt, g, g', h, hnd, hlt => by
    cases tgt with
    | none =>
      simp only [sureLoopG] at h
      have h' : some ((), g) = some ((), g') := h
      cases h'
      exact ⟨FrontO.refl _ g, Nat.le_refl _⟩
    | this d =>
      simp only [sureLoopG] at h
      by_cases hrd : r = d
      · rw [if_pos hrd] at h; simp [crashM] at h
      · rw [if_neg hrd] at h
        exact ⟨frontO_addOps_in h (nodup_one d) (fun y hy => hy), by rw [addOps_re h]; exact Nat.le_refl _⟩
    | lax gg d th tt =>
      simp only [sureLoopG] at h
      exact ⟨frontO_addOps_in h (by rw [opDsts_laxWhole]; exact nodup_laxDst hnd)
        (fun y hy => by rw [opDsts_laxWhole] at hy; exact laxDst_flat hy),
        by rw [addOps_re h]; exact Nat.le_refl _⟩
    | pair tp tq =>
      simp only [sureLoopG] at h
      obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      have hlt' : ∀ y ∈ flattenNeed tp ++ flattenNeed tq, y < g.re := hlt
      obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hnd'
      obtain ⟨f1, r1⟩ := sureLoopG_once o hh _ _ tp g g1 h1 np (fun y hy => hlt' y (List.mem_append_left _ hy))
      obtain ⟨f2, r2⟩ := sureLoopG_once o t _ _ tq g1 g' h2 nq
        (fun y hy => Nat.lt_of_lt_of_le (hlt' y (List.mem_append_right _ hy)) r1)
      show FrontO (fun d => d ∈ flattenNeed tp ++ flattenNeed tq ∨ (g.re ≤ d ∧ d < g'.re)) g g' ∧ g.re ≤ g'.re
      exact ⟨f1.seq f2 (fun y hy hy' => dpq y hy y hy' rfl)
        (fun y hy => Nat.lt_of_lt_of_le (hlt' y (List.mem_append_left _ hy)) r1)
        (fun y hy => hlt' y (List.mem_append_right _ hy)) r1 r2, Nat.le_trans r1 r2⟩
    | both d th tt =>
      simp only [sureLoopG] at h
      by_cases hrd : r = d
      · rw [if_pos hrd] at h; simp [crashM] at h
      · rw [if_neg hrd] at h
        obtain ⟨u0, g0, h0, h⟩ := bindC_some h
        obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
        have hnd' : (d :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
        have hlt' : ∀ y ∈ d :: (flattenNeed th ++ flattenNeed tt), y < g.re := hlt
        simp only [List.nodup_cons, List.mem_append, not_or] at hnd'
        obtain ⟨⟨hdh, hdt⟩, hnd2⟩ := hnd'
        obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hnd2
        have r0 : g0.re = g.re := addOps_re h0
        have f0 : FrontO (fun y => y ∈ [d] ∨ (g.re ≤ y ∧ y < g0.re)) g g0 :=
          frontO_addOps_in h0 (nodup_one d) (fun y hy => hy)
        obtain ⟨f1, r1⟩ := sureLoopG_once o hh _ _ th g0 g1 h1 np
          (fun y hy => by rw [r0]; exact hlt' y (by simp [hy]))
        obtain ⟨f2, r2⟩ := sureLoopG_once o t _ _ tt g1 g' h2 nq
          (fun y hy => Nat.lt_of_lt_of_le (hlt' y (by simp [hy])) (by omega))
        have f01 := f0.seq f1 (fun y hy hy' => by rw [List.mem_singleton.1 hy] at hy'; exact hdh hy')
          (fun y hy => by rw [List.mem_singleton.1 hy]; have := hlt' d (by simp); omega)
          (fun y hy => hlt' y (by simp [hy])) (by omega) r1
        have f012 := f01.seq f2 (fun y hy hy' => by
            rcases List.mem_append.1 hy with hy | hy
            · rw [List.mem_singleton.1 hy] at hy'; exact hdt hy'
            · exact dpq y hy y hy' rfl)
          (fun y hy => by
            have : y < g.re := hlt' y (by
              rcases List.mem_append.1 hy with hy | hy
              · simp [List.mem_singleton.1 hy]
              · simp [hy])
            omega)
          (fun y hy => hlt' y (by simp [hy])) (by omega) r2
        exact ⟨f012.mono (fun y hy => hy.imp (fun h' => by
          simp only [flattenNeed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at h' ⊢
          exact h') id), by omega⟩

#print axioms laxOpen_once
#print axioms sureLoopG_once

end Formalization.SkaModel.RunSpec

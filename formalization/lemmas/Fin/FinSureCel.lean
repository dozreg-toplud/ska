import lemmas.Fin.FinSure
import lemmas.RunS.RunBlkCelOps
import lemmas.RunS.RunUse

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

end Formalization.SkaModel.RunSpec

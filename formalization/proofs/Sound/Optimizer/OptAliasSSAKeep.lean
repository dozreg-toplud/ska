import proofs.Sound.Optimizer.OptAliasSSA
import proofs.Sound.Optimizer.OptTrimSim

/-!
# Passes that keep single assignment

**`filt_ssa`**: a map whose blocks are those of `bl` with ops dropped from every body by place (`mfilt` of a mask
per block; same labels, parameters and ends), where no dropped op writes a register, keeps `AliasSSAB`.  The `j`-th
op kept sits at place `midx m l j` of the body before (`|l|` past the last), which is monotone and strictly so on
the ops kept (`midx_mono`, `midx_lt_of`), sees the same op (`midx_head`), the same definitions before it
(`midx_defs`) and the same ops after it at the places kept (`midx_drop`).  A read after is a read before at `midx`,
a definition that counts after is one before, and a dead fill before is one after.

**`trim_ssa`**: `+trim-trace-hints` drops trace hint ops only, which write no
register, so it keeps `AliasSSAB`.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- The place in `l` of the `j`-th op that the mask keeps (`|l|` past the last). -/
def midx (m : Nat → Bool) : List Pole → Nat → Nat
  | [], _ => 0
  | _ :: l, j =>
    if m 0 then (match j with | 0 => 0 | j + 1 => midx (fun k => m (k + 1)) l j + 1)
    else midx (fun k => m (k + 1)) l j + 1

theorem midx_len : ∀ (l : List Pole) (m : Nat → Bool) (j : Nat), (mfilt m l).length ≤ j → midx m l j = l.length
  | [], _, _, _ => rfl
  | a :: l, m, j, h => by
    unfold midx
    by_cases ha : m 0 = true
    · rw [mfilt_cons_pos _ _ ha, List.length_cons] at h
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [ha, ite_true, List.length_cons]
      rw [midx_len l _ j (by omega)]
    · rw [mfilt_cons_neg _ _ ha] at h
      simp only [ha, List.length_cons]
      rw [midx_len l _ j h]; rfl

theorem midx_head : ∀ (l : List Pole) (m : Nat → Bool) (j : Nat),
    ((mfilt m l).drop j).head? = (l.drop (midx m l j)).head?
  | [], _, _ => by simp [midx, mfilt]
  | a :: l, m, j => by
    unfold midx
    by_cases ha : m 0 = true
    · rw [mfilt_cons_pos _ _ ha]
      cases j with
      | zero => simp [ha]
      | succ j => simp only [ha, ite_true, List.drop_succ_cons]; exact midx_head l _ j
    · rw [mfilt_cons_neg _ _ ha]
      simp only [ha, Bool.false_eq_true, ite_false, List.drop_succ_cons]; exact midx_head l _ j

theorem midx_drop : ∀ (l : List Pole) (m : Nat → Bool) (j : Nat),
    (mfilt m l).drop j = mfilt (fun k => m (k + midx m l j)) (l.drop (midx m l j))
  | [], _, _ => by simp [midx, mfilt]
  | a :: l, m, j => by
    unfold midx
    by_cases ha : m 0 = true
    · cases j with
      | zero => simp only [ha, ite_true, List.drop_zero, Nat.add_zero]
      | succ j =>
        rw [mfilt_cons_pos _ _ ha]
        simp only [ha, ite_true, List.drop_succ_cons]
        rw [midx_drop l _ j]
        exact mfilt_congr _ fun k _ => congrArg m (by omega)
    · rw [mfilt_cons_neg _ _ ha]
      simp only [ha, Bool.false_eq_true, ite_false, List.drop_succ_cons]
      rw [midx_drop l _ j]
      exact mfilt_congr _ fun k _ => congrArg m (by omega)

theorem mfilt_defs : ∀ (l : List Pole) (m : Nat → Bool),
    (∀ k op, l[k]? = some op → m k = false → aliasDst op = none) →
    (mfilt m l).filterMap aliasDst = l.filterMap aliasDst
  | [], _, _ => rfl
  | a :: l, m, hp => by
    have ht := mfilt_defs l (fun k => m (k + 1)) fun k op hk hm => hp (k + 1) op (by simpa using hk) hm
    by_cases ha : m 0 = true
    · rw [mfilt_cons_pos _ _ ha, List.filterMap_cons, List.filterMap_cons, ht]
    · rw [mfilt_cons_neg _ _ ha, List.filterMap_cons, hp 0 a rfl (by simpa using ha), ht]

theorem midx_defs : ∀ (l : List Pole) (m : Nat → Bool),
    (∀ k op, l[k]? = some op → m k = false → aliasDst op = none) → ∀ j : Nat,
    ((mfilt m l).take j).filterMap aliasDst = (l.take (midx m l j)).filterMap aliasDst
  | [], _, _, _ => by simp [midx, mfilt]
  | a :: l, m, hp, j => by
    have ht := midx_defs l (fun k => m (k + 1)) fun k op hk hm => hp (k + 1) op (by simpa using hk) hm
    unfold midx
    by_cases ha : m 0 = true
    · rw [mfilt_cons_pos _ _ ha]
      cases j with
      | zero => simp [ha]
      | succ j =>
        simp only [ha, ite_true, List.take_succ_cons, List.filterMap_cons]
        rw [ht j]
    · rw [mfilt_cons_neg _ _ ha]
      simp only [ha, Bool.false_eq_true, ite_false, List.take_succ_cons, List.filterMap_cons]
      rw [hp 0 a rfl (by simpa using ha), ht j]

theorem midx_mono : ∀ (l : List Pole) (m : Nat → Bool) (j₁ j₂ : Nat), j₁ ≤ j₂ → midx m l j₁ ≤ midx m l j₂
  | [], _, _, _, _ => Nat.le_refl _
  | a :: l, m, j₁, j₂, h => by
    unfold midx
    by_cases ha : m 0 = true
    · simp only [ha, ite_true]
      cases j₁ with
      | zero => cases j₂ <;> simp
      | succ j₁ =>
        cases j₂ with
        | zero => omega
        | succ j₂ => have := midx_mono l (fun k => m (k + 1)) j₁ j₂ (by omega); simp only; omega
    · simp only [ha, Bool.false_eq_true, ite_false]
      have := midx_mono l (fun k => m (k + 1)) j₁ j₂ h; omega

theorem midx_lt_of : ∀ (l : List Pole) (m : Nat → Bool) (j₁ j₂ : Nat), j₁ < j₂ → j₁ < (mfilt m l).length →
    midx m l j₁ < midx m l j₂
  | [], _, _, _, _, h => by simp [mfilt] at h
  | a :: l, m, j₁, j₂, h, hl => by
    unfold midx
    by_cases ha : m 0 = true
    · rw [mfilt_cons_pos _ _ ha, List.length_cons] at hl
      simp only [ha, ite_true]
      cases j₁ with
      | zero =>
        cases j₂ with
        | zero => omega
        | succ j₂ => simp only; omega
      | succ j₁ =>
        cases j₂ with
        | zero => omega
        | succ j₂ => have := midx_lt_of l (fun k => m (k + 1)) j₁ j₂ (by omega) (by omega); simp only; omega
    · rw [mfilt_cons_neg _ _ ha] at hl
      simp only [ha, Bool.false_eq_true, ite_false]
      have := midx_lt_of l (fun k => m (k + 1)) j₁ j₂ h hl; omega

section filt
variable {bl bl' : Map Blob} {M : Nat → Nat → Bool}
  (hg : ∀ o, HoonMap.get bl' o = (HoonMap.get bl o).map fun b => { b with body := mfilt (M o) b.body })
include hg

theorem reach_filt {o : Nat} (h : Reach bl' o) : Reach bl o := by
  induction h with
  | zero => exact Reach.zero
  | jump _ hb hj ih =>
    rw [hg] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact Reach.jump (j := _) ih hb0 hj

theorem bpath_filt {l : List Nat} (h : BPath bl' l) : BPath bl l := by
  induction h with
  | start => exact BPath.start
  | step _ hb hj ih =>
    rw [hg] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact BPath.step ih hb0 hj

omit hg in
theorem readAt_filt {m : Nat → Bool} {b : Blob} {j r : Nat} (h : ReadAt { b with body := mfilt m b.body } j r) :
    ReadAt b (midx m b.body j) r := by
  rcases h with h | ⟨hj, h⟩
  · left; rw [← midx_head]; exact h
  · right; exact ⟨midx_len b.body m j (by simp at hj; omega), h⟩

end filt

/-- **Dropping from bodies, by place, ops that write no register keeps `AliasSSAB`.** -/
theorem filt_ssa {bl bl' : Map Blob} {M : Nat → Nat → Bool}
    (hg : ∀ o, HoonMap.get bl' o = (HoonMap.get bl o).map fun b => { b with body := mfilt (M o) b.body })
    (hp : ∀ o b k op, HoonMap.get bl o = some b → b.body[k]? = some op → M o k = false → aliasDst op = none)
    (h : AliasSSAB bl) : AliasSSAB bl' := by
  obtain ⟨h1, h2⟩ := h
  -- the place before of a definition after
  let sm : Nat × Option Nat → Nat × Option Nat := fun s =>
    match s.2 with
    | none => s
    | some i => (s.1, some (((HoonMap.get bl s.1).map fun b => midx (M s.1) b.body i).getD i))
  have live : ∀ r s, LiveDef bl' r s → LiveDef bl r (sm s) ∧
      (∀ i, s.2 = some i → ∃ b, HoonMap.get bl s.1 = some b ∧ i < (mfilt (M s.1) b.body).length ∧
        sm s = (s.1, some (midx (M s.1) b.body i))) := by
    rintro r ⟨o, _ | i⟩ ⟨hr, hd, hf⟩
    · obtain ⟨b', hb', hm⟩ := hd
      rw [hg] at hb'
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
      exact ⟨⟨reach_filt hg hr, ⟨b, hb, hm⟩, fun _ h => by cases h⟩, fun _ h => by cases h⟩
    · obtain ⟨b', op, hb', hop, hdst⟩ := hd
      rw [hg] at hb'
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
      have hlt : i < (mfilt (M o) b.body).length := (List.getElem?_eq_some_iff.mp hop).1
      have hop0 : b.body[midx (M o) b.body i]? = some op := by
        rw [← List.head?_drop, ← midx_head, List.head?_drop]; exact hop
      have hsm : sm (o, some i) = (o, some (midx (M o) b.body i)) := by simp only [sm, hb, Option.map_some, Option.getD_some]
      refine ⟨?_, fun i2 h => by cases h; exact ⟨b, hb, hlt, hsm⟩⟩
      rw [hsm]
      refine ⟨reach_filt hg hr, ⟨b, op, hb, hop0, hdst⟩, fun i0 hi0 hdf => ?_⟩
      cases hi0
      apply hf i rfl
      obtain ⟨b1, hb1, hbom, ⟨n, hn⟩, himm, hrd⟩ := hdf
      rw [hb] at hb1; cases hb1
      refine ⟨{ b with body := mfilt (M o) b.body }, by rw [hg, hb]; rfl, hbom, ⟨n, ?_⟩, fun op' hop' => ?_, fun o' b'' j hr' hb'' hj => ?_⟩
      · rw [hop]; rw [hop0] at hn; exact hn
      · simp only at hop'
        rw [midx_drop] at hop'
        exact himm op' (mem_of_mem_mfilt hop')
      · rw [hg] at hb''
        obtain ⟨b2, hb2, rfl⟩ := Option.map_eq_some_iff.mp hb''
        obtain ⟨ho', hlt'⟩ := hrd o' b2 _ (reach_filt hg hr') hb2 (readAt_filt hj)
        subst ho'
        rw [hb] at hb2; cases hb2
        refine ⟨rfl, Classical.byContradiction fun hn' => ?_⟩
        have := midx_mono b.body (M o') i j (by omega)
        omega
  refine ⟨fun r s s' hs hs' => ?_, fun o pth b' hpath hb' i r hread hr => ?_⟩
  · obtain ⟨l1, e1⟩ := live r s hs
    obtain ⟨l2, e2⟩ := live r s' hs'
    have heq := h1 r _ _ l1 l2
    obtain ⟨o, _ | i⟩ := s <;> obtain ⟨o', _ | i'⟩ := s'
    · exact heq
    · obtain ⟨b, -, -, hsm⟩ := e2 i' rfl
      rw [hsm] at heq; cases heq
    · obtain ⟨b, -, -, hsm⟩ := e1 i rfl
      rw [hsm] at heq; cases heq
    · obtain ⟨b, hb, hlt, hsm⟩ := e1 i rfl
      obtain ⟨b2, hb2, hlt2, hsm2⟩ := e2 i' rfl
      rw [hsm, hsm2] at heq
      simp only [Prod.mk.injEq, Option.some.injEq] at heq
      obtain ⟨rfl, hfi⟩ := heq
      rw [hb] at hb2; cases hb2
      rcases Nat.lt_trichotomy i i' with hc | hc | hc
      · have := midx_lt_of b.body (M o) i i' hc hlt; omega
      · rw [hc]
      · have := midx_lt_of b.body (M o) i' i hc hlt2; omega
  · rw [hg] at hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    have hr0 : r ∈ allDefs bl := by
      unfold allDefs at hr ⊢
      obtain ⟨k, hk, hmem⟩ := List.mem_flatMap.mp hr
      have hks : (HoonMap.get bl' k).isSome := (MapKeys.mem_keys bl' k).mp hk
      rw [hg] at hks hmem
      obtain ⟨bk, hbk⟩ := Option.isSome_iff_exists.mp (by simpa using hks)
      rw [hbk] at hmem
      refine List.mem_flatMap.mpr ⟨k, (MapKeys.mem_keys bl k).mpr (by rw [hbk]; rfl), ?_⟩
      rw [hbk]
      simpa [blockDefs, mfilt_defs bk.body (M k) (fun i op => hp k bk i op hbk)] using hmem
    rcases h2 o pth b (bpath_filt hg hpath) hb (midx (M o) b.body i) r (readAt_filt hread) hr0 with h | h | ⟨o', ho', b2, hb2, hm⟩
    · exact Or.inl h
    · right; left; rw [midx_defs b.body (M o) (fun i op => hp o b i op hb)]; exact h
    · right; right
      refine ⟨o', ho', _, by rw [hg, hb2]; rfl, ?_⟩
      simpa [blockDefs, mfilt_defs b2.body (M o') (fun i op => hp o' b2 i op hb2)] using hm

/-- A push and a pop of a trace frame write no register. -/
theorem trimKind_aliasDst {op : Pole} (h : ∃ stay, trimKind op = TOp.push stay ∨ trimKind op = TOp.pop) :
    aliasDst op = none := by
  obtain ⟨stay, h | h⟩ := h <;> cases op <;> first | rfl | simp [trimKind, notCrashing] at h

/-- **`+trim-trace-hints` keeps `AliasSSAB`**: it drops trace hint ops only, which write no register. -/
theorem trim_ssa {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (h : trimTraceHints bl topo rev = some bl') (hs : AliasSSAB bl) : AliasSSAB bl' := by
  obtain ⟨M, hM, hdrop⟩ := trimTraceHints_mask h
  exact filt_ssa hM (fun o b k op hb hk hm => trimKind_aliasDst (hdrop o b k op hb hk hm).2) hs

end Opt
end SkaModel
end Formalization

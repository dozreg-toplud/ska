import lemmas.Ska.RawInvCLFrameSplit

/-!
# The frame of a run with calls: `+collapse-lazy-atom`, `+forl`, `+done-blocks`, `+mede`

README Gaps 14 (b), track D.  The local steps of `%1`, `%3`, `%4`, `%5`
write only fresh registers and registers of their goal's lazy tree.

* `colWalk_df` (the walk of `+collapse-lazy-atom` from its records);
* **`frame_collapseL`**: `+collapse-lazy-atom` writes fresh registers and
  registers of the goal's lazy tree, and the register it returns is one of
  those;
* **`frame_forl`** (`r` and fresh registers), **`frame_doneBlocks`** (fresh
  registers), **`frame_medeL`** (fresh registers and the goal's).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+mede` -/

/-- **`+mede` writes fresh registers and registers of its lazy tree** (`medeGate_plain`). -/
theorem frame_medeL {th : Jmp} {som : Noun} {laz : Lazy S} {g g' : Comp.Gen Map} {o : Nat}
    (h : medeL th som laz g = some (o, g')) : DF (fun y => g.re ≤ y ∨ LReg laz y) g g' := by
  unfold medeL at h
  obtain ⟨o1, g1, h1, h⟩ := bind_some h
  obtain ⟨d1, -, e1⟩ := df_emit (blobWr_nil (fun y => g.re ≤ y ∨ LReg laz y) _) h1
  obtain ⟨g2, g3, h2, h⟩ := bind_some h
  cases h2
  split at h
  next =>
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact d1
  next hd =>
  obtain ⟨u, g4, h4, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine d1.trans (walkLazy_inv (W := fun a : Comp.Gen Map => a.drop = false ∧ DF (fun y => g.re ≤ y ∨ LReg laz y) g1 a)
    (fun e he a b hab hb => ?_) ⟨Bool.eq_false_iff.mpr hd, DF.refl _ g1⟩ h4).2
  obtain ⟨hda, ha⟩ := hab
  have hra : g1.re ≤ a.re := ha.1
  obtain ⟨k, ned, hl, hre, hdr, -, -, -, hc, hbl⟩ := medeGate_plain hb hda
  have L := sureRequireLook_spec hl
  have lk : a.re ≤ k := L.le
  have le : k ≤ b.re := by rw [hre]; exact medeOut_le _ _ _
  refine ⟨hdr.trans hda, ha.trans ⟨Nat.le_trans lk le, fun j v hj => Or.inl (by rw [← hc]; exact hj), fun y hy => ?_⟩⟩
  obtain ⟨j, b0, hb0, hm⟩ := (defd_prep (bl := a.blocks) (bl' := b.blocks) (fun j => by rw [hbl j]; rfl)).mp hy
  rcases hm with hm | hm
  · exact Or.inl (defd_iff.mpr ⟨j, b0, hb0, hm⟩)
  split at hm
  · rcases defsOf_medeOps hm with hn | ⟨hk, -⟩
    · rcases L.mem y hn with e' | ⟨e', -⟩
      · exact Or.inr (Or.inr (lReg_of_entry he e'))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
  · simp [defsOf] at hm

/-! ## `+forl` and `+done-blocks` -/

/-- **`+forl` writes `r` (the parameter of `barg`) and fresh registers.** -/
theorem frame_forl {r o : Nat} {g g' : Comp.Gen Map} {x : Nat × Nat} (h : forl r o g = some (x, g')) :
    DF (fun y => y = r ∨ g.re ≤ y) g g' := by
  obtain ⟨-, rfl⟩ := forl_eq h
  obtain ⟨g3, g4, h3, h4, h5⟩ := forl_steps r o g
  have side : ∀ (v x : Nat) {g1 g2 : Comp.Gen Map} {o1 : Nat}, g.re ≤ x →
      (emit (forlSide v x g.bo) : CM Map Nat) g1 = some (o1, g2) → DF (fun y => y = r ∨ g.re ≤ y) g1 g2 :=
    fun v x _ _ _ hx he => (df_emit (Raw.blobWr_one (p := Pole.imm (A v) x)
      (fun y hy => by simp only [poleWr, List.mem_singleton] at hy; exact Or.inr (by omega)) _) he).1
  exact DF.trans (b := { g with re := g.re + 2 }) ⟨Nat.le_add_right _ _, fun _ _ h => Or.inl h, fun _ h => Or.inl h⟩
    ((df_emit (Q := fun y => y = r ∨ g.re ≤ y) ⟨fun y hy => by
      simp only [forlJoin, List.mem_singleton] at hy; exact Or.inl hy, opsWr_nil _⟩ h3).1.trans
    ((side 0 g.re (Nat.le_refl _) h4).trans (side 1 (g.re + 1) (by omega) h5)))

/-- **`+done-blocks` writes fresh registers.** -/
theorem frame_doneBlocks {g g' : Comp.Gen Map} {x : Nat × Nat}
    (h : (doneBlocks : CM Map (Nat × Nat)) g = some (x, g')) : DF (fun y => g.re ≤ y) g g' := by
  unfold doneBlocks at h
  obtain ⟨r0, g1, h1, h⟩ := bind_some h
  obtain ⟨d1, rfl, e1⟩ := df_re (Q := fun y => g.re ≤ y) h1
  obtain ⟨r1, g2, h2, h⟩ := bind_some h
  obtain ⟨d2, rfl, e2⟩ := df_re (Q := fun y => g.re ≤ y) h2
  obtain ⟨o0, g3, h3, h⟩ := bind_some h
  obtain ⟨d3, -, e3⟩ := df_emit (Q := fun y => g.re ≤ y) (Raw.blobWr_one (p := Pole.imm (A 0) g.re)
    (fun y hy => by simp only [poleWr, List.mem_singleton] at hy; omega) _) h3
  obtain ⟨o1, g4, h4, h⟩ := bind_some h
  obtain ⟨d4, -, e4⟩ := df_emit (Q := fun y => g.re ≤ y) (Raw.blobWr_one (p := Pole.imm (A 1) g1.re)
    (fun y hy => by simp only [poleWr, List.mem_singleton] at hy; omega) _) h4
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact d1.trans (d2.trans (d3.trans d4))

/-! ## `+collapse-lazy-atom` -/

/-- **The walk of `+collapse-lazy-atom` writes registers of a visit's need and fresh ones**, and its
new keys are fresh (`CollapseSpec.lean`). -/
theorem colWalk_df {r there : Nat} {g g' : Comp.Gen Map} {vs : List (ColV S)} (W : ColWalk r there g g' vs) :
    DF (fun y => (∃ v ∈ vs, NMem v.s.ned y) ∨ (g.re ≤ y ∧ y < g'.re)) g g' := by
  refine ⟨W.le, fun k v hk => ?_, fun _ hy => defd_of_wroteIn W.wrote hy⟩
  rcases W.cond k with e | ⟨w, hw, -, -, rfl⟩
  · exact Or.inl (e ▸ hk)
  · exact Or.inr (Nat.le_trans (W.rng.2 w hw).1 (W.rng.2 w hw).2.1)

/-- **`+collapse-lazy-atom` writes fresh registers and registers of the
goal's lazy tree, and returns one of those.** -/
theorem frame_collapseL {nex : NextL S} {g g' : Comp.Gen Map} {a : Option (Nat × Nat)}
    (h : collapseLazyAtomL nex g = some (a, g')) :
    DF (fun y => g.re ≤ y ∨ LReg nex.laz y) g g' ∧
      ∀ r there, a = some (r, there) → (g.re ≤ r ∨ LReg nex.laz r) := by
  obtain ⟨-, ⟨-, rfl, rfl⟩ | ⟨-, nedS, k, r, there, gH, rfl, h1, HH, hD, hW⟩⟩ := collapse_spec h
  · exact ⟨DF.refl _ _, fun r there e => by cases e⟩
  obtain ⟨d1, hn⟩ := df_sureRequireLook (Q := fun y => g.re ≤ y ∨ LReg nex.laz y) h1
  -- the head: `r` is the need's or fresh, and only a block `[%bom ~]` is new
  have P : DF (fun y => g.re ≤ y ∨ LReg nex.laz y) { g with re := k } gH ∧ (g.re ≤ r ∨ LReg nex.laz r) := by
    cases nedS with
    | this d =>
      obtain ⟨rfl, -, rfl⟩ := HH
      exact ⟨DF.refl _ _, (hn _ rfl).elim (fun e => Or.inr (Or.inl e)) Or.inl⟩
    | none =>
      obtain ⟨rfl, -, rfl⟩ := HH
      exact ⟨df_gen rfl (Nat.le_succ _), Or.inl d1.1⟩
    | pair p q =>
      obtain ⟨rfl, -, rfl⟩ := HH
      exact ⟨(df_gen rfl (Nat.le_succ _)).trans (df_emitted (blobWr_nil _ _)), Or.inl d1.1⟩
    | both x p q =>
      obtain ⟨rfl, -, rfl⟩ := HH
      exact ⟨df_emitted (blobWr_nil _ _), (hn _ (Or.inl rfl)).elim (fun e => Or.inr (Or.inl e)) Or.inl⟩
  obtain ⟨d2, hr⟩ := P
  have d12 := d1.trans d2
  by_cases dH : gH.drop = true
  · rw [hD dH]; exact ⟨d12, fun _ _ e => by cases e; exact hr⟩
  obtain ⟨vs, hvs, W⟩ := hW (by simpa using dH)
  refine ⟨d12.trans ((colWalk_df W).mono fun y hy => ?_), fun _ _ e => by cases e; exact hr⟩
  rcases hy with ⟨v, hv, hm⟩ | hy
  · have hm' : (v.o, v.s) ∈ visits there (mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond) :=
      hvs ▸ List.mem_map_of_mem hv
    rcases mem_visits.mp hm' with e | ⟨e, he, ee⟩
    · simp only [Prod.mk.injEq] at e
      rw [e.2] at hm; cases hm; exact hr
    · simp only [Prod.mk.injEq] at ee
      rw [← ee.2] at hm; rw [entries_reSure] at he
      exact Or.inr (Or.inr ⟨e, he, hm⟩)
  · exact Or.inl (Nat.le_trans d12.1 hy.1)

end Raw
end SkaModel
end Formalization

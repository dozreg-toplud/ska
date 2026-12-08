import lemmas.Ska.OptKidContra

/-!
# `+remove-useless-branching` and the pass form: the twin of a collapsed test (track O38)

`+remove-useless-branching` (`OptBranch.lean`) turns a test at `X` whose two targets `Z` (first) and
`O` have equal blobs into `%hop ~ Z`.  The kid cases of the pass form `KidPass` that the pass breaks
all go through such a test.  Two facts of the map BEFORE the pass carry them:

* **`kr_twin`** (the TWIN): on an acyclic map, a block that `Z` dominates is `Z` itself, when a
  reachable `O ≠ Z` has `Z`'s blob (both have the same successors, so a path through `O` avoids `Z`).
  So a kid at `Z` (or a `Behind` side at `Z`) concerns `Z` alone: the bad block it covers is `Z`, and
  `O` is bad too (`kr_bad_twin`).
* **`kr_twin_kid`** (the KEY STEP, `witRub`): if `X` knows `s = v` (so `Z`, on the side `s = 1 - v`,
  is a DIRECT kid through `X`) and the twin `O` (side `s = v`) has a kid, then a kid dominates `X`
  (`kid_contra` when `O`'s kid is `O` itself through `X`, or when `X → O` is excluded by a decided
  test), except in ONE case, left open: `O` is a COPY kid through `X` (the knowledge of `s = 1 - v`
  at `X` is a join copy's, not a `Src`).  Then after the pass the edge `X → Z` is excluded and `Z` is
  an ORPHAN (its other edges in were excluded before).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {bl : Map Blob} {ρ : Nat → Nat}

/-- The block right after `Z` on a path, and the jump of `Z` that reaches it. -/
theorem kr_next : ∀ {L : List Nat}, BPath bl L → ∀ (l : List Nat) {Z : Nat} {post : List Nat},
    L = l ++ Z :: post → l ≠ [] →
    ∃ l' s' bZ j, l = l' ++ [s'] ∧ HoonMap.get bl Z = some bZ ∧ j ∈ getJmps bZ.fin ∧ j.there = s'
  | _, BPath.start, l, Z, post, e, hl => by
    cases l with
    | nil => exact absurd rfl hl
    | cons c l => simp at e
  | _, BPath.step (o := o1) (p := p1) (j := j) hp hb hj, l, Z, post, e, hl => by
    cases l with
    | nil => exact absurd rfl hl
    | cons c l2 =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      cases l2 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, -⟩ := e
        exact ⟨[], j.there, _, j, rfl, hb, hj, rfl⟩
      | cons d l3 =>
        obtain ⟨l', s', bZ, j', hl', hbZ, hj', he'⟩ := kr_next hp (d :: l3) e (List.cons_ne_nil _ _)
        exact ⟨j.there :: l', s', bZ, j', by rw [hl']; rfl, hbZ, hj', he'⟩

/-- **The twin** (see the header). -/
theorem kr_twin (hρ : ∀ o b j, HoonMap.get bl o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o)
    {Z O x : Nat} {bZ : Blob} (hZ : HoonMap.get bl Z = some bZ) (hO : HoonMap.get bl O = some bZ)
    (hRO : Reach bl O) (hne : Z ≠ O) (hd : Dom bl Z x) (hRx : Reach bl x) : x = Z := by
  refine Classical.byContradiction fun hx => ?_
  obtain ⟨σ, hσ⟩ := awi_reach_bpath hRx
  obtain ⟨l, post, e⟩ := List.append_of_mem (hd σ hσ)
  have hl : l ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.cons.injEq] at e
    exact hx e.1
  have hlt := kc_path_rank2 hρ hσ l e
  obtain ⟨l', s', bZ', j, hl', hbZ', hj, hjs⟩ := kr_next hσ l e hl
  rw [hZ] at hbZ'; cases hbZ'
  obtain ⟨πO, hπO⟩ := awi_reach_bpath hRO
  have hp2 : BPath bl (s' :: O :: πO) := hjs ▸ BPath.step hπO hO hj
  have e' : x :: σ = l' ++ s' :: (Z :: post) := by rw [e, hl']; simp
  have hsp := kc_splice hp2 hσ l' (Z :: post) e'
  have hq : ∃ rest, l' ++ s' :: O :: πO = x :: rest := by
    cases l' with
    | nil => simp only [List.nil_append, List.cons.injEq] at e'; exact ⟨O :: πO, by simp [e'.1]⟩
    | cons c l' => simp only [List.cons_append, List.cons.injEq] at e'; exact ⟨l' ++ s' :: O :: πO, by simp [e'.1]⟩
  obtain ⟨rest, hr⟩ := hq
  have hZ2 := hd rest (hr ▸ hsp)
  rw [← hr] at hZ2
  rcases List.mem_append.mp hZ2 with h | h
  · exact absurd (hlt Z (by rw [hl']; exact List.mem_append_left _ h)) (Nat.lt_irrefl _)
  · rcases List.mem_cons.mp h with h | h
    · exact absurd (hlt Z (by rw [hl', h]; simp)) (Nat.lt_irrefl _)
    · rcases List.mem_cons.mp h with h | h
      · exact hne h
      · -- `Z` on a path to `O`: the block after `Z` there is a successor of `O` too, a cycle
        obtain ⟨l2, post2, e2⟩ := List.append_of_mem (List.mem_cons_of_mem O h)
        have hl2 : l2 ≠ [] := by
          rintro rfl
          simp only [List.nil_append, List.cons.injEq] at e2
          exact hne e2.1.symm
        obtain ⟨l3, s3, bZ3, j3, hl3, hbZ3, hj3, hjs3⟩ := kr_next hπO l2 e2 hl2
        rw [hZ] at hbZ3; cases hbZ3
        have h1 := hρ _ _ _ hO hj3
        rw [hjs3] at h1
        have h2 : ρ O ≤ ρ s3 := by
          by_cases hs : s3 = O
          · rw [hs]; exact Nat.le_refl _
          · have hm : s3 ∈ O :: πO := by rw [e2, hl3]; simp
            rcases List.mem_cons.mp hm with hm | hm
            · exact absurd hm hs
            · exact Nat.le_of_lt (kc_path_rank hρ hπO rfl s3 hm)
        omega

/-- The twin of a bad block is bad. -/
theorem kr_bad_twin {n Z O : Nat} (e : HoonMap.get bl Z = HoonMap.get bl O) (h : BadAt n bl Z) : BadAt n bl O := by
  obtain ⟨b, i, r, hb, hr, h1, h2⟩ := h
  exact ⟨b, i, r, by rw [← e]; exact hb, hr, h1, h2⟩

/-- A fact `s = v` holds of `v ≤ 1`. -/
theorem kr_src_le {ex : Nat → Nat → Prop} {one : Bool} {q s v : Nat} (h : Src bl ex one false cp q s v) : v ≤ 1 := by
  induction h with
  | behind hB =>
    obtain ⟨L, X, bX, hdom, hO, hR, hb, hT⟩ := hB
    exact kg_side_le hT
  | mov _ _ _ _ _ ih => exact ih
  | meet _ _ _ _ _ _ _ _ _ ih _ => exact ih
  | param hp => cases hp
  | copy _ _ _ _ _ _ _ _ _ ih _ => exact ih

/-- Two sides of one end test one register. -/
theorem kr_side_reg {all all' : Bool} {s s' a b L L' : Nat} {f : Termin} (h1 : TestSide all s a L f)
    (h2 : TestSide all' s' b L' f) : s = s' := by
  cases f with
  | brn _ z o => exact h1.1.symm.trans h2.1
  | brz _ z o => exact h1.1.symm.trans h2.1
  | _ => simp [TestSide] at h1

/-- **The key step** (see the header): `X` knows `s = v`, the twin `O` on the side `s = v` of `X`'s test
has a kid of level `ko`; then a kid of some level dominates `X`, or `O` is a COPY kid whose edge from
`X` is kept (OPEN).  Track O40: the kids dominate over the kept edges (`KeptDom`); an excluded edge
`X → O` makes `X` a kid or decides it against `O` (`kid_contra`). -/
theorem kr_twin_kid (hS : AliasSSAB bl) (hA : Acyclic bl) {k ko X O s v : Nat} {bX : Blob}
    (hRX : Reach bl X) (hbX : HoonMap.get bl X = some bX) (hTo : TestSide true s v O bX.fin)
    (hsX : Src bl (ExN bl true false false k) true false false X s v) (hK : KidAt bl (ExN bl true false false ko) true false false O) :
    (∃ k', KidAt bl (ExN bl true false false k') true false false X) ∨
      ∃ K, KeptDom bl (ExN bl true false false ko) K O ∧ KidCopy bl (ExN bl true false false ko) true false false K O := by
  obtain ⟨⟨j, hj, hjO⟩, -⟩ := kg_side_jmp hTo
  have hv := kr_src_le hsX
  have hexc : ExN bl true false false ko X O → ∃ k', KidAt bl (ExN bl true false false k') true false false X := by
    intro hx
    cases ko with
    | zero => exact hx.elim
    | succ k0 =>
      rcases hx with h | ⟨bP, r, d, -, hb, hT, hs⟩ | ⟨hge, -⟩
      · exact ⟨k0, h⟩
      rotate_left
      · exact absurd hge Bool.false_ne_true
      · rw [hbX] at hb; cases hb
        have e1 := kr_side_reg hT hTo
        have e2 := kc_side_eq hT hTo
        subst e1; subst e2
        exact kid_contra hS hA (fun h => absurd h Bool.false_ne_true) hRX (by omega) hsX hs
  obtain ⟨K, hKO, hk⟩ := hK
  by_cases hKe : K = O
  · subst hKe
    rcases hk with hD | hC | ⟨-, -, hall⟩
    · obtain ⟨q, bq, c, w, hRq, hbq, hOq, hTq, hsq⟩ := hD
      by_cases hx : ExN bl true false false ko X K
      · exact Or.inl (hexc hx)
      · have e := hOq X bX j hRX hbX hj hjO hx
        subst e
        rw [hbX] at hbq; cases hbq
        have e1 := kr_side_reg hTq hTo
        have e2 := kc_side_eq hTq hTo
        subst e1
        have hw := kr_src_le hsq
        have e3 : w = 1 - v := by omega
        subst e3
        exact Or.inl (kid_contra hS hA (fun h => absurd h Bool.false_ne_true) hRX (by omega) hsX hsq)
    · by_cases hx : ExN bl true false false ko X K
      · exact Or.inl (hexc hx)
      · exact Or.inr ⟨K, keptDom_refl, hC⟩
    · exact Or.inl (hexc (hall X bX j hRX hbX hj hjO))
  · -- `K` dominates `X`; a COPY kid's guard side moves up unless it is `O` itself (OPEN)
    by_cases hx : ExN bl true false false ko X O
    · exact Or.inl (hexc hx)
    have hKX := keptDom_pred hKO hKe hbX hj hjO hx
    rcases hk with hD | hC | hOr
    · exact Or.inl ⟨ko, K, hKX, Or.inl hD⟩
    · obtain ⟨q, bq, c, w, J, bJ, m, hJ0, hRq, hbq, hOq, hTq, hJq, hbJ, hm, hval, hsig⟩ := hC
      rcases hsig with h0 | ⟨L, X', bX', c', w', hL, hrest⟩
      · exact Or.inl ⟨ko, K, hKX, Or.inr (Or.inl
          ⟨q, bq, c, w, J, bJ, m, hJ0, hRq, hbq, hOq, hTq, hJq, hbJ, hm, hval, Or.inl h0⟩)⟩
      · by_cases hLO : L = O
        · exact Or.inr ⟨K, hKO, q, bq, c, w, J, bJ, m, hJ0, hRq, hbq, hOq, hTq, hJq, hbJ, hm, hval,
            Or.inr ⟨L, X', bX', c', w', hL, hrest⟩⟩
        · exact Or.inl ⟨ko, K, hKX, Or.inr (Or.inl ⟨q, bq, c, w, J, bJ, m, hJ0, hRq, hbq, hOq, hTq, hJq, hbJ,
            hm, hval, Or.inr ⟨L, X', bX', c', w', keptDom_pred hL hLO hbX hj hjO hx, hrest⟩⟩)⟩
    · exact Or.inl ⟨ko, K, hKX, Or.inr (Or.inr hOr)⟩

end

#check @kr_twin
#check @kr_twin_kid
#check @kr_bad_twin
#print axioms kr_twin
#print axioms kr_twin_kid

end Opt
end SkaModel
end Formalization

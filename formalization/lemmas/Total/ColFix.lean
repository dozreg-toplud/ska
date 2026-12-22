import lemmas.Total.ColRank

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The loop of `+inter2-collapse` ends (track TOT, run eight, 2026-12-20)

The chain argument of the old tree (`lemmas/Ska/ShapeColAlgFix.lean`, for shapes without `%lax`), with the rank of
`ColRank.lean`:

* a round keeps every shape of the tree in normal form and no deeper than `d` (`DN d`), keeps the skeleton of the
  tree (`skel`) and its size, and RAISES the potential (the sum of the ranks, `potI`) unless it gives the tree back
  (`fixRound_ok`);
* the potential of a tree of `DN d` shapes is at most `size * hB d` (`pot_bound`);
* so `fixLoop less k t` returns for every `k` above `size t * hB (depth t)` (`fixLoop_fuel`), and the tree handed
  back has the skeleton of `t`;
* `+inter2-orig` returns on two trees of one skeleton (`orig_some`): its crash site is the `?>  ?=(^ fix-kids)`
  of the trap, a fork of the first tree with no fork of the fixed one beside it.

`inter2Collapse_ret`: `+inter2-collapse` returns on a tree of shapes in normal form, at every fuel above the bound.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

mutual
/-- Every shape of a tree. -/
def allI (P : NeedOrd → Prop) : I2 → Prop
  | I2.mk s f => P s ∧ allF P f
def allF (P : NeedOrd → Prop) : List (I2 × I2) → Prop
  | [] => True
  | (y, n) :: r => allI P y ∧ allI P n ∧ allF P r
end

mutual
/-- The potential: the sum of the ranks. -/
def potI (d : Nat) : I2 → Nat
  | I2.mk s f => rk s d + potF d f
def potF (d : Nat) : List (I2 × I2) → Nat
  | [] => 0
  | (y, n) :: r => potI d y + potI d n + potF d r
end

mutual
/-- The tree without its shapes. -/
def skel : I2 → I2
  | I2.mk _ f => I2.mk NeedOrd.none (skelF f)
def skelF : List (I2 × I2) → List (I2 × I2)
  | [] => []
  | (y, n) :: r => (skel y, skel n) :: skelF r
end

theorem all_sure {P : NeedOrd → Prop} : ∀ {t : I2}, allI P t → P t.sure
  | I2.mk _ _, h => by rw [allI] at h; exact h.1

mutual
theorem all_dn : ∀ (t : I2) (D : Nat), allI NormO t → I2.depth t ≤ D → allI (DN D) t
  | I2.mk s f, D, h, hd => by
    rw [allI] at h ⊢; rw [I2.depth] at hd
    exact ⟨⟨h.1, Nat.le_trans (Nat.le_max_left _ _) hd⟩, allF_dn f D h.2 (Nat.le_trans (Nat.le_max_right _ _) hd)⟩
theorem allF_dn : ∀ (f : List (I2 × I2)) (D : Nat), allF NormO f → I2.depthF f ≤ D → allF (DN D) f
  | [], _, _, _ => by rw [allF]; trivial
  | (y, n) :: r, D, h, hd => by
    rw [allF] at h ⊢; rw [I2.depthF] at hd
    have h1 : max (I2.depth y) (I2.depth n) ≤ D := Nat.le_trans (Nat.le_max_left _ _) hd
    exact ⟨all_dn y D h.1 (Nat.le_trans (Nat.le_max_left _ _) h1),
      all_dn n D h.2.1 (Nat.le_trans (Nat.le_max_right _ _) h1),
      allF_dn r D h.2.2 (Nat.le_trans (Nat.le_max_right _ _) hd)⟩
end

/-- The `+roll` of a round keeps `DN d` and is above its start. -/
theorem rollMsg_ok (less : Cape) (d : Nat) : ∀ (kids : List (I2 × I2)) (acc : NeedOrd), DN d acc →
    allF (DN d) kids → DN d (rollMsg less kids acc) ∧ Up d acc (rollMsg less kids acc)
  | [], acc, ha, _ => ⟨ha, Up.refl _ _⟩
  | (y, n) :: r, acc, ha, hk => by
    rw [allF] at hk
    have hm := dn_msgOrd _ _ less d (all_sure hk.1) (all_sure hk.2.1)
    have h1 := dn_uni ha hm
    have ih := rollMsg_ok less d r _ h1 hk.2.2
    have hl : Up d acc (uniOrd acc (msgOrd y.sure n.sure less)) := (uni_rank _ _ d ha.1 hm.1 ha.2 hm.2).1.upa
    unfold rollMsg at ih ⊢
    rw [List.foldl_cons]
    exact ⟨ih.1, hl.trans ih.2⟩

mutual
/-- **A round keeps `DN d`, the size and the skeleton, and raises the potential unless it gives the tree back.** -/
theorem fixRound_ok (less : Cape) (d : Nat) : ∀ (t : I2) (p : NeedOrd), DN d p → allI (DN d) t →
    allI (DN d) (fixRound less t p) ∧ I2.size (fixRound less t p) = I2.size t ∧
    skel (fixRound less t p) = skel t ∧ potI d t ≤ potI d (fixRound less t p) ∧
    (potI d (fixRound less t p) ≤ potI d t → fixRound less t p = t)
  | I2.mk s fk, p, hp, ht => by
    rw [allI] at ht
    have hq := dn_uni hp ht.1
    have hsq : Up d s (uniOrd p s) := (uni_rank p s d hp.1 ht.1.1 hp.2 ht.1.2).1.upw
    obtain ⟨k1, k3, k4, k5, k6⟩ := fixKids_ok less d fk (uniOrd p s) hq ht.2
    have hr := rollMsg_ok less d (fixKids less fk (uniOrd p s)) (uniOrd p s) hq k1
    have hu := hsq.trans hr.2
    have hu1 := hu.1
    rw [fixRound, allI, I2.size, I2.size, k3, potI, potI, skel, skel, k4]
    refine ⟨⟨hr.1, k1⟩, rfl, rfl, by omega, fun hle => ?_⟩
    rw [hu.2 (by omega), k6 (by omega)]
theorem fixKids_ok (less : Cape) (d : Nat) : ∀ (f : List (I2 × I2)) (p : NeedOrd), DN d p → allF (DN d) f →
    allF (DN d) (fixKids less f p) ∧ I2.sizeF (fixKids less f p) = I2.sizeF f ∧
    skelF (fixKids less f p) = skelF f ∧ potF d f ≤ potF d (fixKids less f p) ∧
    (potF d (fixKids less f p) ≤ potF d f → fixKids less f p = f)
  | [], _, _, _ => by
    rw [fixKids, allF]; exact ⟨trivial, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
  | (y, n) :: r, p, hp, hf => by
    rw [allF] at hf
    obtain ⟨a1, a3, a4, a5, a6⟩ := fixRound_ok less d y p hp hf.1
    obtain ⟨b1, b3, b4, b5, b6⟩ := fixRound_ok less d n p hp hf.2.1
    obtain ⟨c1, c3, c4, c5, c6⟩ := fixKids_ok less d r p hp hf.2.2
    rw [fixKids, allF, I2.sizeF, I2.sizeF, a3, b3, c3, skelF, skelF, a4, b4, c4, potF, potF]
    refine ⟨⟨a1, b1, c1⟩, rfl, rfl, by omega, fun hle => ?_⟩
    rw [a6 (by omega), b6 (by omega), c6 (by omega)]
end

mutual
/-- **The potential of a tree of `DN d` shapes is at most `size * hB d`.** -/
theorem pot_bound (d : Nat) : ∀ t : I2, allI (DN d) t → potI d t ≤ I2.size t * hB d
  | I2.mk s f, h => by
    rw [allI] at h
    have hs : rk s d ≤ hB d := rk_le s d h.1.2
    have hf := potF_bound d f h.2
    rw [potI, I2.size, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hs hf
theorem potF_bound (d : Nat) : ∀ f : List (I2 × I2), allF (DN d) f → potF d f ≤ I2.sizeF f * hB d
  | [], _ => by rw [potF, I2.sizeF]; exact Nat.zero_le _
  | (y, n) :: r, h => by
    rw [allF] at h
    rw [potF, I2.sizeF, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (pot_bound d y h.1) (pot_bound d n h.2.1)) (potF_bound d r h.2.2)
end

/-- **`fixLoop` returns** on a tree of `DN d` shapes once the fuel is past the room left under the bound of the
potential; the tree handed back has the skeleton of the first. -/
theorem fixLoop_ret (less : Cape) (d : Nat) : ∀ (k : Nat) (t : I2), allI (DN d) t →
    I2.size t * hB d < potI d t + k → ∃ fx, fixLoop less k t = some fx ∧ skel fx = skel t
  | 0, t, h, hb => by
    have := pot_bound d t h
    omega
  | k + 1, t, h, hb => by
    obtain ⟨h1, h3, hs, h4, h5⟩ := fixRound_ok less d t NeedOrd.none (dn_none d) h
    rw [fixLoop]
    split
    · exact ⟨_, rfl, hs⟩
    · rename_i hne
      have hlt : potI d t < potI d (fixRound less t NeedOrd.none) := by
        by_cases e : potI d (fixRound less t NeedOrd.none) ≤ potI d t
        · exact absurd (by rw [h5 e]) hne
        · omega
      obtain ⟨fx, hf, hk⟩ := fixLoop_ret less d k _ h1 (by rw [h3]; omega)
      exact ⟨fx, hf, hk.trans hs⟩

/-- **The fuel of the loop**: on a tree whose shapes are in normal form, every fuel above `size * hB depth`. -/
theorem fixLoop_fuel (less : Cape) (t : I2) (h : allI NormO t) {k : Nat}
    (hk : I2.size t * hB (I2.depth t) + 1 ≤ k) : ∃ fx, fixLoop less k t = some fx ∧ skel fx = skel t :=
  fixLoop_ret less (I2.depth t) k t (all_dn t _ h (Nat.le_refl _)) (by omega)

mutual
/-- **`+inter2-orig` returns on two trees of one skeleton.** -/
theorem orig_some (less : Cape) : ∀ (t f : I2), skel t = skel f → ∃ o, orig less t f = some o
  | I2.mk s fk, I2.mk fs ffk, h => by
    rw [skel, skel] at h
    rw [orig]
    exact origLoop_some less fs fk ffk s (by injection h)
theorem origLoop_some (less : Cape) (fs : NeedOrd) : ∀ (fk ffk : List (I2 × I2)) (acc : NeedOrd),
    skelF fk = skelF ffk → ∃ o, origLoop less fs fk ffk acc = some o
  | [], _, acc, _ => ⟨acc, by rw [origLoop]⟩
  | (_, _) :: _, [], _, h => by rw [skelF, skelF] at h; cases h
  | (y, n) :: r, (fy, fn) :: fr, acc, h => by
    rw [skelF, skelF] at h
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨oy, hy⟩ := orig_some less y fy h.1.1
    obtain ⟨on, hn⟩ := orig_some less n fn h.1.2
    obtain ⟨o, ho⟩ := origLoop_some less fs r fr (uniOrd acc (msgFix oy on fs less)) h.2
    exact ⟨o, by rw [origLoop, hy, hn]; exact ho⟩
end

/-- **`+inter2-collapse` returns** on a tree of shapes in normal form, at every fuel above the bound. -/
theorem inter2Collapse_ret (less : Cape) (t : I2) (h : allI NormO t) {k : Nat}
    (hk : I2.size t * hB (I2.depth t) + 1 ≤ k) : ∃ o, inter2Collapse k t less = some o := by
  obtain ⟨fx, hf, hs⟩ := fixLoop_fuel less t h hk
  obtain ⟨o, ho⟩ := orig_some less t fx hs.symm
  exact ⟨o, by unfold inter2Collapse; rw [hf]; exact ho⟩

end Formalization.SkaModel.Total

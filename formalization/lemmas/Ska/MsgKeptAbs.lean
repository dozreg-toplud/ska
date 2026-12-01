import lemmas.Ska.ShapeColKept

/-! # `+msg-need-ord-kept` is idempotent and absorbs (track M2, 2026-12-01)

The two clauses `msgSelf` and `msgAbs` of `Hyp` (`Ska/SccLoop.lean`) for the join that `member` of
`+compile-scc-in` uses since 2a5b618, `+msg-need-ord-kept` (`msgOrdKept`, `Ska/ShapeColKept.lean`;
they existed for `+msg-need-ord` only: `msgOrd_self`, `msgOrd_abs`):

* `kept_self`: `(kept n n) = n` (the first test of the arm);
* **`kept_abs`**: `(kept n (kept n p)) = (kept n p)`, for EVERY new shape, entry and cape (no
  `Canon` premise).  So an entry that came out of a join with `need-new` is a fixed point of the
  join with the same `need-new`: the final pass, which finds the `need-new` of the last sweep,
  leaves it (`finalStill_of`, `Ska/TabModel.lean`).

On the way: `kept_none_old` (`(kept n [%none ~])` is `(msg-need-ord [%none ~] n)` for `n` not
`[%none ~]`), `kept_leaf` (with a new shape `%none` or `%this` the kept join is `+msg-need-ord`),
`kept_msgNone` (`msgNone n` is a fixed point of the join with `n`), `kept_eq_none'` (a kept join
that is `[%none ~]`: the new shape collapses to it), `kept_none_atom` (under a cape that is no cell
only `[%none ~]` with itself). -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

/-- **`msgSelf`**: the first test of `+msg-need-ord-kept`. -/
theorem kept_self (n : NeedOrd) (c : Cape) : msgOrdKept n n c = n := by
  rw [msgOrdKept.eq_def, if_pos rfl]

theorem kept_pp {a b a' b' : NeedOrd} (c : Cape) (h : NeedOrd.pair a b ≠ NeedOrd.pair a' b') :
    msgOrdKept (NeedOrd.pair a b) (NeedOrd.pair a' b') c =
      consOrd (msgOrdKept a a' (capeHed c)) (msgOrdKept b b' (capeTel c)) := by
  rw [msgOrdKept.eq_def, if_neg h]

theorem kept_pb (a b h t : NeedOrd) (c : Cape) :
    msgOrdKept (NeedOrd.pair a b) (NeedOrd.both h t) c =
      NeedOrd.both (msgOrdKept a h (capeHed c)) (msgOrdKept b t (capeTel c)) := by
  rw [msgOrdKept.eq_def, if_neg (by simp)]

theorem kept_bp (h t a b : NeedOrd) (c : Cape) :
    msgOrdKept (NeedOrd.both h t) (NeedOrd.pair a b) c =
      NeedOrd.both (msgOrdKept h a (capeHed c)) (msgOrdKept t b (capeTel c)) := by
  rw [msgOrdKept.eq_def, if_neg (by simp)]

theorem kept_bb (h t h' t' : NeedOrd) (c : Cape) :
    msgOrdKept (NeedOrd.both h t) (NeedOrd.both h' t') c =
      NeedOrd.both (msgOrdKept h h' (capeHed c)) (msgOrdKept t t' (capeTel c)) := by
  by_cases e : NeedOrd.both h t = NeedOrd.both h' t'
  · cases e
    rw [kept_self, kept_self, kept_self]
  · rw [msgOrdKept.eq_def, if_neg e]

/-- With a new shape `%none` or `%this` the kept join is `+msg-need-ord`. -/
theorem kept_leaf (s p : NeedOrd) (c : Cape) (hs : s = NeedOrd.none ∨ s = NeedOrd.this) :
    msgOrdKept s p c = msgOrd s p c := by
  by_cases e : s = p
  · subst e; rw [kept_self, msgOrd_self]
  · rw [msgOrdKept.eq_def, if_neg e]
    rcases hs with rfl | rfl <;> cases p <;> first | rfl | exact absurd rfl e | simp [msgOrd]

/-- On an entry `[%none ~]` the kept join is `+msg-need-ord` with it. -/
theorem kept_none_old (n : NeedOrd) (c : Cape) : msgOrdKept n NeedOrd.none c = msgOrd n NeedOrd.none c := by
  by_cases e : n = NeedOrd.none
  · subst e; rw [kept_self, msgOrd_self]
  · rw [msgOrdKept.eq_def, if_neg e]

/-- `(msg-need-ord d [%none ~])` at a cell or a `%both` is `msgNone d`. -/
theorem msgOrd_none_msgNone (d : NeedOrd) (c : Cape) : msgOrd d NeedOrd.none c = msgNone d c := by
  cases d with
  | none => rw [msgOrd_self]; rfl
  | this => simp [msgOrd, msgNone]
  | pair p q =>
    rw [msgOrd_none_r _ _ (by simp) (by simp)]
    cases c <;> simp [msgOne, msgNone, ordHed, ordTel]
  | both h t =>
    rw [msgOrd_none_r _ _ (by simp) (by simp)]
    cases c <;> simp [msgOne, msgNone, ordHed, ordTel]

theorem consOrd_eq_none {a b : NeedOrd} (h : consOrd a b = NeedOrd.none) : a = NeedOrd.none ∧ b = NeedOrd.none := by
  unfold consOrd at h
  split at h
  · assumption
  · cases h

theorem capeHed_atom {c : Cape} (hc : ∀ x y, c ≠ Cape.cell x y) : ∀ x y, capeHed c ≠ Cape.cell x y := by
  cases c with
  | cell x y => exact absurd rfl (hc x y)
  | _ => exact hc

theorem capeTel_atom {c : Cape} (hc : ∀ x y, c ≠ Cape.cell x y) : ∀ x y, capeTel c ≠ Cape.cell x y := by
  cases c with
  | cell x y => exact absurd rfl (hc x y)
  | _ => exact hc

/-- Under a cape that is no cell, a kept join is `[%none ~]` only on `[%none ~]` and `[%none ~]`. -/
theorem kept_none_atom : ∀ (n p : NeedOrd) (c : Cape), (∀ x y, c ≠ Cape.cell x y) →
    msgOrdKept n p c = NeedOrd.none → n = NeedOrd.none ∧ p = NeedOrd.none := by
  intro n
  induction n with
  | none =>
    intro p c hc h
    rw [kept_leaf _ _ _ (Or.inl rfl)] at h
    cases p with
    | none => exact ⟨rfl, rfl⟩
    | this => simp [msgOrd] at h
    | pair a b => rw [msgOrd_none_l _ _ (by simp) (by simp), msgOne_atom _ _ _ hc] at h; cases h
    | both a b => rw [msgOrd_none_l _ _ (by simp) (by simp), msgOne_atom _ _ _ hc] at h; cases h
  | this =>
    intro p c hc h
    rw [kept_leaf _ _ _ (Or.inr rfl)] at h
    cases p with
    | none => simp [msgOrd] at h
    | this => rw [msgOrd_self] at h; cases h
    | pair a b => rw [msgOrd_this_l _ _ (by simp) (by simp), msgOne_atom _ _ _ hc] at h; cases h
    | both a b => rw [msgOrd_this_l _ _ (by simp) (by simp), msgOne_atom _ _ _ hc] at h; cases h
  | pair a b iha ihb =>
    intro p c hc h
    cases p with
    | none =>
      rw [kept_none_old, msgOrd_none_r _ _ (by simp) (by simp), msgOne_atom _ _ _ hc] at h; cases h
    | this => rw [kept_this] at h; cases h
    | pair a' b' =>
      by_cases e : NeedOrd.pair a b = NeedOrd.pair a' b'
      · rw [← e, kept_self] at h; cases h
      · rw [kept_pp c e] at h
        obtain ⟨h1, h2⟩ := consOrd_eq_none h
        obtain ⟨rfl, rfl⟩ := iha a' _ (capeHed_atom hc) h1
        obtain ⟨rfl, rfl⟩ := ihb b' _ (capeTel_atom hc) h2
        exact absurd rfl e
    | both h' t' => rw [kept_pb] at h; cases h
  | both a b _ _ =>
    intro p c hc h
    cases p with
    | none =>
      rw [kept_none_old, msgOrd_none_r _ _ (by simp) (by simp), msgOne_atom _ _ _ hc] at h; cases h
    | this => rw [kept_this] at h; cases h
    | pair a' b' => rw [kept_bp] at h; cases h
    | both h' t' => rw [kept_bb] at h; cases h

/-- **A kept join that is `[%none ~]`**: the new shape collapses to `[%none ~]` under the cape. -/
theorem kept_eq_none' : ∀ (n p : NeedOrd) (c : Cape), msgOrdKept n p c = NeedOrd.none → msgNone n c = NeedOrd.none := by
  intro n
  induction n with
  | none => intro p c _; rfl
  | this =>
    intro p c h
    rw [kept_leaf _ _ _ (Or.inr rfl)] at h
    exact msgOrd_eq_none _ _ _ h
  | pair a b iha ihb =>
    intro p c h
    cases p with
    | none => rw [kept_none_old] at h; exact msgOrd_eq_none _ _ _ h
    | this => rw [kept_this] at h; cases h
    | pair a' b' =>
      by_cases e : NeedOrd.pair a b = NeedOrd.pair a' b'
      · rw [← e, kept_self] at h; cases h
      · cases c with
        | cell lh lt =>
          rw [kept_pp _ e] at h
          obtain ⟨h1, h2⟩ := consOrd_eq_none h
          have e1 := iha a' lh h1
          have e2 := ihb b' lt h2
          simp [msgNone, e1, e2, consOrd, msgCap_none]
        | yes => exact absurd (kept_none_atom _ _ Cape.yes (by simp) h).1 (by simp)
        | no => exact absurd (kept_none_atom _ _ Cape.no (by simp) h).1 (by simp)
    | both h' t' => rw [kept_pb] at h; cases h
  | both a b _ _ =>
    intro p c h
    cases p with
    | none => rw [kept_none_old] at h; exact msgOrd_eq_none _ _ _ h
    | this => rw [kept_this] at h; cases h
    | pair a' b' => rw [kept_bp] at h; cases h
    | both h' t' => rw [kept_bb] at h; cases h

/-- **`msgNone d` is a fixed point of the kept join with `d`.** -/
theorem kept_msgNone : ∀ (d : NeedOrd) (c : Cape), msgOrdKept d (msgNone d c) c = msgNone d c := by
  intro d
  induction d with
  | none => intro c; exact kept_self _ _
  | this => intro c; exact kept_self _ _
  | pair p q ihp ihq =>
    intro c
    cases c with
    | cell lh lt =>
      show msgOrdKept _ (msgCap (consOrd (msgNone p lh) (msgNone q lt))) _ = msgCap (consOrd (msgNone p lh) (msgNone q lt))
      rcases msgCap_or (consOrd (msgNone p lh) (msgNone q lt)) with e | e <;> rw [e]
      · exact kept_this _ _
      · by_cases hn : msgNone p lh = NeedOrd.none ∧ msgNone q lt = NeedOrd.none
        · have hm : msgNone (NeedOrd.pair p q) (Cape.cell lh lt) = NeedOrd.none := by
            simp [msgNone, hn.1, hn.2, consOrd, msgCap_none]
          have hc : consOrd (msgNone p lh) (msgNone q lt) = NeedOrd.none := by simp [consOrd, hn.1, hn.2]
          rw [hc, kept_none_old, msgOrd_none_msgNone, hm]
        · rw [consOrd_pair hn]
          by_cases e' : NeedOrd.pair p q = NeedOrd.pair (msgNone p lh) (msgNone q lt)
          · rw [← e', kept_self]
          · rw [kept_pp _ e']
            show consOrd (msgOrdKept p (msgNone p lh) lh) (msgOrdKept q (msgNone q lt) lt) = _
            rw [ihp, ihq, consOrd_pair hn]
    | yes => exact kept_this _ _
    | no => exact kept_this _ _
  | both h t ihh iht =>
    intro c
    cases c with
    | cell lh lt =>
      show msgOrdKept _ (msgCap (NeedOrd.both (msgNone h lh) (msgNone t lt))) _ = msgCap (NeedOrd.both (msgNone h lh) (msgNone t lt))
      rcases msgCap_or (NeedOrd.both (msgNone h lh) (msgNone t lt)) with e | e <;> rw [e]
      · exact kept_this _ _
      · rw [kept_bb]
        show NeedOrd.both (msgOrdKept h (msgNone h lh) lh) (msgOrdKept t (msgNone t lt) lt) = _
        rw [ihh, iht]
    | yes => exact kept_this _ _
    | no => exact kept_this _ _

/-- **`msgAbs`: `+msg-need-ord-kept` absorbs**, `(kept n (kept n p)) = (kept n p)`. -/
theorem kept_abs : ∀ (n p : NeedOrd) (c : Cape), msgOrdKept n (msgOrdKept n p c) c = msgOrdKept n p c := by
  intro n
  induction n with
  | none =>
    intro p c
    rw [kept_leaf _ p _ (Or.inl rfl), kept_leaf _ _ _ (Or.inl rfl), msgOrd_abs]
  | this =>
    intro p c
    rw [kept_leaf _ p _ (Or.inr rfl), kept_leaf _ _ _ (Or.inr rfl), msgOrd_abs]
  | pair a b iha ihb =>
    intro p c
    cases p with
    | none => rw [kept_none_old, msgOrd_none_msgNone, kept_msgNone]
    | this => rw [kept_this, kept_this]
    | pair a' b' =>
      by_cases e : NeedOrd.pair a b = NeedOrd.pair a' b'
      · rw [← e, kept_self, kept_self]
      · by_cases hn : msgOrdKept a a' (capeHed c) = NeedOrd.none ∧ msgOrdKept b b' (capeTel c) = NeedOrd.none
        · have hr : msgOrdKept (NeedOrd.pair a b) (NeedOrd.pair a' b') c = NeedOrd.none := by
            rw [kept_pp c e]; simp [consOrd, hn.1, hn.2]
          rw [hr, kept_none_old, msgOrd_none_msgNone]
          exact kept_eq_none' _ _ _ hr
        · rw [kept_pp c e, consOrd_pair hn]
          by_cases e' : NeedOrd.pair a b =
              NeedOrd.pair (msgOrdKept a a' (capeHed c)) (msgOrdKept b b' (capeTel c))
          · rw [← e', kept_self]
          · rw [kept_pp c e', iha, ihb, consOrd_pair hn]
    | both h t => rw [kept_pb, kept_pb, iha, ihb]
  | both a b iha ihb =>
    intro p c
    cases p with
    | none => rw [kept_none_old, msgOrd_none_msgNone, kept_msgNone]
    | this => rw [kept_this, kept_this]
    | pair a' b' => rw [kept_bp, kept_bb, iha, ihb]
    | both h t => rw [kept_bb, kept_bb, iha, ihb]

end Comp
end SkaModel
end Formalization

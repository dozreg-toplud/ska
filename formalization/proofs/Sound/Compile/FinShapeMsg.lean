import proofs.Sound.Compile.FinEnvPure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (MSG-REFL) and (MSG-IDEM): `+msg-need-ord-kept` at the fixed point of the sweeps

The sweep loop of `+compile-scc-in` keeps for a member the shape `(msg-need-ord-kept new old less)` of its new
shape with its previous one.  The final pass computes the shape once more and takes the same MSG with what the
last sweep left.  Two facts of `msgOrdKept` alone make that MSG the shape of the sweeps again:

* **(MSG-REFL)** `msgKept_refl`: `msgOrdKept s s less = some s` (the first line of the arm);
* **(MSG-IDEM)** `msgKept_idem`: `msgOrdKept s p less = some np → msgOrdKept s np less = some np`.

No hypothesis on the shapes: (MSG-IDEM) holds of every `s`, `p` and `less`, normalized or not, with or without
`%lax` (a `%lax` on either side that is not the whole of both is the crash, so the hypothesis is false there).

The proof goes by the cases of the arm.  Where one side is `%none` or `%this` the answer is `msgNone` of the
other (capped by `split-max`), which `msgNone` leaves as it is (`msgNone_idem`) and which the member's shape
meets to itself (`kept_msgNone`).  The one case that is not by parts: two cells whose MSG is `[%none ~]`
(`kept_none`: then `less` is a cell and `msgNone` of the new shape is `[%none ~]`).
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-! ## The small equations -/

theorem msgCap_cases (x : NeedOrd) : msgCap x = NeedOrd.this ∨ msgCap x = x := by
  unfold msgCap
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem consOrd_none {a b : NeedOrd} (h : consOrd a b = NeedOrd.none) : a = NeedOrd.none ∧ b = NeedOrd.none := by
  unfold consOrd at h
  split at h
  · assumption
  · cases h

theorem msgNone_pair_cell (p q : NeedOrd) (lh lt : Cape) :
    msgNone (NeedOrd.pair p q) (Cape.cell lh lt) = msgCap (consOrd (msgNone p lh) (msgNone q lt)) := by
  simp [msgNone]

theorem msgNone_both_cell (h t : NeedOrd) (lh lt : Cape) :
    msgNone (NeedOrd.both h t) (Cape.cell lh lt) = msgCap (NeedOrd.both (msgNone h lh) (msgNone t lt)) := by
  simp [msgNone]

theorem msgOne_none_pair (p q : NeedOrd) (c : Cape) :
    msgOne NeedOrd.none (NeedOrd.pair p q) c = msgNone (NeedOrd.pair p q) c := by
  cases c <;> simp [msgOne, msgNone, ordHed, ordTel]

theorem msgOne_none_both (h t : NeedOrd) (c : Cape) :
    msgOne NeedOrd.none (NeedOrd.both h t) c = msgNone (NeedOrd.both h t) c := by
  cases c <;> simp [msgOne, msgNone, ordHed, ordTel]

theorem msgOne_this_pair (p q : NeedOrd) (lh lt : Cape) :
    msgOne NeedOrd.this (NeedOrd.pair p q) (Cape.cell lh lt) =
      msgCap (NeedOrd.both (msgNone p lh) (msgNone q lt)) := by
  simp [msgOne, ordHed, ordTel]

theorem msgOne_this_both (h t : NeedOrd) (lh lt : Cape) :
    msgOne NeedOrd.this (NeedOrd.both h t) (Cape.cell lh lt) =
      msgCap (NeedOrd.both (msgNone h lh) (msgNone t lt)) := by
  simp [msgOne, ordHed, ordTel]

theorem msgOrd_none_pair (p q : NeedOrd) (c : Cape) :
    msgOrd NeedOrd.none (NeedOrd.pair p q) c = msgNone (NeedOrd.pair p q) c := by
  rw [← msgOne_none_pair]; simp [msgOrd]

theorem msgOrd_none_both (h t : NeedOrd) (c : Cape) :
    msgOrd NeedOrd.none (NeedOrd.both h t) c = msgNone (NeedOrd.both h t) c := by
  rw [← msgOne_none_both]; simp [msgOrd]

theorem msgOrd_pair_none (p q : NeedOrd) (c : Cape) :
    msgOrd (NeedOrd.pair p q) NeedOrd.none c = msgNone (NeedOrd.pair p q) c := by
  rw [← msgOne_none_pair]; simp [msgOrd]

theorem msgOrd_both_none (h t : NeedOrd) (c : Cape) :
    msgOrd (NeedOrd.both h t) NeedOrd.none c = msgNone (NeedOrd.both h t) c := by
  rw [← msgOne_none_both]; simp [msgOrd]

theorem msgOrd_this_none (c : Cape) : msgOrd NeedOrd.this NeedOrd.none c = NeedOrd.this := by
  simp [msgOrd]

theorem msgOrd_this_pair (p q : NeedOrd) (c : Cape) :
    msgOrd NeedOrd.this (NeedOrd.pair p q) c = msgOne NeedOrd.this (NeedOrd.pair p q) c := by
  simp [msgOrd]

theorem msgOrd_this_both (h t : NeedOrd) (c : Cape) :
    msgOrd NeedOrd.this (NeedOrd.both h t) c = msgOne NeedOrd.this (NeedOrd.both h t) c := by
  simp [msgOrd]

theorem bind_map_some' {α β γ : Type} {x : Option α} {y : Option β} {f : α → β → γ} {r : γ}
    (h : (x.bind fun a => y.map fun b => f a b) = some r) : ∃ a b, x = some a ∧ y = some b ∧ r = f a b := by
  cases x with
  | none => cases h
  | some a =>
    cases y with
    | none => cases h
    | some b => cases h; exact ⟨a, b, rfl, rfl, rfl⟩

/-! ## `msgNone` is idempotent -/

/-- `msgNone` leaves its own answer as it is. -/
theorem msgNone_idem : ∀ (x : NeedOrd) (c : Cape), msgNone (msgNone x c) c = msgNone x c := by
  intro x
  induction x with
  | none => intro c; simp [msgNone]
  | this => intro c; simp [msgNone]
  | lax h t _ _ => intro c; simp [msgNone]
  | pair p q ihp ihq =>
    intro c
    cases c with
    | yes => simp [msgNone]
    | no => simp [msgNone]
    | cell lh lt =>
      rw [msgNone_pair_cell]
      rcases msgCap_cases (consOrd (msgNone p lh) (msgNone q lt)) with e | e
      · rw [e]; simp [msgNone]
      · rw [e]
        by_cases hn : msgNone p lh = NeedOrd.none ∧ msgNone q lt = NeedOrd.none
        · rw [consOrd, ite_eq_left hn]; simp [msgNone]
        · have hc : consOrd (msgNone p lh) (msgNone q lt) = NeedOrd.pair (msgNone p lh) (msgNone q lt) := by
            rw [consOrd, ite_eq_right hn]
          rw [hc, msgNone_pair_cell, ihp, ihq, e]
          exact hc
  | both h t ihh iht =>
    intro c
    cases c with
    | yes => simp [msgNone]
    | no => simp [msgNone]
    | cell lh lt =>
      rw [msgNone_both_cell]
      rcases msgCap_cases (NeedOrd.both (msgNone h lh) (msgNone t lt)) with e | e
      · rw [e]; simp [msgNone]
      · rw [e, msgNone_both_cell, ihh, iht, e]

/-- `msgNone` of a cell or of a `%both` is no `%lax`. -/
theorem msgNone_pair_noLax (p q : NeedOrd) (c : Cape) (a b : NeedOrd) :
    msgNone (NeedOrd.pair p q) c ≠ NeedOrd.lax a b := by
  cases c with
  | yes => simp [msgNone]
  | no => simp [msgNone]
  | cell lh lt =>
    rw [msgNone_pair_cell]
    rcases msgCap_cases (consOrd (msgNone p lh) (msgNone q lt)) with e | e
    · rw [e]; simp
    · rw [e]; unfold consOrd; split <;> simp

theorem msgNone_both_noLax (h t : NeedOrd) (c : Cape) (a b : NeedOrd) :
    msgNone (NeedOrd.both h t) c ≠ NeedOrd.lax a b := by
  cases c with
  | yes => simp [msgNone]
  | no => simp [msgNone]
  | cell lh lt =>
    rw [msgNone_both_cell]
    rcases msgCap_cases (NeedOrd.both (msgNone h lh) (msgNone t lt)) with e | e
    · rw [e]; simp
    · rw [e]; simp

/-! ## The cases of `msgOrdKept` as equations -/

/-- **(MSG-REFL)**: a shape met with itself is itself. -/
theorem msgKept_refl (s : NeedOrd) (c : Cape) : msgOrdKept s s c = some s := by
  rw [msgOrdKept.eq_def, ite_eq_left rfl]

theorem kept_this {s : NeedOrd} (c : Cape) (hl : ∀ a b, s ≠ NeedOrd.lax a b) :
    msgOrdKept s NeedOrd.this c = some NeedOrd.this := by
  by_cases e : s = NeedOrd.this
  · subst e; exact msgKept_refl _ _
  · rw [msgOrdKept.eq_def, ite_eq_right e]
    cases s with
    | this => exact absurd rfl e
    | lax a b => exact absurd rfl (hl a b)
    | none => rfl
    | pair p q => rfl
    | both h t => rfl

theorem kept_none_r {s : NeedOrd} (c : Cape) (hn : s ≠ NeedOrd.none) (hl : ∀ a b, s ≠ NeedOrd.lax a b) :
    msgOrdKept s NeedOrd.none c = some (msgOrd s NeedOrd.none c) := by
  rw [msgOrdKept.eq_def, ite_eq_right hn]
  cases s with
  | none => exact absurd rfl hn
  | lax a b => exact absurd rfl (hl a b)
  | this => rfl
  | pair p q => rfl
  | both h t => rfl

theorem kept_none_pair (p q : NeedOrd) (c : Cape) :
    msgOrdKept NeedOrd.none (NeedOrd.pair p q) c = some (msgNone (NeedOrd.pair p q) c) := by
  rw [msgOrdKept.eq_def, ite_eq_right (by simp), ← msgOrd_none_pair]

theorem kept_none_both (h t : NeedOrd) (c : Cape) :
    msgOrdKept NeedOrd.none (NeedOrd.both h t) c = some (msgNone (NeedOrd.both h t) c) := by
  rw [msgOrdKept.eq_def, ite_eq_right (by simp), ← msgOrd_none_both]

theorem kept_this_both (h t : NeedOrd) (c : Cape) :
    msgOrdKept NeedOrd.this (NeedOrd.both h t) c = some (msgOne NeedOrd.this (NeedOrd.both h t) c) := by
  rw [msgOrdKept.eq_def, ite_eq_right (by simp), ← msgOrd_this_both]

/-- Two `%both`s (or a `%both` against one that the parts already answer) meet by parts. -/
theorem fix_bb {h t a b : NeedOrd} {c : Cape} (ha : msgOrdKept h a (capeHed c) = some a)
    (hb : msgOrdKept t b (capeTel c) = some b) :
    msgOrdKept (NeedOrd.both h t) (NeedOrd.both a b) c = some (NeedOrd.both a b) := by
  by_cases e : NeedOrd.both h t = NeedOrd.both a b
  · rw [← e]; exact msgKept_refl _ _
  · rw [msgOrdKept.eq_def, ite_eq_right e]
    show ((msgOrdKept h a (capeHed c)).bind fun x => (msgOrdKept t b (capeTel c)).map fun y => NeedOrd.both x y) = _
    rw [ha, hb]; rfl

theorem fix_pb {h t a b : NeedOrd} {c : Cape} (ha : msgOrdKept h a (capeHed c) = some a)
    (hb : msgOrdKept t b (capeTel c) = some b) :
    msgOrdKept (NeedOrd.pair h t) (NeedOrd.both a b) c = some (NeedOrd.both a b) := by
  rw [msgOrdKept.eq_def, ite_eq_right (by simp)]
  show ((msgOrdKept h a (capeHed c)).bind fun x => (msgOrdKept t b (capeTel c)).map fun y => NeedOrd.both x y) = _
  rw [ha, hb]; rfl

theorem fix_pp {h t a b : NeedOrd} {c : Cape} (ha : msgOrdKept h a (capeHed c) = some a)
    (hb : msgOrdKept t b (capeTel c) = some b) (hn : ¬ (a = NeedOrd.none ∧ b = NeedOrd.none)) :
    msgOrdKept (NeedOrd.pair h t) (NeedOrd.pair a b) c = some (NeedOrd.pair a b) := by
  by_cases e : NeedOrd.pair h t = NeedOrd.pair a b
  · rw [← e]; exact msgKept_refl _ _
  · rw [msgOrdKept.eq_def, ite_eq_right e]
    show ((msgOrdKept h a (capeHed c)).bind fun x => (msgOrdKept t b (capeTel c)).map fun y => consOrd x y) = _
    rw [ha, hb]
    show some (consOrd a b) = _
    rw [consOrd, ite_eq_right hn]

/-! ## A shape against its own `msgNone` -/

/-- **A shape met with its `msgNone` gives that `msgNone`.** -/
theorem kept_msgNone : ∀ (x : NeedOrd) (c : Cape), msgOrdKept x (msgNone x c) c = some (msgNone x c) := by
  intro x
  induction x with
  | none => intro c; simp only [msgNone]; exact msgKept_refl _ _
  | this => intro c; simp only [msgNone]; exact msgKept_refl _ _
  | lax h t _ _ => intro c; simp only [msgNone]; exact msgKept_refl _ _
  | pair p q ihp ihq =>
    intro c
    cases c with
    | yes => simp only [msgNone]; exact kept_this _ (by simp)
    | no => simp only [msgNone]; exact kept_this _ (by simp)
    | cell lh lt =>
      have hm := msgNone_pair_cell p q lh lt
      rcases msgCap_cases (consOrd (msgNone p lh) (msgNone q lt)) with e | e
      · rw [hm, e]; exact kept_this _ (by simp)
      · by_cases hn : msgNone p lh = NeedOrd.none ∧ msgNone q lt = NeedOrd.none
        · have hc : msgNone (NeedOrd.pair p q) (Cape.cell lh lt) = NeedOrd.none := by
            rw [hm, e, consOrd, ite_eq_left hn]
          rw [hc, kept_none_r _ (by simp) (by simp), msgOrd_pair_none, hc]
        · have hc : msgNone (NeedOrd.pair p q) (Cape.cell lh lt) = NeedOrd.pair (msgNone p lh) (msgNone q lt) := by
            rw [hm, e, consOrd, ite_eq_right hn]
          rw [hc]
          exact fix_pp (c := Cape.cell lh lt) (ihp lh) (ihq lt) hn
  | both h t ihh iht =>
    intro c
    cases c with
    | yes => simp only [msgNone]; exact kept_this _ (by simp)
    | no => simp only [msgNone]; exact kept_this _ (by simp)
    | cell lh lt =>
      rw [msgNone_both_cell]
      rcases msgCap_cases (NeedOrd.both (msgNone h lh) (msgNone t lt)) with e | e
      · rw [e]; exact kept_this _ (by simp)
      · rw [e]; exact fix_bb (c := Cape.cell lh lt) (ihh lh) (iht lt)

/-- `[%none ~]` met with a fixed point of `msgNone` that is no `%lax` gives it. -/
theorem kept_none_fix {y : NeedOrd} {c : Cape} (hy : msgNone y c = y) (hl : ∀ a b, y ≠ NeedOrd.lax a b) :
    msgOrdKept NeedOrd.none y c = some y := by
  cases y with
  | none => exact msgKept_refl _ _
  | this => exact kept_this _ (by simp)
  | lax a b => exact absurd rfl (hl a b)
  | pair p q => rw [kept_none_pair, hy]
  | both h t => rw [kept_none_both, hy]

/-- `[%this ~]` met with its own answer against a cell or a `%both`. -/
theorem kept_this_one (l r : NeedOrd) (lh lt : Cape) (hl : msgNone l lh = l) (hr : msgNone r lt = r) :
    msgOrdKept NeedOrd.this (msgCap (NeedOrd.both l r)) (Cape.cell lh lt) = some (msgCap (NeedOrd.both l r)) := by
  rcases msgCap_cases (NeedOrd.both l r) with e | e
  · rw [e]; exact msgKept_refl _ _
  · rw [e, kept_this_both, msgOne_this_both, hl, hr, e]

/-! ## Two cells whose MSG is `[%none ~]` -/

theorem capeHed_cell {c a b : Cape} (h : capeHed c = Cape.cell a b) : ∃ lh lt, c = Cape.cell lh lt := by
  cases c with
  | yes => cases h
  | no => cases h
  | cell lh lt => exact ⟨lh, lt, rfl⟩

theorem capeTel_cell {c a b : Cape} (h : capeTel c = Cape.cell a b) : ∃ lh lt, c = Cape.cell lh lt := by
  cases c with
  | yes => cases h
  | no => cases h
  | cell lh lt => exact ⟨lh, lt, rfl⟩

theorem msgNone_none_of {x : NeedOrd} {c : Cape} (h : msgNone x c = NeedOrd.none) (hx : ∃ p q, x = NeedOrd.pair p q ∨ x = NeedOrd.both p q) :
    ∃ lh lt, c = Cape.cell lh lt := by
  obtain ⟨p, q, rfl | rfl⟩ := hx
  · cases c with
    | yes => simp [msgNone] at h
    | no => simp [msgNone] at h
    | cell lh lt => exact ⟨lh, lt, rfl⟩
  · cases c with
    | yes => simp [msgNone] at h
    | no => simp [msgNone] at h
    | cell lh lt => exact ⟨lh, lt, rfl⟩

/-- **Where two different shapes meet to `[%none ~]`**, `less` is a cell and `msgNone` of the new shape is
`[%none ~]` (not normalized shapes only: a cell of two `%none`s somewhere). -/
theorem kept_none : ∀ (s p : NeedOrd) (c : Cape), msgOrdKept s p c = some NeedOrd.none → s ≠ p →
    msgNone s c = NeedOrd.none ∧ ∃ lh lt, c = Cape.cell lh lt := by
  intro s
  induction s with
  | none =>
    intro p c h hne
    rw [msgOrdKept.eq_def, ite_eq_right hne] at h
    cases p with
    | none => exact absurd rfl hne
    | this => cases h
    | lax a b => cases h
    | pair p q =>
      have h' : msgOrd NeedOrd.none (NeedOrd.pair p q) c = NeedOrd.none := Option.some.inj h
      rw [msgOrd_none_pair] at h'
      exact ⟨by simp [msgNone], msgNone_none_of h' ⟨p, q, Or.inl rfl⟩⟩
    | both p q =>
      have h' : msgOrd NeedOrd.none (NeedOrd.both p q) c = NeedOrd.none := Option.some.inj h
      rw [msgOrd_none_both] at h'
      exact ⟨by simp [msgNone], msgNone_none_of h' ⟨p, q, Or.inr rfl⟩⟩
  | this =>
    intro p c h hne
    rw [msgOrdKept.eq_def, ite_eq_right hne] at h
    cases p with
    | this => exact absurd rfl hne
    | none =>
      have h' : msgOrd NeedOrd.this NeedOrd.none c = NeedOrd.none := Option.some.inj h
      rw [msgOrd_this_none] at h'; cases h'
    | lax a b => cases h
    | pair p q =>
      have h' : msgOrd NeedOrd.this (NeedOrd.pair p q) c = NeedOrd.none := Option.some.inj h
      rw [msgOrd_this_pair] at h'
      cases c with
      | yes => simp [msgOne] at h'
      | no => simp [msgOne] at h'
      | cell lh lt =>
        rw [msgOne_this_pair] at h'
        rcases msgCap_cases (NeedOrd.both (msgNone p lh) (msgNone q lt)) with e | e <;> rw [e] at h' <;> cases h'
    | both p q =>
      have h' : msgOrd NeedOrd.this (NeedOrd.both p q) c = NeedOrd.none := Option.some.inj h
      rw [msgOrd_this_both] at h'
      cases c with
      | yes => simp [msgOne] at h'
      | no => simp [msgOne] at h'
      | cell lh lt =>
        rw [msgOne_this_both] at h'
        rcases msgCap_cases (NeedOrd.both (msgNone p lh) (msgNone q lt)) with e | e <;> rw [e] at h' <;> cases h'
  | lax a b _ _ =>
    intro p c h hne
    rw [msgOrdKept.eq_def, ite_eq_right hne] at h
    cases p <;> cases h
  | pair x y ihx ihy =>
    intro p c h hne
    rw [msgOrdKept.eq_def, ite_eq_right hne] at h
    cases p with
    | this => cases h
    | lax a b => cases h
    | none =>
      have h' : msgOrd (NeedOrd.pair x y) NeedOrd.none c = NeedOrd.none := Option.some.inj h
      rw [msgOrd_pair_none] at h'
      exact ⟨h', msgNone_none_of h' ⟨x, y, Or.inl rfl⟩⟩
    | both x' y' =>
      obtain ⟨a, b, -, -, e⟩ := bind_map_some' h
      cases e
    | pair x' y' =>
      obtain ⟨a, b, ha, hb, e⟩ := bind_map_some' h
      obtain ⟨rfl, rfl⟩ := consOrd_none e.symm
      -- each half: `msgNone` of it is `%none`, and `less` is a cell where the halves differ
      have hx : msgNone x (capeHed c) = NeedOrd.none ∧ (x ≠ x' → ∃ lh lt, c = Cape.cell lh lt) := by
        by_cases e1 : x = x'
        · subst e1
          rw [msgKept_refl] at ha
          cases ha
          exact ⟨by simp [msgNone], fun h => absurd rfl h⟩
        · obtain ⟨h1, lh, lt, h2⟩ := ihx x' (capeHed c) ha e1
          exact ⟨h1, fun _ => capeHed_cell h2⟩
      have hy : msgNone y (capeTel c) = NeedOrd.none ∧ (y ≠ y' → ∃ lh lt, c = Cape.cell lh lt) := by
        by_cases e1 : y = y'
        · subst e1
          rw [msgKept_refl] at hb
          cases hb
          exact ⟨by simp [msgNone], fun h => absurd rfl h⟩
        · obtain ⟨h1, lh, lt, h2⟩ := ihy y' (capeTel c) hb e1
          exact ⟨h1, fun _ => capeTel_cell h2⟩
      have hcell : ∃ lh lt, c = Cape.cell lh lt := by
        by_cases e1 : x = x'
        · by_cases e2 : y = y'
          · subst e1; subst e2; exact absurd rfl hne
          · exact hy.2 e2
        · exact hx.2 e1
      obtain ⟨lh, lt, rfl⟩ := hcell
      refine ⟨?_, lh, lt, rfl⟩
      have h1 : msgNone x lh = NeedOrd.none := hx.1
      have h2 : msgNone y lt = NeedOrd.none := hy.1
      rw [msgNone_pair_cell, h1, h2]
      simp [consOrd, msgCap, ordRegs, splitMax]
  | both x y _ _ =>
    intro p c h hne
    rw [msgOrdKept.eq_def, ite_eq_right hne] at h
    cases p with
    | this => cases h
    | lax a b => cases h
    | none =>
      have h' : msgOrd (NeedOrd.both x y) NeedOrd.none c = NeedOrd.none := Option.some.inj h
      rw [msgOrd_both_none] at h'
      cases c with
      | yes => simp [msgNone] at h'
      | no => simp [msgNone] at h'
      | cell lh lt =>
        rw [msgNone_both_cell] at h'
        rcases msgCap_cases (NeedOrd.both (msgNone x lh) (msgNone y lt)) with e | e <;> rw [e] at h' <;> cases h'
    | both x' y' =>
      obtain ⟨a, b, -, -, e⟩ := bind_map_some' h
      cases e
    | pair x' y' =>
      obtain ⟨a, b, -, -, e⟩ := bind_map_some' h
      cases e

/-! ## (MSG-IDEM) -/

/-- **(MSG-IDEM)**: the shape that `+msg-need-ord-kept` keeps for a member is kept again when the member's new
shape comes back the same: `msgOrdKept s p less = some np → msgOrdKept s np less = some np`. -/
theorem msgKept_idem : ∀ (s p : NeedOrd) (c : Cape) (np : NeedOrd),
    msgOrdKept s p c = some np → msgOrdKept s np c = some np := by
  intro s
  induction s with
  | none =>
    intro p c np h
    by_cases e : NeedOrd.none = p
    · subst e; rw [msgKept_refl] at h; cases h; exact msgKept_refl _ _
    · rw [msgOrdKept.eq_def, ite_eq_right e] at h
      cases p with
      | none => exact absurd rfl e
      | this => cases h; exact kept_this _ (by simp)
      | lax a b => cases h
      | pair p q =>
        have h' : msgOrd NeedOrd.none (NeedOrd.pair p q) c = np := Option.some.inj h
        rw [msgOrd_none_pair] at h'
        subst h'
        exact kept_none_fix (msgNone_idem _ _) (msgNone_pair_noLax p q c)
      | both p q =>
        have h' : msgOrd NeedOrd.none (NeedOrd.both p q) c = np := Option.some.inj h
        rw [msgOrd_none_both] at h'
        subst h'
        exact kept_none_fix (msgNone_idem _ _) (msgNone_both_noLax p q c)
  | this =>
    intro p c np h
    by_cases e : NeedOrd.this = p
    · subst e; rw [msgKept_refl] at h; cases h; exact msgKept_refl _ _
    · rw [msgOrdKept.eq_def, ite_eq_right e] at h
      cases p with
      | this => exact absurd rfl e
      | none =>
        have h' : msgOrd NeedOrd.this NeedOrd.none c = np := Option.some.inj h
        rw [msgOrd_this_none] at h'
        subst h'
        exact msgKept_refl _ _
      | lax a b => cases h
      | pair p q =>
        have h' : msgOrd NeedOrd.this (NeedOrd.pair p q) c = np := Option.some.inj h
        rw [msgOrd_this_pair] at h'
        subst h'
        cases c with
        | yes => simp only [msgOne]; exact msgKept_refl _ _
        | no => simp only [msgOne]; exact msgKept_refl _ _
        | cell lh lt =>
          rw [msgOne_this_pair]
          exact kept_this_one _ _ lh lt (msgNone_idem _ _) (msgNone_idem _ _)
      | both p q =>
        have h' : msgOrd NeedOrd.this (NeedOrd.both p q) c = np := Option.some.inj h
        rw [msgOrd_this_both] at h'
        subst h'
        cases c with
        | yes => simp only [msgOne]; exact msgKept_refl _ _
        | no => simp only [msgOne]; exact msgKept_refl _ _
        | cell lh lt =>
          rw [msgOne_this_both]
          exact kept_this_one _ _ lh lt (msgNone_idem _ _) (msgNone_idem _ _)
  | lax a b _ _ =>
    intro p c np h
    by_cases e : NeedOrd.lax a b = p
    · subst e; rw [msgKept_refl] at h; cases h; exact msgKept_refl _ _
    · rw [msgOrdKept.eq_def, ite_eq_right e] at h
      cases p <;> cases h
  | pair x y ihx ihy =>
    intro p c np h
    by_cases e : NeedOrd.pair x y = p
    · subst e; rw [msgKept_refl] at h; cases h; exact msgKept_refl _ _
    · have h0 := h
      rw [msgOrdKept.eq_def, ite_eq_right e] at h
      cases p with
      | this => cases h; exact kept_this _ (by simp)
      | lax a b => cases h
      | none =>
        have h' : msgOrd (NeedOrd.pair x y) NeedOrd.none c = np := Option.some.inj h
        rw [msgOrd_pair_none] at h'
        subst h'
        exact kept_msgNone _ _
      | both x' y' =>
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some' h
        exact fix_pb (ihx _ _ _ ha) (ihy _ _ _ hb)
      | pair x' y' =>
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some' h
        by_cases hn : a = NeedOrd.none ∧ b = NeedOrd.none
        · have hc : consOrd a b = NeedOrd.none := by rw [consOrd, ite_eq_left hn]
          rw [hc] at h0 ⊢
          obtain ⟨h1, -⟩ := kept_none _ _ _ h0 e
          rw [kept_none_r _ (by simp) (by simp), msgOrd_pair_none, h1]
        · have hc : consOrd a b = NeedOrd.pair a b := by rw [consOrd, ite_eq_right hn]
          rw [hc]
          exact fix_pp (ihx _ _ _ ha) (ihy _ _ _ hb) hn
  | both x y ihx ihy =>
    intro p c np h
    by_cases e : NeedOrd.both x y = p
    · subst e; rw [msgKept_refl] at h; cases h; exact msgKept_refl _ _
    · rw [msgOrdKept.eq_def, ite_eq_right e] at h
      cases p with
      | this => cases h; exact kept_this _ (by simp)
      | lax a b => cases h
      | none =>
        have h' : msgOrd (NeedOrd.both x y) NeedOrd.none c = np := Option.some.inj h
        rw [msgOrd_both_none] at h'
        subst h'
        exact kept_msgNone _ _
      | both x' y' =>
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some' h
        exact fix_bb (ihx _ _ _ ha) (ihy _ _ _ hb)
      | pair x' y' =>
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some' h
        exact fix_bb (ihx _ _ _ ha) (ihy _ _ _ hb)

end Drv
end Formalization.SkaModel.RunSpec

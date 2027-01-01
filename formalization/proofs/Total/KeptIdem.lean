import proofs.Total.HeldKept

/-!
# The shape the sweeps left is kept by the final pass: (MSG-IDEM) with a lore and with `+held-out`

`member` of `+compile-scc-in` stores, for a function that has a shape `p` already and whose compile finds the shape
`s`, the shape `(held-out (msg-need-ord-kept s p lor) fre)`.  The final pass compiles every member once more, in
the environment the sweeps left, finds the same `s` and takes the same two arms with the stored shape.  The
callers were compiled against the stored shape, so the final pass must get it again:

**`keptH_idem`**: `msgOrdKept s p lor = some k → heldOut k fre = some np →
∃ k', msgOrdKept s np lor = some k' ∧ heldOut k' fre = some np`, for strictly normal `s`, `p` that have no `%both`
where `fre` is a cell (`HeldFree`: every shape a compile finds and every stored shape is one, `SweepEnds.lean`).
The lore and `fre` are arbitrary capes.

Its two parts:

* where `fre` is an atom `+held-out` is the identity, and the statement is master's (MSG-IDEM), `kept_idem`, here
  for a lore (`+msg-need-ord` cuts a one-branch split by what the call sites hold, `msgCapL`);
* under a cell of `fre` both shapes are `%none`, `%this` or a cell.  A `%both` comes out of the kept meet there
  only from `%this` against a cell, as the `%both` of the `msgNone` of the halves; `+held-out` makes the cell of
  their `+full-ord`s, and `%this` against that cell gives the `%both` of the same halves again, because
  `+full-ord` of a fixed point of `msgNone` is one (`msgNone_fullOrd`) and `+full-ord` leaves its own answer as
  it is (`fullOrd_idem`).

Before the proof the statement was searched for a counterexample on every pair of strictly normal shapes of depth
2 under every lore and `fre` of depth 2, and on random deeper ones, with no hypothesis on the shapes but "strictly
normal" (`K/sp/hs/tools/kidem*.py`): none.  A stronger form, without "`s` is the shape the compile found again",
is false: `+held-out` does not commute with the kept meet.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-! ## The cases of `msgOrdKept` as equations -/

/-- **(MSG-REFL)**: a shape met with itself is itself. -/
theorem kept_refl (s : NeedOrd) (l : Lore) : msgOrdKept s s l = some s := by
  rw [msgOrdKept.eq_def, ite_eq_left rfl]

theorem kept_this {s : NeedOrd} (l : Lore) (hl : NoLaxO s) : msgOrdKept s NeedOrd.this l = some NeedOrd.this := by
  by_cases e : s = NeedOrd.this
  · subst e; exact kept_refl _ _
  · rw [msgOrdKept.eq_def, ite_eq_right e]
    cases s with
    | this => exact absurd rfl e
    | lax a b => simp only [NoLaxO] at hl
    | none => rfl
    | pair p q => rfl
    | both h t => rfl

theorem kept_none_r {s : NeedOrd} (l : Lore) (hs : SNormO s) :
    msgOrdKept s NeedOrd.none l = some (msgNone s l) := by
  by_cases e : s = NeedOrd.none
  · subst e; rw [kept_refl]; simp [msgNone]
  · rw [msgOrdKept.eq_def, ite_eq_right e]
    cases s with
    | none => exact absurd rfl e
    | lax a b => simp only [SNormO] at hs
    | this => show some (msgOrd NeedOrd.this NeedOrd.none l) = _; rw [msgOrd_none_r _ hs l]
    | pair p q => show some (msgOrd (NeedOrd.pair p q) NeedOrd.none l) = _; rw [msgOrd_none_r _ hs l]
    | both h t => show some (msgOrd (NeedOrd.both h t) NeedOrd.none l) = _; rw [msgOrd_none_r _ hs l]

theorem kept_none_l {o : NeedOrd} (l : Lore) (ho : SNormO o) :
    msgOrdKept NeedOrd.none o l = some (msgNone o l) := by
  by_cases e : NeedOrd.none = o
  · subst e; rw [kept_refl]; simp [msgNone]
  · rw [msgOrdKept.eq_def, ite_eq_right e]
    cases o with
    | none => exact absurd rfl e
    | lax a b => simp only [SNormO] at ho
    | this => show some NeedOrd.this = _; simp [msgNone]
    | pair p q => show some (msgOrd NeedOrd.none (NeedOrd.pair p q) l) = _; rw [msgOrd_none_l _ ho l]
    | both h t => show some (msgOrd NeedOrd.none (NeedOrd.both h t) l) = _; rw [msgOrd_none_l _ ho l]

theorem kept_this_cel {o : NeedOrd} (l : Lore) (hc : CelO o) :
    msgOrdKept NeedOrd.this o l = some (msgOne NeedOrd.this o l) := by
  cases o with
  | none => simp only [CelO] at hc
  | this => simp only [CelO] at hc
  | lax a b => simp only [CelO] at hc
  | pair p q =>
    rw [msgOrdKept.eq_def, ite_eq_right (by simp)]
    show some (msgOrd NeedOrd.this (NeedOrd.pair p q) l) = _
    rw [msgOrd_this_l _ hc l]
  | both h t =>
    rw [msgOrdKept.eq_def, ite_eq_right (by simp)]
    show some (msgOrd NeedOrd.this (NeedOrd.both h t) l) = _
    rw [msgOrd_this_l _ hc l]

/-- Two `%both`s meet by parts. -/
theorem kept_bb_of {h t a b x y : NeedOrd} {l : Lore} (ha : msgOrdKept h a l.hed = some x)
    (hb : msgOrdKept t b l.tel = some y) (e : NeedOrd.both h t ≠ NeedOrd.both a b) :
    msgOrdKept (NeedOrd.both h t) (NeedOrd.both a b) l = some (NeedOrd.both x y) := by
  rw [msgOrdKept.eq_def, ite_eq_right e]
  show ((msgOrdKept h a l.hed).bind fun x => (msgOrdKept t b l.tel).map fun y => NeedOrd.both x y) = _
  rw [ha, hb]; rfl

theorem fix_bb {h t a b : NeedOrd} {l : Lore} (ha : msgOrdKept h a l.hed = some a)
    (hb : msgOrdKept t b l.tel = some b) :
    msgOrdKept (NeedOrd.both h t) (NeedOrd.both a b) l = some (NeedOrd.both a b) := by
  by_cases e : NeedOrd.both h t = NeedOrd.both a b
  · rw [← e]; exact kept_refl _ _
  · exact kept_bb_of ha hb e

theorem fix_pb {h t a b : NeedOrd} {l : Lore} (ha : msgOrdKept h a l.hed = some a)
    (hb : msgOrdKept t b l.tel = some b) :
    msgOrdKept (NeedOrd.pair h t) (NeedOrd.both a b) l = some (NeedOrd.both a b) := by
  rw [msgOrdKept.eq_def, ite_eq_right (by simp)]
  show ((msgOrdKept h a l.hed).bind fun x => (msgOrdKept t b l.tel).map fun y => NeedOrd.both x y) = _
  rw [ha, hb]; rfl

/-- Two different cells meet by parts. -/
theorem kept_pp_of {h t a b x y : NeedOrd} {l : Lore} (ha : msgOrdKept h a l.hed = some x)
    (hb : msgOrdKept t b l.tel = some y) (e : NeedOrd.pair h t ≠ NeedOrd.pair a b) :
    msgOrdKept (NeedOrd.pair h t) (NeedOrd.pair a b) l = some (consOrd x y) := by
  rw [msgOrdKept.eq_def, ite_eq_right e]
  show ((msgOrdKept h a l.hed).bind fun x => (msgOrdKept t b l.tel).map fun y => consOrd x y) = _
  rw [ha, hb]; rfl

theorem fix_pp {h t a b : NeedOrd} {l : Lore} (ha : msgOrdKept h a l.hed = some a)
    (hb : msgOrdKept t b l.tel = some b) (hn : ¬ (a = NeedOrd.none ∧ b = NeedOrd.none)) :
    msgOrdKept (NeedOrd.pair h t) (NeedOrd.pair a b) l = some (NeedOrd.pair a b) := by
  by_cases e : NeedOrd.pair h t = NeedOrd.pair a b
  · rw [← e]; exact kept_refl _ _
  · rw [kept_pp_of ha hb e, consOrd_pair hn]

/-! ## `msgNone`, `msgOne` and the cut of a one-branch split -/

/-- Where the cut leaves a cell or a `%both` as it is, the call sites hold the parts, and it leaves every shape. -/
theorem msgCapL_id {l : Lore} {x : NeedOrd} (h : msgCapL l x = x) (hx : CelO x) (y : NeedOrd) : msgCapL l y = y := by
  by_cases hc : capeAtom l.hel = true
  · cases x with
    | none => simp only [CelO] at hx
    | this => simp only [CelO] at hx
    | lax a b => simp only [CelO] at hx
    | pair p q => simp [msgCapL, hc] at h
    | both p q => simp [msgCapL, hc] at h
  · simp [msgCapL, hc]

theorem msgOne_this_flat {l : Lore} (d : NeedOrd) (h : l.flat = true) : msgOne NeedOrd.this d l = NeedOrd.this := by
  simp [msgOne, h]

theorem msgOne_this_split {l : Lore} (d : NeedOrd) (h : l.flat = false) :
    msgOne NeedOrd.this d l =
      msgCapL l (NeedOrd.both (msgNone (ordHed d) l.hed) (msgNone (ordTel d) l.tel)) := by
  simp [msgOne, h]

/-- `msgNone` leaves its own answer as it is. -/
theorem msgNone_idem : ∀ (x : NeedOrd) (l : Lore), msgNone (msgNone x l) l = msgNone x l := by
  intro x
  induction x with
  | none => intro l; simp [msgNone]
  | this => intro l; simp [msgNone]
  | lax h t _ _ => intro l; simp [msgNone]
  | pair p q ihp ihq =>
    intro l
    cases hf : l.flat with
    | true => rw [msgNone_pair_flat p q hf]; simp [msgNone]
    | false =>
      rw [msgNone_pair_split p q hf]
      rcases msgCapL_cases l (consOrd (msgNone p l.hed) (msgNone q l.tel)) with e | e
      · rw [e]; simp [msgNone]
      · rw [e]
        by_cases hn : msgNone p l.hed = NeedOrd.none ∧ msgNone q l.tel = NeedOrd.none
        · rw [consOrd, ite_eq_left hn]; simp [msgNone]
        · have hc := consOrd_pair hn
          rw [hc, msgNone_pair_split _ _ hf, ihp, ihq, e]
          exact hc
  | both h t ihh iht =>
    intro l
    cases hf : l.flat with
    | true => rw [msgNone_both_flat h t hf]; simp [msgNone]
    | false =>
      rw [msgNone_both_split h t hf]
      rcases msgCapL_cases l (NeedOrd.both (msgNone h l.hed) (msgNone t l.tel)) with e | e
      · rw [e]; simp [msgNone]
      · rw [e, msgNone_both_split _ _ hf, ihh, iht, e]

/-- A cell that `msgNone` leaves as it is: the lore is not flat there, the halves are left as they are, and the cut
leaves every shape. -/
theorem msgNone_pair_fix {p q : NeedOrd} {l : Lore} (h : msgNone (NeedOrd.pair p q) l = NeedOrd.pair p q) :
    l.flat = false ∧ msgNone p l.hed = p ∧ msgNone q l.tel = q ∧ ∀ y, msgCapL l y = y := by
  cases hf : l.flat with
  | true => rw [msgNone_pair_flat p q hf] at h; cases h
  | false =>
    rw [msgNone_pair_split p q hf] at h
    rcases msgCapL_cases l (consOrd (msgNone p l.hed) (msgNone q l.tel)) with c | c
    · rw [c] at h; cases h
    · have c' := c
      rw [c] at h
      rw [h] at c'
      have h' := h
      unfold consOrd at h'
      split at h'
      · cases h'
      · injection h' with h1 h2
        exact ⟨rfl, h1, h2, msgCapL_id c' trivial⟩

/-- The same for a `%both`. -/
theorem msgNone_both_fix {p q : NeedOrd} {l : Lore} (h : msgNone (NeedOrd.both p q) l = NeedOrd.both p q) :
    l.flat = false ∧ msgNone p l.hed = p ∧ msgNone q l.tel = q ∧ ∀ y, msgCapL l y = y := by
  cases hf : l.flat with
  | true => rw [msgNone_both_flat p q hf] at h; cases h
  | false =>
    rw [msgNone_both_split p q hf] at h
    rcases msgCapL_cases l (NeedOrd.both (msgNone p l.hed) (msgNone q l.tel)) with c | c
    · rw [c] at h; cases h
    · have c' := c
      rw [c] at h
      rw [h] at c'
      injection h with h1 h2
      exact ⟨rfl, h1, h2, msgCapL_id c' trivial⟩

/-- `msgNone` makes no `%both` where there was none. -/
theorem msgNone_free : ∀ (x : NeedOrd) (l : Lore) (f : Cape), HeldFree x f → HeldFree (msgNone x l) f := by
  intro x
  induction x with
  | none => intro l f _; simp only [msgNone]; exact heldFree_none f
  | this => intro l f _; simp only [msgNone]; exact heldFree_this f
  | lax a b _ _ => intro l f h; simp only [msgNone]; exact h
  | both p q _ _ =>
    intro l f h
    rcases cape_cases f with hf | ⟨fh, ft, rfl⟩
    · exact heldFree_atom _ hf
    · simp only [HeldFree] at h
  | pair p q ihp ihq =>
    intro l f h
    rcases cape_cases f with hf | ⟨fh, ft, rfl⟩
    · exact heldFree_atom _ hf
    · simp only [HeldFree] at h
      cases hfl : l.flat with
      | true => rw [msgNone_pair_flat p q hfl]; exact heldFree_this _
      | false =>
        rw [msgNone_pair_split p q hfl]
        rcases msgCapL_cases l (consOrd (msgNone p l.hed) (msgNone q l.tel)) with c | c
        · rw [c]; exact heldFree_this _
        · rw [c]; exact consOrd_free (ihp l.hed fh h.1) (ihq l.tel ft h.2)

/-! ## A shape against its own `msgNone` -/

/-- **A shape met with its `msgNone` gives that `msgNone`.** -/
theorem kept_msgNone : ∀ (x : NeedOrd) (l : Lore), SNormO x → msgOrdKept x (msgNone x l) l = some (msgNone x l) := by
  intro x
  induction x with
  | none => intro l _; simp only [msgNone]; exact kept_refl _ _
  | this => intro l _; simp only [msgNone]; exact kept_refl _ _
  | lax h t _ _ => intro l hx; simp only [SNormO] at hx
  | pair p q ihp ihq =>
    intro l hx
    have hx' := hx
    simp only [SNormO] at hx'
    cases hf : l.flat with
    | true => rw [msgNone_pair_flat p q hf]; exact kept_this l (snormO_noLaxO _ hx)
    | false =>
      rw [msgNone_pair_split p q hf]
      rcases msgCapL_cases l (consOrd (msgNone p l.hed) (msgNone q l.tel)) with e | e
      · rw [e]; exact kept_this l (snormO_noLaxO _ hx)
      · rw [e]
        have hn : ¬ (msgNone p l.hed = NeedOrd.none ∧ msgNone q l.tel = NeedOrd.none) := fun c =>
          hx'.1 ⟨msgNone_none p l.hed hx'.2.1 c.1, msgNone_none q l.tel hx'.2.2 c.2⟩
        rw [consOrd_pair hn]
        exact fix_pp (ihp l.hed hx'.2.1) (ihq l.tel hx'.2.2) hn
  | both h t ihh iht =>
    intro l hx
    have hx' := hx
    simp only [SNormO] at hx'
    cases hf : l.flat with
    | true => rw [msgNone_both_flat h t hf]; exact kept_this l (snormO_noLaxO _ hx)
    | false =>
      rw [msgNone_both_split h t hf]
      rcases msgCapL_cases l (NeedOrd.both (msgNone h l.hed) (msgNone t l.tel)) with e | e
      · rw [e]; exact kept_this l (snormO_noLaxO _ hx)
      · rw [e]; exact fix_bb (ihh l.hed hx'.2.1) (iht l.tel hx'.2.2)

/-- `[%this ~]` met with its own answer against a cell or a `%both`. -/
theorem kept_this_one (d : NeedOrd) (l : Lore) :
    msgOrdKept NeedOrd.this (msgOne NeedOrd.this d l) l = some (msgOne NeedOrd.this d l) := by
  cases hf : l.flat with
  | true => rw [msgOne_this_flat d hf]; exact kept_refl _ _
  | false =>
    rw [msgOne_this_split d hf]
    rcases msgCapL_cases l (NeedOrd.both (msgNone (ordHed d) l.hed) (msgNone (ordTel d) l.tel)) with e | e
    · rw [e]; exact kept_refl _ _
    · rw [e, kept_this_cel (o := NeedOrd.both _ _) l trivial, msgOne_this_split _ hf]
      show some (msgCapL l (NeedOrd.both (msgNone (msgNone (ordHed d) l.hed) l.hed)
        (msgNone (msgNone (ordTel d) l.tel) l.tel))) = _
      rw [msgNone_idem, msgNone_idem, e]

/-- **Two strictly normal shapes meet to `[%none ~]` only when the new one is `[%none ~]`.** -/
theorem kept_eq_none : ∀ (s p : NeedOrd) (l : Lore), SNormO s → SNormO p → msgOrdKept s p l = some NeedOrd.none →
    s = NeedOrd.none := by
  intro s
  induction s with
  | none => intro _ _ _ _ _; rfl
  | lax a b _ _ => intro p l hs _ _; simp only [SNormO] at hs
  | this =>
    intro p l hs hp h
    cases p with
    | none => rw [kept_none_r l hs] at h; simp [msgNone] at h
    | this => rw [kept_refl] at h; cases h
    | lax a b => simp only [SNormO] at hp
    | pair x y =>
      rw [kept_this_cel (o := NeedOrd.pair x y) l trivial] at h
      rcases msgOne_this_cases (NeedOrd.pair x y) l with e | e
      · rw [e] at h; cases h
      · rw [e] at h
        rcases msgCapL_cases l (NeedOrd.both (msgNone (ordHed (NeedOrd.pair x y)) l.hed)
            (msgNone (ordTel (NeedOrd.pair x y)) l.tel)) with c | c <;> rw [c] at h <;> cases h
    | both x y =>
      rw [kept_this_cel (o := NeedOrd.both x y) l trivial] at h
      rcases msgOne_this_cases (NeedOrd.both x y) l with e | e
      · rw [e] at h; cases h
      · rw [e] at h
        rcases msgCapL_cases l (NeedOrd.both (msgNone (ordHed (NeedOrd.both x y)) l.hed)
            (msgNone (ordTel (NeedOrd.both x y)) l.tel)) with c | c <;> rw [c] at h <;> cases h
  | pair x y ihx ihy =>
    intro p l hs hp h
    have hs' := hs
    simp only [SNormO] at hs'
    cases p with
    | this => rw [kept_this l (snormO_noLaxO _ hs)] at h; cases h
    | none => rw [kept_none_r l hs] at h; exact msgNone_none _ l hs (Option.some.inj h)
    | lax a b => simp only [SNormO] at hp
    | both x' y' =>
      rw [msgOrdKept.eq_def, ite_eq_right (by simp)] at h
      obtain ⟨a, b, -, -, e⟩ := bind_map_some h
      cases e
    | pair x' y' =>
      have hp' := hp
      simp only [SNormO] at hp'
      by_cases e : NeedOrd.pair x y = NeedOrd.pair x' y'
      · rw [← e, kept_refl] at h; exact Option.some.inj h
      · rw [msgOrdKept.eq_def, ite_eq_right e] at h
        obtain ⟨a, b, ha, hb, e'⟩ := bind_map_some h
        obtain ⟨rfl, rfl⟩ := consOrd_none e'.symm
        exact absurd ⟨ihx x' l.hed hs'.2.1 hp'.2.1 ha, ihy y' l.tel hs'.2.2 hp'.2.2 hb⟩ hs'.1
  | both x y _ _ =>
    intro p l hs hp h
    cases p with
    | this => rw [kept_this l (snormO_noLaxO _ hs)] at h; cases h
    | none => rw [kept_none_r l hs] at h; exact msgNone_none _ l hs (Option.some.inj h)
    | lax a b => simp only [SNormO] at hp
    | both x' y' =>
      by_cases e : NeedOrd.both x y = NeedOrd.both x' y'
      · rw [← e, kept_refl] at h; exact Option.some.inj h
      · rw [msgOrdKept.eq_def, ite_eq_right e] at h
        obtain ⟨a, b, -, -, e'⟩ := bind_map_some h
        cases e'
    | pair x' y' =>
      rw [msgOrdKept.eq_def, ite_eq_right (by simp)] at h
      obtain ⟨a, b, -, -, e'⟩ := bind_map_some h
      cases e'

/-! ## (MSG-IDEM) -/

/-- **(MSG-IDEM)**: the shape that `+msg-need-ord-kept` keeps for a member is kept again when the member's new
shape comes back the same, for every lore. -/
theorem kept_idem : ∀ (s p : NeedOrd) (l : Lore) (k : NeedOrd), SNormO s → SNormO p →
    msgOrdKept s p l = some k → msgOrdKept s k l = some k := by
  intro s
  induction s with
  | none =>
    intro p l k _ hp h
    rw [kept_none_l l hp] at h
    cases h
    rw [kept_none_l l (msgNone_norm p l hp), msgNone_idem]
  | lax a b _ _ => intro p l k hs _ _; simp only [SNormO] at hs
  | this =>
    intro p l k hs hp h
    cases p with
    | none =>
      rw [kept_none_r l hs] at h
      cases h
      simp only [msgNone]
      exact kept_refl _ _
    | this => rw [kept_refl] at h; cases h; exact kept_refl _ _
    | lax a b => simp only [SNormO] at hp
    | pair x y => rw [kept_this_cel (o := NeedOrd.pair x y) l trivial] at h; cases h; exact kept_this_one _ l
    | both x y => rw [kept_this_cel (o := NeedOrd.both x y) l trivial] at h; cases h; exact kept_this_one _ l
  | pair x y ihx ihy =>
    intro p l k hs hp h
    have hs' := hs
    simp only [SNormO] at hs'
    cases p with
    | this => rw [kept_this l (snormO_noLaxO _ hs)] at h; cases h; exact kept_this l (snormO_noLaxO _ hs)
    | none => rw [kept_none_r l hs] at h; cases h; exact kept_msgNone _ l hs
    | lax a b => simp only [SNormO] at hp
    | both x' y' =>
      have hp' := hp
      simp only [SNormO] at hp'
      rw [msgOrdKept.eq_def, ite_eq_right (by simp)] at h
      obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some h
      exact fix_pb (ihx x' l.hed a hs'.2.1 hp'.2.1 ha) (ihy y' l.tel b hs'.2.2 hp'.2.2 hb)
    | pair x' y' =>
      have hp' := hp
      simp only [SNormO] at hp'
      by_cases e : NeedOrd.pair x y = NeedOrd.pair x' y'
      · rw [← e, kept_refl] at h; cases h; exact kept_refl _ _
      · rw [msgOrdKept.eq_def, ite_eq_right e] at h
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some h
        have hn : ¬ (a = NeedOrd.none ∧ b = NeedOrd.none) := fun c => by
          obtain ⟨rfl, rfl⟩ := c
          exact hs'.1 ⟨kept_eq_none x x' l.hed hs'.2.1 hp'.2.1 ha, kept_eq_none y y' l.tel hs'.2.2 hp'.2.2 hb⟩
        rw [consOrd_pair hn]
        exact fix_pp (ihx x' l.hed a hs'.2.1 hp'.2.1 ha) (ihy y' l.tel b hs'.2.2 hp'.2.2 hb) hn
  | both x y ihx ihy =>
    intro p l k hs hp h
    have hs' := hs
    simp only [SNormO] at hs'
    cases p with
    | this => rw [kept_this l (snormO_noLaxO _ hs)] at h; cases h; exact kept_this l (snormO_noLaxO _ hs)
    | none => rw [kept_none_r l hs] at h; cases h; exact kept_msgNone _ l hs
    | lax a b => simp only [SNormO] at hp
    | both x' y' =>
      have hp' := hp
      simp only [SNormO] at hp'
      by_cases e : NeedOrd.both x y = NeedOrd.both x' y'
      · rw [← e, kept_refl] at h; cases h; exact kept_refl _ _
      · rw [msgOrdKept.eq_def, ite_eq_right e] at h
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some h
        exact fix_bb (ihx x' l.hed a hs'.2.1 hp'.2.1 ha) (ihy y' l.tel b hs'.2.2 hp'.2.2 hb)
    | pair x' y' =>
      have hp' := hp
      simp only [SNormO] at hp'
      rw [msgOrdKept.eq_def, ite_eq_right (by simp)] at h
      obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some h
      exact fix_bb (ihx x' l.hed a hs'.2.1 hp'.2.1 ha) (ihy y' l.tel b hs'.2.2 hp'.2.2 hb)

/-! ## `+full-ord` and the fixed points of `msgNone` -/

/-- `+full-ord` leaves its own answer as it is. -/
theorem fullOrd_idem : ∀ (a : NeedOrd) (f : Cape) (r : NeedOrd), fullOrd a f = some r → fullOrd r f = some r := by
  intro a
  induction a with
  | none => intro f r h; simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
  | this => intro f r h; simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
  | lax a b _ _ => intro f r h; simp [fullOrd] at h
  | both p q _ _ => intro f r h; simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
  | pair p q ihp ihq =>
    intro f r h
    cases f with
    | cell fh ft =>
      simp only [fullOrd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [fullOrd, ihp fh a ha, ihq ft b hb, Option.bind_some, Option.map_some]
    | yes => simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
    | no => simp only [fullOrd, Option.some.injEq] at h; subst h; rfl

/-- **`+full-ord` of a shape that `msgNone` leaves as it is, is left as it is**: a part asked for whole stays
whole, and a cell that became a `%both` is cut the same way, since the call sites hold its parts. -/
theorem msgNone_fullOrd : ∀ (y : NeedOrd) (l : Lore) (f : Cape) (r : NeedOrd), msgNone y l = y →
    fullOrd y f = some r → msgNone r l = r := by
  intro y
  induction y with
  | none => intro l f r _ h; simp only [fullOrd, Option.some.injEq] at h; subst h; simp [msgNone]
  | this => intro l f r _ h; simp only [fullOrd, Option.some.injEq] at h; subst h; simp [msgNone]
  | lax a b _ _ => intro l f r _ h; simp [fullOrd] at h
  | both p q _ _ => intro l f r hy h; simp only [fullOrd, Option.some.injEq] at h; subst h; exact hy
  | pair p q ihp ihq =>
    intro l f r hy h
    obtain ⟨hfl, hp, hq, hc⟩ := msgNone_pair_fix hy
    cases f with
    | cell fh ft =>
      simp only [fullOrd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      rw [msgNone_pair_split _ _ hfl, hc, ihp l.hed fh a hp ha, ihq l.tel ft b hq hb]
      exact consOrd_pair (fun c => fullOrd_ne_none ha c.1)
    | yes =>
      simp only [fullOrd, Option.some.injEq] at h; subst h
      rw [msgNone_both_split _ _ hfl, hc, hp, hq]
    | no =>
      simp only [fullOrd, Option.some.injEq] at h; subst h
      rw [msgNone_both_split _ _ hfl, hc, hp, hq]

/-! ## The final pass keeps the stored shape -/

/-- Where `fre` is an atom the statement is (MSG-IDEM). -/
theorem keptH_idem_atom {s p k np : NeedOrd} {l : Lore} {f : Cape} (hf : capeAtom f = true) (hs : SNormO s)
    (hp : SNormO p) (hk : msgOrdKept s p l = some k) (hh : heldOut k f = some np) :
    ∃ k', msgOrdKept s np l = some k' ∧ heldOut k' f = some np := by
  rw [heldOut_atom k hf] at hh
  cases hh
  exact ⟨k, kept_idem s p l k hs hp hk, heldOut_atom k hf⟩

/-- **(K-IDEM): the shape that `member` stores is stored again when the compile finds the same shape**:
`(held-out (msg-need-ord-kept s p lor) fre)` met with `s` once more and taken through `+held-out` is itself.  `s` and
`p` are strictly normal and have no `%both` where `fre` is a cell; the lore and `fre` are arbitrary. -/
theorem keptH_idem : ∀ (s p : NeedOrd) (l : Lore) (f : Cape) (k np : NeedOrd), SNormO s → HeldFree s f →
    SNormO p → HeldFree p f → msgOrdKept s p l = some k → heldOut k f = some np →
    ∃ k', msgOrdKept s np l = some k' ∧ heldOut k' f = some np := by
  intro s
  induction s with
  | none =>
    intro p l f k np _ _ hp hpf hk hh
    rw [kept_none_l l hp] at hk
    cases hk
    rw [heldOut_of_free _ f (msgNone_free p l f hpf)] at hh
    cases hh
    exact ⟨msgNone p l, by rw [kept_none_l l (msgNone_norm p l hp), msgNone_idem],
      heldOut_of_free _ f (msgNone_free p l f hpf)⟩
  | lax a b _ _ => intro p l f k np hs _ _ _ _ _; simp only [SNormO] at hs
  | this =>
    intro p l f k np hs _ hp hpf hk hh
    cases p with
    | none =>
      rw [kept_none_r l hs] at hk
      cases hk
      simp only [msgNone] at hh
      rw [heldOut_this_eq] at hh
      cases hh
      exact ⟨NeedOrd.this, kept_refl _ _, heldOut_this_eq f⟩
    | this =>
      rw [kept_refl] at hk
      cases hk
      rw [heldOut_this_eq] at hh
      cases hh
      exact ⟨NeedOrd.this, kept_refl _ _, heldOut_this_eq f⟩
    | lax a b => simp only [SNormO] at hp
    | both a b =>
      rcases cape_cases f with hf | ⟨fh, ft, rfl⟩
      · exact keptH_idem_atom hf hs hp hk hh
      · simp only [HeldFree] at hpf
    | pair a b =>
      rcases cape_cases f with hf | ⟨fh, ft, rfl⟩
      · exact keptH_idem_atom hf hs hp hk hh
      · have hp' := hp
        simp only [SNormO] at hp'
        simp only [HeldFree] at hpf
        rw [kept_this_cel (o := NeedOrd.pair a b) l trivial] at hk
        cases hk
        have hthis : ∀ np', heldOut NeedOrd.this (Cape.cell fh ft) = some np' →
            ∃ k', msgOrdKept NeedOrd.this np' l = some k' ∧ heldOut k' (Cape.cell fh ft) = some np' := by
          intro np' h'
          rw [heldOut_this_eq] at h'
          cases h'
          exact ⟨NeedOrd.this, kept_refl _ _, heldOut_this_eq _⟩
        cases hfl : l.flat with
        | true => rw [msgOne_this_flat _ hfl] at hh; exact hthis np hh
        | false =>
          rw [msgOne_this_split _ hfl] at hh
          simp only [ordHed, ordTel] at hh
          rcases msgCapL_cases l (NeedOrd.both (msgNone a l.hed) (msgNone b l.tel)) with c | c
          · rw [c] at hh; exact hthis np hh
          · rw [c] at hh
            have hc : ∀ y, msgCapL l y = y := msgCapL_id c trivial
            -- the halves of the `%both`, and their `+full-ord`s
            have fu : HeldFree (msgNone a l.hed) fh := msgNone_free a l.hed fh hpf.1
            have fv : HeldFree (msgNone b l.tel) ft := msgNone_free b l.tel ft hpf.2
            obtain ⟨u', hu', -⟩ := fullOrd_snormE (msgNone a l.hed) fh (msgNone_norm a l.hed hp'.2.1)
            obtain ⟨v', hv', -⟩ := fullOrd_snormE (msgNone b l.tel) ft (msgNone_norm b l.tel hp'.2.2)
            have e1 : heldOut (NeedOrd.both (msgNone a l.hed) (msgNone b l.tel)) (Cape.cell fh ft) =
                some (NeedOrd.pair u' v') := by
              simp only [heldOut, heldOut_of_free _ fh fu, heldOut_of_free _ ft fv, hu', hv', Option.bind_some,
                Option.map_some]
            rw [e1] at hh
            cases hh
            have nu : msgNone u' l.hed = u' := msgNone_fullOrd _ l.hed fh u' (msgNone_idem a l.hed) hu'
            have nv : msgNone v' l.tel = v' := msgNone_fullOrd _ l.tel ft v' (msgNone_idem b l.tel) hv'
            refine ⟨NeedOrd.both u' v', ?_, ?_⟩
            · rw [kept_this_cel (o := NeedOrd.pair u' v') l trivial, msgOne_this_split _ hfl]
              simp only [ordHed, ordTel]
              rw [hc, nu, nv]
            · simp only [heldOut, heldOut_of_free _ fh (fullOrd_free _ fh u' fu hu'),
                heldOut_of_free _ ft (fullOrd_free _ ft v' fv hv'), fullOrd_idem _ fh u' hu',
                fullOrd_idem _ ft v' hv', Option.bind_some, Option.map_some]
  | both sa sb _ _ =>
    intro p l f k np hs hsf hp _ hk hh
    rcases cape_cases f with hf | ⟨fh, ft, rfl⟩
    · exact keptH_idem_atom hf hs hp hk hh
    · simp only [HeldFree] at hsf
  | pair sa sb iha ihb =>
    intro p l f k np hs hsf hp hpf hk hh
    have hs' := hs
    simp only [SNormO] at hs'
    cases p with
    | this =>
      rw [kept_this l (snormO_noLaxO _ hs)] at hk
      cases hk
      rw [heldOut_this_eq] at hh
      cases hh
      exact ⟨NeedOrd.this, kept_this l (snormO_noLaxO _ hs), heldOut_this_eq f⟩
    | none =>
      rw [kept_none_r l hs] at hk
      cases hk
      rw [heldOut_of_free _ f (msgNone_free _ l f hsf)] at hh
      cases hh
      exact ⟨_, kept_msgNone _ l hs, heldOut_of_free _ f (msgNone_free _ l f hsf)⟩
    | lax a b => simp only [SNormO] at hp
    | both a b =>
      rcases cape_cases f with hf | ⟨fh, ft, rfl⟩
      · exact keptH_idem_atom hf hs hp hk hh
      · simp only [HeldFree] at hpf
    | pair pa pb =>
      have hp' := hp
      simp only [SNormO] at hp'
      by_cases e : NeedOrd.pair sa sb = NeedOrd.pair pa pb
      · rw [← e, kept_refl] at hk
        cases hk
        rw [heldOut_of_free _ f hsf] at hh
        cases hh
        exact ⟨_, kept_refl _ _, heldOut_of_free _ f hsf⟩
      · rcases cape_cases f with hf | ⟨fh, ft, rfl⟩
        · exact keptH_idem_atom hf hs hp hk hh
        · simp only [HeldFree] at hsf hpf
          rw [msgOrdKept.eq_def, ite_eq_right e] at hk
          obtain ⟨ka, kb, ha, hb, rfl⟩ := bind_map_some hk
          have hn : ¬ (ka = NeedOrd.none ∧ kb = NeedOrd.none) := fun c => by
            obtain ⟨rfl, rfl⟩ := c
            exact hs'.1 ⟨kept_eq_none sa pa l.hed hs'.2.1 hp'.2.1 ha, kept_eq_none sb pb l.tel hs'.2.2 hp'.2.2 hb⟩
          rw [consOrd_pair hn] at hh
          simp only [heldOut] at hh
          obtain ⟨na, nb, hna, hnb, rfl⟩ := bind_map_some hh
          obtain ⟨ka', hka', hna'⟩ := iha pa l.hed fh ka na hs'.2.1 hsf.1 hp'.2.1 hpf.1 ha hna
          obtain ⟨kb', hkb', hnb'⟩ := ihb pb l.tel ft kb nb hs'.2.2 hsf.2 hp'.2.2 hpf.2 hb hnb
          by_cases e2 : NeedOrd.pair sa sb = NeedOrd.pair na nb
          · refine ⟨NeedOrd.pair sa sb, by rw [← e2]; exact kept_refl _ _, ?_⟩
            rw [← e2]
            exact heldOut_of_free _ _ (by simp only [HeldFree]; exact hsf)
          · have hn' : ¬ (ka' = NeedOrd.none ∧ kb' = NeedOrd.none) := fun c => by
              obtain ⟨rfl, rfl⟩ := c
              rw [heldOut_none_eq] at hna' hnb'
              cases hna'
              cases hnb'
              exact hn ⟨heldOut_none hna, heldOut_none hnb⟩
            refine ⟨NeedOrd.pair ka' kb', by rw [kept_pp_of hka' hkb' e2, consOrd_pair hn'], ?_⟩
            simp only [heldOut, hna', hnb', Option.bind_some, Option.map_some]

end Formalization.SkaModel.Total

import lemmas.RunS.RunSeven

/-! # (RUN) at `[%0 ax]` (track RN1, round of 2026-12-16, Stage 3)

Hoon line 3930.  The case emits at most one block (`+bomb`, or `+simple-next` toward a goal without a need); its
work is on the need: the need of the subject is the need of the part at `ax`, put at `ax` (`+from`), and an entry
at a soft label is named anew with a longer prefix (`+soft-from`).  The laws are those of
`SPEC-CASES-2026-12-16.md`, section 3.

1. Axes: `Hoon.pegF` against `slot?`, `cap` and `mas`.
2. (FROM) for one request: `fromPath`, `fromSure`, the looks, `fillReq_from`, `fillReq_from_none`.
3. (SOFT-FROM-CUT): `softCut_from`, `softCut_fromRec`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Axes -/

theorem zpeg_eq (a b : Nat) :
    Hoon.pegF a b = if b = 1 then a else if b = 2 then a * 2 else if b = 3 then a * 2 + 1
      else if b < 1 then 0 else b % 2 + Hoon.pegF a (b / 2) * 2 := by
  rw [Hoon.pegF]

theorem zpeg_one (a : Nat) : Hoon.pegF a 1 = a := by rw [zpeg_eq]; simp

theorem zpeg_zero (a : Nat) : Hoon.pegF a 0 = 0 := by rw [zpeg_eq]; simp

/-- `(peg a b)` is at least `a`. -/
theorem zpeg_ge (a : Nat) : ∀ b, 1 ≤ b → a ≤ Hoon.pegF a b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    rw [zpeg_eq]
    by_cases b1 : b = 1
    · rw [if_pos b1]; exact Nat.le_refl _
    rw [if_neg b1]
    by_cases b2 : b = 2
    · rw [if_pos b2]; omega
    rw [if_neg b2]
    by_cases b3 : b = 3
    · rw [if_pos b3]; omega
    rw [if_neg b3, if_neg (by omega)]
    have := ih (b / 2) (by omega) (by omega)
    omega

/-- `(peg 1 b)` is `b`. -/
theorem zpeg_left : ∀ b, 1 ≤ b → Hoon.pegF 1 b = b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    rw [zpeg_eq]
    by_cases b1 : b = 1
    · rw [if_pos b1]; exact b1.symm
    rw [if_neg b1]
    by_cases b2 : b = 2
    · rw [if_pos b2]; omega
    rw [if_neg b2]
    by_cases b3 : b = 3
    · rw [if_pos b3]; omega
    rw [if_neg b3, if_neg (by omega), ih (b / 2) (by omega) (by omega)]
    omega

theorem zslot_bit (m : Nat) (hm : 1 ≤ m) (bit : Nat) (hb : bit < 2) (s : Noun) :
    slot? (2 * m + bit) s = (slot? m s).bind (child (decide (bit = 1))) := by
  rw [slot?_step _ (by omega)]
  have h1 : (2 * m + bit) / 2 = m := by omega
  have h2 : (2 * m + bit) % 2 = bit := by omega
  rw [h1, h2]

theorem zslot_two (t : Noun) : slot? 2 t = child false t := by
  rw [slot?_step 2 (by decide)]; simp

theorem zslot_three (t : Noun) : slot? 3 t = child true t := by
  rw [slot?_step 3 (by decide)]; simp

/-- The noun at the axis `(peg a b)` is the noun at `b` of the noun at `a`. -/
theorem slot_zpeg (a : Nat) (ha : 1 ≤ a) (s : Noun) : ∀ (b : Nat), 1 ≤ b →
    slot? (Hoon.pegF a b) s = (slot? a s).bind (slot? b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    rw [zpeg_eq]
    by_cases b1 : b = 1
    · subst b1
      cases h : slot? a s <;> simp [h]
    by_cases b2 : b = 2
    · subst b2
      rw [if_neg (by decide), if_pos rfl, show a * 2 = 2 * a + 0 by omega, zslot_bit a ha 0 (by decide)]
      congr 1; funext t; rw [zslot_two]; rfl
    by_cases b3 : b = 3
    · subst b3
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl, show a * 2 + 1 = 2 * a + 1 by omega,
        zslot_bit a ha 1 (by decide)]
      congr 1; funext t; rw [zslot_three]; rfl
    rw [if_neg b1, if_neg b2, if_neg b3, if_neg (by omega)]
    have hm : 1 ≤ Hoon.pegF a (b / 2) := Nat.le_trans ha (zpeg_ge a (b / 2) (by omega))
    have hb' : slot? b = fun t => (slot? (b / 2) t).bind (child (decide (b % 2 = 1))) := by
      funext t; exact slot?_step b (by omega) t
    rw [show b % 2 + Hoon.pegF a (b / 2) * 2 = 2 * Hoon.pegF a (b / 2) + b % 2 by omega,
      zslot_bit _ hm (b % 2) (by omega), ih (b / 2) (by omega) (by omega), Option.bind_assoc, hb']

/-- The same at every `b`: the axis 0 is in no noun. -/
theorem slot_zpeg_all (a : Nat) (ha : 1 ≤ a) (s : Noun) (b : Nat) :
    slot? (Hoon.pegF a b) s = (slot? a s).bind (slot? b) := by
  by_cases hb : b = 0
  · subst hb
    rw [zpeg_zero, slot?_zero]
    cases slot? a s with
    | none => rfl
    | some v => exact (slot?_zero v).symm
  · exact slot_zpeg a ha s b (by omega)

/-- `(peg a b)` goes the way of `a` first: its `+cap` is that of `a`, its `+mas` is `(peg (mas a) b)`. -/
theorem capmas_zpeg (a : Nat) (ha : 2 ≤ a) : ∀ b, 1 ≤ b →
    cap (Hoon.pegF a b) = cap a ∧ mas (Hoon.pegF a b) = Hoon.pegF (mas a) b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    rw [zpeg_eq a b, zpeg_eq (mas a) b]
    by_cases b1 : b = 1
    · rw [if_pos b1, if_pos b1]; exact ⟨rfl, rfl⟩
    rw [if_neg b1, if_neg b1]
    by_cases b2 : b = 2
    · rw [if_pos b2, if_pos b2]
      have e : a * 2 / 2 = a := by omega
      refine ⟨?_, ?_⟩
      · rw [cap_four _ (by omega), e]
      · rw [mas_four _ (by omega), e]; omega
    rw [if_neg b2, if_neg b2]
    by_cases b3 : b = 3
    · rw [if_pos b3, if_pos b3]
      have e : (a * 2 + 1) / 2 = a := by omega
      refine ⟨?_, ?_⟩
      · rw [cap_four _ (by omega), e]
      · rw [mas_four _ (by omega), e]; omega
    rw [if_neg b3, if_neg b3, if_neg (by omega), if_neg (by omega)]
    obtain ⟨i1, i2⟩ := ih (b / 2) (by omega) (by omega)
    have hge := zpeg_ge a (b / 2) (by omega)
    have e : (b % 2 + Hoon.pegF a (b / 2) * 2) / 2 = Hoon.pegF a (b / 2) := by omega
    refine ⟨?_, ?_⟩
    · rw [cap_four _ (by omega), e, i1]
    · rw [mas_four _ (by omega), e, i2]; omega

/-! ## 2. (FROM) for one request -/

theorem zfromPath_one (ned : Need) : fromPath ned 1 = ned := by rw [fromPath]; simp

theorem zfromPath_step (ned : Need) {axe : Nat} (h : 2 ≤ axe) :
    fromPath ned axe = if cap axe = 2 then Need.pair (fromPath ned (mas axe)) Need.none
      else Need.pair Need.none (fromPath ned (mas axe)) := by
  rw [fromPath]; simp [show ¬ axe ≤ 1 by omega]

/-- The need at `ax` names the registers of the need, in their order. -/
theorem flatten_fromPath (ned : Need) : ∀ (ax : Nat), 1 ≤ ax → flattenNeed (fromPath ned ax) = flattenNeed ned := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha
    by_cases h1 : ax = 1
    · subst h1; rw [zfromPath_one]
    · have h2 : 2 ≤ ax := by omega
      rw [zfromPath_step ned h2]
      have := ih (mas ax) (mas_lt ax h2) (mas_pos ax h2)
      split <;> simp [flattenNeed, this]

theorem noLax_fromPath (ned : Need) : ∀ (ax : Nat), 1 ≤ ax → noLax (fromPath ned ax) = noLax ned := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha
    by_cases h1 : ax = 1
    · subst h1; rw [zfromPath_one]
    · have h2 : 2 ≤ ax := by omega
      rw [zfromPath_step ned h2]
      have := ih (mas ax) (mas_lt ax h2) (mas_pos ax h2)
      split <;> simp [noLax, this]

theorem laxIn_fromPath (ned : Need) : ∀ (ax : Nat), 1 ≤ ax → laxIn false (fromPath ned ax) = laxIn false ned := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha
    by_cases h1 : ax = 1
    · subst h1; rw [zfromPath_one]
    · have h2 : 2 ≤ ax := by omega
      rw [zfromPath_step ned h2]
      have := ih (mas ax) (mas_lt ax h2) (mas_pos ax h2)
      split <;> simp [laxIn, this]

theorem fromPath_ne (ned : Need) (hn : ned ≠ Need.none) : ∀ (ax : Nat), 1 ≤ ax → fromPath ned ax ≠ Need.none := by
  intro ax ha
  by_cases h1 : ax = 1
  · subst h1; rw [zfromPath_one]; exact hn
  · rw [zfromPath_step ned (by omega)]
    split <;> exact fun h => by cases h

theorem noPNN_fromPath (ned : Need) (hn : ned ≠ Need.none) (hp : NoPNN ned) :
    ∀ (ax : Nat), 1 ≤ ax → NoPNN (fromPath ned ax) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha
    by_cases h1 : ax = 1
    · subst h1; rw [zfromPath_one]; exact hp
    · have h2 : 2 ≤ ax := by omega
      rw [zfromPath_step ned h2]
      have i := ih (mas ax) (mas_lt ax h2) (mas_pos ax h2)
      have ne := fromPath_ne ned hn (mas ax) (mas_pos ax h2)
      split
      · exact ⟨fun h => ne h.1, i, trivial⟩
      · exact ⟨fun h => ne h.2, trivial, i⟩

/-- **(FROM), the need.**  The need at `ax` against a noun with the part `v` at `ax` is the need against `v`. -/
theorem fillNeed_fromPath (f : Form) (ned : Need) : ∀ (ax : Nat), 1 ≤ ax → ∀ (s v : Noun) (m : Regs),
    slot? ax s = some v → fillNeed f (fromPath ned ax) s m = fillNeed f ned v m := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha s v m hs
    by_cases h1 : ax = 1
    · subst h1
      rw [slot?_one] at hs
      cases hs
      rw [zfromPath_one]
    · have h2 : 2 ≤ ax := by omega
      rw [slot?_cap h2] at hs
      rw [zfromPath_step ned h2]
      cases s with
      | atom n => cases hs
      | cell a b =>
        have hs' : slot? (mas ax) (if cap ax = 2 then a else b) = some v := hs
        by_cases hc : cap ax = 2
        · rw [if_pos hc] at hs' ⊢
          show (fillNeed f (fromPath ned (mas ax)) a m).bind (fillNeed f Need.none b) = _
          rw [ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) a v m hs']
          cases fillNeed f ned v m with
          | none => rfl
          | some m' => exact fillNeed_none f b m'
        · rw [if_neg hc] at hs' ⊢
          show (fillNeed f Need.none a m).bind (fillNeed f (fromPath ned (mas ax)) b) = _
          rw [fillNeed_none]
          exact ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) b v m hs'

/-- The need at `ax` against a noun without a part at `ax` cannot be met. -/
theorem fillNeed_fromPath_none (f : Form) (ned : Need) : ∀ (ax : Nat), 1 ≤ ax → ∀ (s : Noun) (m : Regs),
    slot? ax s = none → fillNeed f (fromPath ned ax) s m = none := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha s m hs
    by_cases h1 : ax = 1
    · subst h1
      rw [slot?_one] at hs
      cases hs
    · have h2 : 2 ≤ ax := by omega
      rw [slot?_cap h2] at hs
      rw [zfromPath_step ned h2]
      cases s with
      | atom n => split <;> rfl
      | cell a b =>
        have hs' : slot? (mas ax) (if cap ax = 2 then a else b) = none := hs
        by_cases hc : cap ax = 2
        · rw [if_pos hc] at hs' ⊢
          show (fillNeed f (fromPath ned (mas ax)) a m).bind (fillNeed f Need.none b) = _
          rw [ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) a m hs']
          rfl
        · rw [if_neg hc] at hs' ⊢
          show (fillNeed f Need.none a m).bind (fillNeed f (fromPath ned (mas ax)) b) = _
          rw [fillNeed_none]
          exact ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) b m hs'

theorem zmem_setRun (f : Nat → Nat) (s : LS) (y : Nat) :
    y ∈ HoonSet.toList (setRun f s) ↔ ∃ x ∈ HoonSet.toList s, y = f x := by
  unfold setRun
  induction HoonSet.toList s with
  | nil => simp [HoonSet.mem_empty]
  | cons a l ih => simp [List.foldr, HoonSet.mem_put, ih]

theorem zmem_setOne (x y : Nat) : y ∈ HoonSet.toList (setOne x : LS) ↔ y = x := by
  simp [setOne, HoonSet.mem_put, HoonSet.mem_empty]

/-- What `+from-sure` gives at an axis above 1. -/
theorem fromSure_cases {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur') :
    (sur.ned = Need.none ∧ sur'.ned = Need.none ∧
      sur'.lok = (if HoonSet.isEmpty sur.lok then setOne ax else setRun (Hoon.pegF ax) sur.lok)) ∨
    (sur.ned ≠ Need.none ∧ sur'.ned = fromPath sur.ned ax ∧ sur'.lok = setRun (Hoon.pegF ax) sur.lok) := by
  unfold fromSure at h
  rw [if_neg (by omega)] at h
  by_cases hn : sur.ned = Need.none
  · rw [if_pos hn, if_neg (by omega)] at h
    cases h
    exact Or.inl ⟨hn, rfl, rfl⟩
  · rw [if_neg hn] at h
    cases h
    exact Or.inr ⟨hn, rfl, rfl⟩

/-- **(FROM), the looks**, on a noun with the part `v` at `ax`. -/
theorem looks_from {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur') (s v : Noun)
    (hs : slot? ax s = some v) :
    (HoonSet.toList sur'.lok).all (fun a => (slot? a s).isSome) =
      (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) := by
  have run : (HoonSet.toList (setRun (Hoon.pegF ax) sur.lok)).all (fun a => (slot? a s).isSome) =
      (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro hh a ha
      have := hh (Hoon.pegF ax a) ((zmem_setRun _ _ _).2 ⟨a, ha, rfl⟩)
      rw [slot_zpeg_all ax (by omega) s a, hs] at this
      exact this
    · intro hh y hy
      obtain ⟨a, ha, rfl⟩ := (zmem_setRun _ _ _).1 hy
      rw [slot_zpeg_all ax (by omega) s a, hs]
      exact hh a ha
  rcases fromSure_cases hax h with ⟨_, _, hl⟩ | ⟨_, _, hl⟩
  · rw [hl]
    by_cases he : HoonSet.isEmpty sur.lok = true
    · rw [if_pos he, (HoonSet.isEmpty_iff _).1 he]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro _ a ha; cases ha
      · intro _ y hy
        rw [(zmem_setOne _ _).1 hy, hs]; rfl
    · rw [if_neg he]; exact run
  · rw [hl]; exact run

/-- On a noun without a part at `ax` a look fails, or the need is the need at `ax`. -/
theorem looks_from_none {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur') (s : Noun)
    (hs : slot? ax s = none) :
    (HoonSet.toList sur'.lok).all (fun a => (slot? a s).isSome) = false ∨ sur'.ned = fromPath sur.ned ax := by
  rcases fromSure_cases hax h with ⟨_, _, hl⟩ | ⟨_, hn, _⟩
  · refine Or.inl ?_
    rw [hl]
    by_cases he : HoonSet.isEmpty sur.lok = true
    · rw [if_pos he]
      rw [Bool.eq_false_iff]
      intro hall
      have := (List.all_eq_true.1 hall) ax ((zmem_setOne _ _).2 rfl)
      rw [hs] at this; cases this
    · rw [if_neg he]
      rw [Bool.eq_false_iff]
      intro hall
      cases hl' : HoonSet.toList sur.lok with
      | nil => exact he ((HoonSet.isEmpty_iff _).2 hl')
      | cons a l =>
        have := (List.all_eq_true.1 hall) (Hoon.pegF ax a)
          ((zmem_setRun _ _ _).2 ⟨a, by rw [hl']; exact List.mem_cons_self .., rfl⟩)
        rw [slot_zpeg_all ax (by omega) s a, hs] at this
        cases this
  · exact Or.inr hn

/-- **(FROM) for one request**: the request of `(from-sure ax sur)` about a noun with the part `v` at `ax` does
what the request of `sur` about `v` does, in the same form. -/
theorem fillReq_from {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur') (s v : Noun)
    (hs : slot? ax s = some v) (m : Regs) (o o' : Nat) (f : Form) :
    fillReq m ⟨o, sur', s, f⟩ = fillReq m ⟨o', sur, v, f⟩ := by
  have hl := looks_from hax h s v hs
  have hn : fillNeed f sur'.ned s m = fillNeed f sur.ned v m := by
    rcases fromSure_cases hax h with ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
    · rw [h1, h2, fillNeed_none, fillNeed_none]
    · rw [h2]; exact fillNeed_fromPath f sur.ned ax (by omega) s v m hs
  show (if (HoonSet.toList sur'.lok).all (fun a => (slot? a s).isSome) then fillNeed f sur'.ned s m else none) =
    (if (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) then fillNeed f sur.ned v m else none)
  rw [hl, hn]

/-- **(FROM), the crash**: the request of `(from-sure ax sur)` about a noun without a part at `ax` cannot be
honoured. -/
theorem fillReq_from_none {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur')
    (s : Noun) (hs : slot? ax s = none) (m : Regs) (o : Nat) (f : Form) :
    fillReq m ⟨o, sur', s, f⟩ = none := by
  show (if (HoonSet.toList sur'.lok).all (fun a => (slot? a s).isSome) then fillNeed f sur'.ned s m else none) = none
  rcases looks_from_none hax h s hs with hl | hn
  · rw [hl]; rfl
  · rw [hn, fillNeed_fromPath_none f sur.ned ax (by omega) s m hs]
    split <;> rfl

/-- `+from-sure` keeps the registers, the absence of `%lax`, `laxIn` and `NoPNN`. -/
theorem flatten_fromSure {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur') :
    flattenNeed sur'.ned = flattenNeed sur.ned := by
  rcases fromSure_cases hax h with ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
  · rw [h1, h2]
  · rw [h2]; exact flatten_fromPath _ ax (by omega)

theorem noLax_fromSure {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur') :
    noLax sur'.ned = noLax sur.ned := by
  rcases fromSure_cases hax h with ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
  · rw [h1, h2]
  · rw [h2]; exact noLax_fromPath _ ax (by omega)

theorem laxIn_fromSure {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur') :
    laxIn false sur'.ned = laxIn false sur.ned := by
  rcases fromSure_cases hax h with ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
  · rw [h1, h2]
  · rw [h2]; exact laxIn_fromPath _ ax (by omega)

theorem noPNN_fromSure {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur')
    (hp : NoPNN sur.ned) : NoPNN sur'.ned := by
  rcases fromSure_cases hax h with ⟨_, h2, _⟩ | ⟨h1, h2, _⟩
  · rw [h2]; trivial
  · rw [h2]; exact noPNN_fromPath _ h1 hp ax (by omega)

/-! ## 3. (SOFT-FROM-CUT) -/

theorem softCut_none (sur : NeedOrd) (k : Sock) (v : Noun) (node pre : Nat) :
    softCut sur k Need.none v node pre = some ⟨[], []⟩ := by
  cases v <;> rfl

theorem softCut_pair_cell (sur : NeedOrd) (k : Sock) (h t : Need) (a b : Noun) (node pre : Nat) :
    softCut sur k (Need.pair h t) (Noun.cell a b) node pre =
      (softCut sur k h a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2).bind fun x =>
        (softCut sur k t b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2).map fun y =>
          ⟨x.own ++ y.own, x.tries ++ y.tries⟩ := rfl

theorem cut_right (X : Option Cut) :
    (X.bind fun x => (some (⟨[], []⟩ : Cut)).map fun y => (⟨x.own ++ y.own, x.tries ++ y.tries⟩ : Cut)) = X := by
  cases X with
  | none => rfl
  | some x => cases x; simp

theorem cut_left (Y : Option Cut) :
    ((some (⟨[], []⟩ : Cut)).bind fun x => Y.map fun y => (⟨x.own ++ y.own, x.tries ++ y.tries⟩ : Cut)) = Y := by
  cases Y with
  | none => rfl
  | some y => cases y; simp

/-- With the prefix 0 the cut is the cut of a noun no part of which is the callee's. -/
theorem softCut_pre0 (sur : NeedOrd) (k : Sock) (n : Need) (v : Noun) (node : Nat) :
    softCut sur k n v node 0 = softCut sur k n v 0 1 := by
  cases n <;> cases v <;> by_cases hn : node = 0 <;> simp [softCut, softHalves, hn]

/-- Where no part of the noun is the callee's, the cut against the need at `ax` is the cut of the part. -/
theorem softCut_from0 (sur : NeedOrd) (k : Sock) (ned : Need) : ∀ (ax : Nat), 1 ≤ ax → ∀ (s v : Noun) (P : Nat),
    slot? ax s = some v → softCut sur k (fromPath ned ax) s 0 P = softCut sur k ned v 0 1 := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha s v P hs
    by_cases h1 : ax = 1
    · subst h1
      rw [slot?_one] at hs
      cases hs
      rw [zfromPath_one]; exact softCut_zero sur k ned s P
    · have h2 : 2 ≤ ax := by omega
      rw [slot?_cap h2] at hs
      rw [zfromPath_step ned h2]
      cases s with
      | atom n => cases hs
      | cell a b =>
        have hs' : slot? (mas ax) (if cap ax = 2 then a else b) = some v := hs
        have hh : softHalves 0 P = some ((0, 1), (0, 1)) := by unfold softHalves; rw [if_pos rfl]
        by_cases hc : cap ax = 2
        · rw [if_pos hc] at hs' ⊢
          rw [softCut_pair_cell, hh]
          simp only [Option.getD_some]
          rw [softCut_none, cut_right]
          exact ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) a v 1 hs'
        · rw [if_neg hc] at hs' ⊢
          rw [softCut_pair_cell, hh]
          simp only [Option.getD_some]
          rw [softCut_none, cut_left]
          exact ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) b v 1 hs'

/-- **(SOFT-FROM-CUT)** at a node of the callee's: the cut of a noun against the need at `ax`, at the prefix
`(peg ax pre)`, is the cut of its part at `ax` against the need at the prefix `pre`. -/
theorem softCut_from (sur : NeedOrd) (k : Sock) (ned : Need) (node : Nat) (hnode : node ≠ 0) (pre : Nat)
    (hpre : 1 ≤ pre) : ∀ (ax : Nat), 1 ≤ ax → ∀ (s v : Noun),
    slot? ax s = some v → softCut sur k (fromPath ned ax) s node (Hoon.pegF ax pre) = softCut sur k ned v node pre := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha s v hs
    by_cases h1 : ax = 1
    · subst h1
      rw [slot?_one] at hs
      cases hs
      rw [zfromPath_one, zpeg_left pre hpre]
    · have h2 : 2 ≤ ax := by omega
      rw [slot?_cap h2] at hs
      rw [zfromPath_step ned h2]
      cases s with
      | atom n => cases hs
      | cell a b =>
        have hs' : slot? (mas ax) (if cap ax = 2 then a else b) = some v := hs
        obtain ⟨c1, c2⟩ := capmas_zpeg ax h2 pre hpre
        have hge := zpeg_ge ax pre hpre
        have hh : softHalves node (Hoon.pegF ax pre) =
            if cap ax = 2 then some ((node, Hoon.pegF (mas ax) pre), (0, 1))
            else some ((0, 1), (node, Hoon.pegF (mas ax) pre)) := by
          unfold softHalves
          rw [if_neg hnode, if_neg (by omega), if_neg (by omega), c1, c2]
        by_cases hc : cap ax = 2
        · rw [if_pos hc] at hs' hh ⊢
          rw [softCut_pair_cell, hh]
          simp only [Option.getD_some]
          rw [softCut_none, cut_right]
          exact ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) a v hs'
        · rw [if_neg hc] at hs' hh ⊢
          rw [softCut_pair_cell, hh]
          simp only [Option.getD_some]
          rw [softCut_none, cut_left]
          exact ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) b v hs'

/-- **(SOFT-FROM-CUT)** with the record that `+soft-from` gives the new label: `[at (peg ax pre)]`, or `[0 1]`
when no part of the noun is the callee's. -/
theorem softCut_fromRec (sur : NeedOrd) (k : Sock) (ned : Need) (node pre ax : Nat) (hax : 1 ≤ ax) (s v : Noun)
    (hs : slot? ax s = some v) :
    softCut sur k (fromPath ned ax) s node (if node = 0 then 1 else Hoon.pegF ax pre) =
      softCut sur k ned v node pre := by
  by_cases hn : node = 0
  · subst hn
    rw [if_pos rfl, softCut_from0 sur k ned ax hax s v 1 hs]
    exact (softCut_zero sur k ned v pre).symm
  · rw [if_neg hn]
    by_cases hp : pre = 0
    · subst hp
      rw [zpeg_zero, softCut_pre0, softCut_from0 sur k ned ax hax s v 1 hs]
      exact (softCut_pre0 sur k ned v node).symm
    · exact softCut_from sur k ned node hn pre (by omega) ax hax s v hs

/-- The cut of the request that `+soft-from` and `+from-sure` make of a request at a soft label. -/
theorem softCut_fromSure (sur0 : NeedOrd) (k : Sock) {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS}
    (h : fromSure ax sur = some sur') (node pre : Nat) (s v : Noun) (hs : slot? ax s = some v) :
    softCut sur0 k sur'.ned s node (if node = 0 then 1 else Hoon.pegF ax pre) = softCut sur0 k sur.ned v node pre := by
  rcases fromSure_cases hax h with ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
  · rw [h1, h2, softCut_none, softCut_none]
  · rw [h2]; exact softCut_fromRec sur0 k sur.ned node pre ax (by omega) s v hs

end Formalization.SkaModel.RunSpec

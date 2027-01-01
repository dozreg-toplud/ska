import proofs.Sound.Run.RunSeven
import proofs.Sound.Run.RunAxis
import proofs.Sound.Run.RunBondStep
import proofs.Sound.Run.RunRecW

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) at `[%0 ax]`

Hoon line 4599.  The case emits at most one block (`+bomb`, or `+simple-next` toward a goal without a need); its work
is on the need: the need of the subject is the need of the part at `ax`, put at `ax` (`+from`), and an entry at a soft
label is named anew with a longer prefix (`+soft-from`).

1. Axes: `Hoon.pegF` against `slot?`, `cap` and `mas`.
2. (FROM) for one request: `fromPath`, `fromSure`, the looks, `fillReq_from`, `fillReq_from_none`.
3. (SOFT-FROM-CUT): `softCut_from`, `softCut_fromRec`.
4. `+soft-from` and `+from` on the entries of a need: `softFromEnts_spec` (`SFInv`: what the `spin` does to the
   state and to the entries), `softFrom_from` (`ER`: an entry handed back against the entry of the goal's need).
5. The state after `+soft-from` is well formed (`SFInv.ok`); the requests of the two needs do the same at every
   block (`fills_ER`) and hand nouns with the same cuts to every open call (`pend_ER`).
6. The run toward a need: `zero_next_run` (the axis in the subject), `zero_next_crash` (not in it).
7. The case toward a need: `zeroRun` (the model, `runLCS2_zero`), `zero_next`.
8. The case toward a goal without a need: `ZSure`, `RunS_via_at`, `RunS_drop_fresh`, `zero_via_run`, `zero_flat`.
9. The law: `zero_law`; `mono` `&`: `runH_zero`, `law_zero_H`; `mono` `|`: `law_zero` of `RunTwo.lean`, behind the
law of `+done-next`; `RunLawGA.ofOne` for the shape of the function.

The law holds in EVERY class of needs given entry by entry (`EntClass`), with no premise: an entry at a soft label
stays in its class under `+soft-from` by the field `relab` of `EntClass`, since the new label names the same call
and the need has the same registers.  Nothing of (DOM) and nothing of the oracle is used.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. Axes -/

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
      rw [ite_eq_right (by decide), ite_eq_left rfl, show a * 2 = 2 * a + 0 by omega, zslot_bit a ha 0 (by decide)]
      congr 1; funext t; rw [zslot_two]; rfl
    by_cases b3 : b = 3
    · subst b3
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, show a * 2 + 1 = 2 * a + 1 by omega,
        zslot_bit a ha 1 (by decide)]
      congr 1; funext t; rw [zslot_three]; rfl
    rw [ite_eq_right b1, ite_eq_right b2, ite_eq_right b3, ite_eq_right (by omega)]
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
    · rw [ite_eq_left b1, ite_eq_left b1]; exact ⟨rfl, rfl⟩
    rw [ite_eq_right b1, ite_eq_right b1]
    by_cases b2 : b = 2
    · rw [ite_eq_left b2, ite_eq_left b2]
      have e : a * 2 / 2 = a := by omega
      refine ⟨?_, ?_⟩
      · rw [cap_four _ (by omega), e]
      · rw [mas_four _ (by omega), e]; omega
    rw [ite_eq_right b2, ite_eq_right b2]
    by_cases b3 : b = 3
    · rw [ite_eq_left b3, ite_eq_left b3]
      have e : (a * 2 + 1) / 2 = a := by omega
      refine ⟨?_, ?_⟩
      · rw [cap_four _ (by omega), e]
      · rw [mas_four _ (by omega), e]; omega
    rw [ite_eq_right b3, ite_eq_right b3, ite_eq_right (by omega), ite_eq_right (by omega)]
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

/-- `+from-path` makes pairs with one `%none` half only: it keeps the `%both` half of the normal form. -/
theorem noBNN_fromPath (ned : Need) (hp : NoBNN ned) :
    ∀ (ax : Nat), 1 ≤ ax → NoBNN (fromPath ned ax) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha
    by_cases h1 : ax = 1
    · subst h1; rw [zfromPath_one]; exact hp
    · have h2 : 2 ≤ ax := by omega
      rw [zfromPath_step ned h2]
      have i := ih (mas ax) (mas_lt ax h2) (mas_pos ax h2)
      split
      · exact ⟨i, trivial⟩
      · exact ⟨trivial, i⟩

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
        · rw [ite_eq_left hc] at hs' ⊢
          show (fillNeed f (fromPath ned (mas ax)) a m).bind (fillNeed f Need.none b) = _
          rw [ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) a v m hs']
          cases fillNeed f ned v m with
          | none => rfl
          | some m' => exact fillNeed_none f b m'
        · rw [ite_eq_right hc] at hs' ⊢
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
        · rw [ite_eq_left hc] at hs' ⊢
          show (fillNeed f (fromPath ned (mas ax)) a m).bind (fillNeed f Need.none b) = _
          rw [ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) a m hs']
          rfl
        · rw [ite_eq_right hc] at hs' ⊢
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

/-- **`+from-sure` returns only where no look is 0**: `(peg axe 0)` is a crash, and the model has it as `none`. -/
theorem fromSure_look0 {ax : Nat} {sur sur' : Sure LS} (h : fromSure ax sur = some sur') :
    0 ∉ HoonSet.toList sur.lok := by
  intro h0
  unfold fromSure at h
  by_cases ha : ax = 0
  · rw [ite_eq_left ha] at h; cases h
  · rw [ite_eq_right ha, ite_eq_left h0] at h; cases h

/-- What `+from-sure` gives at an axis above 1. -/
theorem fromSure_cases {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur') :
    (sur.ned = Need.none ∧ sur'.ned = Need.none ∧
      sur'.lok = (if HoonSet.isEmpty sur.lok then setOne ax else setRun (Hoon.pegF ax) sur.lok)) ∨
    (sur.ned ≠ Need.none ∧ sur'.ned = fromPath sur.ned ax ∧ sur'.lok = setRun (Hoon.pegF ax) sur.lok) := by
  unfold fromSure at h
  rw [ite_eq_right (by omega)] at h
  by_cases h0 : 0 ∈ HoonSet.toList sur.lok
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases hn : sur.ned = Need.none
  · rw [ite_eq_left hn, ite_eq_right (by omega)] at h
    cases h
    exact Or.inl ⟨hn, rfl, rfl⟩
  · rw [ite_eq_right hn] at h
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
    · rw [ite_eq_left he, (HoonSet.isEmpty_iff _).1 he]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro _ a ha; cases ha
      · intro _ y hy
        rw [(zmem_setOne _ _).1 hy, hs]; rfl
    · rw [ite_eq_right he]; exact run
  · rw [hl]; exact run

/-- On a noun without a part at `ax` a look fails, or the need is the need at `ax`. -/
theorem looks_from_none {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur') (s : Noun)
    (hs : slot? ax s = none) :
    (HoonSet.toList sur'.lok).all (fun a => (slot? a s).isSome) = false ∨ sur'.ned = fromPath sur.ned ax := by
  rcases fromSure_cases hax h with ⟨_, _, hl⟩ | ⟨_, hn, _⟩
  · refine Or.inl ?_
    rw [hl]
    by_cases he : HoonSet.isEmpty sur.lok = true
    · rw [ite_eq_left he]
      rw [Bool.eq_false_iff]
      intro hall
      have := (List.all_eq_true.1 hall) ax ((zmem_setOne _ _).2 rfl)
      rw [hs] at this; cases this
    · rw [ite_eq_right he]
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

theorem noBNN_fromSure {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur')
    (hp : NoBNN sur.ned) : NoBNN sur'.ned := by
  rcases fromSure_cases hax h with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
  · rw [h2]; trivial
  · rw [h2]; exact noBNN_fromPath _ hp ax (by omega)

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
        have hh : softHalves 0 P = some ((0, 1), (0, 1)) := by unfold softHalves; rw [ite_eq_left rfl]
        by_cases hc : cap ax = 2
        · rw [ite_eq_left hc] at hs' ⊢
          rw [softCut_pair_cell, hh]
          simp only [Option.getD_some]
          rw [softCut_none, cut_right]
          exact ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) a v 1 hs'
        · rw [ite_eq_right hc] at hs' ⊢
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
          rw [ite_eq_right hnode, ite_eq_right (by omega), ite_eq_right (by omega), c1, c2]
        by_cases hc : cap ax = 2
        · rw [ite_eq_left hc] at hs' hh ⊢
          rw [softCut_pair_cell, hh]
          simp only [Option.getD_some]
          rw [softCut_none, cut_right]
          exact ih (mas ax) (mas_lt ax h2) (mas_pos ax h2) a v hs'
        · rw [ite_eq_right hc] at hs' hh ⊢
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
    rw [ite_eq_left rfl, softCut_from0 sur k ned ax hax s v 1 hs]
    exact (softCut_zero sur k ned v pre).symm
  · rw [ite_eq_right hn]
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

/-! ## 4. `+soft-from` and `+from` on the entries of a need -/

/-- Two lists related element by element. -/
inductive Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Rel2 R [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → Rel2 R l l' → Rel2 R (a :: l) (b :: l')

theorem Rel2.imp {α β : Type} {R Q : α → β → Prop} : ∀ {l : List α} {l' : List β}, Rel2 R l l' →
    (∀ a b, a ∈ l → b ∈ l' → R a b → Q a b) → Rel2 Q l l'
  | _, _, Rel2.nil, _ => Rel2.nil
  | _, _, Rel2.cons h t, hi =>
    Rel2.cons (hi _ _ (List.mem_cons_self ..) (List.mem_cons_self ..) h)
      (Rel2.imp t (fun a b ha hb => hi a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)))

theorem Rel2.comp {α β γ : Type} {R : α → β → Prop} {Q : β → γ → Prop} {T : α → γ → Prop}
    (hT : ∀ a b c, R a b → Q b c → T a c) : ∀ {l : List α} {l' : List β} {l'' : List γ}, Rel2 R l l' →
    Rel2 Q l' l'' → Rel2 T l l''
  | _, _, _, Rel2.nil, Rel2.nil => Rel2.nil
  | _, _, _, Rel2.cons h t, Rel2.cons h' t' => Rel2.cons (hT _ _ _ h h') (Rel2.comp hT t t')

theorem Rel2.same {α : Type} {R : α → α → Prop} : ∀ (l : List α), (∀ a ∈ l, R a a) → Rel2 R l l
  | [], _ => Rel2.nil
  | a :: l, h => Rel2.cons (h a (List.mem_cons_self ..)) (Rel2.same l (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- Every element of the left list has its partner in the right list. -/
theorem Rel2.left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Rel2 R l l' →
    ∀ a ∈ l, ∃ b ∈ l', R a b
  | _, _, Rel2.nil, a, ha => by cases ha
  | _, _, Rel2.cons h t, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, hr⟩ := Rel2.left t a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem Rel2.map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} :
    ∀ {l : List α} {l' : List β}, Rel2 R l l' → (∀ a b, R a b → f a = g b) → l.map f = l'.map g
  | _, _, Rel2.nil, _ => rfl
  | _, _, Rel2.cons h t, hi => by rw [List.map_cons, List.map_cons, hi _ _ h, Rel2.map_eq t hi]

/-- The record that `+soft-from` gives the new label. -/
def fromPart (ax : Nat) (p : SoftPart) : SoftPart := ⟨p.o, p.node, if p.node = 0 then 1 else Hoon.pegF ax p.pre⟩

/-- **(ENT-SHAPE) of the need of the noun that holds the noun at `ax`** (`+from-sure`, `+need-from`), at the
prefix grown by `ax` (`+soft-from`, `+soft-make`). -/
theorem ShapeE.from {cn : Need} {node : Nat} {e : Need} {pre : Nat} (hpre : 1 ≤ pre) (hs : ShapeE cn node e pre) :
    ∀ (ax : Nat), 1 ≤ ax → ShapeE cn node (fromPath e ax) (Hoon.pegF ax pre) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha
    by_cases h1 : ax = 1
    · subst h1
      rw [zfromPath_one, zpeg_left pre hpre]; exact hs
    · have h2 : 2 ≤ ax := by omega
      obtain ⟨c1, c2⟩ := capmas_zpeg ax h2 pre hpre
      have hge := zpeg_ge ax pre hpre
      have IH := ih (mas ax) (mas_lt ax h2) (mas_pos ax h2)
      rw [zfromPath_step e h2]
      by_cases hc : cap ax = 2
      · rw [ite_eq_left hc, ShapeE]
        exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inl ⟨by rw [c1]; exact hc, by rw [c2]; exact IH⟩⟩))
      · rw [ite_eq_right hc, ShapeE]
        exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr ⟨by rw [c1]; exact hc, by rw [c2]; exact IH⟩⟩))

/-- **`+soft-from` meets `ShapeTr`**: the need that `+from-sure` gives, at the label whose prefix is grown by the
axis (`fromPart`), is of (ENT-SHAPE) against every callee's need that the need of the entry is. -/
theorem shapeTr_from {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur')
    (p : SoftPart) : ShapeTr p sur.ned (fromPart ax p) sur'.ned := by
  intro cn hs
  show ShapeE cn p.node sur'.ned (if p.node = 0 then 1 else Hoon.pegF ax p.pre)
  by_cases hn : p.node = 0
  · rw [hn]; exact ShapeE.zero _ _ _
  rw [ite_eq_right hn]
  by_cases h0 : p.pre = 0
  · rw [h0, zpeg_zero]; exact ShapeE.pre0 _ _ _
  rcases fromSure_cases hax h with ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
  · rw [h1] at hs
    rw [h2]
    rw [ShapeE] at hs
    rw [ShapeE]
    rcases hs with h | h | h
    · exact Or.inl h
    · exact absurd h h0
    · exact Or.inr (Or.inr h)
  · rw [h2]; exact ShapeE.from (by omega) hs ax (by omega)

/-- **(ENT-PATH) with (ENT-OFF) of the need of the noun that holds the noun at `ax`** (`+from-sure`,
`+need-from`), at the prefix grown by `ax`: the new pairs have `%none` beside the way. -/
theorem PathE.from {cn e : Need} {pre : Nat} (hpre : 1 ≤ pre) (hP : PathE cn e pre) :
    ∀ (ax : Nat), 1 ≤ ax → PathE cn (fromPath e ax) (Hoon.pegF ax pre) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha
    by_cases h1 : ax = 1
    · subst h1
      rw [zfromPath_one, zpeg_left pre hpre]; exact hP
    · have h2 : 2 ≤ ax := by omega
      obtain ⟨c1, c2⟩ := capmas_zpeg ax h2 pre hpre
      have hge := zpeg_ge ax pre hpre
      have IH := ih (mas ax) (mas_lt ax h2) (mas_pos ax h2)
      have hno : ∀ y ∈ flattenNeed Need.none, y ∉ flattenNeed cn := fun y hy => by simp [flattenNeed] at hy
      rw [zfromPath_step e h2]
      by_cases hc : cap ax = 2
      · rw [ite_eq_left hc, PathE]
        exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨by rw [c1]; exact hc, hno, by rw [c2]; exact IH⟩⟩)
      · rw [ite_eq_right hc, PathE]
        exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr ⟨by rw [c1]; exact hc, hno, by rw [c2]; exact IH⟩⟩)

/-- (ENT-REG) of the need of the noun that holds the noun at `ax`: it has the same registers. -/
theorem RegsE.from {cn : Need} {node : Nat} {e : Need} (hR : RegsE cn node e) (ax : Nat) (ha : 1 ≤ ax) :
    RegsE cn node (fromPath e ax) := by
  intro y hy
  rw [flatten_fromPath e ax ha] at hy
  exact hR y hy

/-- The three clauses of the need of the noun that holds the noun at `ax`, at the prefix grown by `ax`. -/
theorem EntR.from {cn : Need} {node : Nat} {e : Need} {pre : Nat} (hpre : 1 ≤ pre) (hE : EntR cn node e pre)
    (ax : Nat) (ha : 1 ≤ ax) : EntR cn node (fromPath e ax) (Hoon.pegF ax pre) :=
  ⟨ShapeE.from hpre hE.shape ax ha, RegsE.from hE.regs ax ha, PathE.from hpre hE.path ax ha⟩

/-- **`+soft-from` hands the three clauses on**: the need that `+from-sure` gives, at the label whose prefix is
grown by the axis (`fromPart`), meets `EntR` against every callee's need that the need of the entry does. -/
theorem entR_from {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur')
    (p : SoftPart) (cn : Need) (hE : EntR cn p.node sur.ned p.pre) :
    EntR cn (fromPart ax p).node sur'.ned (fromPart ax p).pre := by
  have hsh : ShapeE cn (fromPart ax p).node sur'.ned (fromPart ax p).pre := shapeTr_from hax h p cn hE.shape
  refine ⟨hsh, ?_, ?_⟩
  · show RegsE cn p.node sur'.ned
    rcases fromSure_cases hax h with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · rw [h2]; intro y hy; simp [flattenNeed] at hy
    · rw [h2]; exact RegsE.from hE.regs ax (by omega)
  · show PathE cn sur'.ned (if p.node = 0 then 1 else Hoon.pegF ax p.pre)
    rcases fromSure_cases hax h with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · rw [h2]; simp [PathE]
    · rw [h2]
      by_cases hn : p.node = 0
      · rw [ite_eq_left hn]; exact PathE.one _ _
      rw [ite_eq_right hn]
      by_cases h0 : p.pre = 0
      · have hp0 : PathE cn sur.ned 0 := by rw [← h0]; exact hE.path
        have hoff := PathE.zero_off hp0
        rw [h0, zpeg_zero, zfromPath_step _ hax]
        have hfl := flatten_fromPath sur.ned (mas ax) (mas_pos ax hax)
        have hno : ∀ y ∈ flattenNeed Need.none, y ∉ flattenNeed cn := fun y hy => by simp [flattenNeed] at hy
        have hof : ∀ y ∈ flattenNeed (fromPath sur.ned (mas ax)), y ∉ flattenNeed cn := by
          intro y hy
          rw [hfl] at hy
          exact hoff y hy
        by_cases hc : cap ax = 2
        · rw [ite_eq_left hc, PathE]; exact Or.inr (Or.inl ⟨rfl, hof, hno⟩)
        · rw [ite_eq_right hc, PathE]; exact Or.inr (Or.inl ⟨rfl, hno, hof⟩)
      · exact PathE.from (by omega) hE.path ax (by omega)

/-- **The gate of `+soft-from`**: an entry at a block is as it was; an entry at a soft label is at the fresh label
`bo-gen`, the old label retired. -/
theorem softFromEnt_spec {ax : Nat} {e e' : LazyEnt LS} {s s1 : GenSf TM} (h : softFromEnt ax e s = some (e', s1)) :
    (HoonMap.get s.sofp e.o = none ∧ e' = e ∧ s1 = s) ∨
    (∃ p, HoonMap.get s.sofp e.o = some p ∧ e' = { e with o := s.g.bo } ∧
      s1 = ⟨{ s.g with bo := s.g.bo + 1 }, s.soft, HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo (fromPart ax p)⟩) := by
  unfold softFromEnt at h
  obtain ⟨p0, s0, hp, h⟩ := bind_some h
  have hp' : some (HoonMap.get s.sofp e.o, s) = some (p0, s0) := hp
  cases hp'
  cases hg : HoonMap.get s.sofp e.o with
  | none =>
    rw [hg] at h
    have h' : some (e, s) = some (e', s1) := h
    cases h'
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | some p =>
    rw [hg] at h
    obtain ⟨x, s2, h2, hb⟩ := bind_some h
    have e2 : s2 = s := by
      unfold softSaneGot at h2
      rw [hg] at h2
      simp only [Option.bind_some] at h2
      split at h2
      · cases h2; rfl
      · cases h2
    subst e2
    by_cases hz : p.node ≠ 0 ∧ p.pre = 0
    · rw [ite_eq_left hz] at hb; cases hb
    rw [ite_eq_right hz] at hb
    obtain ⟨u, s3, h3, hc⟩ := bind_some hb
    have h3' : some ((), (⟨s2.g, s2.soft, HoonMap.del s2.sofp e.o⟩ : GenSf TM)) = some (u, s3) := h3
    cases h3'
    obtain ⟨n, s4, h4, hd⟩ := bind_some hc
    have h4' : some (s2.g.bo, (⟨{ s2.g with bo := s2.g.bo + 1 }, s2.soft,
        HoonMap.put (HoonMap.del s2.sofp e.o) s2.g.bo (fromPart ax p)⟩ : GenSf TM)) = some (n, s4) := h4
    cases h4'
    have h' : some (({ e with o := s2.g.bo } : LazyEnt LS), (⟨{ s2.g with bo := s2.g.bo + 1 }, s2.soft,
        HoonMap.put (HoonMap.del s2.sofp e.o) s2.g.bo (fromPart ax p)⟩ : GenSf TM)) = some (e', s1) := hd
    cases h'
    exact Or.inr ⟨p, rfl, rfl, rfl⟩

/-- An entry after `+soft-from`, against the entry before: the way and the need are the same; an entry at a block
is at its block, an entry at a soft label is at a new label with the record `fromPart`. -/
def SF (ax : Nat) (s s' : GenSf TM) (e' e : LazyEnt LS) : Prop :=
  e'.way = e.way ∧ e'.sure = e.sure ∧
    ((HoonMap.get s.sofp e.o = none ∧ e'.o = e.o) ∨
      ∃ p, HoonMap.get s.sofp e.o = some p ∧ s.g.bo ≤ e'.o ∧ HoonMap.get s'.sofp e'.o = some (fromPart ax p))

/-- What `+soft-from` does to the state, for the entries `es` handed back as `es'`. -/
structure SFInv (ax : Nat) (es : List (LazyEnt LS)) (s s' : GenSf TM) (es' : List (LazyEnt LS)) : Prop where
  /-- the code is the same: only `bo-gen` moves -/
  g : s'.g = { s.g with bo := s'.g.bo }
  bo : s.g.bo ≤ s'.g.bo
  soft : s'.soft = s.soft
  /-- an old label that is no entry's is as it was -/
  keep : ∀ l, l < s.g.bo → (∀ e ∈ es, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l
  /-- an old label that is alive after was alive before, with its record -/
  old : ∀ l p, l < s.g.bo → HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p
  /-- the label of an entry at a soft label is retired -/
  gone : ∀ e ∈ es, (HoonMap.get s.sofp e.o).isSome = true → HoonMap.get s'.sofp e.o = none
  /-- a new label is below the new `bo-gen` and names the call of an entry at a soft label -/
  new : ∀ l p', s.g.bo ≤ l → HoonMap.get s'.sofp l = some p' →
    l < s'.g.bo ∧ ∃ e ∈ es, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p'.o = p.o ∧ p'.node = p.node
  rel : Rel2 (SF ax s s') es' es
  /-- the entries are at different places still -/
  nodup : (es'.map (·.o)).Nodup
  /-- (NODES) is kept: a label named anew names the node that it named (`fromPart`) -/
  nodes : NodesOK s.sofp → NodesOK s'.sofp

/-- Every label behind `+soft-from` names the call and the node of a label before. -/
theorem SFInv.labSub {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es') :
    LabSub s s' := fun l p' hl => by
  by_cases hlt : l < s.g.bo
  · exact ⟨l, p', I.old l p' hlt hl, rfl, fun _ hm => hm⟩
  · obtain ⟨_, e, _, p, hp, hpo, hnode⟩ := I.new l p' (Nat.le_of_not_lt hlt) hl
    exact ⟨e.o, p, hp, hpo, fun m hm => by rw [hnode]; exact hm⟩

/-- A state against itself, when no entry is at a soft label. -/
theorem SFInv.refl (ax : Nat) (es : List (LazyEnt LS)) (s : GenSf TM)
    (hn : ∀ e ∈ es, HoonMap.get s.sofp e.o = none) (hnew : ∀ l, s.g.bo ≤ l → HoonMap.get s.sofp l = none)
    (hnd : (es.map (·.o)).Nodup) :
    SFInv ax es s s es :=
  ⟨rfl, Nat.le_refl _, rfl, fun _ _ _ => rfl, fun _ _ _ h => h,
    fun e he h => (by rw [hn e he] at h; cases h),
    fun l p' hl h => (by rw [hnew l hl] at h; cases h),
    Rel2.same es (fun e he => ⟨rfl, rfl, Or.inl ⟨hn e he, rfl⟩⟩), hnd, id⟩

/-- An old label that is the label of no entry at a soft label is as it was. -/
theorem SFInv.same {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es') {l : Nat}
    (hl : l < s.g.bo) (h : ∀ e ∈ es, (HoonMap.get s.sofp e.o).isSome = true → e.o ≠ l) :
    HoonMap.get s'.sofp l = HoonMap.get s.sofp l := by
  by_cases hex : ∃ e ∈ es, e.o = l
  · obtain ⟨e, he, rfl⟩ := hex
    have hn : HoonMap.get s.sofp e.o = none := by
      cases hg : HoonMap.get s.sofp e.o with
      | none => rfl
      | some p => exact absurd rfl (h e he (by rw [hg]; rfl))
    rw [hn]
    cases hg : HoonMap.get s'.sofp e.o with
    | none => rfl
    | some p => rw [I.old _ p hl hg] at hn; cases hn
  · exact I.keep l hl (fun e he heq => hex ⟨e, he, heq⟩)

/-- **The `spin` of `+soft-from`.** -/
theorem softFromEnts_spec (ax : Nat) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM) (es' : List (LazyEnt LS)),
    softFromEnts ax es s = some (es', s') →
    (∀ e ∈ es, e.o < s.g.bo) → (es.map (·.o)).Nodup → (∀ l, s.g.bo ≤ l → HoonMap.get s.sofp l = none) →
    SFInv ax es s s' es'
  | [], s, s', es', h, _, _, hnew => by
    have h' : some (([] : List (LazyEnt LS)), s) = some (es', s') := h
    cases h'
    exact SFInv.refl ax [] s (fun e he => by cases he) hnew List.nodup_nil
  | e :: rest, s, s', es', h, hlt, hnd, hnew => by
    unfold softFromEnts at h
    obtain ⟨e', s1, h1, h⟩ := bind_some h
    obtain ⟨r, sX, h2, h⟩ := bind_some h
    have h' : some (e' :: r, sX) = some (es', s') := h
    cases h'
    have hnd' : (rest.map (·.o)).Nodup := (List.nodup_cons.1 hnd).2
    have hne : ∀ x ∈ rest, x.o ≠ e.o := fun x hx heq =>
      (List.nodup_cons.1 hnd).1 (List.mem_map.2 ⟨x, hx, heq⟩)
    have hlt' : ∀ x ∈ rest, x.o < s.g.bo := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    rcases softFromEnt_spec h1 with ⟨hn, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩
    · have I := softFromEnts_spec ax rest s1 s' r h2 hlt' hnd' hnew
      refine ⟨I.g, I.bo, I.soft, fun l hl hall => I.keep l hl (fun x hx => hall x (List.mem_cons_of_mem _ hx)),
        I.old, ?_, ?_, Rel2.cons ⟨rfl, rfl, Or.inl ⟨hn, rfl⟩⟩ I.rel, ?_, I.nodes⟩
      · intro x hx hsome
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hn] at hsome; cases hsome
        · exact I.gone x hx hsome
      · intro l p' hl hsome
        obtain ⟨a, x, hx, q, hq, hpo⟩ := I.new l p' hl hsome
        exact ⟨a, x, List.mem_cons_of_mem _ hx, q, hq, hpo⟩
      · rw [List.map_cons]
        refine List.nodup_cons.2 ⟨fun hmem => ?_, I.nodup⟩
        obtain ⟨x', hx', heq⟩ := List.mem_map.1 hmem
        obtain ⟨x, hx, _, _, hc⟩ := Rel2.left I.rel x' hx'
        rcases hc with ⟨_, c2⟩ | ⟨q, _, c2, _⟩
        · exact hne x hx (by rw [← c2]; exact heq)
        · have := hlt e'  (List.mem_cons_self ..)
          have h3 : x'.o = e'.o := heq
          omega
    · -- the state after the first entry
      have hs1 : ∀ l, HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo (fromPart ax p)) l =
          if l = s.g.bo then some (fromPart ax p) else if l = e.o then none else HoonMap.get s.sofp l := by
        intro l; rw [HoonMap.get_put, HoonMap.get_del]
      have heo : e.o < s.g.bo := hlt e (List.mem_cons_self ..)
      have I := softFromEnts_spec ax rest _ s' r h2 (fun x hx => Nat.lt_succ_of_lt (hlt' x hx)) hnd'
        (fun l hl => by
          have hl' : s.g.bo + 1 ≤ l := hl
          show HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo (fromPart ax p)) l = none
          rw [hs1, ite_eq_right (by omega)]
          split
          · rfl
          · exact hnew l (by omega))
      have Ibo : s.g.bo + 1 ≤ s'.g.bo := I.bo
      have Ikeep : ∀ l, l < s.g.bo + 1 → (∀ x ∈ rest, x.o ≠ l) → HoonMap.get s'.sofp l =
          HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo (fromPart ax p)) l := I.keep
      have Iold : ∀ l q, l < s.g.bo + 1 → HoonMap.get s'.sofp l = some q →
          HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo (fromPart ax p)) l = some q := I.old
      have hnewl : HoonMap.get s'.sofp s.g.bo = some (fromPart ax p) := by
        rw [Ikeep s.g.bo (by omega) (fun x hx => Nat.ne_of_lt (hlt' x hx)), hs1, ite_eq_left rfl]
      refine ⟨I.g, by omega, I.soft, ?_, ?_, ?_, ?_, Rel2.cons ⟨rfl, rfl, Or.inr ⟨p, hp, Nat.le_refl _, hnewl⟩⟩ ?_,
        ?_, fun hN => I.nodes ((hN.del e.o).put s.g.bo (fromPart ax p) (fun l q hl hq ho => ?_))⟩
      rotate_right
      · -- (NODES): the new name has the node of the label that is retired
        rw [HoonMap.get_del] at hq
        by_cases hle : l = e.o
        · rw [ite_eq_left hle] at hq; cases hq
        · rw [ite_eq_right hle] at hq
          exact (hN l e.o q p hq hp hle ho).symm
      · intro l hl hall
        rw [Ikeep l (by omega) (fun x hx => hall x (List.mem_cons_of_mem _ hx)), hs1, ite_eq_right (by omega),
          ite_eq_right (fun h => hall e (List.mem_cons_self ..) h.symm)]
      · intro l q hl hsome
        have := Iold l q (by omega) hsome
        rw [hs1, ite_eq_right (by omega)] at this
        split at this
        · cases this
        · exact this
      · intro x hx hsome
        rcases List.mem_cons.1 hx with rfl | hx
        · cases hg : HoonMap.get s'.sofp x.o with
          | none => rfl
          | some q =>
            have := Iold x.o q (by omega) hg
            rw [hs1, ite_eq_right (by omega), ite_eq_left rfl] at this
            cases this
        · refine I.gone x hx ?_
          show (HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo (fromPart ax p)) x.o).isSome = true
          rw [hs1, ite_eq_right (Nat.ne_of_lt (hlt' x hx)), ite_eq_right (hne x hx)]
          exact hsome
      · intro l p' hl hsome
        by_cases hlb : l = s.g.bo
        · subst hlb
          rw [hnewl] at hsome
          cases hsome
          exact ⟨by omega, e, List.mem_cons_self .., p, hp, rfl, rfl⟩
        · obtain ⟨a, x, hx, q, hq, hpo⟩ := I.new l p' (by show s.g.bo + 1 ≤ l; omega) hsome
          have hq' : HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo (fromPart ax p)) x.o = some q := hq
          rw [hs1, ite_eq_right (Nat.ne_of_lt (hlt' x hx)), ite_eq_right (hne x hx)] at hq'
          exact ⟨a, x, List.mem_cons_of_mem _ hx, q, hq', hpo⟩
      · refine Rel2.imp I.rel (fun a b _ hb hab => ?_)
        obtain ⟨hw, hsu, hcase⟩ := hab
        refine ⟨hw, hsu, ?_⟩
        have hbo : HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo (fromPart ax p)) b.o =
            HoonMap.get s.sofp b.o := by
          rw [hs1, ite_eq_right (Nat.ne_of_lt (hlt' b hb)), ite_eq_right (hne b hb)]
        rcases hcase with ⟨h1', h2'⟩ | ⟨q, h1', h2', h3'⟩
        · exact Or.inl ⟨by rw [← hbo]; exact h1', h2'⟩
        · exact Or.inr ⟨q, by rw [← hbo]; exact h1', by have : s.g.bo + 1 ≤ a.o := h2'; omega, h3'⟩
      · rw [List.map_cons]
        refine List.nodup_cons.2 ⟨fun hmem => ?_, I.nodup⟩
        obtain ⟨x', hx', heq⟩ := List.mem_map.1 hmem
        obtain ⟨x, hx, _, _, hc⟩ := Rel2.left I.rel x' hx'
        have h3 : x'.o = s.g.bo := heq
        rcases hc with ⟨_, c2⟩ | ⟨q, _, c2, _⟩
        · have := hlt' x hx
          omega
        · have c2' : s.g.bo + 1 ≤ x'.o := c2
          omega

/-- **`+soft-from`.** -/
theorem softFrom_spec {ax : Nat} {laz laz1 : Lazy LS} {s s1 : GenSf TM} (h : softFrom ax laz s = some (laz1, s1))
    (hlt : ∀ e ∈ laz.ents, e.o < s.g.bo) (hnd : (laz.ents.map (·.o)).Nodup)
    (hnew : ∀ l, s.g.bo ≤ l → HoonMap.get s.sofp l = none) :
    laz1.sure = laz.sure ∧ SFInv ax laz.ents s s1 laz1.ents := by
  unfold softFrom at h
  by_cases he : laz.ents.isEmpty = true
  · rw [ite_eq_left he] at h
    cases h
    refine ⟨rfl, SFInv.refl ax _ s (fun e hin => ?_) hnew hnd⟩
    rw [List.isEmpty_iff] at he
    rw [he] at hin; cases hin
  · rw [ite_eq_right he] at h
    by_cases ha : (!(laz.ents.any fun e => (HoonMap.get s.sofp e.o).isSome)) = true
    · rw [ite_eq_left ha] at h
      cases h
      refine ⟨rfl, SFInv.refl ax _ s (fun e hin => ?_) hnew hnd⟩
      cases hg : HoonMap.get s.sofp e.o with
      | none => rfl
      | some p =>
        have : (laz.ents.any fun e => (HoonMap.get s.sofp e.o).isSome) = true :=
          List.any_eq_true.2 ⟨e, hin, by rw [hg]; rfl⟩
        rw [this] at ha; cases ha
    · rw [ite_eq_right ha] at h
      cases hx : softFromEnts ax laz.ents s with
      | none =>
        have h' : (softFromEnts ax laz.ents s).bind (fun p => some ((⟨laz.sure, p.1⟩ : Lazy LS), p.2)) = some (laz1, s1) := h
        rw [hx] at h'; cases h'
      | some r =>
        have h' : (softFromEnts ax laz.ents s).bind (fun p => some ((⟨laz.sure, p.1⟩ : Lazy LS), p.2)) = some (laz1, s1) := h
        rw [hx] at h'
        cases h'
        exact ⟨rfl, softFromEnts_spec ax laz.ents s r.2 r.1 hx hlt hnd hnew⟩

/-- An entry after `+from`, against the entry before. -/
def FR (ax : Nat) (e' e : LazyEnt LS) : Prop := e'.o = e.o ∧ e'.way = e.way ∧ fromSure ax e.sure = some e'.sure

theorem fromEnts_rel (ax : Nat) : ∀ (es es' : List (LazyEnt LS)), fromEnts ax es = some es' → Rel2 (FR ax) es' es
  | [], es', h => by
    have h' : some ([] : List (LazyEnt LS)) = some es' := h
    cases h'; exact Rel2.nil
  | e :: rest, es', h => by
    unfold fromEnts at h
    cases h1 : fromSure ax e.sure with
    | none => rw [h1] at h; cases h
    | some s' =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      unfold entNe at h
      split at h
      · cases h
      · simp only [Option.bind_some] at h
        cases h2 : fromEnts ax rest with
        | none => rw [h2] at h; cases h
        | some r =>
          rw [h2] at h
          cases h
          exact Rel2.cons ⟨rfl, rfl, h1⟩ (fromEnts_rel ax rest r h2)

/-- **An entry after `+soft-from` and `+from`, against the entry of the goal's need**: its need is
`(from-sure ax)` of the need; an entry at a block is at its block; an entry at a soft label is at a new label with
the record `fromPart`. -/
def ER (ax : Nat) (s s' : GenSf TM) (e' e : LazyEnt LS) : Prop :=
  e'.way = e.way ∧ fromSure ax e.sure = some e'.sure ∧
    ((HoonMap.get s.sofp e.o = none ∧ e'.o = e.o) ∨
      ∃ p, HoonMap.get s.sofp e.o = some p ∧ s.g.bo ≤ e'.o ∧ HoonMap.get s'.sofp e'.o = some (fromPart ax p))

/-- **`+soft-from`, then `+from`.** -/
theorem softFrom_from {ax : Nat} {laz laz1 laz2 : Lazy LS} {s s1 : GenSf TM}
    (h : softFrom ax laz s = some (laz1, s1)) (h2 : fromL ax laz1 = some laz2)
    (hlt : ∀ e ∈ laz.ents, e.o < s.g.bo) (hnd : (laz.ents.map (·.o)).Nodup)
    (hnew : ∀ l, s.g.bo ≤ l → HoonMap.get s.sofp l = none) :
    fromSure ax laz.sure = some laz2.sure ∧ SFInv ax laz.ents s s1 laz1.ents ∧
      Rel2 (ER ax s s1) laz2.ents laz.ents ∧ (laz2.ents.map (·.o)).Nodup := by
  obtain ⟨hs, I⟩ := softFrom_spec h hlt hnd hnew
  unfold fromL at h2
  cases h3 : fromSure ax laz1.sure with
  | none => rw [h3] at h2; cases h2
  | some su =>
    rw [h3] at h2
    simp only [Option.bind_some] at h2
    cases h4 : fromEnts ax laz1.ents with
    | none => rw [h4] at h2; cases h2
    | some es =>
      rw [h4] at h2
      cases h2
      refine ⟨by rw [← hs]; exact h3, I, ?_, ?_⟩
      · refine Rel2.comp (fun a b c hab hbc => ?_) (fromEnts_rel ax _ _ h4) I.rel
        obtain ⟨ho, hw, hf⟩ := hab
        obtain ⟨hw', hsu, hcase⟩ := hbc
        refine ⟨hw.trans hw', by rw [← hsu]; exact hf, ?_⟩
        rcases hcase with ⟨c1, c2⟩ | ⟨p, c1, c2, c3⟩
        · exact Or.inl ⟨c1, ho.trans c2⟩
        · exact Or.inr ⟨p, c1, by rw [ho]; exact c2, by rw [ho]; exact c3⟩
      · have e : es.map (·.o) = laz1.ents.map (·.o) :=
          Rel2.map_eq (fromEnts_rel ax _ _ h4) (fun a b hab => hab.1)
        show (es.map (·.o)).Nodup
        rw [e]; exact I.nodup

/-! ## 5. The state after `+soft-from`, and the requests of the two needs -/

theorem SFInv.blocks {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es') :
    s'.g.blocks = s.g.blocks := congrArg (·.blocks) I.g

theorem SFInv.cond {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es') :
    s'.g.cond = s.g.cond := congrArg (·.cond) I.g

theorem SFInv.re {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es') :
    s'.g.re = s.g.re := congrArg (·.re) I.g

theorem SFInv.tags {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es') :
    s'.g.tags = s.g.tags := congrArg (·.tags) I.g

theorem SFInv.drop {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es') :
    s'.g.drop = s.g.drop := congrArg (·.drop) I.g

theorem SFInv.unp {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es') (o : Nat) :
    HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o := by
  rw [get_unpM, get_unpM, I.blocks, I.cond]

/-- (REC-W) is kept by `+soft-from`: the open calls and the open code are the same. -/
theorem SFInv.recW {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es')
    (h : RecW s) : RecW s' := h.frame I.soft (fun o _ _ => I.unp o)

/-- (BOND-POS) is kept by `+soft-from`: no block changes its open code, and a label named anew names the call and the
node that it named. -/
theorem SFInv.bk {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es') :
    BK s s' := BK.mk (fun al _ hB =>
  hB.ofFrame al I.soft (fun o _ _ => I.unp o) (fun l p' hl => by
    by_cases hlt : l < s.g.bo
    · exact ⟨l, p', I.old l p' hlt hl, rfl, al.subRefl _⟩
    · obtain ⟨_, e, _, p, hp, hpo, hnode⟩ := I.new l p' (Nat.le_of_not_lt hlt) hl
      exact ⟨e.o, p, hp, hpo, by rw [hnode]; exact al.subRefl _⟩)) I.recW

/-- **The state after `+soft-from` is well formed.** -/
theorem SFInv.ok {ax : Nat} {es es' : List (LazyEnt LS)} {s s' : GenSf TM} (I : SFInv ax es s s' es')
    (hok : StOK s) : StOK s' := by
  have eb := I.blocks
  have ec := I.cond
  have er := I.re
  have et := I.tags
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  refine ⟨by rw [I.drop]; exact hok.nodrop, ?_, ⟨rank, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    hok.dom.mono I.bo (fun x b' hb' => Or.inl ⟨b', by rw [← eb]; exact hb', rfl, fun h => by rw [← et]; exact h⟩)
      (fun o c' hc' => ⟨c', by rw [← I.soft]; exact hc', rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun o ho => by rw [I.soft]; exact ho)
      (fun l p hp => by
        by_cases hl : l < s.g.bo
        · exact ⟨l, p, I.old l p hl hp, rfl⟩
        · obtain ⟨_, e, _, q, hq, hpo⟩ := I.new l p (Nat.le_of_not_lt hl) hp
          exact ⟨e.o, q, hq, hpo.1.symm⟩) (I.nodes hok.dom.nodes)
      (hok.dom.shape.same eb et I.soft hok.soft.regs (fun r _ hx => by rw [ec]; exact hx)),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, fun o e he hk2 ep body ha =>
      Nat.lt_of_lt_of_le (hok.soft.epi o e (by rw [← I.soft]; exact he) hk2 ep body ha) I.bo⟩,
    ⟨Nat.lt_of_lt_of_le hok.zero.1 I.bo, by rw [eb]; exact hok.zero.2⟩⟩
  · intro o b hb; rw [eb] at hb
    exact ⟨Nat.lt_of_lt_of_le (hok.lab o b hb).1 I.bo, fun t ht => Nat.lt_of_lt_of_le ((hok.lab o b hb).2 t ht) I.bo⟩
  · intro o b hb; rw [eb] at hb; exact hrank o b hb
  · intro o e he; rw [I.soft] at he; exact hrankS o e he
  · intro o b hb; rw [eb] at hb; rw [er]; exact hok.defs o b hb
  · intro k e hk; rw [ec] at hk; rw [er]; exact hok.cond k e hk
  · intro o b hb; rw [eb] at hb; rw [er]; exact hok.uses o b hb
  · intro l p hp
    rw [I.soft]
    by_cases hl : l < s.g.bo
    · exact hok.sofp l p (I.old l p hl hp)
    · obtain ⟨_, e, _, q, hq, hpo⟩ := I.new l p (Nat.le_of_not_lt hl) hp
      rw [hpo.1]; exact hok.sofp e.o q hq
  · intro o t ht; rw [et] at ht; exact Nat.lt_of_lt_of_le (hok.tagl o t ht) I.bo
  · intro o e he; rw [I.soft] at he; rw [eb]; exact hok.soft.key o e he
  · intro o e he hk; rw [I.soft] at he; exact Nat.lt_of_lt_of_le (hok.soft.out o e he hk) I.bo
  · intro o e he; rw [I.soft] at he; rw [er]; exact hok.soft.regs o e he
  · intro o e he; rw [I.soft] at he; rw [er]; exact hok.soft.pros o e he
  · intro o e he; rw [I.soft] at he; rw [er]; exact hok.soft.req o e he
  · intro l p hp
    rw [eb]
    by_cases hl : l < s.g.bo
    · exact ⟨Nat.lt_of_lt_of_le hl I.bo, (hok.soft.lab l p (I.old l p hl hp)).2⟩
    · refine ⟨(I.new l p (Nat.le_of_not_lt hl) hp).1, ?_⟩
      cases hb : HoonMap.get s.g.blocks l with
      | none => rfl
      | some b => exact absurd (hok.lab l b hb).1 hl

/-- The requests of the entries of the two needs do the same at a block: an entry at a block asks at its block
for the part at `ax` what it asked for the whole, and an entry at a soft label is at no block on either side. -/
theorem fills_ER {ax : Nat} (hax : 2 ≤ ax) {sa sb : GenSf TM} (subj v : Noun) (hs : slot? ax subj = some v)
    (f : Form) (x : Nat) (hx : HoonMap.get sa.sofp x = none) (hxlt : x < sa.g.bo) :
    ∀ {es2 es : List (LazyEnt LS)}, Rel2 (ER ax sa sb) es2 es → ∀ m,
      fills m ((es2.map fun e => (⟨e.o, e.sure, subj, f⟩ : Req)).filter (·.o == x)) =
        fills m ((es.map fun e => (⟨e.o, e.sure, v, f⟩ : Req)).filter (·.o == x))
  | _, _, Rel2.nil, _ => rfl
  | _, _, @Rel2.cons _ _ _ e2 e l2 l hR t, m => by
    obtain ⟨_, hsu, hcase⟩ := hR
    have ih := fills_ER hax subj v hs f x hx hxlt t
    rw [List.map_cons, List.map_cons]
    rcases hcase with ⟨_, ho⟩ | ⟨p, hp, hge, _⟩
    · by_cases hxo : e.o = x
      · rw [List.filter_cons_of_pos (by simp [ho, hxo]), List.filter_cons_of_pos (by simp [hxo]), fills_cons,
          fills_cons, fillReq_from hax hsu subj v hs m e2.o e.o f]
        congr 1; funext m1; exact ih m1
      · rw [List.filter_cons_of_neg (by simp [ho, hxo]), List.filter_cons_of_neg (by simp [hxo])]
        exact ih m
    · have h1 : e.o ≠ x := fun h => by rw [h, hx] at hp; cases hp
      have h2 : e2.o ≠ x := by omega
      rw [List.filter_cons_of_neg (by simp [h2]), List.filter_cons_of_neg (by simp [h1])]
      exact ih m

/-- The requests at soft labels count through the records of the labels only. -/
theorem pend_congr_sofp {s s' : GenSf TM} (M : List Req)
    (h : ∀ q ∈ M, HoonMap.get s'.sofp q.o = HoonMap.get s.sofp q.o) (x : Nat) : pend s' M x = pend s M x := by
  unfold pend
  have e1 : M.filter (atBond s' x) = M.filter (atBond s x) :=
    List.filter_congr (fun q hq => by simp only [atBond, h q hq])
  rw [e1]
  exact mapM_congr_mem (fun q hq => by unfold takePend; rw [h q (List.mem_filter.1 hq).1])

/-- **(SOFT-FROM-CUT) for the entries of a need**: the nouns that the soft labels of the two needs hand to the
call `x` have the same cuts. -/
theorem pend_ER {ax : Nat} (hax : 2 ≤ ax) {sa sb : GenSf TM} (subj v : Noun) (hs : slot? ax subj = some v)
    (f : Form) (cal : List Nat) (sur : NeedOrd) (k : Sock) (x : Nat)
    (hold : ∀ l p, l < sa.g.bo → HoonMap.get sb.sofp l = some p → HoonMap.get sa.sofp l = some p) :
    ∀ {es2 es : List (LazyEnt LS)}, Rel2 (ER ax sa sb) es2 es → (∀ e ∈ es, e.o < sa.g.bo) →
      TakenR cal sur k (pend sa (es.map fun e => (⟨e.o, e.sure, v, f⟩ : Req)) x)
        (pend sb (es2.map fun e => (⟨e.o, e.sure, subj, f⟩ : Req)) x)
  | _, _, Rel2.nil, _ => TakenR.refl _ _ _ _
  | _, _, @Rel2.cons _ _ _ e2 e l2 l hR t, hlt => by
    obtain ⟨_, hsu, hcase⟩ := hR
    have ih := pend_ER hax subj v hs f cal sur k x hold t (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.map_cons]
    show TakenR cal sur k (pend sa ([_] ++ _) x) (pend sb ([_] ++ _) x)
    rw [pend_append, pend_append]
    refine TakenR.append ?_ ih
    rw [pend_one, pend_one]
    rcases hcase with ⟨hn, ho⟩ | ⟨p, hp, hge, hp2⟩
    · have hn2 : HoonMap.get sb.sofp e2.o = none := by
        rw [ho]
        cases hg : HoonMap.get sb.sofp e.o with
        | none => rfl
        | some q => rw [hold e.o q (hlt e (List.mem_cons_self ..)) hg] at hn; cases hn
      have b1 : atBond sa x ⟨e.o, e.sure, v, f⟩ = false := by simp only [atBond, hn]
      have b2 : atBond sb x ⟨e2.o, e2.sure, subj, f⟩ = false := by simp only [atBond, hn2]
      rw [b1, b2]
      exact TakenR.refl _ _ _ _
    · have b1 : atBond sa x ⟨e.o, e.sure, v, f⟩ = (p.o == x) := by simp only [atBond, hp]
      have b2 : atBond sb x ⟨e2.o, e2.sure, subj, f⟩ = (p.o == x) := by simp only [atBond, hp2, fromPart]
      rw [b1, b2]
      by_cases hpx : (p.o == x) = true
      · rw [ite_eq_left hpx, ite_eq_left hpx]
        have t1 : takePend sa ⟨e.o, e.sure, v, f⟩ =
            if noLax e.sure.ned then some ⟨v, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩
            else Option.none := by simp only [takePend, hp, Option.bind_some]
        have t2 : takePend sb ⟨e2.o, e2.sure, subj, f⟩ =
            if noLax e.sure.ned then some ⟨subj, e2.sure.ned, HoonSet.toList e2.sure.lok, p.node,
              if p.node = 0 then 1 else Hoon.pegF ax p.pre⟩
            else Option.none := by
          simp only [takePend, hp2, Option.bind_some, fromPart, noLax_fromSure hax hsu]
        rw [t1, t2]
        by_cases hnl : noLax e.sure.ned = true
        · rw [ite_eq_left hnl, ite_eq_left hnl]
          show CutR cal (cutAll sur k [_]) (cutAll sur k [_])
          rw [cutAll_one, cutAll_one]
          have ec : cutOne sur k ⟨subj, e2.sure.ned, HoonSet.toList e2.sure.lok, p.node,
              if p.node = 0 then 1 else Hoon.pegF ax p.pre⟩ =
              cutOne sur k ⟨v, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩ := by
            simp only [cutOne]
            rw [looks_from hax hsu subj v hs, softCut_fromSure sur k hax hsu p.node p.pre subj v hs]
          rw [ec]
          exact CutR.refl _ _
        · rw [ite_eq_right hnl, ite_eq_right hnl]
          trivial
      · rw [ite_eq_right hpx, ite_eq_right hpx]
        exact TakenR.refl _ _ _ _

/-! ## 6. The run toward a need: the goal's target under the need handed back -/

set_option maxHeartbeats 1600000 in
/-- **`[%0 ax]` toward `[%next laz th]`, the axis in the subject.**  The run of the state after `+soft-from` from
`then` under the need handed back about the subject is the run of the state before under the goal's need about
the part at `ax`. -/
theorem zero_next_run {ax : Nat} (hax : 2 ≤ ax) {sa sb : GenSf TM} {laz laz1 laz2 : Lazy LS} {th : Jmp}
    (hok : StOK sa) (hG : GoalN sa laz th)
    (hsu : fromSure ax laz.sure = some laz2.sure) (I : SFInv ax laz.ents sa sb laz1.ents)
    (R : Rel2 (ER ax sa sb) laz2.ents laz.ents)
    (w : World σ) (subj v : Noun) (hs : slot? ax subj = some v) (rs : List Rider) (f : Form)
    (hW : WOld w sa (laz :: rs.map (·.1))) (hN : NeedsOK sa (rs.map (·.1)))
    (hL : LabApart sa laz (ridersE rs ++ w.frames)) :
    RunS (gul := gul) w sb (jmp0 th.there) (about subj th.there laz2 f ++ riders th.there rs) =
      RunS (gul := gul) w sa (jmp0 th.there) (about v th.there laz f ++ riders th.there rs) := by
  obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
  have hth : th.there < sa.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hthl : HoonMap.get sa.sofp th.there = none := hok.not_label (by rw [hbt]; rfl)
  have hentlt : ∀ e ∈ laz.ents, e.o < sa.g.bo := fun e he =>
    (hG.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).lt hok
  have hkeep : ∀ l, l < sa.g.bo → (∀ e ∈ laz.ents, (HoonMap.get sa.sofp e.o).isSome = true → e.o ≠ l) →
      HoonMap.get sb.sofp l = HoonMap.get sa.sofp l := fun l hl h => I.same hl h
  have hthb : HoonMap.get sb.sofp th.there = none := by
    rw [hkeep th.there hth (fun e he hsome heq => by rw [heq, hthl] at hsome; cases hsome)]; exact hthl
  have hsame : ∀ q ∈ riders th.there rs ++ w.frames, HoonMap.get sb.sofp q.o = HoonMap.get sa.sofp q.o := by
    intro q hq
    rcases List.mem_append.1 hq with h1 | h1
    · rcases mem_riders h1 with h2 | h2
      · rw [h2, hthb, hthl]
      · exact hkeep q.o (hN.ridersE_lt hok q h2) (fun e he hsome heq =>
          hL ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) hsome q (List.mem_append_left _ h2) heq.symm)
    · exact hkeep q.o (hW.frames q h1).1 (fun e he hsome heq =>
        hL ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) hsome q (List.mem_append_right _ h1) heq.symm)
  have shape : ∀ (q : Req) (E : List Req), ((q :: E ++ riders th.there rs) ++ w.frames) =
      q :: (E ++ (riders th.there rs ++ w.frames)) := by intro q E; simp
  have hfill : ∀ x, (HoonMap.get (unpM sa.g) x).isSome = true → ∀ m,
      fills m (((about subj th.there laz2 f ++ riders th.there rs) ++ w.frames).filter (·.o == x)) =
        fills m (((about v th.there laz f ++ riders th.there rs) ++ w.frames).filter (·.o == x)) := by
    intro x hx m
    have hE : ∀ m, fills m ((entries subj laz2 f).filter (·.o == x)) =
        fills m ((entries v laz f).filter (·.o == x)) :=
      fills_ER hax subj v hs f x (hok.not_label hx) (unpM_lt hok hx) R
    have split : ∀ (E : List Req) (m : Regs),
        fills m ((E ++ (riders th.there rs ++ w.frames)).filter (·.o == x)) =
          (fills m (E.filter (·.o == x))).bind
            (fills · ((riders th.there rs ++ w.frames).filter (·.o == x))) := by
      intro E m; rw [List.filter_append, fills_append]
    rw [about_eq, about_eq, shape, shape]
    by_cases hxt : th.there = x
    · rw [List.filter_cons_of_pos (by simp [hxt]), List.filter_cons_of_pos (by simp [hxt]), fills_cons, fills_cons,
        fillReq_from hax hsu subj v hs m th.there th.there f]
      congr 1; funext m1
      rw [split, split, hE m1]
    · rw [List.filter_cons_of_neg (by simp [hxt]), List.filter_cons_of_neg (by simp [hxt]), split, split, hE m]
  refine RunS_prepX (s := sa) (s' := sb) (P := fun _ => True) hok (Stable.true _) (fun _ => []) (fun _ _ => rfl) (fun x => ?_)
    th.there ⟨bt, hbt, hpt⟩ hG.th_soft w (about v th.there laz f ++ riders th.there rs)
    (about subj th.there laz2 f ++ riders th.there rs) (fun x h => by rw [I.soft]; exact h)
    (fun x e he => ⟨rfl, fun J hJ => ?_⟩) ?_ ?_
  · rw [I.unp]; cases HoonMap.get (unpM sa.g) x <;> rfl
  · have he' : HoonMap.get sb.soft x = some e := by rw [I.soft]; exact he
    refine softX_resp_cut (Stable.true _) w.O gul he he' rfl rfl rfl rfl rfl rfl ?_
      (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.pros x e he hk).1) (fun _ _ _ _ _ _ => trivial) J hJ
    · intro a a' hA _
      rw [takenAt_eq, takenAt_eq]
      have e1 : e.req.reverse.mapM (takeRec (unproxy sb.g.cond) a') =
          e.req.reverse.mapM (takeRec (unproxy sa.g.cond) a) := by
        rw [I.cond]
        refine mapM_congr_mem (fun y hy => ?_)
        have hy' := hok.soft.req x e he y (List.mem_reverse.1 hy)
        unfold takeRec
        rw [read_agree hA (unproxy_lt hok hy'.1)]
      rw [e1]
      refine TakenR.append (TakenR.refl _ _ _ _) ?_
      rw [about_eq, about_eq, shape, shape,
        pend_cons_none (s := sa) (q := ⟨th.there, laz.sure, v, f⟩) hthl,
        pend_cons_none (s := sb) (q := ⟨th.there, laz2.sure, subj, f⟩) hthb,
        pend_append sa (entries v laz f), pend_append sb (entries subj laz2 f)]
      refine TakenR.append (pend_ER hax subj v hs f _ _ _ x I.old R hentlt) ?_
      rw [pend_congr_sofp _ hsame x]
      exact TakenR.refl _ _ _ _
  · intro x _ hx st tr a a' hA _
    refine entryRel_nil w.O gul st tr _ a' _ ?_
    rw [hfill x hx a']
    exact FRel.fills _ hA
  · refine entryRel_nil w.O gul w.st w.trace _ w.store _ ?_
    rw [hfill th.there (by rw [hbt]; rfl) w.store]
    exact FRel.fills _ (Agree.refl _ _)

/-- **`[%0 ax]` toward `[%next laz th]`, the axis not in the subject.**  The request of the sure part of the
need handed back fails at `then`, which is a crash with the trace of the entry. -/
theorem zero_next_crash {ax : Nat} (hax : 2 ≤ ax) {sb : GenSf TM} {sur : Sure LS} {laz2 : Lazy LS} {t : Nat}
    (hsu : fromSure ax sur = some laz2.sure) (b : Blob) (hb : HoonMap.get (unpM sb.g) t = some b)
    (hpar : b.par = []) (hso : HoonMap.get sb.soft t = none)
    (w : World σ) (subj : Noun) (hs : slot? ax subj = none) (more : List Req) (f : Form) :
    RunS (gul := gul) w sb (jmp0 t) (about subj t laz2 f ++ more) = some (Tone.two w.trace) := by
  show RunS (gul := gul) w sb ⟨[], t⟩ _ = _
  rw [RunS_block w _ _ _ hb hso, blockStep_nopar _ _ _ hpar]
  have e : List.foldlM fillReq w.store (((about subj t laz2 f ++ more) ++ w.frames).filter (·.o == t)) =
      none := by
    show fills w.store _ = none
    rw [about_eq, List.cons_append, List.cons_append, List.filter_cons_of_pos (by simp), fills_cons,
      fillReq_from_none hax hsu subj hs]
    rfl
  unfold blockRest
  rw [e]
  rfl

/-! ## 7. The case toward a need -/

theorem Rel2.flatMap_eq {α β γ : Type} {R : α → β → Prop} {f : α → List γ} {g : β → List γ} :
    ∀ {l : List α} {l' : List β}, Rel2 R l l' → (∀ a b, R a b → f a = g b) → l.flatMap f = l'.flatMap g
  | _, _, Rel2.nil, _ => rfl
  | _, _, Rel2.cons h t, hi => by rw [List.flatMap_cons, List.flatMap_cons, hi _ _ h, Rel2.flatMap_eq t hi]

theorem lazyRegs_split (l : Lazy LS) :
    lazyRegs l = flattenNeed l.sure.ned ++ l.ents.flatMap (fun e => flattenNeed e.sure.ned) := by
  simp [lazyRegs, about, entries, List.flatMap_map]

/-- `+from` and `+soft-from` keep the registers of a need. -/
theorem lazyRegs_ER {ax : Nat} (hax : 2 ≤ ax) {sa sb : GenSf TM} {laz laz2 : Lazy LS}
    (hsu : fromSure ax laz.sure = some laz2.sure) (R : Rel2 (ER ax sa sb) laz2.ents laz.ents) :
    lazyRegs laz2 = lazyRegs laz := by
  rw [lazyRegs_split, lazyRegs_split, flatten_fromSure hax hsu]
  congr 1
  exact Rel2.flatMap_eq R (fun a b hab => flatten_fromSure hax hab.2.1)

/-- **The model of `$` at `[%0 ax]`, `mono` `|`** (Hoon lines 4599 to 4604): `+bomb` at axis 0, else
`+simple-next`, and at an axis above 1 `+soft-from` and `+from` of the need. -/
def zeroRun (ax : Nat) (goal : CGoalL LS) : CMS TM (NextL LS) :=
  if ax = 0 then liftS (bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none))
  else do
    let nex ← liftS (simpleNextL goal)
    if ax = 1 then pure nex else do
    let laz ← softFrom ax nex.laz
    match fromL ax laz with
    | some laz => pure ⟨laz, nex.th⟩
    | Option.none => fun _ => Option.none

/-- `+simple-next` toward a goal with a need gives the goal back, whatever the shape. -/
theorem simpleNextM_next (mine : Rets) (laz : Lazy LS) (th : Jmp) (s : GenSf TM) :
    liftS (simpleNextM mine (CGoalL.next laz th)) s = some (⟨laz, th⟩, s) := by
  cases mine <;> rfl

/-- `+simple-next` of a function of the shape `mine` is `simpleNextL` except at `%done` of a function that returns
its product in parts. -/
theorem simpleNextM_eq {mine : Rets} {goal : CGoalL LS} (h : goal = CGoalL.done → mine = Rets.one) :
    (simpleNextM mine goal : CM TM (NextL LS)) = simpleNextL goal := by
  cases mine with
  | one => rfl
  | pair p q =>
    cases goal with
    | done => cases h rfl
    | next laz th => rfl
    | pick z o => rfl

/-- `$` at `[%0 ax]`, `mono` `|`, is `zeroRun` except at `%done` of a function that returns its product in parts
(there `+simple-next` is `+done-next`). -/
theorem runLCS2_zero (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (ax : Nat) (goal : CGoalL LS) (region : List Nat)
    (hm : goal = CGoalL.done → env.mine = Rets.one) :
    (runLCS2 env snd (Nomm.n0 ax) goal region : CMS TM (NextL LS)) = zeroRun ax goal := by
  cases goal <;> rw [runLCS2] <;> first
    | (intro _ _ h; cases h)
    | (unfold zeroRun
       rw [simpleNextM_eq hm]
       refine ite_congr rfl (fun _ => rfl) (fun _ => bind_congr (fun nex => ?_))
       refine ite_congr rfl (fun _ => rfl) (fun _ => bind_congr (fun laz => ?_))
       cases fromL ax laz <;> rfl)

theorem nommF_zero_some (code : Bell → Option Nomm) (n : Nat) (tr : Trace) (subj v : Noun) (ax : Nat)
    (h : slot? ax subj = some v) : nommF libT gul code (n + 1) tr subj (Nomm.n0 ax) = some (Tone.zero v) := by
  show (match slot? ax subj with
    | Option.none => some (Tone.two tr)
    | some p => some (Tone.zero p)) = _
  rw [h]

theorem nommA_zero_some (ans : CallAns) (gul : Noun) (n : Nat) (tr : Trace) (subj v : Noun) (ax : Nat)
    (h : slot? ax subj = some v) : nommA libT gul ans (n + 1) tr subj (Nomm.n0 ax) = some (Tone.zero v) := by
  show (match slot? ax subj with
    | Option.none => some (Tone.two tr)
    | some p => some (Tone.zero p)) = _
  rw [h]

theorem nommA_zero_none (ans : CallAns) (gul : Noun) (n : Nat) (tr : Trace) (subj : Noun) (ax : Nat)
    (h : slot? ax subj = none) : nommA libT gul ans (n + 1) tr subj (Nomm.n0 ax) = some (Tone.two tr) := by
  show (match slot? ax subj with
    | Option.none => some (Tone.two tr)
    | some p => some (Tone.zero p)) = _
  rw [h]

/-- **The view behind `+soft-from` and `+from` is the view before**: the code is the
same; an entry at a block is at its block with its registers; an entry at a soft label is at a new label of the
same call, so its fill is at the end of the same head block; an entry in flight is at no soft label of the
goal's (`FlightApart`), so its label reads the same. -/
theorem from_view {ax : Nat} (hax : 2 ≤ ax) {sa sb : GenSf TM} {laz laz2 : Lazy LS} {es1 : List (LazyEnt LS)}
    (hok : StOK sa) (hlt : ∀ e ∈ laz.ents, e.o < sa.g.bo) (I : SFInv ax laz.ents sa sb es1)
    (R : Rel2 (ER ax sa sb) laz2.ents laz.ents) {F : List (LazyEnt LS)} (hF : Total.FlightOK sa F)
    (hA : Total.FlightApart sa laz F) :
    Total.viewE (laz2.ents ++ F) sb = Total.viewE (laz.ents ++ F) sa ∧
      (Total.SrcAp (laz.ents ++ F) sa → Total.SrcAp (laz2.ents ++ F) sb) := by
  have hpair : Rel2 (fun e2 e => Total.softHome sb e2.o = Total.softHome sa e.o ∧
      (Total.softHome sa e.o = Option.none → e2.o = e.o) ∧
      flattenNeed e2.sure.ned = flattenNeed e.sure.ned) laz2.ents laz.ents :=
    Rel2.imp R (fun e2 e _ he hab => by
      obtain ⟨_, hfs, hc⟩ := hab
      refine ⟨?_, ?_, flatten_fromSure hax hfs⟩
      · rcases hc with ⟨c1, c2⟩ | ⟨p, c1, _, c3⟩
        · have c3 : HoonMap.get sb.sofp e.o = none := by
            cases hg : HoonMap.get sb.sofp e.o with
            | none => rfl
            | some q => rw [I.old e.o q (hlt e he) hg] at c1; cases c1
          show (HoonMap.get sb.sofp e2.o).bind _ = (HoonMap.get sa.sofp e.o).bind _
          rw [c2, c3, c1] <;> rfl
        · show (HoonMap.get sb.sofp e2.o).bind _ = (HoonMap.get sa.sofp e.o).bind _
          rw [c3, c1, I.soft] <;> rfl
      · intro hn
        rcases hc with ⟨_, c2⟩ | ⟨p, c1, _, _⟩
        · exact c2
        · have hs := hok.sofp e.o p c1
          cases hcc : HoonMap.get sa.soft p.o with
          | none => rw [hcc] at hs; cases hs
          | some c => simp [Total.softHome, c1, hcc] at hn)
  have hsf : ∀ k, laz2.ents.flatMap (Total.softF sb k) = laz.ents.flatMap (Total.softF sa k) :=
    fun k => Rel2.flatMap_eq hpair (fun e2 e h => Total.softF_pair h.1 h.2.2 k)
  have hFh : ∀ e ∈ F, Total.softHome sb e.o = Total.softHome sa e.o := fun e he => by
    show (HoonMap.get sb.sofp e.o).bind _ = (HoonMap.get sa.sofp e.o).bind _
    rw [I.same (hF e he) (fun q hq hs heq => hA q hq hs e he heq.symm), I.soft]
  exact ⟨Total.viewE_entsEq I.blocks I.cond I.soft
    (fun k => Rel2.flatMap_eq hpair (fun e2 e h => Total.ownF_pair h.1 h.2.1 h.2.2 k)) hsf hFh,
    Total.SrcAp.entsEq I.cond I.soft hsf hFh⟩

set_option maxHeartbeats 1600000 in
/-- **`[%0 ax]` toward `[%next laz th]`, the axis above 1.** -/
theorem zero_next_from {E : GenSf TM → Req → Prop} (hE : EntClass E) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    (env : CallEnv) (code : Bell → Option Nomm) {ax : Nat} (hax : 2 ≤ ax) {laz laz1 laz2 : Lazy LS} {th : Jmp}
    (region : List Nat) {sa sb : GenSf TM}
    (hsf : softFrom ax laz sa = some (laz1, sb)) (hfl : fromL ax laz1 = some laz2)
    (hps : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hcl : Ents E sa laz)
    (hst : StatPre sa (CGoalL.next laz th) region) :
    pre sb ∧ PostN sa sb laz th region ⟨laz2, th⟩ ∧ RunEqNA ans gul env code (Nomm.n0 ax) laz th sa sb ⟨laz2, th⟩ ∧
      Ents E sb laz2 := by
  have hmem : laz ∈ goalNeeds (CGoalL.next laz th) := by simp [goalNeeds]
  have mem1 : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole :=
    fun e he => List.mem_map.2 ⟨e, he, rfl⟩
  have mem2 : ∀ q ∈ entries (A 0) laz2 whole, ∃ e2 ∈ laz2.ents, q = ⟨e2.o, e2.sure, A 0, whole⟩ := fun q hq => by
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 hq
    exact ⟨e2, he2, rfl⟩
  have hentlt : ∀ e ∈ laz.ents, e.o < sa.g.bo := fun e he => (hG.ent _ (mem1 e he)).lt hok
  obtain ⟨hsu, I, R, hnd2⟩ := softFrom_from hsf hfl hentlt (keysOK_iff.1 (hst.keys laz hmem))
    (fun l hl => hok.sofp_none hl)
  have hent : ∀ e2 ∈ laz2.ents, ∃ e ∈ laz.ents, fromSure ax e.sure = some e2.sure ∧
      ((HoonMap.get sa.sofp e.o = none ∧ e2.o = e.o ∧ HoonMap.get sb.sofp e2.o = none) ∨
       ∃ p, HoonMap.get sa.sofp e.o = some p ∧ sa.g.bo ≤ e2.o ∧
        HoonMap.get sb.sofp e2.o = some (fromPart ax p)) := by
    intro e2 he2
    obtain ⟨e, he, _, hfs, hc⟩ := Rel2.left R e2 he2
    refine ⟨e, he, hfs, ?_⟩
    rcases hc with ⟨c1, c2⟩ | ⟨p, c1, c2, c3⟩
    · refine Or.inl ⟨c1, c2, ?_⟩
      rw [c2]
      cases hg : HoonMap.get sb.sofp e.o with
      | none => rfl
      | some q => rw [I.old e.o q (hentlt e he) hg] at c1; cases c1
    · exact Or.inr ⟨p, c1, c2, c3⟩
  have hregs : lazyRegs laz2 = lazyRegs laz := lazyRegs_ER hax hsu R
  -- (G): an entry of the need handed back is at the block of an entry of the goal, or at a soft label
  have hcelE : ∀ q ∈ entries (A 0) laz2 whole, CelLab sb q.o := by
    intro q hq
    obtain ⟨e2, he2, rfl⟩ := mem2 q hq
    obtain ⟨e, he, _, hc⟩ := hent e2 he2
    rcases hc with ⟨_, c2, _⟩ | ⟨p, _, _, c3⟩
    · show CelLab sb e2.o
      rw [c2]; exact (hG.cel.entC _ (mem1 e he)).same (by rw [I.g])
    · exact CelLab.of_sofp (I.ok hok) (by show (HoonMap.get sb.sofp e2.o).isSome = true; rw [c3]; rfl)
  have hparE : ∀ q ∈ entries (A 0) laz2 whole, NoPar sb q.o := by
    intro q hq
    obtain ⟨e2, he2, rfl⟩ := mem2 q hq
    obtain ⟨e, he, _, hc⟩ := hent e2 he2
    rcases hc with ⟨_, c2, _⟩ | ⟨p, _, _, c3⟩
    · show NoPar sb e2.o
      rw [c2]; exact (hG.cel.entP _ (mem1 e he)).same (by rw [I.g])
    · exact NoPar.of_sofp (I.ok hok) (by show (HoonMap.get sb.sofp e2.o).isSome = true; rw [c3]; rfl)
  refine ⟨hpre.same I.soft hps, ⟨⟨⟨I.ok hok, I.bo, (by rw [I.re]; exact Nat.le_refl _), fun o _ _ _ _ => I.unp o,
      fun o _ h => (by rw [I.soft]; exact h), fun o _ _ => (by rw [I.soft]),
      fun l hl h => I.keep l hl (fun e he => h _ (mem1 e he)), fun k _ => (by rw [I.cond]),
      fun o b hb => ⟨b, (by rw [I.unp]; exact hb), rfl⟩,
      fun o b _ hb _ => front_of_eq (I.unp o) hb, hG.th_args, Or.inr rfl,
      (by obtain ⟨b, hb, hp⟩ := hG.th_blk; exact ⟨b, (by rw [I.unp]; exact hb), hp⟩),
      ?ent, ?entReg, (by rw [I.soft]; exact hG.th_soft), ?regs, (by rw [hregs]; exact hG.nodup), ?ncond,
      fun k e hk => Or.inl (by rw [I.cond] at hk; exact hk), fun o _ => (by rw [I.tags]), ?ent_tag, ?blk, ?lax,
      ?norm, ?normB, keysOK_iff.2 hnd2, ?lab_new, ReqOld.of_eq (fun o _ => by rw [I.soft]),
      fun _ hl => (show noLax laz2.sure.ned = true from by rw [noLax_fromSure hax hsu]; exact hl),
      Defs.sameU (fun o => I.unp o) I.soft,
      fun x hx => (hG.once x (by rw [← hregs]; exact hx)).sameU (fun o => I.unp o) I.soft, ?own,
      fun _ _ _ _ => Total.VwN.viewEq rfl (flatten_fromSure hax hsu) I.cond I.soft
        (fun F hF hA => from_view hax hok hentlt I R hF hA) (fun F hF hA hfar e2 he2 p' hp' => by
          -- (ENT-FAR): the label of an entry behind `+soft-from` names the call that the label before named
          obtain ⟨e, he, _, _, hc⟩ := Rel2.left R e2 he2
          rw [(from_view hax hok hentlt I R hF hA).1]
          rcases hc with ⟨c1, c2⟩ | ⟨p, c1, _, c3⟩
          · rw [c2] at hp'
            rw [I.old e.o p' (hentlt e he) hp'] at c1
            cases c1
          · rw [c3] at hp'
            cases hp'
            exact hfar e he p c1)⟩,
      Jmps.same (by rw [I.g]) I.soft, fun h => h.same (by rw [I.g]) I.soft,
      fun _ => EJ.same hok.elt _ (by rw [I.g]) I.soft, fun hs => BornP.same hs I.soft _, fun hs => ChainN.ofSame hs I.soft, fun hS => hS.same (by rw [I.g]) I.cond (es := fun h t => by rw [← I.soft]; exact h t), CelKeep.same (by rw [I.g]), ParKeep.same (by rw [I.g]), ⟨hG.cel.thC.same (by rw [I.g]), hcelE, hparE⟩⟩, ?fam, Names.sameU I.soft (fun o => I.unp o) I.cond _ _⟩, ?eq, ?cls⟩
  case fam =>
    -- the pass of (HOME): the same code; the need re-rooted keeps its registers, entry by entry
    rintro ⟨hH, hGF, hPF⟩
    obtain ⟨hH', f', k'⟩ := hH.sameU hok I.soft (fun o => I.unp o) I.cond
    refine ⟨⟨hH', fun x hx => ?_, fun e2 he2 p2 hp2 x hx => ?_⟩, f'⟩
    · rcases hx with hx | ⟨e2, he2, hp2, hx⟩
      · rw [flatten_fromSure hax hsu] at hx
        exact k'.noFam (hGF x (Or.inl hx))
      · obtain ⟨e, he, hfs, hc⟩ := hent e2 he2
        rw [flatten_fromSure hax hfs] at hx
        rcases hc with ⟨c1, _, _⟩ | ⟨p, _, _, c3⟩
        · exact k'.noFam (hGF x (Or.inr ⟨e, he, c1, hx⟩))
        · rw [c3] at hp2; cases hp2
    · obtain ⟨e, he, hfs, hc⟩ := hent e2 he2
      rw [flatten_fromSure hax hfs] at hx
      rcases hc with ⟨_, _, c3⟩ | ⟨p, c1, _, c3⟩
      · rw [c3] at hp2; cases hp2
      · rw [c3] at hp2; cases hp2
        obtain ⟨c, hc, hf⟩ := hPF e he p c1 x hx
        exact f'.grow p.o c x hc hf
  case own =>
    refine hG.ownP hok (OwnAll.same I.soft I.bk I.labSub) (Or.inr rfl)
      (fun _ hl => (show noLax laz2.sure.ned = true from by rw [noLax_fromSure hax hsu]; exact hl))
      (fun q hq => ?_)
    obtain ⟨e2, he2, rfl⟩ := mem2 q hq
    obtain ⟨e, he, _, hc⟩ := hent e2 he2
    rcases hc with ⟨c1, c2, c3⟩ | ⟨p, c1, c2, c3⟩
    · exact Or.inr ⟨_, mem1 e he, c2.symm⟩
    · exact Or.inl c2
  case ent =>
    intro q hq
    obtain ⟨e2, he2, rfl⟩ := mem2 q hq
    obtain ⟨e, he, _, hc⟩ := hent e2 he2
    rcases hc with ⟨c1, c2, c3⟩ | ⟨p, c1, c2, c3⟩
    · refine ⟨Or.inr ⟨_, mem1 e he, c2.symm⟩, ?_⟩
      rcases hG.ent _ (mem1 e he) with ⟨hb, hs⟩ | hl
      · exact Or.inl ⟨(by show (HoonMap.get (unpM sb.g) e2.o).isSome = true; rw [c2, I.unp]; exact hb),
          (by show HoonMap.get sb.soft e2.o = none; rw [c2, I.soft]; exact hs)⟩
      · have hl' : (HoonMap.get sa.sofp e.o).isSome = true := hl
        rw [c1] at hl'; cases hl'
    · exact ⟨Or.inl c2, Or.inr (by show (HoonMap.get sb.sofp e2.o).isSome = true; rw [c3]; rfl)⟩
  case entReg =>
    intro e2 he2 hlt r hr
    obtain ⟨e, he, hfs, hc⟩ := hent e2 he2
    rw [flatten_fromSure hax hfs] at hr
    rcases hc with ⟨_, c2, _⟩ | ⟨p, _, c2, _⟩
    · exact Or.inr ⟨e, he, c2.symm, hr⟩
    · exact absurd c2 (Nat.not_le.2 hlt)
  case regs =>
    intro r hr; rw [hregs] at hr; exact ⟨Or.inr hr, by rw [I.re]; exact hG.regs r hr⟩
  case ncond =>
    intro r hr; rw [hregs] at hr; rw [I.cond]; exact hG.ncond r hr
  case ent_tag =>
    intro q hq t ht
    obtain ⟨e2, he2, rfl⟩ := mem2 q hq
    obtain ⟨e, he, _, hc⟩ := hent e2 he2
    refine Or.inr ⟨_, mem1 e he, ?_⟩
    rcases hc with ⟨c1, c2, c3⟩ | ⟨p, c1, c2, c3⟩
    · rcases ht with ht | ⟨p', hp', _⟩
      · have ht' : HoonMap.get sb.g.tags e2.o = some t := ht
        rw [I.tags, c2] at ht'; exact Or.inl ht'
      · have hp'' : HoonMap.get sb.sofp e2.o = some p' := hp'
        rw [c3] at hp''; cases hp''
    · rcases ht with ht | ⟨p', hp', ht⟩
      · have ht' : HoonMap.get sb.g.tags e2.o = some t := ht
        rw [I.tags] at ht'
        have := hok.tagl _ _ ht'
        omega
      · have hp'' : HoonMap.get sb.sofp e2.o = some p' := hp'
        rw [c3] at hp''; cases hp''
        rw [I.tags] at ht
        exact Or.inr ⟨p, c1, ht⟩
  case blk =>
    intro o _ hsb
    obtain ⟨q, hq, p', hp', hor⟩ := hsb
    obtain ⟨e2, he2, rfl⟩ := mem2 q hq
    obtain ⟨e, he, _, hc⟩ := hent e2 he2
    have hp'' : HoonMap.get sb.sofp e2.o = some p' := hp'
    rcases hc with ⟨c1, c2, c3⟩ | ⟨p, c1, c2, c3⟩
    · rw [c3] at hp''; cases hp''
    · rw [c3] at hp''; cases hp''
      rw [I.soft] at hor
      exact ⟨_, mem1 e he, p, c1, hor⟩
  case lax =>
    have hl := laxOK_iff.1 (hst.lax laz hmem)
    refine laxOK_iff.2 ⟨by rw [laxIn_fromSure hax hsu]; exact hl.1, fun e2 he2 => ?_⟩
    obtain ⟨e, he, hfs, _⟩ := hent e2 he2
    rw [laxIn_fromSure hax hfs]; exact hl.2 e he
  case norm =>
    have hn := hst.norm laz hmem
    refine ⟨noPNN_fromSure hax hsu hn.1, fun q hq => ?_⟩
    obtain ⟨e2, he2, rfl⟩ := mem2 q hq
    obtain ⟨e, he, hfs, _⟩ := hent e2 he2
    exact noPNN_fromSure hax hfs (hn.2 _ (mem1 e he))
  case normB =>
    have hn := hst.normB laz hmem
    refine ⟨noBNN_fromSure hax hsu hn.1, fun e2 he2 => ?_⟩
    obtain ⟨e, he, hfs, _⟩ := hent e2 he2
    exact noBNN_fromSure hax hfs (hn.2 e he)
  case lab_new =>
    intro q hq p' hp'
    obtain ⟨e2, he2, rfl⟩ := mem2 q hq
    obtain ⟨e, he, _, hc⟩ := hent e2 he2
    have hp'' : HoonMap.get sb.sofp e2.o = some p' := hp'
    rcases hc with ⟨c1, c2, c3⟩ | ⟨p, c1, c2, c3⟩
    · rw [c3] at hp''; cases hp''
    · rw [c3] at hp''; cases hp''
      exact Or.inr ⟨_, mem1 e he, p, c1, rfl⟩
  case cls =>
    intro q hq
    obtain ⟨e2, he2, rfl⟩ := mem2 q hq
    obtain ⟨e, he, hfs, hc⟩ := hent e2 he2
    rcases hc with ⟨c1, c2, c3⟩ | ⟨p, c1, c2, c3⟩
    · exact hE.blk _ _ c3
    · exact hE.relab sa sb ⟨e.o, e.sure, A 0, whole⟩ _ p (fromPart ax p) (hcl _ (mem1 e he)) c1 c3 rfl
        (by rw [I.soft]) (noLax_fromSure hax hfs) (flatten_fromSure hax hfs) (fun c _ hEc => entR_from hax hfs p c.ned hEc)
  case eq =>
    intro σ w subj rs fuel f hW hN hRA hL hO hF hR hS
    refine ⟨f, ?_⟩
    cases fuel with
    | zero => simp [nommF, nommA] at hS
    | succ n =>
      show RunSpec.blur (RunS (gul := gul) w sb th (about subj th.there laz2 f ++ riders th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n0 ax) with
          | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f rs
          | x => x)
      have hj : th = jmp0 th.there := jmp_eta th hG.th_args
      have e1 : ∀ (s : GenSf TM) (X : List Req), RunS (gul := gul) w s th X = RunS (gul := gul) w s (jmp0 th.there) X :=
        fun s X => congrArg (fun j => RunS (gul := gul) w s j X) hj
      cases hs : slot? ax subj with
      | none =>
        rw [nommA_zero_none ans gul n w.trace subj ax hs]
        obtain ⟨b, hb, hp⟩ := hG.th_blk
        rw [e1, zero_next_crash hax hsu b (by rw [I.unp]; exact hb) hp (by rw [I.soft]; exact hG.th_soft) w subj hs
          (riders th.there rs) f]
      | some v =>
        rw [nommA_zero_some ans gul n w.trace subj v ax hs]
        show RunSpec.blur (RunS (gul := gul) w sb th (about subj th.there laz2 f ++ riders th.there rs)) =
          RunSpec.blur (RunS (gul := gul) w sa th (about v th.there laz f ++ riders th.there rs))
        rw [e1, e1, zero_next_run hax hok hG hsu I R w subj v hs rs f hW hN hL]

/-- **`[%0 1]` toward `[%next laz th]`**: the goal itself is handed back, and nothing is emitted. -/
theorem zero_next_one {E : GenSf TM → Req → Prop} {pre : GenSf TM → Prop} (env : CallEnv)
    (code : Bell → Option Nomm) {laz : Lazy LS} {th : Jmp} (region : List Nat) {sa : GenSf TM}
    (hps : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hcl : Ents E sa laz)
    (hst : StatPre sa (CGoalL.next laz th) region) :
    pre sa ∧ PostN sa sa laz th region ⟨laz, th⟩ ∧ RunEqNA ans gul env code (Nomm.n0 1) laz th sa sa ⟨laz, th⟩ ∧
      Ents E sa laz := by
  have hmem : laz ∈ goalNeeds (CGoalL.next laz th) := by simp [goalNeeds]
  refine ⟨hps, ⟨⟨⟨hok, Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ _ => rfl, fun _ _ h => h, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun o b hb => ⟨b, hb, rfl⟩, fun o b _ hb _ => front_of_eq rfl hb, hG.th_args, Or.inr rfl, hG.th_blk,
    fun q hq => ⟨Or.inr ⟨q, hq, rfl⟩, hG.ent q hq⟩, EntReg.refl _ _, hG.th_soft, fun r hr => ⟨Or.inr hr, hG.regs r hr⟩, hG.nodup,
    hG.ncond, fun _ _ h => Or.inl h, fun _ _ => rfl, fun q hq t ht => Or.inr ⟨q, hq, ht⟩, fun _ _ h => h,
    hst.lax laz hmem, hst.norm laz hmem, hst.normB laz hmem, hst.keys laz hmem, fun q hq p hp => Or.inr ⟨q, hq, p, hp, rfl⟩,
    ReqOld.of_eq (fun _ _ => rfl), fun _ hl => hl, Defs.refl _ _, hG.once,
    ⟨Owns.refl _, fun h => absurd (hG.th_lt hok) (Nat.not_lt.2 h), hG.own⟩, fun _ _ _ _ => Total.VwN.same rfl rfl rfl rfl⟩, Jmps.refl _ _,
    fun h => h, fun _ => EJ.refl hok.elt _, fun hs => BornP.same hs rfl _, fun hs => ChainN.ofSame hs rfl, fun hS => hS, CelKeep.refl _, ParKeep.refl _, hG.cel⟩,
    fun hF => ⟨hF, FamFr.refl _⟩, Names.refl _ _ _⟩, ?_, hcl⟩
  intro σ w subj rs fuel f _ _ _ _ _ _ _ hS
  refine ⟨f, ?_⟩
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
    show RunSpec.blur (RunS (gul := gul) w sa th (about subj th.there laz f ++ riders th.there rs)) =
      RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n0 1) with
        | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f rs
        | x => x)
    rw [nommA_zero_some ans gul n w.trace subj subj 1 (slot?_one subj)]
    rfl

/-- The state after `+bomb`: one new block that crashes. -/
theorem bomb_eq {sa sb : GenSf TM} {nex : NextL LS} (hok : StOK sa) (miss : Option Nat)
    (h : liftS (bombL miss) sa = some (nex, sb)) :
    sb = emitS sa ⟨[], [], Termin.bom miss⟩ ∧ nex = ⟨ofSure Sure.bunt, jmp0 sa.g.bo⟩ := by
  simp only [bombL] at h
  rw [liftS_bind] at h
  obtain ⟨ob, s2, hob, h⟩ := bind_some h
  rw [emit_eq sa _ hok.nodrop] at hob
  cases hob
  simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The run from the block of `+bomb` is a crash with the trace of the entry. -/
theorem bomb_run {sa : GenSf TM} (hok : StOK sa) (miss : Option Nat) (w : World σ) (rq : List Req) :
    RunS (gul := gul) w (emitS sa ⟨[], [], Termin.bom miss⟩) ⟨[], sa.g.bo⟩ rq = some (Tone.two w.trace) := by
  have hb : HoonMap.get (unpM (emitS sa ⟨[], [], Termin.bom miss⟩).g) sa.g.bo =
      some ⟨[], [], Termin.bom miss⟩ := by
    rw [get_unpM_emitS]; exact ite_eq_left rfl
  rw [RunS_block w _ _ _ hb (hok.soft_none (Nat.le_refl _)), blockStep_bom]
  rfl

/-- **`[%0 0]` toward `[%next laz th]`**: `+bomb`. -/
theorem zero_next_bomb {E : GenSf TM → Req → Prop} {pre : GenSf TM → Prop} (hpre : PreOK pre) (env : CallEnv)
    (code : Bell → Option Nomm) {laz : Lazy LS} {th : Jmp} (region : List Nat) {sa sb : GenSf TM} {nex : NextL LS}
    (miss : Option Nat) (h : liftS (bombL miss) sa = some (nex, sb))
    (hps : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) :
    pre sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code (Nomm.n0 0) laz th sa sb nex ∧ Ents E sb nex.laz := by
  obtain ⟨rfl, rfl⟩ := bomb_eq hok miss h
  have hb : HoonMap.get (unpM (emitS sa ⟨[], [], Termin.bom miss⟩).g) sa.g.bo =
      some ⟨[], [], Termin.bom miss⟩ := by
    rw [get_unpM_emitS]; exact ite_eq_left rfl
  refine ⟨hpre.same (s := sa) (s' := emitS sa ⟨[], [], Termin.bom miss⟩) rfl hps,
    ⟨⟨⟨StOK_emit hok _ (by simp [finTargets]) (by simp [Opt.blockDefs]) (by simp [Opt.finRegs]) (by simp [finTargets]),
    Nat.le_succ _, Nat.le_refl _, ?_, fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_,
    (fun o b ho hb' _ => front_of_eq (by rw [get_unpM_emitS, ite_eq_right (Nat.ne_of_lt ho)]) hb'), rfl,
    Or.inl (Nat.le_refl _), ⟨_, hb, rfl⟩, fun q hq => (by cases hq), EntReg.ofSure _ _ _, hok.soft_none (Nat.le_refl _),
    (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), List.nodup_nil,
    (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ => rfl,
    fun q hq => (by cases hq), (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq), rfl,
    ⟨trivial, fun q hq => by cases hq⟩, ⟨trivial, fun e he => by cases he⟩, keysOK_ofSure _, fun q hq => (by cases hq),
    ReqOld.of_eq (fun _ _ => rfl), fun _ _ => rfl, Defs.emit hok _ (by simp [Opt.blockDefs]), Once.bunt _,
    OwnP.ofAll hok (OwnAll.sameF rfl (BFr.emit hok _)) (fun _ => rfl) (fun q hq => by cases hq),
    fun _ _ _ _ => Total.VwN.bom (s1 := sa) (s0 := sa) miss rfl rfl rfl rfl rfl hok
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hG.th_lt hok)))⟩,
    Jmps.emit _ _ (by simp [finTargets]), fun h => h.emit _ (by simp [finTargets]),
    fun _ => EJ.emit hok _ (fun t ht => by simp [finTargets] at ht), fun hs => BornP.same hs (by rfl) _, fun hs => ChainN.ofSame hs rfl, fun hS => hS.emitEnd hok.toLab _ _ rfl, by cel_keep, by par_keep, by cel_new⟩,
    fun hF => hF.1.emitBunt hok _ (fun x hx => by simp [Opt.finRegs] at hx),
    Names.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) _
      (fun x hx => by simp [Opt.finRegs] at hx)⟩, ?_, Ents.ofSure _ _ _⟩
  · intro o ho _ _ _
    rw [get_unpM_emitS, ite_eq_right (Nat.ne_of_lt ho)]
  · intro o b hb'
    refine ⟨b, ?_, rfl⟩
    rw [get_unpM_emitS, ite_eq_right (Nat.ne_of_lt (unpM_lt hok (by rw [hb']; rfl)))]
    exact hb'
  · intro σ w subj rs fuel f _ _ _ _ _ _ _ hS
    refine ⟨f, ?_⟩
    cases fuel with
    | zero => simp [nommF, nommA] at hS
    | succ n =>
      show RunSpec.blur (RunS (gul := gul) w _ ⟨[], sa.g.bo⟩ (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n0 0) with
          | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f rs
          | x => x)
      rw [nommA_zero_none ans gul n w.trace subj 0 (slot?_zero subj), bomb_run hok]

/-- **(RUN) for `[%0 ax]` toward every goal with a need**, in every class of needs given entry by entry. -/
theorem zero_next {E : GenSf TM → Req → Prop} (hE : EntClass E) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    (env : CallEnv) (code : Bell → Option Nomm) (ax : Nat) :
    RunLawNGA ans gul (Ents E) pre (fun goal _ => zeroRun ax goal) env code (Nomm.n0 ax) := by
  intro laz th region sa sb nex h hps hok hG hcl hst
  have h' : zeroRun ax (CGoalL.next laz th) sa = some (nex, sb) := h
  unfold zeroRun at h'
  by_cases h0 : ax = 0
  · rw [ite_eq_left h0] at h'
    subst h0
    exact zero_next_bomb (gul := gul) hpre env code region _ h' hps hok hG
  · rw [ite_eq_right h0] at h'
    obtain ⟨nex0, s1, hn, h'⟩ := bind_some h'
    have hn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nex0, s1) := hn
    cases hn'
    by_cases h1 : ax = 1
    · rw [ite_eq_left h1] at h'
      have h'' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nex, sb) := h'
      cases h''
      subst h1
      exact zero_next_one (gul := gul) env code region hps hok hG hcl hst
    · rw [ite_eq_right h1] at h'
      obtain ⟨laz1, s2, hsf, h'⟩ := bind_some h'
      cases hfl : fromL ax laz1 with
      | none => rw [hfl] at h'; cases h'
      | some laz2 =>
        rw [hfl] at h'
        have h'' : some ((⟨laz2, th⟩ : NextL LS), s2) = some (nex, sb) := h'
        cases h''
        exact zero_next_from (gul := gul) hE hpre env code (by omega) region hsf hfl hps hok hG hcl hst

/-! ## 8. The case toward a goal without a need

`+simple-next` emits one block, `[~ ~ %don r]` or `[~ ~ %brn r z o]` with a fresh register `r`, and hands back
the need `[%this r]` at it.  `+from` turns the need into the request for the part at `ax`. -/

/-- The sure need that `[%0 ax]` hands back toward a goal without a need: `r` is to hold the part at `ax`. -/
def ZSure (ax r : Nat) (sur' : Sure LS) : Prop :=
  (ax = 1 ∧ sur' = ⟨Need.this r, HoonSet.empty⟩) ∨
    (2 ≤ ax ∧ fromSure ax ⟨Need.this r, HoonSet.empty⟩ = some sur')

theorem ZSure.fill {ax r : Nat} {sur' : Sure LS} (h : ZSure ax r sur') (m : Regs) (o : Nat) (subj : Noun)
    (f : Form) : fillReq m ⟨o, sur', subj, f⟩ = (slot? ax subj).map fun v => HoonMap.put m r (some v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hax, hs⟩
  · rw [slot?_one, fillReq_this]; rfl
  · cases hv : slot? ax subj with
    | none => rw [fillReq_from_none hax hs subj hv]; rfl
    | some v => rw [fillReq_from hax hs subj v hv m o o f, fillReq_this]; rfl

theorem ZSure.regs {ax r : Nat} {sur' : Sure LS} (h : ZSure ax r sur') : flattenNeed sur'.ned = [r] := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hax, hs⟩
  · rfl
  · rw [flatten_fromSure hax hs]; rfl

theorem ZSure.norm {ax r : Nat} {sur' : Sure LS} (h : ZSure ax r sur') : NoPNN sur'.ned := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hax, hs⟩
  · trivial
  · exact noPNN_fromSure hax hs trivial

theorem ZSure.normB {ax r : Nat} {sur' : Sure LS} (h : ZSure ax r sur') : NoBNN sur'.ned := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hax, hs⟩
  · trivial
  · exact noBNN_fromSure hax hs trivial

theorem ZSure.lax {ax r : Nat} {sur' : Sure LS} (h : ZSure ax r sur') : laxIn false sur'.ned = true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hax, hs⟩
  · rfl
  · rw [laxIn_fromSure hax hs]; rfl

theorem softFrom_ofSure (ax : Nat) (sur : Sure LS) (s : GenSf TM) :
    softFrom ax (ofSure sur) s = some (ofSure sur, s) := by
  unfold softFrom
  rfl

theorem fromL_ofSure {ax : Nat} {sur : Sure LS} {laz2 : Lazy LS} (h : fromL ax (ofSure sur) = some laz2) :
    ∃ sur', fromSure ax sur = some sur' ∧ laz2 = ofSure sur' := by
  unfold fromL at h
  cases h3 : fromSure ax sur with
  | none =>
    have h' : (fromSure ax sur).bind (fun s' => (fromEnts ax ([] : List (LazyEnt LS))).map fun es => (⟨s', es⟩ : Lazy LS)) =
        some laz2 := h
    rw [h3] at h'; cases h'
  | some su =>
    have h' : (fromSure ax sur).bind (fun s' => (fromEnts ax ([] : List (LazyEnt LS))).map fun es => (⟨s', es⟩ : Lazy LS)) =
        some laz2 := h
    rw [h3] at h'
    cases h'
    exact ⟨su, rfl, rfl⟩

/-- `+simple-next` toward `%done`. -/
theorem simple_done {sa s1 : GenSf TM} {nex0 : NextL LS} (hok : StOK sa)
    (h : liftS (simpleNextL CGoalL.done) sa = some (nex0, s1)) :
    s1 = emitS (reS sa) ⟨[], [], Termin.don sa.g.re⟩ ∧
      nex0 = ⟨ofSure ⟨Need.this sa.g.re, HoonSet.empty⟩, jmp0 sa.g.bo⟩ := by
  simp only [simpleNextL] at h
  rw [liftS_bind] at h
  obtain ⟨r, s2, hr, h⟩ := bind_some h
  rw [re_eq] at hr
  cases hr
  rw [liftS_bind] at h
  obtain ⟨o, s3, ho, h⟩ := bind_some h
  rw [emit_eq (reS sa) _ hok.nodrop] at ho
  cases ho
  simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- `+simple-next` toward `[%pick z o]`. -/
theorem simple_pick {sa s1 : GenSf TM} {nex0 : NextL LS} (hok : StOK sa) (z o : Jmp)
    (h : liftS (simpleNextL (CGoalL.pick z o)) sa = some (nex0, s1)) :
    s1 = emitS (reS sa) ⟨[], [], Termin.brn sa.g.re z o⟩ ∧
      nex0 = ⟨ofSure ⟨Need.this sa.g.re, HoonSet.empty⟩, jmp0 sa.g.bo⟩ := by
  simp only [simpleNextL] at h
  rw [liftS_bind] at h
  obtain ⟨r, s2, hr, h⟩ := bind_some h
  rw [re_eq] at hr
  cases hr
  rw [liftS_bind] at h
  obtain ⟨o', s3, ho, h⟩ := bind_some h
  rw [emit_eq (reS sa) _ hok.nodrop] at ho
  cases ho
  simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The requests at a new block: the sure part of the need handed back, then the sure parts of the riders. -/
theorem new_block_reqsS {s : GenSf TM} (hok : StOK s) (w : World σ) (subj : Noun) (sur : Sure LS) (f : Form)
    (rs : List Rider) (hW : WOld w s (rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1))) :
    ((about subj s.g.bo (ofSure sur) f ++ riders s.g.bo rs) ++ w.frames).filter (·.o == s.g.bo) =
      ⟨s.g.bo, sur, subj, f⟩ :: ridersS s.g.bo rs := by
  have n2 : (riders s.g.bo rs).filter (·.o == s.g.bo) = ridersS s.g.bo rs :=
    riders_at_self _ rs (fun x hx => by have := hN.ridersE_lt hok x hx; omega)
  have n3 : w.frames.filter (·.o == s.g.bo) = [] :=
    filter_o_nil (fun x hx => by have := (hW.frames x hx).1; omega)
  rw [about_eq, entries_ofSure]
  simp [List.filter_append, List.filter_cons, n2, n3, ofSure, Lazy.sure]

/-- A block without parameters and ops whose requests can be honoured: its terminator on the store that they
leave. -/
theorem blockRest_fin (O : Oracle σ) (scry : Noun) (fin : Termin) (rqs : List Req) (st : σ) (tr : Trace)
    (a m2 : Regs) (h : fills a rqs = some m2) :
    blockRest O scry ⟨[], [], fin⟩ rqs st tr a = finStep O scry fin st m2 tr := by
  have h' : rqs.foldlM fillReq a = some m2 := h
  simp [blockRest, h', runOps]

/-- A block one of whose requests cannot be honoured is a crash with the trace of the entry. -/
theorem blockRest_fail (O : Oracle σ) (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (tr : Trace) (a : Regs)
    (h : fills a rqs = none) : blockRest O scry b rqs st tr a = some (.inl (Tone.two tr, st)) := by
  have h' : rqs.foldlM fillReq a = none := h
  simp [blockRest, h']

/-- The request of the need handed back, then the sure parts of the riders whose nouns have their parts or
whose registers are old: the fresh register holds the part at `ax`. -/
theorem zfills_get {s : GenSf TM} {rs : List Rider} (hN : NeedsOK s (rs.map (·.1))) (o : Nat) (m m2 : Regs)
    (v : Noun) (h : fills (HoonMap.put m s.g.re (some v)) (ridersS o rs) = some m2) :
    HoonMap.get m2 s.g.re = some (some v) := by
  rw [fills_get _ _ _ h s.g.re (fun q hq hin => ?_), HoonMap.get_put, ite_eq_left rfl]
  simp only [ridersS, List.mem_map] at hq
  obtain ⟨rd, hrd, rfl⟩ := hq
  exact Nat.lt_irrefl _ (hN.sure_lt rd hrd _ hin)

/-- **An emitted block that only jumps**, the requests `S` honoured at it on the one side and at its target on
the other, the other requests `E` and those of the other frames at old blocks (`RunS_hop_at` for any
terminator). -/
theorem RunS_via_at {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp) (hcond : s'.g.cond = s.g.cond)
    (fin : Termin) (ho : HoonMap.get (unpM s'.g) s.g.bo = some ⟨[], [], fin⟩)
    (t : Nat) (b : Blob) (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (S E : List Req) (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo)
    (hfin : ∀ m2, fills w.store (S.map (atO s.g.bo)) = some m2 →
      finStep w.O gul fin w.st m2 w.trace = some (.inr (w.st, m2, w.trace, ⟨[], t⟩))) :
    RunS (gul := gul) w s' ⟨[], s.g.bo⟩ (S.map (atO s.g.bo) ++ E) = RunS (gul := gul) w s ⟨[], t⟩ (S.map (atO t) ++ E) := by
  have ht : t < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have zE : E.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hE q hq))
  have zF : w.frames.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hF q hq))
  have l1 : labs s (S.map (atO s.g.bo)) = [] :=
    labs_nil_of (fun q hq => by obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq; exact hok.sofp_none (Nat.le_refl _))
  have l2 : labs s (S.map (atO t)) = [] :=
    labs_nil_of (fun q hq => by
      obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq
      exact hok.not_label (o := t) (by rw [hb]; rfl))
  refine RunS_via (s' := s') hok hfr s.g.bo t fin b ho (by rw [hsoft]; exact hok.soft_none (Nat.le_refl _)) hb hpar
    w w rfl rfl rfl _ _
    (fun x _ => HSame.of_labs hsoft hsofp hcond (by show labs s _ = labs s _; simp only [labs_append, l1, l2]) x)
    ?_ ?_ ?_
  · intro m2 hm
    refine hfin m2 ?_
    simpa only [List.filter_append, filter_atO_self, zE, zF, List.append_nil] using hm
  · simp only [List.filter_append, filter_atO_self, filter_atO_ne (Nat.ne_of_gt ht), zE, zF, List.append_nil,
      List.nil_append]
    simp only [fills_append, fills_atO, Option.bind_assoc]
  · intro x hx hxt m
    simp only [List.filter_append, filter_atO_ne (Nat.ne_of_gt hx), filter_atO_ne (Ne.symm hxt)]

set_option maxHeartbeats 800000 in
/-- **A request that writes a register at or above `re-gen` does nothing that the run sees.** -/
theorem RunS_drop_fresh {s : GenSf TM} (hok : StOK s) (t : Nat)
    (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = []) (hso : HoonMap.get s.soft t = none)
    (w : World σ) (q : Req) (hqo : q.o = t) (L : List Req) (r : Nat) (hr : s.g.re ≤ r) (v : Noun)
    (hq : ∀ m, fillReq m q = some (HoonMap.put m r (some v)))
    (hreg : ∀ e ∈ L ++ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re) :
    RunS (gul := gul) w s (jmp0 t) (q :: L) = RunS (gul := gul) w s (jmp0 t) L := by
  obtain ⟨bt, hbt, hpt⟩ := hb
  have hql : HoonMap.get s.sofp q.o = none := by rw [hqo]; exact hok.not_label (by rw [hbt]; rfl)
  refine RunS_prepX (s := s) (s' := s) (P := fun _ => True) hok (Stable.true _) (fun _ => []) (fun _ _ => rfl) (fun x => ?_) t
    ⟨bt, hbt, hpt⟩ hso w L (q :: L) (fun x h => h) (fun x e he => ⟨rfl, fun J hJ => ?_⟩) ?_ ?_
  · cases HoonMap.get (unpM s.g) x <;> rfl
  · refine softX_resp_cut (Stable.true _) w.O gul he he rfl rfl rfl rfl rfl rfl ?_
      (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.pros x e he hk).1) (fun _ _ _ _ _ _ => trivial) J hJ
    · intro a a' hA _
      rw [takenAt_eq, takenAt_eq]
      have e1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a') =
          e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
        refine mapM_congr_mem (fun y hy => ?_)
        have hy' := hok.soft.req x e he y (List.mem_reverse.1 hy)
        unfold takeRec
        rw [read_agree hA (unproxy_lt hok hy'.1)]
      rw [e1, List.cons_append, pend_cons_none hql]
      exact TakenR.refl _ _ _ _
  · intro x hxt hx st tr a a' hA _
    refine entryRel_nil w.O gul st tr _ a' _ ?_
    rw [List.cons_append, List.filter_cons_of_neg (by simpa [hqo] using fun h => hxt h.symm)]
    exact FRel.fills _ hA
  · refine entryRel_nil w.O gul w.st w.trace _ w.store _ ?_
    rw [List.cons_append, List.filter_cons_of_pos (by simp [hqo]), fills_cons, hq]
    exact FRel.fills _ (Agree.put_right (Agree.refl _ _) r _ hr)

/-- **The block of `+simple-next` toward a `%pick`, when the part at `ax` sends it to the target `t`**: the run
of the new state from the new block under the need handed back is the run of the old state from `t` under the
riders. -/
theorem zero_via_run {sa sb : GenSf TM} (hok : StOK sa) {ax : Nat} {sur' : Sure LS} (hZ : ZSure ax sa.g.re sur')
    (hfr : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o)
    (hsoft : sb.soft = sa.soft) (hsofp : sb.sofp = sa.sofp) (hcond : sb.g.cond = sa.g.cond)
    (fin : Termin) (ho : HoonMap.get (unpM sb.g) sa.g.bo = some ⟨[], [], fin⟩)
    (t : Nat) (bt : Blob) (hbt : HoonMap.get (unpM sa.g) t = some bt) (hpt : bt.par = [])
    (hst : HoonMap.get sa.soft t = none)
    (w : World σ) (subj v : Noun) (hv : slot? ax subj = some v) (f : Form) (rs : List Rider)
    (hW : WOld w sa (rs.map (·.1))) (hN : NeedsOK sa (rs.map (·.1))) (hRA : RidersApart rs)
    (hjump : ∀ m2, HoonMap.get m2 sa.g.re = some (some v) →
      finStep w.O gul fin w.st m2 w.trace = some (.inr (w.st, m2, w.trace, ⟨[], t⟩))) :
    RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ (about subj sa.g.bo (ofSure sur') f ++ riders sa.g.bo rs) =
      RunS (gul := gul) w sa ⟨[], t⟩ (riders t rs) := by
  have n1 : HoonMap.get sa.sofp sa.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have n2 : HoonMap.get sa.sofp t = none := hok.not_label (by rw [hbt]; rfl)
  have hEl : ∀ q ∈ ridersE rs, q.o < sa.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < sa.g.bo := fun q hq => (hW.frames q hq).1
  have eS : ∀ x, ((⟨0, sur', subj, f⟩ : Req) :: ridersS 0 rs).map (atO x) = ⟨x, sur', subj, f⟩ :: ridersS x rs := by
    intro x; rw [List.map_cons, ridersS_atO]; rfl
  -- the sure parts first, then the entries
  have stepA : RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ (about subj sa.g.bo (ofSure sur') f ++ riders sa.g.bo rs) =
      RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ ((⟨sa.g.bo, sur', subj, f⟩ :: ridersS sa.g.bo rs) ++ ridersE rs) := by
    rw [about_eq, entries_ofSure]
    refine RunS_reqEq w _ ((ReqEq.refl [⟨sa.g.bo, sur', subj, f⟩]).append (riders_split _ rs hRA)) ?_
    rw [labs_sofp hsofp, labs_sofp hsofp]
    show labs sa ([_] ++ riders sa.g.bo rs) = labs sa ([_] ++ (ridersS sa.g.bo rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
    rfl
  have stepB : RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ ((⟨sa.g.bo, sur', subj, f⟩ :: ridersS sa.g.bo rs) ++ ridersE rs) =
      RunS (gul := gul) w sa ⟨[], t⟩ ((⟨t, sur', subj, f⟩ :: ridersS t rs) ++ ridersE rs) := by
    have := RunS_via_at (gul := gul) hok hfr hsoft hsofp hcond fin ho t bt hbt hpt w
      ((⟨0, sur', subj, f⟩ : Req) :: ridersS 0 rs) (ridersE rs) hEl hFl (fun m2 hm => by
        rw [eS, fills_cons, hZ.fill, hv] at hm
        exact hjump m2 (zfills_get hN _ _ _ v hm))
    rwa [eS, eS] at this
  have stepC : RunS (gul := gul) w sa ⟨[], t⟩ ((⟨t, sur', subj, f⟩ :: ridersS t rs) ++ ridersE rs) =
      RunS (gul := gul) w sa ⟨[], t⟩ (⟨t, sur', subj, f⟩ :: riders t rs) := by
    refine RunS_reqEq w _ ((ReqEq.refl [⟨t, sur', subj, f⟩]).append (riders_split _ rs hRA).symm) ?_
    show labs sa ([_] ++ (ridersS t rs ++ ridersE rs)) = labs sa ([_] ++ riders t rs)
    rw [labs_append, labs_append, labs_append, labs_riders n2, labs_ridersS n2, List.nil_append]
  rw [stepA, stepB, stepC]
  refine RunS_drop_fresh hok t ⟨bt, hbt, hpt⟩ hst w ⟨t, sur', subj, f⟩ rfl (riders t rs) sa.g.re (Nat.le_refl _) v
    (fun m => by rw [hZ.fill, hv]; rfl) (fun e he x hx => ?_)
  rcases List.mem_append.1 he with h1 | h1
  · obtain ⟨rd, hrd, hall⟩ := riders_regs h1
    exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 x (hall x hx)
  · exact ((hW.frames e h1).2 x hx).1

/-- What `+simple-next` toward a goal without a need leaves, whatever the terminator of its block. -/
theorem zero_flat_post {sa : GenSf TM} (hok : StOK sa) {ax : Nat} {sur' : Sure LS} (hZ : ZSure ax sa.g.re sur')
    (goal : CGoalL LS) (region : List Nat) (fin : Termin) (hT : ∀ t ∈ finTargets fin, t < sa.g.bo)
    (hU : ∀ x ∈ Opt.finRegs fin, x < sa.g.re + 1)
    (hTs : ∀ t ∈ finTargets fin, HoonMap.get sa.soft t = none)
    (hTj : ∀ t ∈ finTargets fin, PickT goal t) (hUn : ∀ x ∈ Opt.finRegs fin, sa.g.re ≤ x)
    (hNew : NewOK sa ⟨[], [], fin⟩) (hTc : ∀ t ∈ finTargets fin, CelLab sa t)
    (hA : ∀ j ∈ Opt.getJmps fin, j.args = []) :
    Post sa (emitS (reS sa) ⟨[], [], fin⟩) goal region ⟨ofSure sur', jmp0 sa.g.bo⟩ := by
  refine ⟨StOK_emit (StOK_re hok) _ hT (by simp [Opt.blockDefs]) (fun x hx => hU x (by simpa using hx)) hTs,
    Nat.le_succ _, Nat.le_succ _, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, Or.inl (Nat.le_refl _),
    ⟨renBlob (unproxy sa.g.cond) ⟨[], [], fin⟩, (by rw [get_unpM_emitS]; exact ite_eq_left rfl), rfl⟩,
    fun q hq => (by cases hq), ?_, ?_, ?_, fun _ _ h => Or.inl h, fun _ _ => rfl,
    fun q hq => (by cases hq), (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq),
    laxOK_iff.2 ⟨hZ.lax, fun e he => by cases he⟩, ⟨hZ.norm, fun q hq => by cases hq⟩, ⟨hZ.normB, fun e he => by cases he⟩, keysOK_ofSure _,
    fun q hq => (by cases hq), fun _ => hok.soft_none (Nat.le_refl _),
    fun h => absurd h (Nat.lt_irrefl _),
    Jmps.emitOf (sa := sa) (s := reS sa) rfl rfl (Nat.le_refl _) _ (fun t ht => Or.inr (hTj t ht)),
    Defs.emitOf (sa := sa) (s := reS sa) hok rfl rfl rfl _ (by simp [Opt.blockDefs]),
    fun x hx => by
      rw [lazyRegs_ofSure, hZ.regs] at hx
      rw [List.mem_singleton.1 hx]
      exact NoDef.emitOf (sa := sa) (s := reS sa) hok (Nat.le_refl _) rfl rfl rfl _ (by simp [Opt.blockDefs]),
    fun h => (h.same (s' := reS sa) rfl rfl).emit _ (fun hm => absurd (hT _ hm) (Nat.lt_irrefl _)),
    OwnP.ofAll hok (OwnAll.sameF rfl (BFr.emitRe hok _)) (fun h => absurd h (Nat.lt_irrefl _)) (fun q hq => by cases hq),
    fun _ => EJ.emitOf (sa := sa) (s := reS sa) (StOK_re hok) rfl rfl _ (fun t ht => Or.inr (hTj t ht)),
    fun hs => BornP.same hs (by rfl) _,
    fun hH => by
      obtain ⟨a1, a2, a3⟩ := hH.emitRe hok (StOK_re hok) rfl (fun _ => rfl) rfl (Nat.le_succ _)
        (⟨[], [], fin⟩ : Blob) (fun x hx => Or.inl (hUn x (by simpa using hx)))
      exact ⟨FamG.ofSureFree a1 (fun x hx => by
        rw [hZ.regs] at hx
        rw [List.mem_singleton.1 hx]
        exact a3.noFam (NoFam.of_ge hok (Nat.le_refl _))), a2⟩,
    Names.emitRe hok (StOK_re hok) rfl (fun _ => rfl) rfl (Nat.le_refl _) _
      (fun x hx => Or.inl (hUn x (by simpa using hx))), fun hs => ChainN.ofSame hs rfl, fun hS => (BlkShape.same (s' := reS sa) hS rfl).emitS (StOK_re hok).toLab (NewOK.emitS (s := reS sa) hNew hT _) (fun t ht => (hTc t ht).same rfl), by cel_keep, by par_keep, by cel_new,
    fun _ _ _ => Total.VwF.finBlock (s1 := sa) (s0 := reS sa) rfl rfl rfl rfl rfl (StOK_re hok) hT hA
      (fun x hx => by
        have h1 := hUn x hx
        have h2 := hU x hx
        have e : x = sa.g.re := by omega
        rw [e, hZ.regs]
        show unproxy sa.g.cond sa.g.re ∈ [sa.g.re]
        simp [unproxy, cond_none_of_ge hok (Nat.le_refl _)])
      (fun t ht => Total.flatHeads_pickT (hTj t ht))⟩
  · intro o ho
    rw [get_unpM_emitS]
    show (if o = sa.g.bo then _ else _) = _
    rw [ite_eq_right (Nat.ne_of_lt ho)]; rfl
  · intro r hr
    rw [lazyRegs_ofSure, hZ.regs] at hr
    rw [List.mem_singleton.1 hr]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  · rw [lazyRegs_ofSure, hZ.regs]; simp
  · intro r hr
    rw [lazyRegs_ofSure, hZ.regs] at hr
    rw [List.mem_singleton.1 hr]; exact cond_none_of_ge hok (Nat.le_refl _)

set_option maxHeartbeats 1600000 in
/-- **(RUN) for `[%0 ax]` toward every goal without a need.** -/
theorem zero_flat {G : GenSf TM → Lazy LS → Prop} (hG0 : ∀ s sur, G s (ofSure sur)) {pre : GenSf TM → Prop}
    (hpre : PreOK pre) (env : CallEnv) (code : Bell → Option Nomm) (ax : Nat) :
    RunLawGA ans gul G pre (fun goal _ => zeroRun ax goal) env code (Nomm.n0 ax) := by
  intro goal region sa sb nex h hflat hps hok hG hst
  have h' : zeroRun ax goal sa = some (nex, sb) := h
  unfold zeroRun at h'
  by_cases h0 : ax = 0
  · -- `+bomb`
    rw [ite_eq_left h0] at h'
    subst h0
    obtain ⟨rfl, rfl⟩ := bomb_eq hok _ h'
    refine ⟨hpre.same (s := sa) (s' := emitS sa ⟨[], [], Termin.bom _⟩) rfl hps,
      ⟨StOK_emit hok _ (by simp [finTargets]) (by simp [Opt.blockDefs]) (by simp [Opt.finRegs]) (by simp [finTargets]),
      Nat.le_succ _, Nat.le_refl _, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
      Or.inl (Nat.le_refl _), ⟨_, (by rw [get_unpM_emitS]; exact ite_eq_left rfl), rfl⟩, fun q hq => (by cases hq),
      (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), List.nodup_nil,
      (fun x hx => by rw [lazyRegs_bunt] at hx; cases hx), fun _ _ h => Or.inl h, fun _ _ => rfl,
      fun q hq => (by cases hq), (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq), rfl,
      ⟨trivial, fun q hq => by cases hq⟩, ⟨trivial, fun e he => by cases he⟩, keysOK_ofSure _, fun q hq => (by cases hq),
      fun _ => hok.soft_none (Nat.le_refl _), fun _ => rfl, Jmps.emit _ _ (by simp [finTargets]),
      Defs.emit hok _ (by simp [Opt.blockDefs]), Once.bunt _,
      fun h => h.emit _ (by simp [finTargets]),
      OwnP.ofAll hok (OwnAll.sameF rfl (BFr.emit hok _)) (fun _ => rfl) (fun q hq => by cases hq),
      fun _ => EJ.emit hok _ (fun t ht => by simp [finTargets] at ht), fun hs => BornP.same hs (by rfl) _,
      fun hH => hH.emitBunt hok _ (fun x hx => by simp [Opt.finRegs] at hx),
      Names.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) _
        (fun x hx => by simp [Opt.finRegs] at hx), fun hs => ChainN.ofSame hs rfl, fun hS => hS.emitEnd hok.toLab _ _ rfl, by cel_keep, by par_keep, by cel_new, fun _ _ _ => Total.VwF.bom (s1 := sa) (s0 := sa) _ rfl rfl rfl rfl rfl hok⟩, ?_, hG0 _ _⟩
    · intro x hx
      rw [get_unpM_emitS, ite_eq_right (Nat.ne_of_lt hx)]
    · intro σ w subj rs fuel f _ _ _ _ _ _ _ hS
      refine ⟨f, ?_⟩
      cases fuel with
      | zero => simp [nommF, nommA] at hS
      | succ n =>
        show RunSpec.blur (RunS (gul := gul) w _ ⟨[], sa.g.bo⟩ (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
          RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n0 0) with
            | some (Tone.zero v) => KS (gul := gul) w sa goal v f rs
            | x => x)
        rw [nommA_zero_none ans gul n w.trace subj 0 (slot?_zero subj), bomb_run hok]
  · rw [ite_eq_right h0] at h'
    obtain ⟨nex0, s1, hn, h'⟩ := bind_some h'
    -- `+soft-from` and `+from` of a need with a sure part only
    have tail : ∀ (r : Nat) (j : Jmp), nex0 = ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, j⟩ →
        sb = s1 ∧ ∃ sur', ZSure ax r sur' ∧ nex = ⟨ofSure sur', j⟩ := by
      intro r j hn0
      subst hn0
      by_cases h1 : ax = 1
      · rw [ite_eq_left h1] at h'
        have h'' : some ((⟨ofSure ⟨Need.this r, HoonSet.empty⟩, j⟩ : NextL LS), s1) = some (nex, sb) := h'
        cases h''
        exact ⟨rfl, _, Or.inl ⟨h1, rfl⟩, rfl⟩
      · rw [ite_eq_right h1] at h'
        obtain ⟨laz1, s2, hsf, h'⟩ := bind_some h'
        have hsf' : softFrom ax (ofSure ⟨Need.this r, HoonSet.empty⟩) s1 = some (laz1, s2) := hsf
        rw [softFrom_ofSure] at hsf'
        cases hsf'
        cases hfl : fromL ax (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) with
        | none => rw [hfl] at h'; cases h'
        | some laz2 =>
          rw [hfl] at h'
          have h'' : some ((⟨laz2, j⟩ : NextL LS), s1) = some (nex, sb) := h'
          cases h''
          obtain ⟨sur', hs', rfl⟩ := fromL_ofSure hfl
          exact ⟨rfl, sur', Or.inr ⟨by omega, hs'⟩, rfl⟩
    have hu : unproxy sa.g.cond sa.g.re = sa.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
    cases goal with
    | next laz th => cases hflat
    | done =>
      obtain ⟨rfl, rfl⟩ := simple_done hok hn
      obtain ⟨rfl, sur', hZ, rfl⟩ := tail _ _ rfl
      have hb : HoonMap.get (unpM (emitS (reS sa) ⟨[], [], Termin.don sa.g.re⟩).g) sa.g.bo =
          some ⟨[], [], Termin.don sa.g.re⟩ := by
        rw [get_unpM_emitS]
        show (if sa.g.bo = sa.g.bo then some (⟨[], [], Termin.don (unproxy sa.g.cond sa.g.re)⟩ : Blob) else _) = _
        rw [ite_eq_left rfl, hu]
      refine ⟨hpre.same (s := sa) (s' := emitS (reS sa) ⟨[], [], Termin.don sa.g.re⟩) rfl hps,
        zero_flat_post hok hZ _ region _ (by simp [finTargets]) (by simp [Opt.finRegs]) (by simp [finTargets])
          (by simp [finTargets]) (by simp [Opt.finRegs]) (newOK_nojmp List.nodup_nil rfl) (by simp [finTargets])
          (by intro j hj; simp [Opt.getJmps] at hj),
        ?_, hG0 _ _⟩
      intro σ w subj rs fuel f hW hN _ hDR _ _ _ hS
      refine ⟨f, ?_⟩
      cases fuel with
      | zero => simp [nommF, nommA] at hS
      | succ n =>
        show RunSpec.blur (RunS (gul := gul) w _ ⟨[], sa.g.bo⟩ (about subj sa.g.bo (ofSure sur') f ++ riders sa.g.bo rs)) =
          RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n0 ax) with
            | some (Tone.zero v) => KS (gul := gul) w sa CGoalL.done v f rs
            | x => x)
        rw [RunS_block w _ _ _ hb (hok.soft_none (Nat.le_refl _)), blockStep_nopar _ _ _ rfl]
        have e' : ((about subj sa.g.bo (ofSure sur') f ++ riders sa.g.bo rs) ++ w.frames).filter
            (·.o == sa.g.bo) = ⟨sa.g.bo, sur', subj, f⟩ :: ridersS sa.g.bo rs :=
          new_block_reqsS hok w subj sur' f rs hW hN
        rw [e']
        cases hv : slot? ax subj with
        | none =>
          rw [nommA_zero_none ans gul n w.trace subj ax hv,
            blockRest_fail _ _ _ _ _ _ _ (by rw [fills_cons, hZ.fill, hv]; rfl)]
          rfl
        | some v =>
          rw [nommA_zero_some ans gul n w.trace subj v ax hv]
          have hfs := fills_ridersS_isSome sa.g.bo rs (HoonMap.put w.store sa.g.re (some v)) (hDR rfl)
          cases hf : fills (HoonMap.put w.store sa.g.re (some v)) (ridersS sa.g.bo rs) with
          | none => rw [hf] at hfs; cases hfs
          | some m2 =>
            rw [blockRest_fin _ _ _ _ _ _ _ m2 (by rw [fills_cons, hZ.fill, hv]; exact hf)]
            have hr := zfills_get hN _ _ _ v hf
            simp only [finStep, read, hr]
            rfl
    | pick z o =>
      obtain ⟨rfl, rfl⟩ := simple_pick hok z o hn
      obtain ⟨rfl, sur', hZ, rfl⟩ := tail _ _ rfl
      obtain ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo, hbo, hpo⟩, hsz, hsoo, hzc, hoc⟩ := hG
      have hG' : GoalOK sa (CGoalL.pick z o) := ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo, hbo, hpo⟩, hsz, hsoo, hzc, hoc⟩
      have hz : z.there < sa.g.bo := GoalOK.pickT_lt hok hG' (Or.inl rfl)
      have ho' : o.there < sa.g.bo := GoalOK.pickT_lt hok hG' (Or.inr rfl)
      have ez : z = ⟨[], z.there⟩ := jmp_eta z hza
      have eo : o = ⟨[], o.there⟩ := jmp_eta o hoa
      have hb : HoonMap.get (unpM (emitS (reS sa) ⟨[], [], Termin.brn sa.g.re z o⟩).g) sa.g.bo =
          some ⟨[], [], Termin.brn sa.g.re ⟨[], z.there⟩ ⟨[], o.there⟩⟩ := by
        rw [get_unpM_emitS]
        show (if sa.g.bo = sa.g.bo then some (⟨[], [], Termin.brn (unproxy sa.g.cond sa.g.re)
          (renJmp (unproxy sa.g.cond) z) (renJmp (unproxy sa.g.cond) o)⟩ : Blob) else _) = _
        rw [ite_eq_left rfl, hu]
        have e1 : renJmp (unproxy sa.g.cond) z = ⟨[], z.there⟩ := by simp [renJmp, hza]
        have e2 : renJmp (unproxy sa.g.cond) o = ⟨[], o.there⟩ := by simp [renJmp, hoa]
        rw [e1, e2]
      have hfr : ∀ x, x < sa.g.bo → HoonMap.get (unpM (emitS (reS sa) ⟨[], [], Termin.brn sa.g.re z o⟩).g) x =
          HoonMap.get (unpM sa.g) x := by
        intro x hx
        rw [get_unpM_emitS]
        show (if x = sa.g.bo then _ else _) = _
        rw [ite_eq_right (Nat.ne_of_lt hx)]; rfl
      refine ⟨hpre.same (s := sa) (s' := emitS (reS sa) ⟨[], [], Termin.brn sa.g.re z o⟩) rfl hps,
        zero_flat_post hok hZ _ region _
          (by intro t ht; simp [finTargets] at ht; rcases ht with rfl | rfl <;> assumption)
          (by intro x hx; simp [Opt.finRegs, Opt.jmpRegs, hza, hoa] at hx; omega)
          (by intro t ht; simp [finTargets] at ht; rcases ht with rfl | rfl <;> assumption)
          (by intro t ht; simp [finTargets] at ht; exact ht)
          (by intro x hx; simp [Opt.finRegs, Opt.jmpRegs, hza, hoa] at hx; omega)
          (newOK_two (z := z) (o := o) List.nodup_nil rfl hza hoa (par_nil_of_unp hG'.2.2.1) (par_nil_of_unp hG'.2.2.2.1))
          (by intro t ht; simp [finTargets] at ht; rcases ht with rfl | rfl <;> assumption)
          (by intro j hj; simp [Opt.getJmps] at hj; rcases hj with rfl | rfl <;> assumption),
          ?_, hG0 _ _⟩
      intro σ w subj rs fuel f hW hN hRA _ _ _ _ hS
      refine ⟨f, ?_⟩
      cases fuel with
      | zero => simp [nommF, nommA] at hS
      | succ n =>
        show RunSpec.blur (RunS (gul := gul) w _ ⟨[], sa.g.bo⟩ (about subj sa.g.bo (ofSure sur') f ++ riders sa.g.bo rs)) =
          RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n0 ax) with
            | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.pick z o) v f rs
            | x => x)
        have e' : ((about subj sa.g.bo (ofSure sur') f ++ riders sa.g.bo rs) ++ w.frames).filter
            (·.o == sa.g.bo) = ⟨sa.g.bo, sur', subj, f⟩ :: ridersS sa.g.bo rs :=
          new_block_reqsS hok w subj sur' f rs hW hN
        have h10 : ¬ (A 1 : Noun) = A 0 := by decide
        cases hv : slot? ax subj with
        | none =>
          rw [nommA_zero_none ans gul n w.trace subj ax hv,
            RunS_block w _ _ _ hb (hok.soft_none (Nat.le_refl _)), blockStep_nopar _ _ _ rfl, e',
            blockRest_fail _ _ _ _ _ _ _ (by rw [fills_cons, hZ.fill, hv]; rfl)]
          rfl
        | some v =>
          rw [nommA_zero_some ans gul n w.trace subj v ax hv]
          by_cases hv0 : v = A 0
          · subst hv0
            have hrun := zero_via_run (gul := gul) hok hZ hfr rfl rfl rfl _ hb z.there bz hbz hpz hsz w subj (A 0) hv f rs hW hN
              hRA (fun m2 hm => by simp [finStep, read, hm])
            rw [hrun]
            simp only [KS, ite_true]
            rw [← ez]
          · by_cases hv1 : v = A 1
            · subst hv1
              have hrun := zero_via_run (gul := gul) hok hZ hfr rfl rfl rfl _ hb o.there bo hbo hpo hsoo w subj (A 1) hv f rs hW
                hN hRA (fun m2 hm => by simp [finStep, read, hm, h10])
              rw [hrun]
              simp only [KS, ite_eq_right h10, ite_true]
              rw [← eo]
            · rw [RunS_block w _ _ _ hb (hok.soft_none (Nat.le_refl _)), blockStep_nopar _ _ _ rfl, e']
              cases hf : fills (HoonMap.put w.store sa.g.re (some v)) (ridersS sa.g.bo rs) with
              | none =>
                rw [blockRest_fail _ _ _ _ _ _ _ (by rw [fills_cons, hZ.fill, hv]; exact hf)]
                simp only [KS, ite_eq_right hv0, ite_eq_right hv1, crash]
                rfl
              | some m2 =>
                rw [blockRest_fin _ _ _ _ _ _ _ m2 (by rw [fills_cons, hZ.fill, hv]; exact hf)]
                have hr := zfills_get hN _ _ _ v hf
                simp only [finStep, read, hr, KS, ite_eq_right hv0, ite_eq_right hv1, crash, Option.bind_some]
                rfl

/-! ## 9. The law -/

/-- **The law of `[%0 ax]`** over the model `zeroRun`, in every class of needs given entry by entry, whatever
the premise on the soft calls. -/
theorem zero_law {E : GenSf TM → Req → Prop} (hE : EntClass E) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    (env : CallEnv) (code : Bell → Option Nomm) (ax : Nat) :
    LawA ans gul (Ents E) pre (fun goal _ => zeroRun ax goal) env code (Nomm.n0 ax) :=
  ⟨zero_flat (fun s sur => Ents.ofSure E s sur) hpre env code ax, zero_next hE hpre env code ax⟩

/-! ### The law at the shape of the function -/

/-- `RunEqA` at the shape `~` is `RunEqA` at every shape, except at `%done`: only the return reads the shape. -/
theorem RunEqA.mine {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {goal : CGoalL LS} {sa sb : GenSf TM}
    {nex : NextL LS} {mine : Rets} (hm : goal = CGoalL.done → mine = Rets.one)
    (h : RunEqA ans gul env code nm goal sa sb nex) : RunEqA ans gul env code nm goal sa sb nex mine := by
  cases goal with
  | done => rw [hm rfl]; exact h
  | next laz th => exact h
  | pick z o => exact h

/-- The conclusion of a flat law at the shape `~` is the one at every shape, except at `%done`. -/
theorem flat_mine {A B D : Prop} {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {goal : CGoalL LS}
    {sa sb : GenSf TM} {nex : NextL LS} {mine : Rets} (hm : goal = CGoalL.done → mine = Rets.one)
    (h : A ∧ B ∧ RunEqA ans gul env code nm goal sa sb nex ∧ D) :
    A ∧ B ∧ RunEqA ans gul env code nm goal sa sb nex mine ∧ D :=
  ⟨h.1, h.2.1, RunEqA.mine hm h.2.2.1, h.2.2.2⟩

/-- **The law toward the goals without a need at the shape `mine`** from the law at the shape `~` of a run that is
the same but at `%done` of a function that returns its product in parts, and the law there. -/
theorem RunLawGA.ofOne {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run run0 : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    {mine : Rets} (h0 : RunLawGA ans gul G pre run0 env code nm)
    (he : ∀ goal region, (goal = CGoalL.done → mine = Rets.one) → run goal region = run0 goal region)
    (hd : mine ≠ Rets.one → RunLawDoneA ans gul G pre run env code nm mine) :
    RunLawGA ans gul G pre run env code nm mine := by
  intro goal region sa sb nex hr hflat hps hok hG hst
  by_cases hm : goal = CGoalL.done → mine = Rets.one
  · rw [he goal region hm] at hr
    exact flat_mine hm (h0 goal region sa sb nex hr hflat hps hok hG hst)
  · obtain ⟨rfl, hm'⟩ := Classical.not_imp.1 hm
    exact hd hm' region sa sb nex hr hps hok hst

theorem cms_bind_congr {α β : Type} (m : CMS TM α) (f g : α → CMS TM β) (s : GenSf TM)
    (h : ∀ a s', m s = some (a, s') → f a s' = g a s') : (m >>= f) s = (m >>= g) s := by
  show (m s).bind (fun p => f p.1 p.2) = (m s).bind (fun p => g p.1 p.2)
  cases hm : m s with
  | none => rfl
  | some p => exact h p.1 p.2 hm

theorem cms_bind_some {α β : Type} {m : CMS TM α} (f : α → CMS TM β) {s s' : GenSf TM} {a : α}
    (h : m s = some (a, s')) : (m >>= f) s = f a s' := by
  show (m s).bind (fun p => f p.1 p.2) = _
  rw [h]; rfl

/-- `+soft-from` of a need with no entry at a soft label does nothing. -/
theorem softFrom_noSoft (ax : Nat) {laz : Lazy LS} {s : GenSf TM} (h : NoSoftEnt s laz) :
    softFrom ax laz s = some (laz, s) := by
  unfold softFrom
  by_cases he : laz.ents.isEmpty = true
  · rw [ite_eq_left he]
  · rw [ite_eq_right he]
    have ha : (!(laz.ents.any fun e => (HoonMap.get s.sofp e.o).isSome)) = true := by
      rw [Bool.not_eq_true', List.any_eq_false]
      intro e he'
      rw [h e he']; simp
    rw [ite_eq_left ha]

/-- **The model of `$` at `[%0 ax]`, `mono` `&`**, toward a goal whose need has no entry at a soft label, is the
model at `mono` `|`: `+soft-from` does nothing there. -/
theorem runH_zero (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (ax : Nat)
    (goal : CGoalL LS) (region : List Nat) (sa : GenSf TM) (hok : StOK sa)
    (hns : ∀ laz th, goal = CGoalL.next laz th → NoSoftEnt sa laz) :
    runH env snd (Nomm.n0 ax) goal region sa = zeroRun ax goal sa := by
  unfold zeroRun
  simp only [runH, runLCHR, runLCHG, runLCX]
  by_cases h0 : ax = 0
  · simp only [ite_eq_left h0]
    cases goal <;> rfl
  · simp only [ite_eq_right h0]
    rw [liftS_bind]
    refine cms_bind_congr _ _ _ _ (fun nex0 s1 hsn => ?_)
    have hno : NoSoftEnt s1 nex0.laz := by
      cases goal with
      | next laz th =>
        have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nex0, s1) := hsn
        cases hsn'
        exact hns laz th rfl
      | done =>
        obtain ⟨_, rfl⟩ := simple_done hok hsn
        exact NoSoftEnt.ofSure _ _
      | pick z o =>
        obtain ⟨_, rfl⟩ := simple_pick hok z o hsn
        exact NoSoftEnt.ofSure _ _
    by_cases h1 : ax = 1
    · simp only [ite_eq_left h1]
      rfl
    · simp only [ite_eq_right h1]
      rw [cms_bind_some _ (softFrom_noSoft ax hno)]
      cases fromL ax nex0.laz <;> rfl

/-- **The law of `[%0 ax]`, `mono` `&`**, from a state with no soft call open, in every class of needs given entry
by entry. -/
theorem law_zero_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (ax : Nat) {E : GenSf TM → Req → Prop} (hE : EntClass E) :
    LawA ans gul (Ents E) SoftNone (runH env snd (Nomm.n0 ax)) env code (Nomm.n0 ax) := by
  have L := zero_law (gul := gul) (ans := ans) hE PreOK.none env code ax
  refine ⟨fun goal region sa sb nex h hflat hps hok hG hst => ?_, fun laz th region sa sb nex h hps hok hG hcl hst => ?_⟩
  · rw [runH_zero env snd ax goal region sa hok (fun laz th e => by rw [e] at hflat; cases hflat)] at h
    exact L.flat goal region sa sb nex h hflat hps hok hG hst
  · rw [runH_zero env snd ax _ region sa hok (fun laz' th' e => by
      cases e; exact NoSoftEnt.of_none hok hps laz)] at h
    exact L.next laz th region sa sb nex h hps hok hG hcl hst

end Formalization.SkaModel.RunSpec

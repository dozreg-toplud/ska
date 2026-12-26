import proofs.Sound.Compile.FinEnvPure
import proofs.Sound.Run.RunSoftInto

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The sure need of `+run-shape`, read on a noun

`+run-shape` (`proofs/Model/Ska/RunShape.lean`) gives a `laze`; its part `sure` (a shape `ned` and a set of
looks `lok`) is what `+sure-of` reads.  This file says what a sure need ASKS of a noun, and shows that every arm
of `+run-shape` that moves a sure need keeps the reading.  No nomm and no semantics here: only shapes, axes and
nouns.  The semantic law (L1, (SHAPE-SURE)) is `proofs/Sound/Compile/FinShapeLaw.lean`.

`hasO ned x`: the noun `x` has the cells that the shape `ned` takes apart.  A `%lax` asks its parts of a noun that
IS a cell and nothing of an atom.  This is NOT `hasPartsOrd` (`proofs/Sound/Run/LawsSix.lean`), where a `%lax` asks
nothing: with that reading `splitNed (lax h t) = (h, t)` and the walk of `intoGo` through a `%lax` lose the law (the
halves of a `%lax` would ask more than the `%lax`).  The two agree on a shape with no `%lax` (`hasO_of_parts`), which is
where `+sound-far` and (SURE) are read.

`HasS s x`: `hasO` of the shape and every look of `s.lok` is an axis of `x`.

What is proved, for the arms in the order of the file:
* `hasO_uni`: `+uni-need-ord` asks no more than both of its arguments (no normality needed with this reading).
* `lazeSplitSure_has`: the halves of `+laze-split-sure` ask of the head and the tail no more than the whole asks
  of the cell.
* `fromSureS_has`: `+laze-from-sure` at `axe` asks of the noun no more than the need asks of the noun at `axe`.
* `lazeIntoSure_has`: `+laze-into-sure` at `axe` asks of the donor and of the recipient no more than the need asks
  of the edited noun.
* `lookOrd_has`, `laxOut_has`, `sureAt_has`: `+look-ord`, `+lax-out` and `+sure-at`, for the root of a compile
  (`sureOfS_read`): where `+sure-at` of `+sure-of` of a sure need says "a cell" and the subject has an atom, the
  subject does not have what the sure need asks. -/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

variable {S : Type} [HoonSet S]

/-! ## 1. The reading -/

/-- A noun has the cells that a shape takes apart; a `%lax` asks its parts of a cell and nothing of an atom. -/
def hasO : NeedOrd → Noun → Prop
  | NeedOrd.none, _ => True
  | NeedOrd.this, _ => True
  | NeedOrd.pair p q, Noun.cell a b => hasO p a ∧ hasO q b
  | NeedOrd.pair _ _, Noun.atom _ => False
  | NeedOrd.both p q, Noun.cell a b => hasO p a ∧ hasO q b
  | NeedOrd.both _ _, Noun.atom _ => False
  | NeedOrd.lax h t, Noun.cell a b => hasO h a ∧ hasO t b
  | NeedOrd.lax _ _, Noun.atom _ => True

/-- A noun has what a sure need asks: the cells of the shape, and every look is an axis of it. -/
def HasS (s : SureO S) (x : Noun) : Prop :=
  hasO s.ned x ∧ ∀ a ∈ HoonSet.toList s.lok, (slot? a x).isSome = true

theorem hasO_none (x : Noun) : hasO NeedOrd.none x := by simp [hasO]

theorem hasO_this (x : Noun) : hasO NeedOrd.this x := by simp [hasO]

theorem hasS_bunt (x : Noun) : HasS (SureO.bunt : SureO S) x :=
  ⟨hasO_none x, fun a ha => absurd ha (HoonSet.mem_empty a)⟩

theorem hasS_ned {ned : NeedOrd} {x : Noun} (h : hasO ned x) : HasS (⟨ned, HoonSet.empty⟩ : SureO S) x :=
  ⟨h, fun a ha => absurd ha (HoonSet.mem_empty a)⟩

/-- A sure need that `+sure-empty` calls empty asks nothing. -/
theorem hasS_empty {s : SureO S} (h : sureEmptyO s = true) (x : Noun) : HasS s x := by
  simp only [sureEmptyO, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by rw [h.1]; exact hasO_none x, fun a ha => ?_⟩
  rw [(HoonSet.small_iff s.lok).1 h.2 a ha, slot?_one]
  rfl

/-- The two readings agree where the shape has no `%lax`. -/
theorem hasO_of_parts : ∀ (n : NeedOrd) (x : Noun), ordNoLax n = true → hasPartsOrd n x = true → hasO n x
  | NeedOrd.none, _, _, _ => hasO_none _
  | NeedOrd.this, _, _, _ => hasO_this _
  | NeedOrd.lax _ _, _, h, _ => by simp [ordNoLax] at h
  | NeedOrd.pair p q, Noun.atom _, _, h => by simp [hasPartsOrd] at h
  | NeedOrd.both p q, Noun.atom _, _, h => by simp [hasPartsOrd] at h
  | NeedOrd.pair p q, Noun.cell a b, hn, h => by
    simp only [ordNoLax, Bool.and_eq_true] at hn
    simp only [hasPartsOrd, Bool.and_eq_true] at h
    exact ⟨hasO_of_parts p a hn.1 h.1, hasO_of_parts q b hn.2 h.2⟩
  | NeedOrd.both p q, Noun.cell a b, hn, h => by
    simp only [ordNoLax, Bool.and_eq_true] at hn
    simp only [hasPartsOrd, Bool.and_eq_true] at h
    exact ⟨hasO_of_parts p a hn.1 h.1, hasO_of_parts q b hn.2 h.2⟩

theorem hasO_cons {a b : NeedOrd} {x y : Noun} (ha : hasO a x) (hb : hasO b y) :
    hasO (consOrd a b) (Noun.cell x y) := by
  unfold consOrd
  split
  · exact hasO_none _
  · exact ⟨ha, hb⟩

theorem hasO_uniBoth {a b : NeedOrd} {x y : Noun} (ha : hasO a x) (hb : hasO b y) :
    hasO (uniBoth a b) (Noun.cell x y) := by
  by_cases h : a = NeedOrd.none ∧ b = NeedOrd.none
  · simp [uniBoth, consOrd, h, hasO]
  · simp only [uniBoth, consOrd, ite_eq_right h]
    exact ⟨ha, hb⟩

theorem hasO_must {n : NeedOrd} {x : Noun} (h : hasO n x) : hasO (lazeMust n) x := by
  cases n <;> cases x <;> simp_all [lazeMust, hasO]

/-! ## 2. `+uni-need-ord` -/

theorem hasO_uni_aux : ∀ (n : Nat) (a b : NeedOrd), a.size + b.size ≤ n → ∀ x, hasO a x → hasO b x →
    hasO (uniOrd a b) x := by
  intro n
  induction n with
  | zero => intro a b h; cases a <;> simp [NeedOrd.size] at h
  | succ n ih =>
    intro a b hs x ha hb
    rw [uniOrd.eq_def]
    split
    · exact ha
    · cases a with
      | none => exact hb
      | this =>
        cases b with
        | none => exact ha
        | this => exact ha
        | lax _ _ => exact ha
        | both _ _ => exact hb
        | pair p q => cases x <;> simp_all [hasO]
      | pair p q =>
        cases b with
        | none => exact ha
        | this => cases x <;> simp_all [hasO]
        | lax h t =>
          cases x with
          | atom _ => simp [hasO] at ha
          | cell u v =>
            simp only [hasO] at ha hb
            simp only [NeedOrd.size] at hs
            exact hasO_cons (ih _ _ (by omega) u hb.1 ha.1) (ih _ _ (by omega) v hb.2 ha.2)
        | pair p' q' =>
          cases x with
          | atom _ => simp [hasO] at ha
          | cell u v =>
            simp only [hasO] at ha hb
            simp only [NeedOrd.size] at hs
            exact hasO_cons (ih _ _ (by omega) u ha.1 hb.1) (ih _ _ (by omega) v ha.2 hb.2)
        | both h t =>
          cases x with
          | atom _ => simp [hasO] at ha
          | cell u v =>
            simp only [hasO] at ha hb
            simp only [NeedOrd.size] at hs
            exact hasO_uniBoth (ih _ _ (by omega) u ha.1 hb.1) (ih _ _ (by omega) v ha.2 hb.2)
      | both h t =>
        cases b with
        | none => exact ha
        | this => exact ha
        | lax _ _ => exact ha
        | pair p q =>
          cases x with
          | atom _ => simp [hasO] at ha
          | cell u v =>
            simp only [hasO] at ha hb
            simp only [NeedOrd.size] at hs
            exact hasO_uniBoth (ih _ _ (by omega) u ha.1 hb.1) (ih _ _ (by omega) v ha.2 hb.2)
        | both h' t' =>
          cases x with
          | atom _ => simp [hasO] at ha
          | cell u v =>
            simp only [hasO] at ha hb
            simp only [NeedOrd.size] at hs
            exact hasO_uniBoth (ih _ _ (by omega) u ha.1 hb.1) (ih _ _ (by omega) v ha.2 hb.2)
      | lax h t =>
        cases b with
        | none => exact ha
        | this => exact hb
        | both _ _ => exact hb
        | pair p q =>
          cases x with
          | atom _ => simp [hasO] at hb
          | cell u v =>
            simp only [hasO] at ha hb
            simp only [NeedOrd.size] at hs
            exact hasO_cons (ih _ _ (by omega) u ha.1 hb.1) (ih _ _ (by omega) v ha.2 hb.2)
        | lax h' t' =>
          cases x with
          | atom _ => simp [hasO]
          | cell u v =>
            simp only [hasO] at ha hb
            simp only [NeedOrd.size] at hs
            exact ⟨ih _ _ (by omega) u ha.1 hb.1, ih _ _ (by omega) v ha.2 hb.2⟩

/-- **`+uni-need-ord` asks no more than both of its arguments.** -/
theorem hasO_uni {a b : NeedOrd} {x : Noun} (ha : hasO a x) (hb : hasO b x) : hasO (uniOrd a b) x :=
  hasO_uni_aux _ a b (Nat.le_refl _) x ha hb

/-- The sure need of `+laze-copy` asks no more than both. -/
theorem hasS_uni {a b : SureO S} {x : Noun} (ha : HasS a x) (hb : HasS b x) :
    HasS (⟨uniOrd a.ned b.ned, HoonSet.uni a.lok b.lok⟩ : SureO S) x :=
  ⟨hasO_uni ha.1 hb.1, fun m hm => ((HoonSet.mem_uni _ _ _).1 hm).elim (ha.2 m) (hb.2 m)⟩

/-! ## 3. Folds over the looks -/

theorem foldl_none {α β : Type} (f : Option β → α → Option β) (hf : ∀ a, f Option.none a = Option.none) :
    ∀ l : List α, l.foldl f Option.none = Option.none
  | [] => rfl
  | a :: l => by rw [List.foldl_cons, hf]; exact foldl_none f hf l

/-- An invariant of a fold whose accumulator may crash. -/
theorem foldl_inv {α β : Type} (f : Option β → α → Option β) (hf : ∀ a, f Option.none a = Option.none)
    (I : β → Prop) : ∀ (l : List α) (acc r : β), I acc →
      (∀ a ∈ l, ∀ b r, I b → f (some b) a = some r → I r) → l.foldl f (some acc) = some r → I r
  | [], acc, r, hi, _, h => by cases h; exact hi
  | a :: l, acc, r, hi, hs, h => by
    rw [List.foldl_cons] at h
    cases hfa : f (some acc) a with
    | none => rw [hfa, foldl_none f hf] at h; cases h
    | some b =>
      rw [hfa] at h
      exact foldl_inv f hf I l b r (hs a List.mem_cons_self acc b hi hfa)
        (fun a' ha' => hs a' (List.mem_cons_of_mem _ ha')) h

theorem mem_setRunS (f : Nat → Nat) (s : S) (y : Nat) :
    y ∈ HoonSet.toList (setRun f s) ↔ ∃ x ∈ HoonSet.toList s, y = f x := by
  unfold setRun
  induction HoonSet.toList s with
  | nil => simp [HoonSet.mem_empty]
  | cons a l ih => simp [List.foldr, HoonSet.mem_put, ih]

theorem mem_setOneS (x y : Nat) : y ∈ HoonSet.toList (setOne x : S) ↔ y = x := by
  simp [setOne, HoonSet.mem_put, HoonSet.mem_empty]

/-! ## 4. `+laze-split-sure` -/

theorem splitNed_has : ∀ (n : NeedOrd) (a b : Noun), hasO n (Noun.cell a b) →
    hasO (splitNed n).1 a ∧ hasO (splitNed n).2 b
  | NeedOrd.none, _, _, _ => ⟨hasO_none _, hasO_none _⟩
  | NeedOrd.this, _, _, _ => ⟨hasO_this _, hasO_this _⟩
  | NeedOrd.pair _ _, _, _, h => h
  | NeedOrd.lax _ _, _, _, h => h
  | NeedOrd.both _ _, _, _, h => ⟨hasO_must h.1, hasO_must h.2⟩

theorem splitLokS_has {lok h t : S} {a b : Noun} (e : splitLokS lok = some (h, t))
    (hl : ∀ m ∈ HoonSet.toList lok, (slot? m (Noun.cell a b)).isSome = true) :
    (∀ m ∈ HoonSet.toList h, (slot? m a).isSome = true) ∧ (∀ m ∈ HoonSet.toList t, (slot? m b).isSome = true) := by
  unfold splitLokS at e
  refine foldl_inv _ (fun _ => rfl) (fun p : S × S => (∀ m ∈ HoonSet.toList p.1, (slot? m a).isSome = true) ∧
    (∀ m ∈ HoonSet.toList p.2, (slot? m b).isSome = true)) _ _ _
    ⟨fun m hm => absurd hm (HoonSet.mem_empty m), fun m hm => absurd hm (HoonSet.mem_empty m)⟩ ?_ e
  rintro axe hax ⟨h1, t1⟩ r ⟨i1, i2⟩ hr
  simp only [Option.bind_some] at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr; exact ⟨i1, i2⟩
    · rename_i h0 h123
      have h4 : 2 ≤ axe := by omega
      have hs := hl axe ((mem_looks _ _).1 hax)
      rw [slot?_cap h4] at hs
      split at hr
      · rename_i hc
        cases hr
        simp only [ite_eq_left hc] at hs
        refine ⟨fun m hm => ?_, i2⟩
        rcases (HoonSet.mem_put _ _ _).1 hm with rfl | hm
        · exact hs
        · exact i1 m hm
      · rename_i hc
        cases hr
        simp only [ite_eq_right hc] at hs
        refine ⟨i1, fun m hm => ?_⟩
        rcases (HoonSet.mem_put _ _ _).1 hm with rfl | hm
        · exact hs
        · exact i2 m hm

/-- **`+laze-split-sure`**: the halves ask of the head and the tail no more than the whole asks of the cell. -/
theorem lazeSplitSure_has {s h t : SureO S} {a b : Noun} (e : lazeSplitSure s = some (h, t))
    (hs : HasS s (Noun.cell a b)) : HasS h a ∧ HasS t b := by
  unfold lazeSplitSure at e
  obtain ⟨⟨lh, lt⟩, hl, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  obtain ⟨k1, k2⟩ := splitLokS_has hl hs.2
  obtain ⟨n1, n2⟩ := splitNed_has s.ned a b hs.1
  exact ⟨⟨n1, k1⟩, ⟨n2, k2⟩⟩

theorem lazeSplit_sure {laz hed tel : Laze S} (e : lazeSplit laz = some (hed, tel)) :
    lazeSplitSure laz.sure = some (hed.sure, tel.sure) := by
  unfold lazeSplit at e
  cases hs : lazeSplitSure laz.sure with
  | none => rw [hs] at e; cases e
  | some p =>
    obtain ⟨h, t⟩ := p
    rw [hs] at e
    simp only [Option.bind_some] at e
    split at e
    · cases e; rfl
    · obtain ⟨halves, -, e⟩ := Option.map_eq_some_iff.1 e
      cases e; rfl

/-! ## 5. `+laze-from-sure` -/

theorem fromOrd_has : ∀ (ax : Nat) (ned n : NeedOrd) (x v : Noun), fromOrd ax ned = some n →
    slot? ax x = some v → hasO ned v → hasO n x := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ned n x v hf hs hv
    rw [fromOrd] at hf
    by_cases h1 : ax = 1
    · subst h1
      simp only [ite_true] at hf
      cases hf
      rw [slot?_one] at hs
      cases hs
      exact hv
    · rw [ite_eq_right h1] at hf
      by_cases h0 : ax = 0
      · rw [ite_eq_left h0] at hf; cases hf
      · rw [ite_eq_right h0] at hf
        have h2 : 2 ≤ ax := by omega
        rw [slot?_cap h2] at hs
        cases x with
        | atom _ => cases hs
        | cell xa xb =>
          by_cases hc : cap ax = 2
          · simp only [ite_eq_left hc] at hf hs
            obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.1 hf
            exact ⟨ih _ (mas_lt ax h2) ned n' xa v hn' hs hv, hasO_none _⟩
          · simp only [ite_eq_right hc] at hf hs
            obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.1 hf
            exact ⟨hasO_none _, ih _ (mas_lt ax h2) ned n' xb v hn' hs hv⟩

/-- **`+laze-from-sure`**: the need of the noun asks no more than the need of its part at `axe` asks of the
part. -/
theorem fromSureS_has {ax : Nat} {s s' : SureO S} {x v : Noun} (e : fromSureS ax s = some s')
    (hs : slot? ax x = some v) (hv : HasS s v) : HasS s' x := by
  unfold fromSureS at e
  by_cases h0 : ax = 0
  · rw [ite_eq_left h0] at e; cases e
  · rw [ite_eq_right h0] at e
    by_cases hz : 0 ∈ HoonSet.toList s.lok
    · rw [ite_eq_left hz] at e; cases e
    rw [ite_eq_right hz] at e
    have hpeg : ∀ m ∈ HoonSet.toList (setRun (Hoon.pegF ax) s.lok), (slot? m x).isSome = true := by
      intro m hm
      obtain ⟨a, ha, rfl⟩ := (mem_setRunS _ _ _).1 hm
      rw [slot_zpeg_all ax (by omega) x a, hs]
      exact hv.2 a ha
    by_cases hn : s.ned = NeedOrd.none
    · rw [ite_eq_left hn] at e
      by_cases h1 : ax = 1
      · rw [ite_eq_left h1] at e; cases e
      · rw [ite_eq_right h1] at e
        cases e
        refine ⟨hasO_none _, ?_⟩
        show ∀ a ∈ HoonSet.toList (if HoonSet.isEmpty s.lok then setOne ax else setRun (Hoon.pegF ax) s.lok),
          (slot? a x).isSome = true
        split
        · intro m hm
          rw [mem_setOneS] at hm
          subst hm
          rw [hs]; rfl
        · exact hpeg
    · rw [ite_eq_right hn] at e
      obtain ⟨n, hn', rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨fromOrd_has ax s.ned n x v hn' hs hv.1, hpeg⟩

theorem lazeFrom_sure {ax : Nat} {laz l : Laze S} (e : lazeFrom ax laz = some l) :
    fromSureS ax laz.sure = some l.sure := by
  unfold lazeFrom at e
  cases hs : fromSureS ax laz.sure with
  | none => rw [hs] at e; cases e
  | some sur =>
    rw [hs] at e
    simp only [Option.bind_some] at e
    obtain ⟨ents, -, e⟩ := Option.map_eq_some_iff.1 e
    cases e; rfl

/-! ## 6. `+laze-into-sure` -/

/-- The stack of `intoGo`, read on nouns: `sub` with the siblings of the stack around it is `whole`, and every
sibling has what its need asks. -/
def TackHas : List (Bool × NeedOrd) → Noun → Noun → Prop
  | [], sub, whole => sub = whole
  | (true, sib) :: rest, sub, whole => ∃ o, hasO sib o ∧ TackHas rest (Noun.cell sub o) whole
  | (false, sib) :: rest, sub, whole => ∃ o, hasO sib o ∧ TackHas rest (Noun.cell o sub) whole

theorem tack_wrap : ∀ (tack : List (Bool × NeedOrd)) (acc : NeedOrd) (sub whole : Noun), TackHas tack sub whole →
    hasO acc sub →
    hasO (tack.foldl (fun acc (e : Bool × NeedOrd) => if e.1 then consOrd acc e.2 else consOrd e.2 acc) acc) whole
  | [], acc, sub, whole, ht, ha => by cases ht; exact ha
  | (true, sib) :: rest, acc, sub, whole, ⟨o, ho, ht⟩, ha => by
    rw [List.foldl_cons]
    exact tack_wrap rest _ _ whole ht (hasO_cons ha ho)
  | (false, sib) :: rest, acc, sub, whole, ⟨o, ho, ht⟩, ha => by
    rw [List.foldl_cons]
    exact tack_wrap rest _ _ whole ht (hasO_cons ho ha)

theorem intoGo_has : ∀ (a : Nat) (ned : NeedOrd) (tack : List (Bool × NeedOrd)) (nd nr : NeedOrd)
    (xv tq r whole : Noun), intoGo a ned tack = some (nd, nr) → edit? a xv tq = some r → hasO ned r →
    TackHas tack tq whole → hasO nd xv ∧ hasO nr whole := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ned tack nd nr xv tq r whole hg he hn ht
    rw [intoGo.eq_def] at hg
    by_cases h1 : a = 1
    · subst h1
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [edit?_one] at he
      cases he
      exact ⟨hn, tack_wrap tack _ tq whole ht (hasO_none _)⟩
    · rw [ite_eq_right h1] at hg
      by_cases h0 : a = 0
      · rw [ite_eq_left h0] at hg; cases hg
      · rw [ite_eq_right h0] at hg
        have h2 : 2 ≤ a := by omega
        have hm := mas_lt a h2
        rw [edit?_cap h2] at he
        cases tq with
        | atom _ => cases he
        | cell th tt =>
          by_cases hc : cap a = 2
          · simp only [ite_eq_left hc] at he
            obtain ⟨rh, hrh, rfl⟩ := Option.map_eq_some_iff.1 he
            simp only [hc, decide_true, ite_true] at hg
            cases ned with
            | none => exact ih _ hm _ _ nd nr xv th rh whole hg hrh (hasO_none _) ⟨tt, hasO_none _, ht⟩
            | this => exact ih _ hm _ _ nd nr xv th rh whole hg hrh (hasO_this _) ⟨tt, hasO_this _, ht⟩
            | pair p q => exact ih _ hm _ _ nd nr xv th rh whole hg hrh hn.1 ⟨tt, hn.2, ht⟩
            | lax p q => exact ih _ hm _ _ nd nr xv th rh whole hg hrh hn.1 ⟨tt, hn.2, ht⟩
            | both l r' =>
              exact ih _ hm _ _ nd nr xv th rh whole hg hrh (hasO_must hn.1) ⟨tt, hasO_must hn.2, ht⟩
          · simp only [ite_eq_right hc] at he
            obtain ⟨rt, hrt, rfl⟩ := Option.map_eq_some_iff.1 he
            simp only [hc, decide_false, Bool.false_eq_true, ite_false] at hg
            cases ned with
            | none => exact ih _ hm _ _ nd nr xv tt rt whole hg hrt (hasO_none _) ⟨th, hasO_none _, ht⟩
            | this => exact ih _ hm _ _ nd nr xv tt rt whole hg hrt (hasO_this _) ⟨th, hasO_this _, ht⟩
            | pair p q => exact ih _ hm _ _ nd nr xv tt rt whole hg hrt hn.2 ⟨th, hn.1, ht⟩
            | lax p q => exact ih _ hm _ _ nd nr xv tt rt whole hg hrt hn.2 ⟨th, hn.1, ht⟩
            | both l r' =>
              exact ih _ hm _ _ nd nr xv tt rt whole hg hrt (hasO_must hn.2) ⟨th, hasO_must hn.1, ht⟩

theorem intoLokS_has {a : Nat} {lok d rl : S} {xv tq r : Noun} (e : intoLokS a lok = some (d, rl))
    (he : edit? a xv tq = some r) (hl : ∀ m ∈ HoonSet.toList lok, (slot? m r).isSome = true) :
    (∀ m ∈ HoonSet.toList d, (slot? m xv).isSome = true) ∧
      (∀ m ∈ HoonSet.toList rl, (slot? m tq).isSome = true) := by
  unfold intoLokS at e
  obtain ⟨⟨d0, r0⟩, hf, e2⟩ := Option.map_eq_some_iff.1 e
  have hse := IntoLook.slot_edit he
  have key := foldl_inv _ (fun _ => rfl) (fun p : S × S => (∀ m ∈ HoonSet.toList p.1, (slot? m xv).isSome = true) ∧
    (∀ m ∈ HoonSet.toList p.2, (slot? m tq).isSome = true)) _ _ _
    ⟨fun m hm => absurd hm (HoonSet.mem_empty m), fun m hm => absurd hm (HoonSet.mem_empty m)⟩ (by
      rintro l hlm ⟨d1, r1⟩ res ⟨i1, i2⟩ hr
      simp only [Option.bind_some] at hr
      obtain ⟨rest, hg, rfl⟩ := Option.map_eq_some_iff.1 hr
      have hsl := hl l ((mem_looks _ _).1 hlm)
      cases rest with
      | none =>
        have hl1 : 1 ≤ l := by
          rcases Nat.eq_zero_or_pos l with h | h
          · subst h; rw [slot?_zero] at hsl; cases hsl
          · exact h
        refine ⟨i1, fun m hm => ?_⟩
        rcases (HoonSet.mem_put _ _ _).1 hm with rfl | hm
        · exact (IntoLook.slot_edit_off he hl1 (gep_none' hg)).1 hsl
        · exact i2 m hm
      | some u =>
        obtain ⟨ha1, hu1, hpe, -⟩ := gep_some' hg
        by_cases hu : u = 1
        · simp only [ite_eq_left hu]; exact ⟨i1, i2⟩
        · simp only [ite_eq_right hu]
          refine ⟨fun m hm => ?_, i2⟩
          rcases (HoonSet.mem_put _ _ _).1 hm with rfl | hm
          · rw [hpe, slot_zpeg_all a ha1 r m, hse.1] at hsl
            exact hsl
          · exact i1 m hm) hf
  cases e2
  refine ⟨key.1, ?_⟩
  split
  · exact key.2
  · intro m hm
    rcases (HoonSet.mem_put _ _ _).1 hm with rfl | hm
    · exact hse.2
    · exact key.2 m hm

/-- **`+laze-into-sure`**: the needs of the donor and of the recipient ask no more than the need asks of the
edited noun. -/
theorem lazeIntoSure_has {a : Nat} {s don rec : SureO S} {xv tq r : Noun}
    (e : lazeIntoSure a s = some (don, rec)) (he : edit? a xv tq = some r) (hs : HasS s r) :
    HasS don xv ∧ HasS rec tq := by
  unfold lazeIntoSure at e
  by_cases h0 : a = 0
  · rw [ite_eq_left h0] at e; cases e
  · rw [ite_eq_right h0] at e
    cases hl : intoLokS a s.lok with
    | none => rw [hl] at e; cases e
    | some p =>
      obtain ⟨ld, lr⟩ := p
      rw [hl] at e
      simp only [Option.bind_some] at e
      obtain ⟨⟨nd, nr⟩, hn, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      obtain ⟨k1, k2⟩ := intoLokS_has hl he hs.2
      have hned : hasO nd xv ∧ hasO nr tq := by
        unfold intoNed at hn
        by_cases h1 : a = 1
        · rw [ite_eq_left h1] at hn
          cases hn
          subst h1
          rw [edit?_one] at he
          cases he
          exact ⟨hs.1, hasO_none _⟩
        · rw [ite_eq_right h1] at hn
          exact intoGo_has a s.ned [] nd nr xv tq r tq hn he hs.1 rfl
      exact ⟨⟨hned.1, k1⟩, ⟨hned.2, k2⟩⟩

theorem lazeInto_sure {a : Nat} {laz don rec : Laze S} (e : lazeInto a laz = some (don, rec)) :
    lazeIntoSure a laz.sure = some (don.sure, rec.sure) := by
  unfold lazeInto at e
  cases hs : lazeIntoSure a laz.sure with
  | none => rw [hs] at e; cases e
  | some p =>
    obtain ⟨d, r⟩ := p
    rw [hs] at e
    simp only [Option.bind_some] at e
    split at e
    · cases e; rfl
    · obtain ⟨halves, -, e⟩ := Option.map_eq_some_iff.1 e
      cases e; rfl

/-! ## 7. `+look-ord`, `+lax-out`, `+sure-at`: the root of a compile -/

theorem ordHalves_has : ∀ (n : NeedOrd) (a b : Noun), hasO n (Noun.cell a b) →
    hasO (ordHalves n).1 a ∧ hasO (ordHalves n).2 b
  | NeedOrd.none, _, _, _ => ⟨hasO_none _, hasO_none _⟩
  | NeedOrd.this, _, _, _ => ⟨hasO_none _, hasO_none _⟩
  | NeedOrd.lax _ _, _, _, _ => ⟨hasO_none _, hasO_none _⟩
  | NeedOrd.pair _ _, _, _, h => h
  | NeedOrd.both _ _, _, _, h => h

theorem ordRebuild_has {new c : NeedOrd} {a b : Noun} (h : hasO c (Noun.cell a b)) :
    hasO (ordRebuild new c) (Noun.cell a b) := by
  cases new <;> cases c <;> simp_all [ordRebuild, hasO]

/-- The trap of `+look-ord`: a look that is an axis of the noun asks no more than the shape did. -/
theorem sureLook_has : ∀ (axe : Nat) (new : NeedOrd) (x : Noun), hasO new x → (slot? axe x).isSome = true →
    hasO (sureLook axe new) x := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro new x hn hs
    rw [sureLook]
    by_cases h1 : axe ≤ 1
    · rw [dite_eq_left h1]
      split
      · exact hasO_this _
      · exact hn
    · rw [dite_eq_right h1]
      have h2 : 2 ≤ axe := by omega
      rw [slot?_cap h2] at hs
      cases x with
      | atom _ => cases hs
      | cell xa xb =>
        obtain ⟨k1, k2⟩ := ordHalves_has new xa xb hn
        apply ordRebuild_has
        by_cases hc : cap axe = 2
        · simp only [ite_eq_left hc] at hs ⊢
          exact hasO_cons (ih _ (mas_lt axe h2) _ xa k1 hs) k2
        · simp only [ite_eq_right hc] at hs ⊢
          exact hasO_cons k1 (ih _ (mas_lt axe h2) _ xb k2 hs)

/-- **`+look-ord`**: a shape with looks that are axes of the noun asks no more than the shape. -/
theorem lookOrd_has {ned w : NeedOrd} {lok : S} {x : Noun} (e : lookOrd ned lok = some w) (hn : hasO ned x)
    (hl : ∀ a ∈ HoonSet.toList lok, (slot? a x).isSome = true) : hasO w x := by
  unfold lookOrd at e
  simp only [← mem_looks] at hl
  generalize looks lok = l at e hl
  induction l generalizing ned with
  | nil =>
    have e' : some ned = some w := e
    cases e'
    exact hn
  | cons a l ih =>
    rw [List.foldlM_cons] at e
    cases hst : Comp.lookStep ned a with
    | none => rw [hst] at e; cases e
    | some n1 =>
      rw [hst] at e
      have e' : List.foldlM Comp.lookStep n1 l = some w := e
      refine ih ?_ e' (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      unfold Comp.lookStep at hst
      split at hst
      · cases hst; exact hn
      · split at hst
        · cases hst
        · cases hst; exact sureLook_has a ned x hn (hl a List.mem_cons_self)

/-- The looks that `+inter1-to-inter2` keeps are looks of the block. -/
theorem lokLess_sub {lok l' : S} {less : Cape} (e : lokLess lok less = some l') :
    ∀ m ∈ HoonSet.toList l', m ∈ HoonSet.toList lok := by
  unfold lokLess at e
  exact foldl_inv _ (fun _ => rfl) (fun s : S => ∀ m ∈ HoonSet.toList s, m ∈ HoonSet.toList lok) _ _ _
    (fun m hm => absurd hm (HoonSet.mem_empty m)) (by
      intro axe hax s r hi hr
      simp only [Option.bind_some] at hr
      obtain ⟨inl, -, rfl⟩ := Option.map_eq_some_iff.1 hr
      split
      · exact hi
      · intro m hm
        rcases (HoonSet.mem_put _ _ _).1 hm with rfl | hm
        · exact hax
        · exact hi m hm) e

/-- **`+lax-out` at `|`** asks no more. -/
theorem laxOut_has : ∀ (w : NeedOrd) (x : Noun), hasO w x → hasO (laxOut false w) x
  | NeedOrd.none, _, _ => hasO_none _
  | NeedOrd.this, _, _ => hasO_this _
  | NeedOrd.lax _ _, _, _ => by simp [laxOut, hasO]
  | NeedOrd.pair p q, Noun.atom _, h => by simp [hasO] at h
  | NeedOrd.both p q, Noun.atom _, h => by simp [hasO] at h
  | NeedOrd.pair p q, Noun.cell a b, h => hasO_cons (laxOut_has p a h.1) (laxOut_has q b h.2)
  | NeedOrd.both p q, Noun.cell a b, h => hasO_uniBoth (laxOut_has p a h.1) (laxOut_has q b h.2)

theorem ordHed_has {s : NeedOrd} {a b : Noun} (h : hasO s (Noun.cell a b)) : hasO (ordHed s) a := by
  cases s <;> simp_all [ordHed, hasO]

theorem ordTel_has {s : NeedOrd} {a b : Noun} (h : hasO s (Noun.cell a b)) : hasO (ordTel s) b := by
  cases s <;> simp_all [ordTel, hasO]

/-- **`+sure-at`**: where it says "a cell" of a shape that the noun has, at a normal sock that the noun fits,
the noun has no atom there. -/
theorem sureAt_has : ∀ (z : Nat) (s : NeedOrd) (k : Sock) (x : Noun) (a : Nat), sockNorm k = true →
    SkaModel.Fits k x → hasO s x → sureAt z s k = some true → slot? z x = some (Noun.atom a) → False := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro s k x a hn hf ho h hs
    by_cases h1 : z = 1
    · subst h1
      rw [sureAt_one] at h
      rw [slot?_one] at hs
      cases hs
      rcases k with _ | ⟨c, d⟩
      · exact hf.elim
      · cases s <;> rcases c with _ | _ | ⟨ch, ct⟩ <;> rcases d with _ | ⟨dh, dt⟩ <;>
          simp_all [cellSure, sockNorm, capeNorm, SkaModel.Fits, FitsCape, hasO]
    · by_cases h0 : z = 0
      · subst h0
        rw [sureAt] at h
        simp at h
      · have hz : 2 ≤ z := by omega
        rw [sureAt_step hz] at h
        rw [slot?_cap hz] at hs
        cases x with
        | atom _ => cases hs
        | cell xa xb =>
          have hs' : slot? (mas z) (if cap z = 2 then xa else xb) = some (Noun.atom a) := hs
          by_cases hc : cap z = 2
          · rw [ite_eq_left hc] at h hs'
            exact ih (mas z) (mas_lt z hz) _ _ xa a (fits_hed hn hf).1 (fits_hed hn hf).2 (ordHed_has ho) h hs'
          · rw [ite_eq_right hc] at h hs'
            exact ih (mas z) (mas_lt z hz) _ _ xb a (fits_tel hn hf).1 (fits_tel hn hf).2 (ordTel_has ho) h hs'

/-- **The root of a compile**: where `+sure-at` of `+sure-of` of a sure need says "a cell" and a subject that
fits the (normal) sock has an atom, the subject does not have what the sure need asks. -/
theorem sureOfS_read {s : SureO S} {cape : Cape} {d : Noun} {sur : NeedOrd} {x : Noun} {z a : Nat}
    (e : sureOfS s.ned s.lok cape = some sur) (hn : sockNorm (Sock.mk cape d) = true)
    (hf : SkaModel.Fits (Sock.mk cape d) x) (h : sureAt z sur (Sock.mk cape d) = some true)
    (hs : slot? z x = some (Noun.atom a)) : ¬ HasS s x := by
  intro hh
  unfold sureOfS at e
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [i12] at hi
  cases hl : lokLess s.lok cape with
  | none => rw [hl] at hi; cases hi
  | some l' =>
    rw [hl] at hi
    simp only [Option.bind_some] at hi
    cases hw : lookOrd s.ned l' with
    | none => rw [hw] at hi; cases hi
    | some w =>
      rw [hw] at hi
      simp only [Option.bind_some, i12Forks, Option.map_some, Option.some.injEq] at hi
      subst hi
      have hw' : hasO w x := lookOrd_has hw hh.1 (fun m hm => hh.2 m (lokLess_sub hl m hm))
      exact sureAt_has z _ _ x a hn hf (laxOut_has w x hw') h hs

end Drv
end Formalization.SkaModel.RunSpec

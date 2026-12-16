import lemmas.RunS.RunSoftGate

/-! # RUN-S: the gate of `+soft-into` (track RN1, Fable 5.2, 2026-12-16)

`+soft-into` (Hoon line 5372) takes the entry `e` of a need at a soft label apart for an edit at the axis `axe`:
it retires the label, takes the sure need apart by `+into-sure` INTO THE BLOCK OF THE BOND of the call, and names
anew the need of the new part (at the place of `axe`), the looks of the edited noun (a part that is none of the
callee's) and every sibling of the way to `axe` that needs something (the loop at lines 5381 to 5390).

0. `IntoLook`: the looks of `+into-sure` (`intoLok_looks`), copied from `lemmas/Ska/CompIntoLook.lean`.
1. `IntoN`, `intoLoop_spec`, `intoNeed_spec`: `+into-need` (line 6366) along the way to the axis, for a need with
   no `%lax`: every step is a step of `+split-need` (`SplitN`), its ops put aside and run deepest first.
2. `splitRel_chain`, `intoCut`: **the cut along the way**: the ops after the cut of the new part and of the parts
   of the edited noun beside the way do what the cut of the edited noun does (`SplitRel`).
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 0. The looks of `+into-sure`

Copied from `lemmas/Ska/CompIntoLook.lean`, lines 161 to 480 (its import chain holds the old model, which the
`RunS` tower does not import), with `gep_crash'`, `gep_some'`, `gep_none'` of `RunMedeSoft.lean` and `Looks`
written out. -/

namespace IntoLook

variable {S : Type} [HoonSet S]

/-- The noun has a part at every axis of the set. -/
def Looks (lok : S) (n : Noun) : Prop := ∀ a ∈ HoonSet.toList lok, (slot? a n).isSome

theorem axisPath_two {x : Nat} (hx : 2 ≤ x) {p : List Bool} (h : axisPath x = some p) :
    ∃ p', axisPath (x / 2) = some p' ∧ p = p' ++ [decide (x % 2 = 1)] := by
  rw [axisPath_step x hx] at h
  obtain ⟨p', h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p', h1, h2.symm⟩

theorem axisPath_nil {x : Nat} (h : axisPath x = some []) : x = 1 := by
  rcases Nat.lt_or_ge x 2 with hx | hx
  · rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · simp [axisPath_zero] at h
    · rfl
  · obtain ⟨p', _, e⟩ := axisPath_two hx h
    simp at e

theorem axisPath_inj : ∀ (l a : Nat) (p : List Bool), axisPath l = some p → axisPath a = some p → l = a := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
  intro a p hl ha
  rcases Nat.lt_or_ge l 2 with h | h
  · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · simp [axisPath_zero] at hl
    · rw [axisPath_one, Option.some.injEq] at hl; subst hl; exact (axisPath_nil ha).symm
  · obtain ⟨p', h1, rfl⟩ := axisPath_two h hl
    rcases Nat.lt_or_ge a 2 with h' | h'
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · simp [axisPath_zero] at ha
      · rw [axisPath_one] at ha; simp at ha
    · obtain ⟨q', h2, e⟩ := axisPath_two h' ha
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      subst e1
      have := ih (l / 2) (by omega) (a / 2) p' h1 h2
      simp only [List.cons.injEq, and_true] at e2
      have : l % 2 = a % 2 := by
        by_cases x : l % 2 = 1 <;> by_cases y : a % 2 = 1 <;> simp [x, y] at e2 <;> omega
      omega

theorem axisPath_some : ∀ (l : Nat), 1 ≤ l → ∃ p, axisPath l = some p := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
  intro hl
  by_cases h1 : l = 1
  · subst h1; exact ⟨[], axisPath_one⟩
  · obtain ⟨q, hq⟩ := ih (l / 2) (by omega) (by omega)
    exact ⟨q ++ [decide (l % 2 = 1)], by rw [axisPath_step l (by omega), hq]; rfl⟩

/-- An axis whose path extends the path of `a` is under `a`. -/
theorem under_of_path : ∀ (l a : Nat) (pa ρ : List Bool), axisPath a = some pa → axisPath l = some (pa ++ ρ) →
    l / 2 ^ ρ.length = a := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
  intro a pa ρ ha hl
  rcases List.eq_nil_or_concat ρ with rfl | ⟨ρ', b, rfl⟩
  · simp only [List.append_nil] at hl
    simp only [List.length_nil, Nat.pow_zero, Nat.div_one]
    exact axisPath_inj l a pa hl ha
  · rw [List.concat_eq_append] at hl ⊢
    have l2 : 2 ≤ l := by
      rcases Nat.lt_or_ge l 2 with h | h
      · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
        · simp [axisPath_zero] at hl
        · rw [axisPath_one] at hl; simp at hl
      · exact h
    obtain ⟨p', h1, e⟩ := axisPath_two l2 hl
    rw [← List.append_assoc] at e
    obtain ⟨e1, _⟩ := List.append_inj' e rfl
    subst e1
    have := ih (l / 2) (by omega) a pa ρ' ha h1
    rw [List.length_append, List.length_singleton, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    exact this

theorem slotAtPath_edit : ∀ (pa : List Bool) (x t n : Noun), editAtPath pa x t = some n →
    slotAtPath n pa = some x ∧ (slotAtPath t pa).isSome
  | [], x, t, n, h => by simp only [editAtPath, Option.some.injEq] at h; subst h; simp [slotAtPath]
  | _ :: _, _, Noun.atom _, _, h => by simp [editAtPath] at h
  | false :: pa, x, Noun.cell th tt, n, h => by
    simp only [editAtPath] at h
    cases e : editAtPath pa x th with
    | none => rw [e] at h; cases h
    | some h' =>
      rw [e] at h; simp only [Option.some.injEq] at h; subst h
      exact slotAtPath_edit pa x th h' e
  | true :: pa, x, Noun.cell th tt, n, h => by
    simp only [editAtPath] at h
    cases e : editAtPath pa x tt with
    | none => rw [e] at h; cases h
    | some h' =>
      rw [e] at h; simp only [Option.some.injEq] at h; subst h
      exact slotAtPath_edit pa x tt h' e

theorem editAtPath_isSome : ∀ (pa : List Bool) (x t : Noun), (slotAtPath t pa).isSome →
    (editAtPath pa x t).isSome
  | [], _, _, _ => by simp [editAtPath]
  | _ :: _, _, Noun.atom _, h => by simp [slotAtPath] at h
  | false :: pa, x, Noun.cell th _, h => by
    simp only [slotAtPath] at h
    have := editAtPath_isSome pa x th h
    simp only [editAtPath]
    cases e : editAtPath pa x th with
    | none => rw [e] at this; cases this
    | some _ => rfl
  | true :: pa, x, Noun.cell _ tt, h => by
    simp only [slotAtPath] at h
    have := editAtPath_isSome pa x tt h
    simp only [editAtPath]
    cases e : editAtPath pa x tt with
    | none => rw [e] at this; cases this
    | some _ => rfl

/-- Off the edited path, the edited noun has the axes the recipient has. -/
theorem slotAtPath_edit_off : ∀ (pa pl : List Bool) (x t n : Noun), editAtPath pa x t = some n →
    (¬ ∃ ρ, pl = pa ++ ρ) → ((slotAtPath n pl).isSome ↔ (slotAtPath t pl).isSome)
  | [], pl, _, _, _, _, hn => absurd ⟨pl, rfl⟩ hn
  | _ :: _, _, _, Noun.atom _, _, h, _ => by simp [editAtPath] at h
  | b :: pa, [], x, Noun.cell th tt, n, h, _ => by
    cases b <;> simp only [editAtPath] at h <;> split at h <;> simp at h <;> subst h <;> simp [slotAtPath]
  | false :: pa, c :: pl, x, Noun.cell th tt, n, h, hn => by
    simp only [editAtPath] at h
    cases e : editAtPath pa x th with
    | none => rw [e] at h; cases h
    | some h' =>
      rw [e] at h; simp only [Option.some.injEq] at h; subst h
      cases c with
      | true => simp [slotAtPath]
      | false =>
        simp only [slotAtPath]
        exact slotAtPath_edit_off pa pl x th h' e (fun ⟨ρ, hρ⟩ => hn ⟨ρ, by simp [hρ]⟩)
  | true :: pa, c :: pl, x, Noun.cell th tt, n, h, hn => by
    simp only [editAtPath] at h
    cases e : editAtPath pa x tt with
    | none => rw [e] at h; cases h
    | some h' =>
      rw [e] at h; simp only [Option.some.injEq] at h; subst h
      cases c with
      | false => simp [slotAtPath]
      | true =>
        simp only [slotAtPath]
        exact slotAtPath_edit_off pa pl x tt h' e (fun ⟨ρ, hρ⟩ => hn ⟨ρ, by simp [hρ]⟩)

/-- What the edit does at the axes: the edited axis holds the donor, ... -/
theorem slot_edit {a : Nat} {x t n : Noun} (h : edit? a x t = some n) :
    slot? a n = some x ∧ (slot? a t).isSome := by
  unfold edit? at h
  unfold slot?
  cases e : axisPath a with
  | none => rw [e] at h; cases h
  | some pa => rw [e] at h; exact slotAtPath_edit pa x t n h

theorem edit_isSome {a : Nat} {x t : Noun} (h : (slot? a t).isSome) : (edit? a x t).isSome := by
  unfold slot? at h
  unfold edit?
  cases e : axisPath a with
  | none => rw [e] at h; cases h
  | some pa => rw [e] at h; exact editAtPath_isSome pa x t h

/-- ... and an axis not under the edited one is there exactly when it is
there in the recipient. -/
theorem slot_edit_off {a l : Nat} {x t n : Noun} (h : edit? a x t = some n) (hl : 1 ≤ l)
    (hu : ∀ k, l / 2 ^ k ≠ a) : (slot? l n).isSome ↔ (slot? l t).isSome := by
  unfold edit? at h
  unfold slot?
  cases e : axisPath a with
  | none => rw [e] at h; cases h
  | some pa =>
    rw [e] at h
    obtain ⟨pl, el⟩ := axisPath_some l hl
    rw [el]
    exact slotAtPath_edit_off pa pl x t n h fun ⟨ρ, hρ⟩ => hu ρ.length (under_of_path l a pa ρ e (hρ ▸ el))

/-! ## The fold of `+into-sure` -/

theorem foldl_intoStep_none (axe : Nat) (xs : List Nat) :
    xs.foldl (intoStep (S := S) axe) Option.none = Option.none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [List.foldl, intoStep] using ih

theorem foldl_intoStep (axe : Nat) : ∀ (xs : List Nat) (d0 r0 ld lr : S),
    xs.foldl (intoStep axe) (some (d0, r0)) = some (ld, lr) →
    (∀ x ∈ xs, ∃ v, gep axe x = some v) ∧
    (∀ y, y ∈ HoonSet.toList ld ↔ y ∈ HoonSet.toList d0 ∨ ∃ x ∈ xs, gep axe x = some (some y) ∧ y ≠ 1) ∧
    (∀ y, y ∈ HoonSet.toList lr ↔ y ∈ HoonSet.toList r0 ∨ ∃ x ∈ xs, gep axe x = some Option.none ∧ y = x) := by
  intro xs
  induction xs with
  | nil =>
    intro d0 r0 ld lr h
    simp only [List.foldl, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons x xs ih =>
    intro d0 r0 ld lr h
    simp only [List.foldl] at h
    by_cases a0 : axe = 0
    · simp [intoStep, a0, foldl_intoStep_none] at h
    cases eg : gep axe x with
    | none => simp [intoStep, a0, eg, foldl_intoStep_none] at h
    | some v =>
      cases v with
      | none =>
        simp only [intoStep, Option.bind_some, a0, if_false, eg] at h
        obtain ⟨G, D, R⟩ := ih _ _ _ _ h
        refine ⟨fun z hz => ?_, fun y => ?_, fun y => ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨_, eg⟩
          · exact G z hz
        · rw [D]; constructor
          · rintro (a | ⟨z, hz, a⟩)
            · exact Or.inl a
            · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, a⟩
          · rintro (a | ⟨z, hz, a⟩)
            · exact Or.inl a
            · rcases List.mem_cons.mp hz with rfl | hz
              · rw [eg] at a; cases a.1
              · exact Or.inr ⟨z, hz, a⟩
        · rw [R, HoonSet.mem_put]; constructor
          · rintro ((a | a) | ⟨z, hz, a⟩)
            · exact Or.inr ⟨x, List.mem_cons_self .., eg, a⟩
            · exact Or.inl a
            · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, a⟩
          · rintro (a | ⟨z, hz, a⟩)
            · exact Or.inl (Or.inr a)
            · rcases List.mem_cons.mp hz with rfl | hz
              · exact Or.inl (Or.inl a.2)
              · exact Or.inr ⟨z, hz, a⟩
      | some r =>
        by_cases r1 : r = 1
        · simp only [intoStep, Option.bind_some, a0, if_false, eg, r1, if_true] at h
          obtain ⟨G, D, R⟩ := ih _ _ _ _ h
          refine ⟨fun z hz => ?_, fun y => ?_, fun y => ?_⟩
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact ⟨_, eg⟩
            · exact G z hz
          · rw [D]; constructor
            · rintro (a | ⟨z, hz, a⟩)
              · exact Or.inl a
              · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, a⟩
            · rintro (a | ⟨z, hz, a⟩)
              · exact Or.inl a
              · rcases List.mem_cons.mp hz with rfl | hz
                · rw [eg] at a; simp only [Option.some.injEq] at a; exact absurd (a.1 ▸ r1) a.2
                · exact Or.inr ⟨z, hz, a⟩
          · rw [R]; constructor
            · rintro (a | ⟨z, hz, a⟩)
              · exact Or.inl a
              · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, a⟩
            · rintro (a | ⟨z, hz, a⟩)
              · exact Or.inl a
              · rcases List.mem_cons.mp hz with rfl | hz
                · rw [eg] at a; simp at a
                · exact Or.inr ⟨z, hz, a⟩
        · simp only [intoStep, Option.bind_some, a0, if_false, eg, r1] at h
          obtain ⟨G, D, R⟩ := ih _ _ _ _ h
          refine ⟨fun z hz => ?_, fun y => ?_, fun y => ?_⟩
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact ⟨_, eg⟩
            · exact G z hz
          · rw [D, HoonSet.mem_put]; constructor
            · rintro ((a | a) | ⟨z, hz, a⟩)
              · exact Or.inr ⟨x, List.mem_cons_self .., by rw [eg, a], by rw [a]; exact r1⟩
              · exact Or.inl a
              · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, a⟩
            · rintro (a | ⟨z, hz, a⟩)
              · exact Or.inl (Or.inr a)
              · rcases List.mem_cons.mp hz with rfl | hz
                · rw [eg] at a; simp only [Option.some.injEq] at a; exact Or.inl (Or.inl a.1.symm)
                · exact Or.inr ⟨z, hz, a⟩
          · rw [R]; constructor
            · rintro (a | ⟨z, hz, a⟩)
              · exact Or.inl a
              · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, a⟩
            · rintro (a | ⟨z, hz, a⟩)
              · exact Or.inl a
              · rcases List.mem_cons.mp hz with rfl | hz
                · rw [eg] at a; simp at a
                · exact Or.inr ⟨z, hz, a⟩

/-- **The looks of `+into-sure`.**  When the edit at `axe` succeeds, the
edited noun has the looks of `lok` exactly when the donor has those of
`ld` and the recipient those of `lr`. -/
theorem intoLok_looks {axe : Nat} {lok ld lr : S} (h : intoLok axe lok = some (ld, lr))
    {x t n : Noun} (he : edit? axe x t = some n) :
    Looks lok n ↔ Looks ld x ∧ Looks lr t := by
  obtain ⟨G, D, R⟩ := foldl_intoStep axe _ _ _ _ _ h
  obtain ⟨sa, _⟩ := slot_edit he
  constructor
  · intro hl
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases (D y).mp hy with e | ⟨l, hl', eg, _⟩
      · exact absurd e (HoonSet.mem_empty _)
      · obtain ⟨a1, r1, rfl, _⟩ := gep_some' eg
        have := hl _ hl'
        rw [slot_zpeg axe a1 n y r1, sa] at this
        exact this
    · rcases (R y).mp hy with e | ⟨l, hl', eg, rfl⟩
      · exact absurd e (HoonSet.mem_empty _)
      · have l1 : 1 ≤ y := by
          rcases Nat.eq_zero_or_pos y with e | e
          · subst e; rw [gep_crash'.mpr (Or.inr rfl)] at eg; cases eg
          · exact e
        exact (slot_edit_off he l1 (gep_none' eg)).mp (hl _ hl')
  · intro ⟨hx, ht⟩ l hl
    obtain ⟨v, eg⟩ := G l hl
    cases v with
    | none =>
      have l1 : 1 ≤ l := by
        rcases Nat.eq_zero_or_pos l with e | e
        · subst e; rw [gep_crash'.mpr (Or.inr rfl)] at eg; cases eg
        · exact e
      exact (slot_edit_off he l1 (gep_none' eg)).mpr (ht _ ((R l).mpr (Or.inr ⟨l, hl, eg, rfl⟩)))
    | some r =>
      obtain ⟨a1, r1, rfl, ra⟩ := gep_some' eg
      rw [slot_zpeg axe a1 n r r1, sa]
      by_cases e : r = 1
      · subst e; simp
      · exact hx _ ((D r).mpr (Or.inr ⟨_, hl, eg, e⟩))


end IntoLook

/-! ## 1. `+into-need` along the way to the axis -/

/-- `+into-need` (Hoon line 6366) along the way to the axis, for a need with no `%lax`: every step is a step of
`+split-need`.  `IntoN N M axe ned nd sibs K`: the counter of registers goes from `N` to `M`; `nd` is the need of
the new part; `sibs` are the siblings of the way, top down (whether the way went into the head, and the need of the
other half); `K` are the ops, those of a deeper step in front. -/
inductive IntoN : Nat → Nat → Nat → Need → Need → List (Bool × Need) → List Pole → Prop
  | stop (N axe : Nat) (ned : Need) : axe ≤ 1 → IntoN N N axe ned ned [] []
  | step (N N1 M axe : Nat) (h : Bool) (ned nh nt : Need) (K0 : List Pole) (nd : Need)
      (sibs : List (Bool × Need)) (K : List Pole) : 2 ≤ axe → h = decide (cap axe = 2) →
      SplitN N ned nh nt K0 → N ≤ N1 → (flattenNeed nh ++ flattenNeed nt).Nodup →
      (∀ r ∈ flattenNeed nh ++ flattenNeed nt, r < N1 ∧ (r ∈ flattenNeed ned ∨ N ≤ r)) →
      noLax nh = true → noLax nt = true →
      IntoN N1 M (mas axe) (if h then nh else nt) nd sibs K →
      IntoN N M axe ned nd ((h, if h then nt else nh) :: sibs) (K ++ K0)

/-- The need of the edited noun beside the way: `(roll tack ...)` of `+into-need`, from the siblings top down. -/
def rollSibs : List (Bool × Need) → Need
  | [] => Need.none
  | (h, off) :: rest => side h (rollSibs rest) off

theorem rollTack_rev : ∀ (sibs : List (Bool × Need)), rollTack sibs.reverse = rollSibs sibs := by
  intro sibs
  unfold rollTack
  rw [List.foldl_reverse]
  induction sibs with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨h, off⟩ := x
    show Comp.side h (List.foldr _ _ rest) off = Comp.side h (rollSibs rest) off
    rw [ih]

theorem rollSibs_none : ∀ {sibs : List (Bool × Need)}, rollSibs sibs = Need.none → ∀ x ∈ sibs, x.2 = Need.none
  | [], _, x, hx => by cases hx
  | (h, off) :: rest, e, x, hx => by
    have e' : Comp.side h (rollSibs rest) off = Need.none := e
    have hb : rollSibs rest = Need.none ∧ off = Need.none := by
      unfold Comp.side consNeed at e'
      cases h
      · simp only [Bool.false_eq_true, if_false] at e'
        by_cases hh : off = Need.none ∧ rollSibs rest = Need.none
        · exact ⟨hh.2, hh.1⟩
        · rw [if_neg hh] at e'; cases e'
      · simp only [if_true] at e'
        by_cases hh : rollSibs rest = Need.none ∧ off = Need.none
        · exact hh
        · rw [if_neg hh] at e'; cases e'
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hb.2
    · exact rollSibs_none hb.1 x hx

set_option maxHeartbeats 1600000 in
/-- **The loop of `+into-need`** (Hoon line 6366) on a need with no `%lax`, in a state that emits code: `IntoN`,
the need of the edited noun is `rollTack` of the siblings, and the ops are in front of the body of the block
`o`. -/
theorem intoLoop_spec (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole)
    (g g' : Gen TM) (nd nr : Need), intoLoop o axe ned tack ops g = some ((nd, nr), g') → g.drop = false →
    noLax ned = true → (flattenNeed ned).Nodup → (∀ r ∈ flattenNeed ned, r < g.re) →
    ∃ sibs K, IntoN g.re g'.re axe ned nd sibs K ∧ nr = rollTack (sibs.reverse ++ tack) ∧
      Prep (fun x => if x = o then K ++ ops else []) g g' := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned tack ops g g' nd nr h hd hnl hnd hreg
    by_cases h1 : axe ≤ 1
    · unfold intoLoop at h
      rw [dif_pos h1] at h
      obtain ⟨u, g1, e1, h⟩ := bindC_some h
      have h' : some ((ned, rollTack tack), g1) = some ((nd, nr), g') := h
      cases h'
      have hre : g'.re = g.re := addOps_re e1
      refine ⟨[], [], ?_, rfl, prep_addOps g g' o ops hd e1⟩
      rw [hre]; exact IntoN.stop _ _ _ h1
    · have h2 : 2 ≤ axe := by omega
      unfold intoLoop at h
      rw [dif_neg h1] at h
      -- a step, from the facts of `+split-need`
      have fin : ∀ (hb : Bool) (nh nt : Need) (K0 : List Pole) (g2 : Gen TM), hb = decide (cap axe = 2) →
          SplitN g.re ned nh nt K0 → g2 = { g with re := g2.re } → g.re ≤ g2.re →
          (flattenNeed nh ++ flattenNeed nt).Nodup →
          (∀ r ∈ flattenNeed nh ++ flattenNeed nt, r < g2.re ∧ (r ∈ flattenNeed ned ∨ g.re ≤ r)) →
          noLax nh = true → noLax nt = true →
          intoLoop o (mas axe) (if hb then nh else nt) ((hb, if hb then nt else nh) :: tack) (K0 ++ ops) g2 =
            some ((nd, nr), g') →
          ∃ sibs K, IntoN g.re g'.re axe ned nd sibs K ∧ nr = rollTack (sibs.reverse ++ tack) ∧
            Prep (fun x => if x = o then K ++ ops else []) g g' := by
        intro hb nh nt K0 g2 ehb S e2 hle hnd' hregs l1 l2 hrun
        have hd2 : g2.drop = false := by rw [e2]; exact hd
        obtain ⟨sibs, K, I, enr, hp⟩ := ih (mas axe) (mas_lt axe h2) (if hb then nh else nt) _ _ g2 g' nd nr hrun
          hd2 (by cases hb <;> simp [l1, l2])
          (by
            cases hb
            · exact (List.nodup_append.1 hnd').2.1
            · exact (List.nodup_append.1 hnd').1)
          (fun r hr => by
            cases hb
            · exact (hregs r (List.mem_append_right _ hr)).1
            · exact (hregs r (List.mem_append_left _ hr)).1)
        refine ⟨(hb, if hb then nt else nh) :: sibs, K ++ K0,
          IntoN.step _ g2.re _ _ hb _ nh nt K0 _ _ _ h2 ehb S hle hnd' hregs l1 l2 I, ?_, ?_⟩
        · rw [enr, List.reverse_cons, List.append_assoc]; rfl
        · have P1 : Prep (fun _ => []) g g2 := by rw [e2]; exact Prep.re g _ hle
          exact (P1.trans hp).congr (fun y => by by_cases hy : y = o <;> simp [hy])
      cases ned with
      | lax _ _ _ _ => cases hnl
      | none =>
        have h' : intoLoop o (mas axe) Need.none ((decide (cap axe = 2), Need.none) :: tack) ops g =
            some ((nd, nr), g') := h
        refine fin (decide (cap axe = 2)) Need.none Need.none [] g rfl SplitN.none rfl (Nat.le_refl _)
          List.nodup_nil (fun r hr => by cases hr) rfl rfl ?_
        revert h'; generalize decide (cap axe = 2) = hb; intro h'
        cases hb <;> exact h'
      | pair p q =>
        have hl : noLax p = true ∧ noLax q = true := by
          have : (noLax p && noLax q) = true := hnl
          simpa using this
        exact fin (decide (cap axe = 2)) p q [] g rfl (SplitN.pair p q) rfl (Nat.le_refl _) hnd
          (fun r hr => ⟨hreg r hr, Or.inl hr⟩) hl.1 hl.2 h
      | this r =>
        obtain ⟨l, g1, e1, h⟩ := bindC_some h
        have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (l, g1) := e1
        cases e1'
        obtain ⟨r', g2, e2, h⟩ := bindC_some h
        have e2' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (r', g2) := e2
        cases e2'
        have hrN : r < g.re := hreg r (by simp [flattenNeed])
        have h' : intoLoop o (mas axe) (Need.this (if decide (cap axe = 2) then g.re else g.re + 1))
            ((decide (cap axe = 2), Need.this (if decide (cap axe = 2) then g.re + 1 else g.re)) :: tack)
            (Pole.con g.re (g.re + 1) r :: ops) ({ g with re := g.re + 1 + 1 } : Gen TM) =
            some ((nd, nr), g') := h
        refine fin (decide (cap axe = 2)) (Need.this g.re) (Need.this (g.re + 1)) [Pole.con g.re (g.re + 1) r]
          ({ g with re := g.re + 1 + 1 } : Gen TM) rfl (SplitN.this r _ _ (Nat.le_refl _) (by omega) (by omega))
          rfl (by show g.re ≤ g.re + 1 + 1; omega) (by simp [flattenNeed]) (fun x hx => ?_) rfl rfl ?_
        · simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨by show g.re < g.re + 1 + 1; omega, Or.inr (Nat.le_refl _)⟩
          · exact ⟨by show g.re + 1 < g.re + 1 + 1; omega, Or.inr (by omega)⟩
        · revert h'; generalize decide (cap axe = 2) = hb; intro h'
          cases hb <;> exact h'
      | both r h0 t0 =>
        obtain ⟨⟨hr, nh0⟩, g1, e1, h⟩ := bindC_some h
        obtain ⟨⟨tr, nt0⟩, g2, e2, h⟩ := bindC_some h
        have hl : noLax h0 = true ∧ noLax t0 = true := by
          have : (noLax h0 && noLax t0) = true := hnl
          simpa using this
        obtain ⟨M1, l1, c1⟩ := mustAt_spec e1 hl.1
        obtain ⟨M2, l2, c2⟩ := mustAt_spec e2 hl.2
        simp only [flattenNeed] at hnd hreg
        obtain ⟨hrn, hnd0⟩ := List.nodup_cons.1 hnd
        have hold : ∀ x ∈ flattenNeed h0 ++ flattenNeed t0, x < g.re :=
          fun x hx => hreg x (List.mem_cons_of_mem _ hx)
        have hrN : r < g.re := hreg r (List.mem_cons_self ..)
        have hg1 : g1 = { g with re := g1.re } ∧ g.re ≤ g1.re := by
          rcases c1 with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e
          · exact ⟨rfl, Nat.le_refl _⟩
          · exact ⟨rfl, Nat.le_succ _⟩
        have hg2 : g2 = { g1 with re := g2.re } ∧ g1.re ≤ g2.re := by
          rcases c2 with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e
          · exact ⟨rfl, Nat.le_refl _⟩
          · exact ⟨rfl, Nat.le_succ _⟩
        have hg2' : g2 = { g with re := g2.re } := by rw [hg2.1, hg1.1]
        have hregs : (flattenNeed nh0 ++ flattenNeed nt0).Nodup ∧
            ∀ x ∈ flattenNeed nh0 ++ flattenNeed nt0,
              x < g2.re ∧ (x ∈ flattenNeed h0 ++ flattenNeed t0 ∨ g.re ≤ x) := by
          rcases c1 with ⟨f1, e1'⟩ | ⟨f1, e1'⟩ <;> rcases c2 with ⟨f2, e2'⟩ | ⟨f2, e2'⟩ <;> subst e1' <;>
            subst e2' <;> rw [f1, f2]
          · exact ⟨hnd0, fun x hx => ⟨hold x hx, Or.inl hx⟩⟩
          · refine ⟨(nodup_ins hnd0 hold (Nat.le_refl _) (Nat.lt_succ_self _)).2.1, fun x hx => ?_⟩
            rcases List.mem_append.1 hx with hx | hx
            · exact ⟨Nat.lt_succ_of_lt (hold x (List.mem_append_left _ hx)), Or.inl (List.mem_append_left _ hx)⟩
            · rcases List.mem_cons.1 hx with rfl | hx
              · exact ⟨Nat.lt_succ_self _, Or.inr (Nat.le_refl _)⟩
              · exact ⟨Nat.lt_succ_of_lt (hold x (List.mem_append_right _ hx)),
                  Or.inl (List.mem_append_right _ hx)⟩
          · refine ⟨(nodup_ins hnd0 hold (Nat.le_refl _) (Nat.lt_succ_self _)).1, fun x hx => ?_⟩
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨Nat.lt_succ_self _, Or.inr (Nat.le_refl _)⟩
            · exact ⟨Nat.lt_succ_of_lt (hold x hx), Or.inl hx⟩
          · refine ⟨(nodup_ins hnd0 hold (Nat.le_refl _) (Nat.lt_succ_self _)).2.2, fun x hx => ?_⟩
            show x < g.re + 1 + 1 ∧ _
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨by omega, Or.inr (Nat.le_refl _)⟩
            · rcases List.mem_append.1 hx with hx | hx
              · exact ⟨by have := hold x (List.mem_append_left _ hx); omega, Or.inl (List.mem_append_left _ hx)⟩
              · rcases List.mem_cons.1 hx with rfl | hx
                · exact ⟨Nat.lt_succ_self _, Or.inr (Nat.le_succ _)⟩
                · exact ⟨by have := hold x (List.mem_append_right _ hx); omega,
                    Or.inl (List.mem_append_right _ hx)⟩
        have h' : intoLoop o (mas axe) (if decide (cap axe = 2) then nh0 else nt0)
            ((decide (cap axe = 2), if decide (cap axe = 2) then nt0 else nh0) :: tack)
            (Pole.con hr tr r :: ops) g2 = some ((nd, nr), g') := h
        exact fin (decide (cap axe = 2)) nh0 nt0 [Pole.con hr tr r] g2 rfl
          (SplitN.both r h0 t0 hr tr nh0 nt0 M1 (M2.mono hg1.2)) hg2' (Nat.le_trans hg1.2 hg2.2) hregs.1
          (fun x hx => ⟨(hregs.2 x hx).1, (hregs.2 x hx).2.elim
            (fun b => Or.inl (by simp only [flattenNeed]; exact List.mem_cons_of_mem _ b)) Or.inr⟩) l1 l2 h'

/-- **`+into-need`** (Hoon line 6366) on a need with no `%lax`: the axis is not 0, and `IntoN`. -/
theorem intoNeed_spec {axe : Nat} {ned nd nr : Need} {o : Nat} {g g' : Gen TM}
    (h : intoNeed axe ned o g = some ((nd, nr), g')) (hd : g.drop = false) (hnl : noLax ned = true)
    (hnd : (flattenNeed ned).Nodup) (hreg : ∀ r ∈ flattenNeed ned, r < g.re) :
    1 ≤ axe ∧ ∃ sibs K, IntoN g.re g'.re axe ned nd sibs K ∧ nr = rollSibs sibs ∧
      Prep (fun x => if x = o then K else []) g g' := by
  unfold intoNeed at h
  by_cases h0 : axe = 0
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  refine ⟨by omega, ?_⟩
  by_cases h1 : axe = 1
  · rw [if_pos h1] at h
    have h' : some ((ned, Need.none), g) = some ((nd, nr), g') := h
    cases h'
    exact ⟨[], [], IntoN.stop _ _ _ (by omega), rfl,
      (Prep.refl g).congr (fun y => by split <;> rfl)⟩
  · rw [if_neg h1] at h
    obtain ⟨sibs, K, I, enr, hp⟩ := intoLoop_spec o axe ned [] [] g g' nd nr h hd hnl hnd hreg
    refine ⟨sibs, K, I, ?_, hp.congr (fun y => by by_cases hy : y = o <;> simp [hy])⟩
    rw [enr, List.append_nil, rollTack_rev]

/-! ## 2. The cut along the way -/

theorem cutApp_none_right (a : Option Cut) : cutApp a Option.none = Option.none := by cases a <;> rfl

theorem cutApp_empty (a : Option Cut) : cutApp a (some ⟨[], []⟩) = a := by
  unfold cutApp; exact cut_right a

theorem cutApp_assoc (a b c : Option Cut) : cutApp a (cutApp b c) = cutApp (cutApp a b) c := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      cases c with
      | none => rfl
      | some z => simp [cutApp, List.append_assoc]

theorem cutAll_app (sur : NeedOrd) (k : Sock) (A B : List Taken) :
    cutAll sur k (A ++ B) = cutApp (cutAll sur k A) (cutAll sur k B) := cutAll_append sur k A B

/-- The cut of one noun with no look. -/
theorem cutAll_bare (sur : NeedOrd) (k : Sock) (v : Noun) (n : Need) (a b : Nat) :
    cutAll sur k [⟨v, n, [], a, b⟩] = softCut sur k n v a b :=
  (HalfG.cut (Or.inl rfl : HalfG _ v n [] (a, b)) sur k)

/-- A cut against itself, with no op, for a need that names no register twice. -/
theorem splitRel_cut {N : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) (sur : NeedOrd) (k : Sock)
    (ned : Need) (v : Noun) (node pre : Nat) (hnd : (flattenNeed ned).Nodup) :
    SplitRel O scry N P [] (softCut sur k ned v node pre) (softCut sur k ned v node pre) := by
  cases hc : softCut sur k ned v node pre with
  | none => trivial
  | some c =>
    have ok := softCut_ok sur k ned v node pre c hc
    exact splitRel_same O scry c (softCut_nodes sur k ned v node pre c hc).2 (ok.nodup hnd) (ok.apart hnd)

/-- The registers of a cut and of the needs of its tries are registers of the need. -/
theorem cut_below (sur : NeedOrd) (k : Sock) {ned : Need} {v : Noun} {node pre : Nat} {c : Cut} {N1 : Nat}
    (hc : softCut sur k ned v node pre = some c) (hreg : ∀ r ∈ flattenNeed ned, r < N1) :
    (∀ y ∈ c.own, y.1 < N1) ∧ ∀ t ∈ c.tries, ∀ r ∈ flattenNeed t.2.2, r < N1 := by
  have ok := softCut_ok sur k ned v node pre c hc
  exact ⟨fun y hy => hreg _ (ok.mem hy), fun t ht r hr => hreg _ (ok.tries t ht r hr)⟩

/-- The two cuts of the pieces in the other order. -/
theorem splitRel_swap {N : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) {K : List Pole}
    {w a b : Option Cut} (h : SplitRel O scry N P K w (cutApp a b)) : SplitRel O scry N P K w (cutApp b a) := by
  cases a with
  | none => rw [cutApp_none_right]; exact h
  | some x =>
    cases b with
    | none => exact h
    | some y =>
      cases w with
      | none => exact h.elim
      | some c =>
        have h' : SplitRel O scry N P K (some c) (some ⟨x.own ++ y.own, x.tries ++ y.tries⟩) := h
        show SplitRel O scry N P K (some c) (some ⟨y.own ++ x.own, y.tries ++ x.tries⟩)
        exact splitRel_perm O scry h' (List.Perm.refl _) (List.Perm.refl _) List.perm_append_comm
          List.perm_append_comm

/-- **One step of the way**: the whole `w` is taken apart into the half on the way (`con`) and the sibling
(`coff`) with the ops `K0`, and the half on the way into `D` with the ops `K`: then `w` is taken apart into `D`
and the sibling with `K ++ K0`. -/
theorem splitRel_chain {N N1 : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) {K0 K : List Pole}
    {w con coff D : Option Cut}
    (R0 : SplitRel O scry N P K0 w (cutApp con coff)) (IH : SplitRel O scry N1 P K con D) (hN : N ≤ N1)
    (hon : ∀ c, con = some c → ∀ y ∈ c.own, y.1 < N1)
    (hoff : ∀ c, coff = some c → (∀ y ∈ c.own, y.1 < N1) ∧ ∀ t ∈ c.tries, ∀ r ∈ flattenNeed t.2.2, r < N1) :
    SplitRel O scry N P (K ++ K0) w (cutApp D coff) := by
  refine splitRel_trans O scry R0 (splitRel_frame O scry IH ?_) hN ?_
  · intro x y ex ey
    subst ex; subst ey
    cases w with
    | none => exact R0.elim
    | some c =>
      have R0' : SplitRel O scry N P K0 (some c) (some ⟨x.own ++ y.own, x.tries ++ y.tries⟩) := R0
      obtain ⟨p1, n1, o1, o1', a1, a1', l1, s1⟩ := R0'
      refine ⟨?_, o1', ?_, (hoff y rfl).1, (hoff y rfl).2⟩
      · exact ((p1.map _).nodup_iff).2 n1
      · intro o ho t ht; exact a1' o ho t (p1.subset ht)
  · intro c ec y hy
    cases con with
    | none => cases ec
    | some a =>
      cases coff with
      | none => cases ec
      | some b =>
        have ec' : some (⟨a.own ++ b.own, a.tries ++ b.tries⟩ : Cut) = some c := ec
        cases ec'
        rcases List.mem_append.1 hy with hy | hy
        · exact hon a rfl y hy
        · exact (hoff b rfl).1 y hy

/-- The place of the new part: down the halves of the place, along the way. -/
def wayPl : Nat × Nat → List (Bool × Need) → Nat × Nat
  | np, [] => np
  | np, (h, _) :: rest => wayPl (descend np (if h then 0 else 1)) rest

/-- The nouns of the siblings of the way, the deepest first: each is the part of the edited noun beside the way,
for the need of that half, at the half of the place. -/
def sibT : Noun → Nat × Nat → List (Bool × Need) → List Taken
  | _, _, [] => []
  | Noun.atom _, _, _ :: _ => []
  | Noun.cell a b, np, (h, off) :: rest =>
    sibT (if h then a else b) (descend np (if h then 0 else 1)) rest ++
      [⟨if h then b else a, off, [], (descend np (if h then 1 else 0)).1, (descend np (if h then 1 else 0)).2⟩]

set_option maxHeartbeats 1600000 in
/-- **The cut along the way to the axis** (`+into-need`, Hoon line 6366): the ops `K` after the cut of the new
part `d` against its need and of the parts of the edited noun `r` beside the way against theirs do what the cut
of the noun `x`, which is `r` with `d` at `axe`, against the whole need does. -/
theorem intoCut {P : Regs → Prop} (O : Oracle σ) (scry : Noun) (sur : NeedOrd) (k : Sock) :
    ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (flattenNeed ned).Nodup → (∀ r ∈ flattenNeed ned, r < N) →
    (∀ (m : Regs) (r : Nat) (v : Noun), P m → (r ∈ flattenNeed ned ∨ N ≤ r) → P (HoonMap.put m r (some v))) →
    ∀ (x d r : Noun) (np : Nat × Nat), edit? axe d r = some x →
    SplitRel O scry N P K (softCut sur k ned x np.1 np.2)
      (cutApp (softCut sur k nd d (wayPl np sibs).1 (wayPl np sibs).2) (cutAll sur k (sibT r np sibs))) := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 =>
    intro hnd hreg hW x d r np he
    have hx : x = d := by
      rcases (by omega : axe = 0 ∨ axe = 1) with rfl | rfl
      · rw [edit?_zero] at he; cases he
      · rw [edit?_one] at he; exact (Option.some.inj he).symm
    rw [hx]
    show SplitRel O scry N P [] (softCut sur k ned d np.1 np.2)
      (cutApp (softCut sur k ned d np.1 np.2) (some ⟨[], []⟩))
    rw [cutApp_empty]
    exact splitRel_cut O scry sur k ned d np.1 np.2 hnd
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hnd hreg hW x d r np he
    have hW0 : ∀ (m : Regs) (r : Nat) (v : Noun), P m → r ∈ flattenNeed ned → P (HoonMap.put m r (some v)) :=
      fun m r v hm hr => hW m r v hm (Or.inl hr)
    cases r with
    | atom n => rw [edit?_cap h2] at he; cases he
    | cell a b =>
      rw [edit?_cap h2] at he
      have he' : (if cap axe = 2 then (edit? (mas axe) d a).map (C · b) else (edit? (mas axe) d b).map (C a ·)) =
          some x := he
      cases h with
      | true =>
        have hc : cap axe = 2 := of_decide_eq_true eh.symm
        rw [if_pos hc] at he'
        cases hea : edit? (mas axe) d a with
        | none => rw [hea] at he'; cases he'
        | some a' =>
          rw [hea] at he'
          have hx : Noun.cell a' b = x := Option.some.inj he'
          subst hx
          have R0 := splitCut_needW O scry sur k S hnd hnd' hreg hW0 a' b [] [] [] np rfl
            (Or.inl rfl : HalfG _ a' nh [] (descend np 0)) (Or.inl rfl : HalfG _ b nt [] (descend np 1))
          unfold SplitCut at R0
          rw [cutAll_bare, cutAll_app, cutAll_bare, cutAll_bare] at R0
          have IH := ih (List.nodup_append.1 hnd').1 (fun r hr => (hregs r (List.mem_append_left _ hr)).1)
            (fun m r v hm hr => hW m r v hm (hr.elim
              (fun h1 => (hregs r (List.mem_append_left _ h1)).2) (fun h1 => Or.inr (Nat.le_trans hN h1))))
            a' d a (descend np 0) hea
          show SplitRel O scry N P (K ++ K0) (softCut sur k ned (Noun.cell a' b) np.1 np.2)
            (cutApp (softCut sur k nd d (wayPl (descend np 0) sibs).1 (wayPl (descend np 0) sibs).2)
              (cutAll sur k (sibT a (descend np 0) sibs ++ [⟨b, nt, [], (descend np 1).1, (descend np 1).2⟩])))
          rw [cutAll_app, cutAll_bare, cutApp_assoc]
          exact splitRel_chain O scry R0 IH hN
            (fun c hc' => (cut_below sur k hc' (fun r hr => (hregs r (List.mem_append_left _ hr)).1)).1)
            (fun c hc' => cut_below sur k hc' (fun r hr => (hregs r (List.mem_append_right _ hr)).1))
      | false =>
        have hc : ¬ cap axe = 2 := of_decide_eq_false eh.symm
        rw [if_neg hc] at he'
        cases heb : edit? (mas axe) d b with
        | none => rw [heb] at he'; cases he'
        | some b' =>
          rw [heb] at he'
          have hx : Noun.cell a b' = x := Option.some.inj he'
          subst hx
          have R0 := splitCut_needW O scry sur k S hnd hnd' hreg hW0 a b' [] [] [] np rfl
            (Or.inl rfl : HalfG _ a nh [] (descend np 0)) (Or.inl rfl : HalfG _ b' nt [] (descend np 1))
          unfold SplitCut at R0
          rw [cutAll_bare, cutAll_app, cutAll_bare, cutAll_bare] at R0
          have IH := ih (List.nodup_append.1 hnd').2.1 (fun r hr => (hregs r (List.mem_append_right _ hr)).1)
            (fun m r v hm hr => hW m r v hm (hr.elim
              (fun h1 => (hregs r (List.mem_append_right _ h1)).2) (fun h1 => Or.inr (Nat.le_trans hN h1))))
            b' d b (descend np 1) heb
          show SplitRel O scry N P (K ++ K0) (softCut sur k ned (Noun.cell a b') np.1 np.2)
            (cutApp (softCut sur k nd d (wayPl (descend np 1) sibs).1 (wayPl (descend np 1) sibs).2)
              (cutAll sur k (sibT b (descend np 1) sibs ++ [⟨a, nh, [], (descend np 0).1, (descend np 0).2⟩])))
          rw [cutAll_app, cutAll_bare, cutApp_assoc]
          exact splitRel_chain O scry (splitRel_swap O scry R0) IH hN
            (fun c hc' => (cut_below sur k hc' (fun r hr => (hregs r (List.mem_append_right _ hr)).1)).1)
            (fun c hc' => cut_below sur k hc' (fun r hr => (hregs r (List.mem_append_left _ hr)).1))

end Formalization.SkaModel.RunSpec

import lemmas.RunS.RunSoftGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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
3. `Mk`, `Mk.st`, `Mk.half`, `softMake_spec`: a run of `+soft-make`s (line 5320): only labels are made, each
   names the call and is the label of one piece at its place.
4. `Jp`, `wayPl_rel`, `newPart_place`: the places that `+soft-rel` (line 5292) gives along the way are the halves
   of the place, as the cut goes down.
5. `SibL`, `softIntoLoop_spec`, `sibL_cut`: the loop of `+soft-into`: one piece for every sibling of the way that
   needs something, asked of the whole edited noun with the need at its axis; its cut is the cut of the part.
6. `softInto_eq`, `softInto_gate`: **the gate**: the state after, `SplitCut` for the entry against its pieces when
   the edited noun has a part at the axis, and a crash of the cut of the pieces when it has none (the look at the
   axis that `+into-sure` adds, line 6345, is asked of the edited noun by the piece at the node 0).
7. `mk_ok`: the state after is well formed; its labels.  `softInto_law`: **the law of the gate**: `Hook.RespK` at
   the block of the bond, through `softX_respKS`; and the crash.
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
  simp only [mem_looks] at G D R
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

/-- The ops of `+into-need` on a need without `%lax` are `%con`s. -/
theorem IntoN.pure {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole}
    (h : IntoN N M axe ned nd sibs K) : ∀ p ∈ K, pureOp p = true := by
  induction h with
  | stop _ _ _ _ => intro p hp; cases hp
  | step N N1 M axe h ned nh nt K0 nd sibs K _ _ hS _ _ _ _ _ _ ih =>
    intro p hp
    rcases List.mem_append.1 hp with h1 | h1
    · exact ih p h1
    · exact hS.pure p h1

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

/-! ## 3. A run of `+soft-make`s -/

/-- The pieces that a run of `+soft-make`s made: the place, the need, and the entry (none for a piece that asks
nothing). -/
abbrev PieceL := List ((Nat × Nat) × Sure LS × List (LazyEnt LS))

/-- A run of `+soft-make`s (Hoon line 5320) for the call `j`, in the order made. -/
inductive Mk (j : Nat) (way : LazyWay) : GenSf TM → PieceL → GenSf TM → Prop
  | nil (s : GenSf TM) : Mk j way s [] s
  | cons {s s1 s2 : GenSf TM} {d : Nat × Nat} {sur : Sure LS} {b : List (LazyEnt LS)} {L : PieceL} :
      (b, s1) = mkPiece j d way sur s → Mk j way s1 L s2 → Mk j way s ((d, sur, b) :: L) s2

set_option maxHeartbeats 800000 in
/-- What a run of `+soft-make`s does to the state: only labels are made, the old ones stay, every new one names
the call `j` and is the label of one piece, and the entry of a piece that asks something has the record of its
place. -/
theorem Mk.st {j : Nat} {way : LazyWay} {s s2 : GenSf TM} {L : PieceL} (h : Mk j way s L s2) :
    (∀ l q, HoonMap.get s.sofp l = some q → l < s.g.bo) →
    s2.soft = s.soft ∧ s2.g = { s.g with bo := s2.g.bo } ∧ s.g.bo ≤ s2.g.bo ∧
    (∀ l, l < s.g.bo → HoonMap.get s2.sofp l = HoonMap.get s.sofp l) ∧
    (∀ l q, s.g.bo ≤ l → HoonMap.get s2.sofp l = some q →
      q.o = j ∧ l < s2.g.bo ∧ ∃ x ∈ L, ∃ b ∈ x.2.2, b.o = l) ∧
    (∀ x ∈ L, (x.2.2 = [] ∧ sureEmpty x.2.1 = true) ∨
      ∃ l, x.2.2 = [⟨l, way, x.2.1⟩] ∧ s.g.bo ≤ l ∧ l < s2.g.bo ∧
        HoonMap.get s2.sofp l = some ⟨j, x.1.1, x.1.2⟩) ∧
    ((L.flatMap (·.2.2)).map (·.o)).Nodup := by
  induction h with
  | nil s =>
    intro hlab
    exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, fun l q hl hq => absurd (hlab l q hq) (by omega),
      fun x hx => (by cases hx), List.nodup_nil⟩
  | @cons s s1 s2 d sur b L e hrest ih =>
    intro hlab
    unfold mkPiece at e
    by_cases he : sureEmpty sur = true
    · rw [if_pos he] at e
      cases e
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ih hlab
      refine ⟨b1, b2, b3, b4, fun l q hl hq => ?_, fun x hx => ?_, ?_⟩
      · obtain ⟨c1, c2, x, hx, hb⟩ := b5 l q hl hq
        exact ⟨c1, c2, x, List.mem_cons_of_mem _ hx, hb⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl ⟨rfl, he⟩
        · exact b6 x hx
      · simpa using b7
    · rw [if_neg he] at e
      cases e
      have hlab1 : ∀ l q, HoonMap.get (HoonMap.put s.sofp s.g.bo (⟨j, d.1, d.2⟩ : SoftPart)) l = some q →
          l < s.g.bo + 1 := by
        intro l q hq
        rw [HoonMap.get_put] at hq
        by_cases hl : l = s.g.bo
        · omega
        · rw [if_neg hl] at hq; have := hlab l q hq; omega
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ih hlab1
      have b3' : s.g.bo + 1 ≤ s2.g.bo := b3
      have hget : HoonMap.get s2.sofp s.g.bo = some ⟨j, d.1, d.2⟩ := by
        rw [b4 s.g.bo (by show s.g.bo < s.g.bo + 1; omega)]
        show HoonMap.get (HoonMap.put s.sofp s.g.bo _) s.g.bo = _
        rw [HoonMap.get_put, if_pos rfl]
      refine ⟨b1, b2, by omega, fun l hl => ?_, fun l q hl hq => ?_, fun x hx => ?_, ?_⟩
      · rw [b4 l (by show l < s.g.bo + 1; omega)]
        show HoonMap.get (HoonMap.put s.sofp s.g.bo _) l = _
        rw [HoonMap.get_put, if_neg (by omega)]
      · by_cases hl0 : l = s.g.bo
        · rw [hl0] at hq ⊢
          rw [hget] at hq
          cases hq
          exact ⟨rfl, by omega, _, List.mem_cons_self, _, List.mem_singleton.2 rfl, rfl⟩
        · obtain ⟨c1, c2, x, hx, hb⟩ := b5 l q (by show s.g.bo + 1 ≤ l; omega) hq
          exact ⟨c1, c2, x, List.mem_cons_of_mem _ hx, hb⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr ⟨s.g.bo, rfl, Nat.le_refl _, by omega, hget⟩
        · rcases b6 x hx with h1 | ⟨l, h1, h2, h3, h4⟩
          · exact Or.inl h1
          · exact Or.inr ⟨l, h1, by have : s.g.bo + 1 ≤ l := h2; omega, h3, h4⟩
      · rw [List.flatMap_cons]
        show (((⟨s.g.bo, way, sur⟩ : LazyEnt LS) :: L.flatMap (·.2.2)).map (·.o)).Nodup
        rw [List.map_cons]
        refine List.nodup_cons.2 ⟨fun hm => ?_, b7⟩
        obtain ⟨y, hy, ey⟩ := List.mem_map.1 hm
        obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 hy
        rcases b6 x hx with ⟨h1, _⟩ | ⟨l, h1, h2, _, _⟩
        · rw [h1] at hyx; cases hyx
        · rw [h1] at hyx
          have ey' := List.mem_singleton.1 hyx
          rw [ey'] at ey
          have h2' : s.g.bo + 1 ≤ l := h2
          have ey2 : l = s.g.bo := ey
          omega

/-- The places of the pieces of one label whose node is `n`: the node of each piece that asks something is inside
`n` or no node, and the nodes of two of them are apart. -/
def PlOK (n : Nat) (L : PieceL) : Prop :=
  (∀ x ∈ L, sureEmpty x.2.1 = false → Sub n x.1.1) ∧
  L.Pairwise (fun x y => sureEmpty x.2.1 = false → sureEmpty y.2.1 = false → NApart x.1.1 y.1.1)

/-- **(NODES) after a run of `+soft-make`s** whose pieces are apart from each other and from the labels of the
call. -/
theorem Mk.nodes {j : Nat} {way : LazyWay} {s s2 : GenSf TM} {L : PieceL} (h : Mk j way s L s2) :
    NodesOK s.sofp →
    (∀ x ∈ L, sureEmpty x.2.1 = false → ∀ l q, HoonMap.get s.sofp l = some q → q.o = j → NApart x.1.1 q.node) →
    L.Pairwise (fun x y => sureEmpty x.2.1 = false → sureEmpty y.2.1 = false → NApart x.1.1 y.1.1) →
    NodesOK s2.sofp := by
  induction h with
  | nil s => exact fun hN _ _ => hN
  | @cons s s1 s2 d sur b L e hrest ih =>
    intro hN hold hpw
    have hpw' := List.pairwise_cons.1 hpw
    refine ih (mkPiece_nodes e hN (fun he l q hq ho => hold _ (List.mem_cons_self ..) he l q hq ho))
      (fun x hx hxe l q hq ho => ?_) hpw'.2
    rcases mkPiece_labs e hq with h1 | ⟨h1, h2⟩
    · exact hold x (List.mem_cons_of_mem _ hx) hxe l q h1 ho
    · rw [h2]; exact (hpw'.1 x hx h1 hxe).symm

theorem Mk.w {j : Nat} {way : LazyWay} {s s2 : GenSf TM} {L : PieceL} (h : Mk j way s L s2) :
    StOKw s → (HoonMap.get s.soft j).isSome = true → StOKw s2 := by
  induction h with
  | nil s => exact fun hw _ => hw
  | @cons s s1 s2 d sur b L e hrest ih =>
    intro hw hj
    exact ih (mkPiece_w e hw hj) (by rw [(mkPiece_st e).1]; exact hj)

/-- The nouns of a piece that a run of `+soft-make`s made, read in the state after. -/
theorem Mk.half {j : Nat} {way : LazyWay} {s s2 : GenSf TM} {L : PieceL} (h : Mk j way s L s2)
    (hlab : ∀ l q, HoonMap.get s.sofp l = some q → l < s.g.bo) :
    ∀ x ∈ L, ∀ v, HalfG (softG s2 j v x.2.2) v x.2.1.ned (HoonSet.toList x.2.1.lok) x.1 := by
  intro x hx v
  rcases (h.st hlab).2.2.2.2.2.1 x hx with ⟨h1, he⟩ | ⟨l, h1, _, _, hg⟩
  · rw [h1]
    unfold sureEmpty at he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact Or.inr ⟨rfl, he.1, (HoonSet.small_iff _).1 he.2⟩
  · rw [h1]
    left
    rw [softG_cons_some (e := ⟨l, way, x.2.1⟩) hg]
    simp [softG]

/-- **`+soft-make`** (Hoon line 5320) at any axis: `mkPiece` at a place, which for a piece that asks something is
the place that `+soft-rel` gives, with the prefix grown by the axis `sx` in the noun of the piece. -/
theorem softMake_spec {p : SoftPart} {x sx : Nat} {way : LazyWay} {sur : Sure LS} {s s' : GenSf TM}
    {b : List (LazyEnt LS)} (h : softMake p x sx way sur s = some (b, s')) :
    ∃ d : Nat × Nat, (b, s') = mkPiece p.o d way sur s ∧
      (sureEmpty sur = false → ∃ node pre, softRel p.node p.pre x = some (node, pre) ∧
        d = (node, if node = 0 then 1 else Hoon.pegF sx pre)) := by
  unfold softMake at h
  by_cases he : sureEmpty sur = true
  · rw [if_pos he] at h
    have h' : some (([] : List (LazyEnt LS)), s) = some (b, s') := h
    cases h'
    refine ⟨(0, 1), ?_, fun hf => by rw [he] at hf; cases hf⟩
    unfold mkPiece; rw [if_pos he]
  · rw [if_neg he] at h
    cases hr : softRel p.node p.pre x with
    | none =>
      rw [hr] at h
      have h' : (Option.none : Option (List (LazyEnt LS) × GenSf TM)) = some (b, s') := h
      cases h'
    | some np =>
      obtain ⟨nd, pr⟩ := np
      rw [hr] at h
      obtain ⟨n, s4, h4, hd⟩ := bind_some h
      have h4' : some (s.g.bo, (⟨{ s.g with bo := s.g.bo + 1 }, s.soft,
          HoonMap.put s.sofp s.g.bo ⟨p.o, nd, if nd = 0 then 1 else Hoon.pegF sx pr⟩⟩ : GenSf TM)) =
          some (n, s4) := h4
      cases h4'
      have hd' : some (([⟨s.g.bo, way, sur⟩] : List (LazyEnt LS)), (⟨{ s.g with bo := s.g.bo + 1 }, s.soft,
          HoonMap.put s.sofp s.g.bo ⟨p.o, nd, if nd = 0 then 1 else Hoon.pegF sx pr⟩⟩ : GenSf TM)) =
          some (b, s') := hd
      cases hd'
      refine ⟨(nd, if nd = 0 then 1 else Hoon.pegF sx pr), ?_, fun _ => ⟨nd, pr, rfl, rfl⟩⟩
      unfold mkPiece; rw [if_neg he]

/-! ## 4. The places along the way -/

/-- `+soft-rel` gives a place at every axis but 0, when the node is the callee's and the prefix is not 0. -/
theorem softRel_total {node pre x : Nat} (hn : node ≠ 0) (hp : 1 ≤ pre) (hx : 1 ≤ x) :
    ∃ np, softRel node pre x = some np := by
  unfold softRel
  rw [if_neg hn]
  cases hg : gep x pre with
  | none => rcases gep_crash'.1 hg with h | h <;> omega
  | some d =>
    cases d with
    | some d' => exact ⟨_, rfl⟩
    | none =>
      cases hg2 : gep pre x with
      | none => rcases gep_crash'.1 hg2 with h | h <;> omega
      | some y => exact ⟨_, rfl⟩

/-- The place `np` is the place at the axis `s`: `+soft-rel` at the two axes under `s` gives its halves. -/
def Jp (node pre s : Nat) (np : Nat × Nat) : Prop :=
  ∀ i, i < 2 → ∀ np', softRel node pre (2 * s + i) = some np' → np' = descend np i

theorem Jp.base (node pre : Nat) : Jp node pre 1 (node, pre) := by
  intro i hi np' h
  rw [show 2 * 1 + i = 2 + i from by omega] at h
  exact softRel_half hi h

theorem Jp.step {node pre s : Nat} {np : Nat × Nat} (h : Jp node pre s np) (hs : 1 ≤ s) {j : Nat} (hj : j < 2) :
    Jp node pre (2 * s + j) (descend np j) := by
  intro i hi np' hr
  by_cases hn : node = 0
  · subst hn
    have e1 : ∀ y, softRel 0 pre y = some (0, 1) := fun y => by unfold softRel; rw [if_pos rfl]
    rw [e1] at hr
    have e2 := h j hj (0, 1) (e1 _)
    rw [← e2, descend_zero]
    exact (Option.some.inj hr).symm
  · by_cases hp : pre = 0
    · subst hp; rw [softRel_pre0 hn] at hr; cases hr
    · obtain ⟨X, hX⟩ := softRel_total hn (by omega : 1 ≤ pre) (by omega : 1 ≤ 2 * s + j)
      have eX := h j hj X hX
      have h2 := softRel_step hn (by omega : 1 ≤ pre) (by omega : 1 ≤ 2 * s + j) hi hX
      rw [h2] at hr
      rw [← eX]; exact (Option.some.inj hr).symm

/-- **The place of the new part**: `+soft-rel` at the axis of the edit gives the place down the halves along the
way. -/
theorem wayPl_rel {node pre : Nat} : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → 2 ≤ axe → ∀ (s : Nat) (np : Nat × Nat), 1 ≤ s → Jp node pre s np →
    ∀ np', softRel node pre (Hoon.pegF s axe) = some np' → np' = wayPl np sibs ∧ (np'.1 = 0 → np'.2 = 1) := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro h2; omega
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro _ s np hs hJ np' hr
    have hcap : cap axe = 2 + (if h then 0 else 1) := by
      cases h
      · rcases cap_cases axe h2 with hc | hc
        · exact absurd hc (of_decide_eq_false eh.symm)
        · rw [hc]; rfl
      · rw [of_decide_eq_true eh.symm]; rfl
    have hpeg : Hoon.pegF s axe = Hoon.pegF (2 * s + (if h then 0 else 1)) (mas axe) := by
      have e1 : Hoon.pegF s (cap axe) = 2 * s + (if h then 0 else 1) := by
        cases h
        · rw [hcap]; exact pegF_three s hs
        · rw [hcap]; exact pegF_two s hs
      rw [← e1, mpeg_assoc s (by rw [hcap]; omega) (mas axe) (mas_pos axe h2), peg_capmas h2]
    rw [hpeg] at hr
    have hJ' := hJ.step hs (j := if h then 0 else 1) (by cases h <;> simp)
    by_cases hm : mas axe ≤ 1
    · have hm1 : mas axe = 1 := by have := mas_pos axe h2; omega
      have hsib : sibs = [] := by
        cases I with
        | stop _ _ _ _ => rfl
        | step _ _ _ _ _ _ _ _ _ _ _ _ h2' => omega
      subst hsib
      rw [hm1, zpeg_one] at hr
      have e := hJ _ (by cases h <;> simp : (if h then 0 else 1) < 2) np' hr
      refine ⟨e, fun h0 => ?_⟩
      rw [e] at h0 ⊢
      exact descend_zero_one np _ h0
    · exact ih (by omega) _ _ (by cases h <;> simp <;> omega) hJ' np' hr

/-- The cut at the place that `+soft-make` records for the new part is the cut at the place down the way. -/
theorem newPart_place (sur : NeedOrd) (k : Sock) {p : SoftPart} {N M axe : Nat} {ned nd : Need}
    {sibs : List (Bool × Need)} {K : List Pole} (I : IntoN N M axe ned nd sibs K) (ha : 1 ≤ axe)
    {node pre : Nat} (hr : softRel p.node p.pre axe = some (node, pre)) (n : Need) (v : Noun) :
    softCut sur k n v node (if node = 0 then 1 else Hoon.pegF 1 pre) =
      softCut sur k n v (wayPl (p.node, p.pre) sibs).1 (wayPl (p.node, p.pre) sibs).2 := by
  by_cases h1 : axe = 1
  · subst h1
    have hsib : sibs = [] := by
      cases I with
      | stop _ _ _ _ => rfl
      | step _ _ _ _ _ _ _ _ _ _ _ _ h2' => omega
    subst hsib
    show _ = softCut sur k n v p.node p.pre
    rcases softRel_one hr with ⟨h0, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩
    · rw [if_pos rfl, h0]; exact (softCut_zero sur k n v p.pre).symm
    · rw [if_neg h0, zpeg_one_left]
  · obtain ⟨e1, e2⟩ := wayPl_rel I (by omega) 1 (p.node, p.pre) (Nat.le_refl 1) (Jp.base _ _) (node, pre)
      (by rw [zpeg_one_left]; exact hr)
    rw [← e1]
    show softCut sur k n v node (if node = 0 then 1 else Hoon.pegF 1 pre) = softCut sur k n v node pre
    rw [zpeg_one_left]
    by_cases hn : node = 0
    · have e3 : pre = 1 := e2 hn
      rw [if_pos hn, e3]
    · rw [if_neg hn]

/-! ## 5. The loop of `+soft-into` -/

/-- The pieces that the loop of `+soft-into` (Hoon lines 5381 to 5390) makes for the siblings of the way from the
axis `s` on: a sibling that needs something is asked of the whole edited noun, with the need at its axis
(`+need-from`), at the place that `+soft-rel` gives with the prefix grown by its axis. -/
inductive SibL (p : SoftPart) : Nat → List (Bool × Need) → PieceL → Prop
  | nil (s : Nat) : SibL p s [] []
  | cons (s : Nat) (h : Bool) (off : Need) (rest : List (Bool × Need)) (L : PieceL) (pl : Nat × Nat)
      (b : List (LazyEnt LS)) :
      (off ≠ Need.none → ∃ node pre, softRel p.node p.pre (2 * s + (if h then 1 else 0)) = some (node, pre) ∧
        pl = (node, if node = 0 then 1 else Hoon.pegF (2 * s + (if h then 1 else 0)) pre)) →
      SibL p (2 * s + (if h then 0 else 1)) rest L →
      SibL p s ((h, off) :: rest)
        ((pl, (⟨if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0)),
          HoonSet.empty⟩ : Sure LS), b) :: L)

/-- The node of the place down the way is inside the node of the place, or no node. -/
theorem wayPl_sub : ∀ (sibs : List (Bool × Need)) (np : Nat × Nat), Sub np.1 (wayPl np sibs).1
  | [], np => Sub.refl _
  | (_, _) :: rest, np => (descend_sub np _).trans (wayPl_sub rest _)

theorem descend_apartB (np : Nat × Nat) (h : Bool) {a b : Nat} (ha : Sub (descend np (if h then 0 else 1)).1 a)
    (hb : Sub (descend np (if h then 1 else 0)).1 b) : NApart a b := by
  cases h
  · exact (descend_apart np hb ha).symm
  · exact descend_apart np ha hb

theorem sureEmpty_none : sureEmpty (⟨Need.none, HoonSet.empty⟩ : Sure LS) = true := by
  unfold sureEmpty
  simp only [decide_true, Bool.true_and]
  exact (HoonSet.small_iff _).2 fun x hx => absurd hx (HoonSet.mem_empty x)

/-- Siblings that need nothing get no piece. -/
theorem sibL_pad (p : SoftPart) (way : LazyWay) : ∀ (sibs : List (Bool × Need)), (∀ x ∈ sibs, x.2 = Need.none) →
    ∀ (s : Nat) (st : GenSf TM), ∃ L : PieceL, L.reverse.flatMap (·.2.2) = [] ∧ Mk p.o way st L st ∧ SibL p s sibs L
  | [], _, s, st => ⟨[], rfl, Mk.nil st, SibL.nil s⟩
  | (h, off) :: rest, hall, s, st => by
    obtain ⟨L, e1, m1, s1⟩ := sibL_pad p way rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      (2 * s + (if h then 0 else 1)) st
    have ho : off = Need.none := hall (h, off) List.mem_cons_self
    subst ho
    refine ⟨(((0, 1) : Nat × Nat), (⟨Need.none, HoonSet.empty⟩ : Sure LS), []) :: L, ?_, Mk.cons ?_ m1, ?_⟩
    · simp [e1]
    · unfold mkPiece; rw [if_pos sureEmpty_none]
    · have := SibL.cons (p := p) s h Need.none rest L (0, 1) [] (fun hne => absurd rfl hne) s1
      simpa using this

set_option maxHeartbeats 800000 in
/-- One turn of the loop of `+soft-into` at a pair. -/
theorem softIntoLoop_pair {p : SoftPart} {way : LazyWay} {bd : List (LazyEnt LS)} {pn qn : Need} {s rut : Nat}
    {out : List (LazyEnt LS)} {st st' : GenSf TM} {res : List (LazyEnt LS) × List (LazyEnt LS)}
    (h2 : 2 ≤ rut) (hs : 1 ≤ s) {hb : Bool} (ehb : hb = decide (cap rut = 2))
    (h : softIntoLoop p way bd (Need.pair pn qn) s rut out st = some (res, st')) :
    ∃ b st1 d,
      (b, st1) = mkPiece p.o d way
        (⟨if (if hb then qn else pn) = Need.none then Need.none
          else fromPath (if hb then qn else pn) (2 * s + (if hb then 1 else 0)), HoonSet.empty⟩ : Sure LS) st ∧
      ((if hb then qn else pn) ≠ Need.none → ∃ node pre,
        softRel p.node p.pre (2 * s + (if hb then 1 else 0)) = some (node, pre) ∧
        d = (node, if node = 0 then 1 else Hoon.pegF (2 * s + (if hb then 1 else 0)) pre)) ∧
      softIntoLoop p way bd (if hb then pn else qn) (2 * s + (if hb then 0 else 1)) (mas rut) (b ++ out) st1 =
        some (res, st') := by
  unfold softIntoLoop at h
  rw [dif_neg (by omega)] at h
  have key : ∀ (on off : Need) (sib nxt : Nat), 2 ≤ sib →
      (match needFrom sib off with
        | Option.none => crashS
        | some nf => do
          let b ← softMake p sib sib way (⟨nf, HoonSet.empty⟩ : Sure LS)
          softIntoLoop p way bd on nxt (mas rut) (b ++ out)) st = some (res, st') →
      ∃ b st1 d, (b, st1) = mkPiece p.o d way
          (⟨if off = Need.none then Need.none else fromPath off sib, HoonSet.empty⟩ : Sure LS) st ∧
        (off ≠ Need.none → ∃ node pre, softRel p.node p.pre sib = some (node, pre) ∧
          d = (node, if node = 0 then 1 else Hoon.pegF sib pre)) ∧
        softIntoLoop p way bd on nxt (mas rut) (b ++ out) st1 = some (res, st') := by
    intro on off sib nxt hsib hm
    have hnf : needFrom sib off = some (if off = Need.none then Need.none else fromPath off sib) := by
      unfold needFrom
      by_cases ho : off = Need.none
      · rw [if_pos ho, if_pos ho, ho]
      · rw [if_neg ho, if_neg ho, if_neg (by omega)]
    rw [hnf] at hm
    obtain ⟨b, st1, hmk, hrest⟩ := bind_some hm
    obtain ⟨d, e, hd⟩ := softMake_spec hmk
    refine ⟨b, st1, d, e, fun ho => hd ?_, hrest⟩
    unfold sureEmpty
    rw [if_neg ho]
    have := fromPath_ne off ho sib (by omega)
    simp [this]
  subst ehb
  have e3 : Hoon.pegF s 3 = 2 * s + 1 := pegF_three s hs
  have e2 : Hoon.pegF s 2 = 2 * s + 0 := pegF_two s hs
  rcases cap_cases rut h2 with hc | hc
  · simp [hc] at h
    have h' := key pn qn (Hoon.pegF s 3) (Hoon.pegF s 2) (by omega) h
    simpa [hc, e3, e2] using h'
  · simp [hc] at h
    have h' := key qn pn (Hoon.pegF s 2) (Hoon.pegF s 3) (by omega) h
    simpa [hc, e3, e2] using h'

set_option maxHeartbeats 800000 in
/-- **The loop of `+soft-into`** (Hoon lines 5381 to 5390) on the need of the edited noun that `+into-need` made:
a run of `+soft-make`s, one for every sibling of the way, handed back deepest first in front of `out`. -/
theorem softIntoLoop_spec (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt LS)) :
    ∀ {N M rut : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole}, IntoN N M rut ned nd sibs K →
    ∀ (s : Nat) (out : List (LazyEnt LS)) (st st' : GenSf TM) (res : List (LazyEnt LS) × List (LazyEnt LS)),
      1 ≤ s → softIntoLoop p way bd (rollSibs sibs) s rut out st = some (res, st') →
      ∃ L : PieceL, res = (bd, L.reverse.flatMap (·.2.2) ++ out) ∧ Mk p.o way st L st' ∧ SibL p s sibs L := by
  intro N M rut ned nd sibs K I
  induction I with
  | stop N rut ned h1 =>
    intro s out st st' res hs hrun
    unfold softIntoLoop at hrun
    rw [dif_pos h1] at hrun
    have hrun' : some ((bd, out), st) = some (res, st') := hrun
    cases hrun'
    exact ⟨[], rfl, Mk.nil _, SibL.nil s⟩
  | step N N1 M rut h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro s out st st' res hs hrun
    by_cases hnn : rollSibs sibs = Need.none ∧ (if h then nt else nh) = Need.none
    · have e0 : rollSibs ((h, if h then nt else nh) :: sibs) = Need.none := by
        show Comp.side h (rollSibs sibs) _ = _
        unfold Comp.side consNeed; rw [hnn.1, hnn.2]; cases h <;> simp
      rw [e0] at hrun
      unfold softIntoLoop at hrun
      rw [dif_neg (by omega)] at hrun
      have hrun' : some ((bd, out), st) = some (res, st') := hrun
      cases hrun'
      obtain ⟨L, e1, m1, s1⟩ := sibL_pad p way ((h, if h then nt else nh) :: sibs) (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hnn.2
        · exact rollSibs_none hnn.1 x hx) s st
      exact ⟨L, by rw [e1]; rfl, m1, s1⟩
    · have e0 : rollSibs ((h, if h then nt else nh) :: sibs) =
          Need.pair (if h then rollSibs sibs else (if h then nt else nh))
            (if h then (if h then nt else nh) else rollSibs sibs) := by
        show Comp.side h (rollSibs sibs) _ = _
        unfold Comp.side consNeed
        cases h
        · simp only [Bool.false_eq_true, if_false] at hnn ⊢
          rw [if_neg (fun hh => hnn ⟨hh.2, hh.1⟩)]
        · simp only [if_true] at hnn ⊢
          rw [if_neg hnn]
      rw [e0] at hrun
      obtain ⟨b, st1, d, e, hd, hrest⟩ := softIntoLoop_pair h2 hs eh hrun
      have eoff : (if h then (if h then (if h then nt else nh) else rollSibs sibs)
          else (if h then rollSibs sibs else (if h then nt else nh))) = (if h then nt else nh) := by
        cases h <;> rfl
      have eon : (if h then (if h then rollSibs sibs else (if h then nt else nh))
          else (if h then (if h then nt else nh) else rollSibs sibs)) = rollSibs sibs := by
        cases h <;> rfl
      rw [eoff] at e hd
      rw [eon] at hrest
      obtain ⟨L, e1, m1, s1⟩ := ih (2 * s + (if h then 0 else 1)) (b ++ out) st1 st' res (by omega) hrest
      refine ⟨(d, _, b) :: L, ?_, Mk.cons e m1, SibL.cons s h _ sibs L d b hd s1⟩
      rw [e1]; simp

/-- At an axis that is 1 the way has no step. -/
theorem IntoN.nil_of_le {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole}
    (I : IntoN N M axe ned nd sibs K) (h : axe ≤ 1) : sibs = [] := by
  cases I with
  | stop _ _ _ _ => rfl
  | step _ _ _ _ _ _ _ _ _ _ _ _ h2' => omega

/-- **The places of the pieces of the siblings** (the loop of `+soft-into`, Hoon lines 5381 to 5390): the node of
each is inside the node of the place at `s`, apart from everything inside the place down the way, and apart from
the nodes of the others. -/
theorem SibL.places {p : SoftPart} : ∀ {s : Nat} {sibs : List (Bool × Need)} {L : PieceL}, SibL p s sibs L →
    1 ≤ s → ∀ np : Nat × Nat, Jp p.node p.pre s np →
    (∀ x ∈ L, sureEmpty x.2.1 = false →
      Sub np.1 x.1.1 ∧ ∀ n, Sub (wayPl np sibs).1 n → NApart n x.1.1) ∧
    L.Pairwise (fun x y => sureEmpty x.2.1 = false → sureEmpty y.2.1 = false → NApart x.1.1 y.1.1) := by
  intro s sibs L h
  induction h with
  | nil s => exact fun _ _ _ => ⟨fun x hx => (by cases hx), List.Pairwise.nil⟩
  | cons s h off rest L pl b hpl hrest ih =>
    intro hs np hJ
    have hJ' := hJ.step hs (j := if h then 0 else 1) (by cases h <;> simp)
    obtain ⟨i1, i2⟩ := ih (by cases h <;> simp <;> omega) _ hJ'
    -- the place of the head piece, when it asks something
    have hhead : sureEmpty (⟨if off = Need.none then Need.none else
        fromPath off (2 * s + (if h then 1 else 0)), HoonSet.empty⟩ : Sure LS) = false →
        pl.1 = (descend np (if h then 1 else 0)).1 := by
      intro he
      have hoff : off ≠ Need.none := by
        intro e0
        rw [if_pos e0, sureEmpty_none] at he
        cases he
      obtain ⟨node, pre, hr, rfl⟩ := hpl hoff
      have := hJ _ (by cases h <;> simp : (if h then 1 else 0) < 2) (node, pre) hr
      rw [← this]
    refine ⟨fun x hx he => ?_, List.pairwise_cons.2 ⟨fun y hy he1 he2 => ?_, i2⟩⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [hhead he]
        exact ⟨descend_sub np _, fun n hn =>
          descend_apartB np h ((wayPl_sub rest _).trans hn) (Sub.refl _)⟩
      · exact ⟨(descend_sub np _).trans (i1 x hx he).1, (i1 x hx he).2⟩
    · rw [hhead he1]
      exact (descend_apartB np h (i1 y hy he2).1 (Sub.refl _)).symm

/-- The edited noun has a cell at every step of the way. -/
def Cells : Noun → List (Bool × Need) → Prop
  | _, [] => True
  | Noun.atom _, _ :: _ => False
  | Noun.cell a b, (h, _) :: rest => Cells (if h then a else b) rest

theorem IntoN.cells : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → ∀ (d r x : Noun), edit? axe d r = some x → Cells r sibs := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro d r x _; cases r <;> trivial
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro d r x he
    cases r with
    | atom n => rw [edit?_cap h2] at he; cases he
    | cell a b =>
      rw [edit?_cap h2] at he
      have he' : (if cap axe = 2 then (edit? (mas axe) d a).map (C · b) else (edit? (mas axe) d b).map (C a ·)) =
          some x := he
      cases h with
      | true =>
        rw [if_pos (of_decide_eq_true eh.symm)] at he'
        cases hea : edit? (mas axe) d a with
        | none => rw [hea] at he'; cases he'
        | some a' => exact ih d a a' hea
      | false =>
        rw [if_neg (of_decide_eq_false eh.symm)] at he'
        cases heb : edit? (mas axe) d b with
        | none => rw [heb] at he'; cases he'
        | some b' => exact ih d b b' heb

theorem toList_empty : HoonSet.toList (HoonSet.empty : LS) = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x => HoonSet.mem_empty x

theorem slot_two_step {s : Nat} (hs : 1 ≤ s) (r a b : Noun) (h : slot? s r = some (Noun.cell a b)) (i : Nat)
    (hi : i < 2) : slot? (2 * s + i) r = some (if i = 0 then a else b) := by
  rw [zslot_bit s hs i hi r, h]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl

set_option maxHeartbeats 1600000 in
/-- **The cut of the siblings' pieces** is the cut of the parts of the edited noun beside the way, each against
the need of that half at the half of the place (`softCut_fromRec`). -/
theorem sibL_cut (sur : NeedOrd) (k : Sock) {p : SoftPart} {s' : GenSf TM} (r : Noun) :
    ∀ {s : Nat} {sibs : List (Bool × Need)} {L : PieceL}, SibL p s sibs L →
    (∀ x ∈ L, HalfG (softG s' p.o r x.2.2) r x.2.1.ned (HoonSet.toList x.2.1.lok) x.1) →
    1 ≤ s → ∀ (np : Nat × Nat) (rc : Noun), Jp p.node p.pre s np → slot? s r = some rc → Cells rc sibs →
    cutAll sur k (softG s' p.o r (L.reverse.flatMap (·.2.2))) = cutAll sur k (sibT rc np sibs) := by
  intro s sibs L hL
  induction hL with
  | nil s => intro _ _ _ _ _ _ _; rfl
  | cons s h off rest L pl b hpl hrest ih =>
    intro hH hs np rc hJ hrc hcl
    cases rc with
    | atom n => exact hcl.elim
    | cell a c =>
      have hcl' : Cells (if h then a else c) rest := hcl
      have e1 : (((pl, (⟨if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0)),
          HoonSet.empty⟩ : Sure LS), b) :: L).reverse.flatMap (·.2.2)) = L.reverse.flatMap (·.2.2) ++ b := by
        simp
      rw [e1, softG_append, cutAll_app]
      show _ = cutAll sur k (sibT (if h then a else c) (descend np (if h then 0 else 1)) rest ++
        [⟨if h then c else a, off, [], (descend np (if h then 1 else 0)).1, (descend np (if h then 1 else 0)).2⟩])
      rw [cutAll_app, cutAll_bare]
      have hi0 : (if h then 0 else 1) < 2 := by cases h <;> simp
      have hi1 : (if h then 1 else 0) < 2 := by cases h <;> simp
      have hon : slot? (2 * s + (if h then 0 else 1)) r = some (if h then a else c) := by
        rw [slot_two_step hs r a c hrc _ hi0]; cases h <;> rfl
      have hoff : slot? (2 * s + (if h then 1 else 0)) r = some (if h then c else a) := by
        rw [slot_two_step hs r a c hrc _ hi1]; cases h <;> rfl
      rw [ih (fun x hx => hH x (List.mem_cons_of_mem _ hx)) (by omega) (descend np (if h then 0 else 1))
        (if h then a else c) (hJ.step hs hi0) hon hcl']
      congr 1
      have hG := (hH _ List.mem_cons_self).cut sur k
      rw [hG]
      show cutOne sur k ⟨r, if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0)),
        HoonSet.toList (HoonSet.empty : LS), pl.1, pl.2⟩ = _
      rw [toList_empty]
      show softCut sur k (if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0)))
        r pl.1 pl.2 = _
      by_cases ho : off = Need.none
      · rw [if_pos ho, ho, softCut_none, softCut_none]
      · rw [if_neg ho]
        obtain ⟨node, pre, hr, epl⟩ := hpl ho
        have enp := hJ _ hi1 (node, pre) hr
        rw [epl]
        show softCut sur k (fromPath off (2 * s + (if h then 1 else 0))) r node
          (if node = 0 then 1 else Hoon.pegF (2 * s + (if h then 1 else 0)) pre) = _
        rw [softCut_fromRec sur k off node pre (2 * s + (if h then 1 else 0)) (by omega) r _ hoff, ← enp]

/-! ## 6. The gate of `+soft-into` -/

/-- The registers that `+into-need` leaves: those of the ops are below the counter after, and the need of the new
part and those of the siblings hold no `%lax` and name registers of the need or new ones. -/
theorem IntoN.facts : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (∀ r ∈ flattenNeed ned, r < N) → noLax ned = true →
    N ≤ M ∧ (∀ q ∈ K, ∀ x ∈ Opt.poleRegs q, x < M ∧ (x ∈ flattenNeed ned ∨ N ≤ x)) ∧
    (noLax nd = true ∧ ∀ z ∈ flattenNeed nd, z < M ∧ (z ∈ flattenNeed ned ∨ N ≤ z)) ∧
    (∀ y ∈ sibs, noLax y.2 = true ∧ ∀ z ∈ flattenNeed y.2, z < M ∧ (z ∈ flattenNeed ned ∨ N ≤ z)) := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 =>
    intro hreg hnl
    exact ⟨Nat.le_refl _, fun q hq => (by cases hq), ⟨hnl, fun z hz => ⟨hreg z hz, Or.inl hz⟩⟩,
      fun y hy => (by cases hy)⟩
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hreg hnl
    obtain ⟨f1, f2, f3, f4⟩ := ih
      (fun r hr => by
        cases h
        · exact (hregs r (List.mem_append_right _ hr)).1
        · exact (hregs r (List.mem_append_left _ hr)).1)
      (by cases h <;> simp [l1, l2])
    have hon : ∀ z, z ∈ flattenNeed (if h then nh else nt) → z ∈ flattenNeed ned ∨ N ≤ z := by
      intro z hz
      cases h
      · exact (hregs z (List.mem_append_right _ hz)).2
      · exact (hregs z (List.mem_append_left _ hz)).2
    have conv : ∀ z, z < M ∧ (z ∈ flattenNeed (if h then nh else nt) ∨ N1 ≤ z) →
        z < M ∧ (z ∈ flattenNeed ned ∨ N ≤ z) :=
      fun z hz => ⟨hz.1, hz.2.elim (hon z) (fun h1 => Or.inr (Nat.le_trans hN h1))⟩
    refine ⟨Nat.le_trans hN f1, fun q hq x hx => ?_, ⟨f3.1, fun z hz => conv z (f3.2 z hz)⟩, fun y hy => ?_⟩
    · rcases List.mem_append.1 hq with hq | hq
      · exact conv x (f2 q hq x hx)
      · rcases S.opRegs q hq x hx with h1 | h1
        · exact ⟨by have := hreg x h1; omega, Or.inl h1⟩
        · exact ⟨by have := (hregs x h1).1; omega, (hregs x h1).2⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · refine ⟨by cases h <;> simp [l1, l2], fun z hz => ?_⟩
        have hz' : z ∈ flattenNeed nh ++ flattenNeed nt := by
          cases h
          · exact List.mem_append_left _ hz
          · exact List.mem_append_right _ hz
        exact ⟨by have := (hregs z hz').1; omega, (hregs z hz').2⟩
      · exact ⟨(f4 y hy).1, fun z hz => conv z ((f4 y hy).2 z hz)⟩

theorem MustN.noPNN {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) (hn : NoPNN h) : NoPNN nh := by
  cases M with
  | both _ h t => exact hn
  | this _ => exact hn
  | pair p q _ hw => exact hn.2
  | none _ hw => trivial

theorem SplitN.noPNN {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitN N ned nh nt K)
    (hn : NoPNN ned) : NoPNN nh ∧ NoPNN nt := by
  cases S with
  | pair _ _ => exact hn.2
  | none => exact ⟨trivial, trivial⟩
  | this r h t hh ht hne => exact ⟨trivial, trivial⟩
  | both r h t hr tr nh nt mh mt => exact ⟨mh.noPNN hn.1, mt.noPNN hn.2⟩

/-- `+into-need` keeps "no pair of two `%none`s": the need of the new part and the need of every sibling of the
way. -/
theorem IntoN.noPNN : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → NoPNN ned → NoPNN nd ∧ ∀ y ∈ sibs, NoPNN y.2 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro hn; exact ⟨hn, fun y hy => (by cases hy)⟩
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hn
    obtain ⟨a, b⟩ := S.noPNN hn
    obtain ⟨f1, f2⟩ := ih (by cases h <;> simp [a, b])
    refine ⟨f1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · cases h <;> simp [a, b]
    · exact f2 y hy

/-- The pieces that the loop of `+soft-into` makes of siblings with no pair of two `%none`s have none. -/
theorem SibL.noPNN {p : SoftPart} : ∀ {s : Nat} {sibs : List (Bool × Need)} {L : PieceL}, SibL p s sibs L →
    1 ≤ s → (∀ y ∈ sibs, NoPNN y.2) → ∀ x ∈ L, NoPNN x.2.1.ned := by
  intro s sibs L hL
  induction hL with
  | nil s => intro _ _ x hx; cases hx
  | cons s h off rest L pl b hpl hrest ih =>
    intro hs hn x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · show NoPNN (if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0)))
      by_cases ho : off = Need.none
      · rw [if_pos ho]; trivial
      · rw [if_neg ho]
        exact noPNN_fromPath off ho (hn (h, off) List.mem_cons_self) _ (by omega)
    · exact ih (by omega) (fun y hy => hn y (List.mem_cons_of_mem _ hy)) x hx

theorem MustN.noBNN {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) (hn : NoPNN h) (hb : NoBNN h) :
    NoBNN nh := by
  cases M with
  | both _ h t => exact hb
  | this _ => exact hb
  | pair p q _ hw => exact ⟨hn.1, hb.1, hb.2⟩
  | none _ hw => trivial

theorem SplitN.noBNN {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitN N ned nh nt K)
    (hn : NoPNN ned) (hb : NoBNN ned) : NoBNN nh ∧ NoBNN nt := by
  cases S with
  | pair _ _ => exact hb
  | none => exact ⟨trivial, trivial⟩
  | this r h t hh ht hne => exact ⟨trivial, trivial⟩
  | both r h t hr tr nh nt mh mt => exact ⟨mh.noBNN hn.1 hb.2.1, mt.noBNN hn.2 hb.2.2⟩

/-- `+into-need` keeps the normal form: the need of the new part and the need of every sibling of the way. -/
theorem IntoN.noBNN : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → NoPNN ned → NoBNN ned → NoBNN nd ∧ ∀ y ∈ sibs, NoBNN y.2 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro _ hb; exact ⟨hb, fun y hy => (by cases hy)⟩
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hn hb
    obtain ⟨a, b⟩ := S.noPNN hn
    obtain ⟨a', b'⟩ := S.noBNN hn hb
    obtain ⟨f1, f2⟩ := ih (by cases h <;> simp [a, b]) (by cases h <;> simp [a', b'])
    refine ⟨f1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · cases h <;> simp [a', b']
    · exact f2 y hy

/-- The pieces that the loop of `+soft-into` makes of siblings without a `%both` of two `%none`s have none. -/
theorem SibL.noBNN {p : SoftPart} : ∀ {s : Nat} {sibs : List (Bool × Need)} {L : PieceL}, SibL p s sibs L →
    1 ≤ s → (∀ y ∈ sibs, NoBNN y.2) → ∀ x ∈ L, NoBNN x.2.1.ned := by
  intro s sibs L hL
  induction hL with
  | nil s => intro _ _ x hx; cases hx
  | cons s h off rest L pl b hpl hrest ih =>
    intro hs hn x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · show NoBNN (if off = Need.none then Need.none else fromPath off (2 * s + (if h then 1 else 0)))
      by_cases ho : off = Need.none
      · rw [if_pos ho]; trivial
      · rw [if_neg ho]
        exact noBNN_fromPath off (hn (h, off) List.mem_cons_self) _ (by omega)
    · exact ih (by omega) (fun y hy => hn y (List.mem_cons_of_mem _ hy)) x hx

theorem SibL.needs {p : SoftPart} : ∀ {s : Nat} {sibs : List (Bool × Need)} {L : PieceL}, SibL p s sibs L →
    1 ≤ s → ∀ x ∈ L, x.2.1.ned = Need.none ∨ ∃ y ∈ sibs, ∃ a, 1 ≤ a ∧ x.2.1.ned = fromPath y.2 a := by
  intro s sibs L hL
  induction hL with
  | nil s => intro _ x hx; cases hx
  | cons s h off rest L pl b hpl hrest ih =>
    intro hs x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · by_cases ho : off = Need.none
      · exact Or.inl (if_pos ho)
      · exact Or.inr ⟨(h, off), List.mem_cons_self, 2 * s + (if h then 1 else 0), by omega, if_neg ho⟩
    · rcases ih (by omega) x hx with h1 | ⟨y, hy, a, ha, e⟩
      · exact Or.inl h1
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, a, ha, e⟩

/-- The looks of the edited noun that `+into-sure` hands back, with the look at the axis of the edit, are those
without it when the noun has a part at the axis. -/
theorem recLok_all {axe : Nat} {lr : LS} {r : Noun} (hax : (slot? axe r).isSome = true) :
    (HoonSet.toList (if axe = 1 then lr else HoonSet.put lr axe)).all (fun a => (slot? a r).isSome) =
      (HoonSet.toList lr).all (fun a => (slot? a r).isSome) := by
  by_cases h1 : axe = 1
  · rw [if_pos h1]
  · rw [if_neg h1, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro hh a ha; exact hh a ((HoonSet.mem_put lr axe a).2 (Or.inr ha))
    · intro hh a ha
      rcases (HoonSet.mem_put lr axe a).1 ha with rfl | ha
      · exact hax
      · exact hh a ha

/-- **`+soft-into` of the model, step by step**: the label of the entry has a record `p` and the looks pass
`+soft-look`; `+into-sure` runs at the block of the bond `p.o`; the label is retired; the new part and the looks of
the edited noun are named; then the loop. -/
theorem softInto_eq {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) :
    ∃ (p : SoftPart) (don rec : Sure LS) (g1 : Gen TM) (dd dl : Nat × Nat) (bd' bl : List (LazyEnt LS))
      (s3 sl : GenSf TM),
      HoonMap.get s.sofp e.o = some p ∧ softLook p e.sure.lok = some true ∧
      intoSure axe e.sure p.o s.g = some ((don, rec), g1) ∧
      (bd', s3) = mkPiece p.o dd e.way don ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩ ∧
      (sureEmpty don = false → ∃ node pre, softRel p.node p.pre axe = some (node, pre) ∧
        dd = (node, if node = 0 then 1 else Hoon.pegF 1 pre)) ∧
      (bl, sl) = mkPiece p.o dl e.way (⟨Need.none, rec.lok⟩ : Sure LS) s3 ∧
      (sureEmpty (⟨Need.none, rec.lok⟩ : Sure LS) = false → dl = (0, 1)) ∧
      softIntoLoop p e.way bd' rec.ned 1 axe bl sl = some ((bd, out), s') := by
  unfold softInto at h
  obtain ⟨p, s0, hp, ha⟩ := bind_some h
  have hp' : HoonMap.get s.sofp e.o = some p ∧ softLook p e.sure.lok = some true ∧ s0 = s := by
    unfold softSaneGot at hp
    cases hg : HoonMap.get s.sofp e.o with
    | none => rw [hg] at hp; cases hp
    | some q =>
      rw [hg] at hp
      simp only [Option.bind_some] at hp
      split at hp
      · rename_i hl; cases hp; exact ⟨rfl, hl, rfl⟩
      · cases hp
  obtain ⟨hg, hl, e0⟩ := hp'
  rw [e0] at ha
  obtain ⟨u, s1, h1, hb⟩ := bind_some ha
  have e1 := softEnd_some h1
  rw [e1] at hb
  obtain ⟨ht, s2, h2, hc⟩ := bind_some hb
  obtain ⟨don, rec⟩ := ht
  obtain ⟨g1, hs, e2⟩ := liftS_some h2
  rw [e2] at hc
  obtain ⟨bd', s3, h3, hd⟩ := bind_some hc
  obtain ⟨bl, sl, h4, he⟩ := bind_some hd
  obtain ⟨dd, e3, hdd⟩ := softMake_spec h3
  obtain ⟨dl, e4, hdl⟩ := softMake_spec h4
  refine ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, hg, hl, hs, e3, hdd, e4, fun hf => ?_, he⟩
  obtain ⟨node, pre, hr, ed⟩ := hdl hf
  have hr' : softRel 0 p.pre 1 = some (node, pre) := hr
  have e00 : softRel 0 p.pre 1 = some (0, 1) := by unfold softRel; rw [if_pos rfl]
  rw [e00] at hr'
  cases hr'
  rw [ed]; rfl

set_option maxHeartbeats 1600000 in
/-- **The gate of `+soft-into`** (Hoon line 5372).  From a run of the model on an entry whose need has no `%lax`,
names no register twice and has its registers below `re-gen`: the record `p` of the label, the ops `K` that
`+into-need` puts in front of the body of the block of the bond `p.o`, the state after (a run of `+soft-make`s on
the state with the label retired), and, read in the state after: `SplitCut` for the noun `x` of the entry against
the new part `d` for the pieces `bd` and the edited noun `r` for the pieces `out`, when `x` is `r` with `d` at
`axe`; and a crash of the cut of the pieces when `r` has no part at `axe`. -/
theorem softInto_gate {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ∃ (p : SoftPart) (g1 : Gen TM) (K : List Pole) (Lf : PieceL),
      HoonMap.get s.sofp e.o = some p ∧ 1 ≤ axe ∧
      Prep (fun x => if x = p.o then K else []) s.g g1 ∧
      Mk p.o e.way ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩ Lf s' ∧ PlOK p.node Lf ∧
      (bd ++ out).Perm (Lf.flatMap (·.2.2)) ∧
      (∀ q ∈ K, ∀ x ∈ Opt.poleRegs q, x < g1.re ∧ (x ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ x)) ∧
      (∀ x ∈ Lf, noLax x.2.1.ned = true ∧
        ∀ z ∈ flattenNeed x.2.1.ned, z < g1.re ∧ (z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z)) ∧
      (∀ (τ : Type) (O : Oracle τ) (scry : Noun) (P : Regs → Prop),
        (∀ (m : Regs) (r : Nat) (v : Noun), P m → (r ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ r) →
          P (HoonMap.put m r (some v))) →
        ∀ (sur : NeedOrd) (k : Sock) (d r x : Noun), edit? axe d r = some x →
          SplitCut O scry s.g.re P sur k K
            [⟨x, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩]
            (softG s' p.o d bd ++ softG s' p.o r out)) ∧
      (∀ (sur : NeedOrd) (k : Sock) (d r : Noun), edit? axe d r = Option.none →
        cutAll sur k (softG s' p.o d bd ++ softG s' p.o r out) = Option.none) ∧
      (NoPNN e.sure.ned → ∀ x ∈ Lf, NoPNN x.2.1.ned ∧ (NoBNN e.sure.ned → NoBNN x.2.1.ned)) ∧
      (∃ (nd : Need) (sibs : List (Bool × Need)), IntoN s.g.re g1.re axe e.sure.ned nd sibs K ∧
        ∀ x ∈ Lf, x.2.1.ned = nd ∨ flattenNeed x.2.1.ned = [] ∨
          ∃ y ∈ sibs, flattenNeed x.2.1.ned = flattenNeed y.2) := by
  obtain ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, hg, hl, hs, e3, hdd, e4, hdl, hloop⟩ := softInto_eq h
  unfold intoSure at hs
  cases hk : intoLok axe e.sure.lok with
  | none => rw [hk] at hs; cases hs
  | some ll =>
    obtain ⟨ld, lr⟩ := ll
    rw [hk] at hs
    simp only [Option.bind_some] at hs
    cases hn : intoNeed axe e.sure.ned p.o s.g with
    | none => rw [hn] at hs; cases hs
    | some rr =>
      obtain ⟨⟨nd, nr⟩, g2⟩ := rr
      rw [hn] at hs
      simp only [Option.map_some] at hs
      cases hs
      obtain ⟨ha, sibs, K, I, enr, hprep⟩ := intoNeed_spec hn hok.nodrop hnl hnd hreg
      have hloop' : softIntoLoop p e.way bd' (rollSibs sibs) 1 axe bl sl = some ((bd, out), s') := by
        rw [← enr]; exact hloop
      obtain ⟨L, eres, mL, sL⟩ := softIntoLoop_spec p e.way bd' I 1 bl sl s' (bd, out) (Nat.le_refl 1) hloop'
      cases eres
      obtain ⟨f1, f2, f3, f4⟩ := I.facts hreg hnl
      have hbo1 : g1.bo = s.g.bo := by rw [hprep.rest]
      have hlabB : ∀ l q, HoonMap.get (HoonMap.del s.sofp e.o) l = some q → l < g1.bo := by
        intro l q hq
        rw [HoonMap.get_del] at hq
        by_cases hl' : l = e.o
        · rw [if_pos hl'] at hq; cases hq
        · rw [if_neg hl'] at hq; rw [hbo1]; exact (hok.soft.lab l q hq).1
      have hmk : Mk p.o e.way ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩
          ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L) s' :=
        Mk.cons e3 (Mk.cons e4 mL)
      have hH := hmk.half hlabB
      -- the cuts of the pieces
      have cD : ∀ (sur : NeedOrd) (k : Sock) (d : Noun), cutAll sur k (softG s' p.o d bd) =
          cutOne sur k ⟨d, nd, HoonSet.toList ld, dd.1, dd.2⟩ :=
        fun sur k d => (hH _ List.mem_cons_self d).cut sur k
      have cL : ∀ (sur : NeedOrd) (k : Sock) (r : Noun), cutAll sur k (softG s' p.o r bl) =
          cutOne sur k ⟨r, Need.none, HoonSet.toList (if axe = 1 then lr else HoonSet.put lr axe), dl.1, dl.2⟩ :=
        fun sur k r => (hH _ (List.mem_cons_of_mem _ List.mem_cons_self) r).cut sur k
      -- (NODES): the places of the pieces
      have SP := sL.places (Nat.le_refl 1) (p.node, p.pre) (Jp.base _ _)
      have hDD : sureEmpty (⟨nd, ld⟩ : Sure LS) = false → Sub (wayPl (p.node, p.pre) sibs).1 dd.1 := by
        intro he
        obtain ⟨node, pre, hr, edd⟩ := hdd he
        rw [edd]
        show Sub _ node
        by_cases h1 : axe = 1
        · subst h1
          have hsib : sibs = [] := I.nil_of_le (Nat.le_refl 1)
          subst hsib
          show Sub p.node node
          rcases softRel_one hr with ⟨_, h0, _⟩ | ⟨_, h0, _⟩
          · exact Or.inl h0
          · rw [h0]; exact Sub.refl _
        · obtain ⟨e1, _⟩ := wayPl_rel I (by omega) 1 (p.node, p.pre) (Nat.le_refl 1) (Jp.base _ _) (node, pre)
            (by rw [zpeg_one_left]; exact hr)
          rw [← e1]; exact Sub.refl _
      have hPl : PlOK p.node ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
          (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L) := by
        refine ⟨fun x hx he => ?_, List.pairwise_cons.2 ⟨fun y hy he1 he2 => ?_,
          List.pairwise_cons.2 ⟨fun y hy he1 he2 => ?_, SP.2⟩⟩⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact (wayPl_sub sibs (p.node, p.pre)).trans (hDD he)
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact Or.inl (by rw [hdl he])
            · exact (SP.1 x hx he).1
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact Or.inr (Or.inl (by rw [hdl he2]))
          · exact (SP.1 y hy he2).2 _ (hDD he1)
        · exact Or.inl (by rw [hdl he1])
      refine ⟨p, g1, K, _, hg, ha, hprep, hmk, hPl, ?_, f2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, List.flatMap_cons]
        exact List.Perm.append_left bd (List.perm_append_comm.trans
          (List.Perm.append_left bl ((List.reverse_perm L).flatMap_right _)))
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact f3
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨rfl, fun z hz => (by cases hz)⟩
          · rcases sL.needs (Nat.le_refl 1) x hx with h1 | ⟨y, hy, a, ha', e1⟩
            · rw [h1]; exact ⟨rfl, fun z hz => (by cases hz)⟩
            · rw [e1, noLax_fromPath _ a ha', flatten_fromPath _ a ha']; exact f4 y hy
      · intro τ O scry P hW sur k d r x he
        unfold SplitCut
        have cS : cutAll sur k (softG s' p.o r (L.reverse.flatMap (·.2.2))) =
            cutAll sur k (sibT r (p.node, p.pre) sibs) :=
          sibL_cut sur k r sL (fun y hy => hH y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) r)
            (Nat.le_refl 1) (p.node, p.pre) r (Jp.base _ _) (slot?_one r) (I.cells d r x he)
        rw [softG_append, cutAll_app, cutAll_app, cD, cS, cL,
          (HalfG.cut (Or.inl rfl : HalfG _ x e.sure.ned (HoonSet.toList e.sure.lok) (p.node, p.pre)) sur k)]
        have hlk := IntoLook.intoLok_looks hk he
        have hax : (slot? axe r).isSome = true := (IntoLook.slot_edit he).2
        have hA : (HoonSet.toList e.sure.lok).all (fun a => (slot? a x).isSome) =
            ((HoonSet.toList ld).all (fun a => (slot? a d).isSome) &&
              (HoonSet.toList lr).all (fun a => (slot? a r).isSome)) := by
          rw [Bool.eq_iff_iff, Bool.and_eq_true, List.all_eq_true, List.all_eq_true, List.all_eq_true]
          exact hlk
        simp only [cutOne]
        rw [hA, recLok_all hax]
        rcases Bool.eq_false_or_eq_true ((HoonSet.toList ld).all (fun a => (slot? a d).isSome)) with h2 | h2
        · rcases Bool.eq_false_or_eq_true ((HoonSet.toList lr).all (fun a => (slot? a r).isSome)) with h3 | h3
          · rw [h2, h3]
            simp only [Bool.and_true, if_true]
            rw [softCut_none, cutApp_empty]
            have hdd' : softCut sur k nd d dd.1 dd.2 =
                softCut sur k nd d (wayPl (p.node, p.pre) sibs).1 (wayPl (p.node, p.pre) sibs).2 := by
              by_cases hem : sureEmpty (⟨nd, ld⟩ : Sure LS) = true
              · unfold sureEmpty at hem
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hem
                rw [hem.1, softCut_none, softCut_none]
              · obtain ⟨node, pre, hr, ed⟩ := hdd (by simpa using hem)
                rw [ed]; exact newPart_place sur k I ha hr nd d
            rw [hdd']
            exact intoCut O scry sur k I hnd hreg hW x d r (p.node, p.pre) he
          · rw [h2, h3]
            simp only [Bool.and_false, Bool.false_eq_true, if_false, if_true, cutApp_none_right]
            trivial
        · rw [h2]
          simp only [Bool.false_and, Bool.false_eq_true, if_false]
          show SplitRel O scry _ P K Option.none Option.none
          trivial
      · intro sur k d r hne
        have hslot : slot? axe r = Option.none := by
          cases hsl : slot? axe r with
          | none => rfl
          | some v =>
            have := IntoLook.edit_isSome (x := d) (a := axe) (t := r) (by rw [hsl]; rfl)
            rw [hne] at this; cases this
        have h1 : axe ≠ 1 := by
          intro h1; rw [h1, edit?_one] at hne; cases hne
        have a3 : (HoonSet.toList (if axe = 1 then lr else HoonSet.put lr axe)).all
            (fun a => (slot? a r).isSome) = false := by
          rw [Bool.eq_false_iff]
          intro hh
          have := List.all_eq_true.1 hh axe (by rw [if_neg h1]; exact (HoonSet.mem_put lr axe axe).2 (Or.inl rfl))
          rw [hslot] at this; cases this
        rw [softG_append, cutAll_app, cutAll_app, cL]
        simp only [cutOne]
        rw [a3]
        simp only [Bool.false_eq_true, if_false, cutApp_none_right]
      · intro hn x hx
        obtain ⟨n1, n2⟩ := I.noPNN hn
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨n1, fun hB => (I.noBNN hn hB).1⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨trivial, fun _ => trivial⟩
          · exact ⟨sL.noPNN (Nat.le_refl 1) n2 x hx, fun hB => sL.noBNN (Nat.le_refl 1) (I.noBNN hn hB).2 x hx⟩
      · refine ⟨nd, sibs, I, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl rfl
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inr (Or.inl rfl)
          · rcases sL.needs (Nat.le_refl 1) x hx with h1 | ⟨y, hy, a, ha', e1⟩
            · exact Or.inr (Or.inl (by rw [h1]; rfl))
            · exact Or.inr (Or.inr ⟨y, hy, by rw [e1, flatten_fromPath _ a ha']⟩)

/-- A label behind a run of `+soft-make`s is an old label or the label of a piece that asks something. -/
theorem Mk.labs {j : Nat} {way : LazyWay} {s s2 : GenSf TM} {L : PieceL} (h : Mk j way s L s2) :
    ∀ l q, HoonMap.get s2.sofp l = some q → HoonMap.get s.sofp l = some q ∨
      ∃ x ∈ L, sureEmpty x.2.1 = false ∧ q.o = j ∧ q.node = x.1.1 := by
  induction h with
  | nil s => exact fun l q hq => Or.inl hq
  | @cons s s1 s2 d sur b L e hrest ih =>
    intro l q hq
    rcases ih l q hq with h1 | ⟨x, hx, h1⟩
    · rcases mkPiece_labs e h1 with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨_, List.mem_cons_self .., h2, by rw [h3], by rw [h3]⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h1⟩

/-- **The labels behind `+soft-into`** (since 2026-12-21, run 33, for (REQ-NODES)): an old label, or a piece at
a node inside the node of the label of the entry, of the same call. -/
theorem softInto_labSub {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) : LabSub s s' := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p, g1, K, Lf, hg, _, _, hmk, hPl, _⟩ := softInto_gate h hok hnl hnd hreg
  intro l q hl
  rcases hmk.labs l q hl with h1 | ⟨x, hx, he, ho, hnode⟩
  · have h1' : HoonMap.get (HoonMap.del s.sofp e.o) l = some q := h1
    rw [HoonMap.get_del] at h1'
    split at h1'
    · cases h1'
    · exact ⟨l, q, h1', rfl, fun _ hm => hm⟩
  · exact ⟨e.o, p, hg, ho, fun m hm => by rw [hnode]; exact hm.sub (hPl.1 x hx he)⟩

/-! ## 7. The state after `+soft-into`, and the law of the gate -/

set_option maxHeartbeats 800000 in
/-- **The state after a soft entry is taken apart is well formed**, and its labels: the label of the entry is
retired, every other old label is as it was, the new labels are those of the pieces and name the call of the
entry.  `E` are the pieces in the order in which the arm hands them back. -/
theorem mk_ok {e : LazyEnt LS} {s s' : GenSf TM} {p : SoftPart} {g1 : Gen TM} {K : List Pole} {L : PieceL}
    {E : List (LazyEnt LS)}
    (hok : StOK s) (hg : HoonMap.get s.sofp e.o = some p)
    (hprep : Prep (fun x => if x = p.o then K else []) s.g g1)
    (hK : ∀ q ∈ K, ∀ x ∈ Opt.poleRegs q, x < g1.re) (hKp : ∀ q ∈ K, pureOp q = true)
    (hmk : Mk p.o e.way ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩ L s') (hPl : PlOK p.node L)
    (hE : E.Perm (L.flatMap (·.2.2))) :
    StOK s' ∧ s'.soft = s.soft ∧ s'.g = { g1 with bo := s'.g.bo } ∧ s.g.bo ≤ s'.g.bo ∧
    HoonMap.get s'.sofp e.o = none ∧
    (∀ l, l < s.g.bo → l ≠ e.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
    (∀ l q, s.g.bo ≤ l → HoonMap.get s'.sofp l = some q → q.o = p.o ∧ l < s'.g.bo ∧ ∃ x ∈ E, x.o = l) ∧
    (∀ x ∈ E, s.g.bo ≤ x.o ∧ x.o < s'.g.bo ∧ x.way = e.way ∧
      ∃ q, HoonMap.get s'.sofp x.o = some q ∧ q.o = p.o) ∧
    (E.map (·.o)).Nodup ∧
    (∀ x ∈ E, ∃ y ∈ L, x.sure = y.2.1) := by
  have hbo1 : g1.bo = s.g.bo := by rw [hprep.rest]
  have hA : StOK (⟨g1, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok hprep (fun o q hq x hx => by
      by_cases ho : o = p.o
      · rw [if_pos ho] at hq; exact hK q hq x hx
      · rw [if_neg ho] at hq; cases hq)
      (NoPl.of_bond hok (fun x hx => by
        by_cases ho : x = p.o
        · rw [ho]; exact hok.sofp e.o p hg
        · exact absurd (if_neg ho) hx) (fun o _ _ q hq => by
        by_cases ho : o = p.o
        · rw [if_pos ho] at hq; exact hKp q hq
        · rw [if_neg ho] at hq; cases hq))
  have hB : StOK (⟨g1, s.soft, HoonMap.del s.sofp e.o⟩ : GenSf TM) := hA.retire e.o
  have hj : (HoonMap.get s.soft p.o).isSome = true := hok.sofp e.o p hg
  have hlabB : ∀ l q, HoonMap.get (HoonMap.del s.sofp e.o) l = some q → l < g1.bo := by
    intro l q hq
    rw [HoonMap.get_del] at hq
    by_cases hl : l = e.o
    · rw [if_pos hl] at hq; cases hq
    · rw [if_neg hl] at hq; rw [hbo1]; exact (hok.soft.lab l q hq).1
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hmk.st hlabB
  have hsoft : s'.soft = s.soft := m1
  have hgg : s'.g = { g1 with bo := s'.g.bo } := m2
  have m3' : s.g.bo ≤ s'.g.bo := by rw [← hbo1]; exact m3
  have hw' : StOKw s' := hmk.w hB.w hj
  have helt : e.o < s.g.bo := (hok.soft.lab e.o p hg).1
  have hold : ∀ l, l < s.g.bo → HoonMap.get s'.sofp l = HoonMap.get (HoonMap.del s.sofp e.o) l := by
    intro l hl; exact m4 l (by show l < g1.bo; omega)
  have hmem : ∀ x, x ∈ E ↔ ∃ y ∈ L, x ∈ y.2.2 := fun x =>
    ⟨fun hx => List.mem_flatMap.1 (hE.subset hx), fun hx => hE.symm.subset (List.mem_flatMap.2 hx)⟩
  have hlab : ∀ l q, HoonMap.get s'.sofp l = some q →
      (l < s.g.bo ∧ l ≠ e.o ∧ HoonMap.get s.sofp l = some q) ∨
      (s.g.bo ≤ l ∧ q.o = p.o ∧ l < s'.g.bo ∧ ∃ x ∈ E, x.o = l) := by
    intro l q hq
    by_cases hl : l < s.g.bo
    · rw [hold l hl, HoonMap.get_del] at hq
      by_cases hle : l = e.o
      · rw [if_pos hle] at hq; cases hq
      · rw [if_neg hle] at hq; exact Or.inl ⟨hl, hle, hq⟩
    · obtain ⟨c1, c2, y, hy, b, hb, eb⟩ := m5 l q (by show g1.bo ≤ l; omega) hq
      exact Or.inr ⟨by omega, c1, c2, b, (hmem b).2 ⟨y, hy, hb⟩, eb⟩
  have hdom : SoftDom s' := by
    refine hA.dom.mono (by show g1.bo ≤ s'.g.bo; omega) (fun x b' hb' => Or.inl ⟨b', ?_, rfl, fun h => ?_⟩)
      (fun o c' hc' => ⟨c', by rw [← hsoft]; exact hc', rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun o ho => by rw [hsoft]; exact ho) (fun l q hq => ?_)
      (hmk.nodes (hok.dom.nodes.del e.o)
        (fun x hx he l q hq ho => nodes_rest hok.dom.nodes hg hq ho (hPl.1 x hx he)) hPl.2)
      (hA.dom.shape.blocks hsoft (fun x b hx => ⟨b, by rw [hgg]; exact hx, rfl, rfl⟩)
        (fun x b _ hx => by rw [hgg]; exact hx) hA.soft.regs (fun r _ hx => by rw [hgg]; exact hx)
        (fun o c _ b hb => by rw [hgg]; exact hb)
        (fun o c _ b' hb' p hp' => Or.inr ⟨b', by rw [hgg] at hb'; exact hb', hp'⟩)
        (fun o c _ b hb => by rw [hgg]; exact hb))
    · rw [hgg] at hb'; exact hb'
    · rw [hgg] at h; exact h
    · rcases hlab l q hq with ⟨_, _, h1⟩ | ⟨_, h1, _⟩
      · exact ⟨l, q, h1, rfl⟩
      · exact ⟨e.o, p, hg, h1.symm⟩
  refine ⟨hw'.ok hdom, hsoft, hgg, m3', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hold e.o helt, HoonMap.get_del, if_pos rfl]
  · intro l hl hne
    rw [hold l hl, HoonMap.get_del, if_neg hne]
  · intro l q hl hq
    rcases hlab l q hq with ⟨h1, _, _⟩ | ⟨_, h1, h2, h3⟩
    · omega
    · exact ⟨h1, h2, h3⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := (hmem x).1 hx
    rcases m6 y hy with ⟨h1, _⟩ | ⟨l, h1, h2, h3, h4⟩
    · rw [h1] at hxy; cases hxy
    · rw [h1] at hxy
      rw [List.mem_singleton.1 hxy]
      exact ⟨by show s.g.bo ≤ l; have : g1.bo ≤ l := h2; omega, h3, rfl, ⟨_, h4, rfl⟩⟩
  · exact ((hE.map _).nodup_iff).2 m7
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := (hmem x).1 hx
    rcases m6 y hy with ⟨h1, _⟩ | ⟨l, h1, _, _, _⟩
    · rw [h1] at hxy; cases hxy
    · rw [h1] at hxy; rw [List.mem_singleton.1 hxy]; exact ⟨y, hy, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The law of the gate of `+soft-into`** (Hoon line 5372), for one entry at a soft label and an edit at the
axis `axe`.  The state after is well formed; its code is the code before with the ops `K` in front of the body of
the block of the bond `p.o`; and at that block:

1. when the edited noun `r` has a part at `axe`, so that `r` with the new part `d` there is `x`: the hooks of the
   state before, with `x` requested at the label of the entry in front of the requests `R`, and the hooks of the
   state after, with `d` requested at the labels of the pieces `bd` and `r` at those of the pieces `out` in its
   place, do the same (`Hook.RespK`);
2. when `r` has no part at `axe`: the entry to the block in the state after is a crash, where it is not stuck.

Asked of the entry: its need has no `%lax`, names no register twice, its registers are below `re-gen`.  Asked of
the other requests `R`: none is at the label of the entry, their labels are below `bo-gen`, their registers are
below `re-gen` and are no registers of the entry.  Asked of the records of the call: no register of the entry is
in the need of a recorded request.  Asked of `P`: a write into a new register keeps it. -/
theorem softInto_law {P : Regs → Prop} (O : Oracle σ) (scry : Noun)
    {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hP : Stable s.g.re P)
    (hPw : ∀ m r v, P m → s.g.re ≤ r → P (HoonMap.put m r (some v)))
    (R : List Req) (hRo : ∀ q ∈ R, q.o ≠ e.o ∧ q.o < s.g.bo)
    (hRr : ∀ q ∈ R, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ flattenNeed e.sure.ned)
    (d r : Noun) (f fd fr : Form) :
    ∃ p K g1, HoonMap.get s.sofp e.o = some p ∧ 1 ≤ axe ∧
      Prep (fun z => if z = p.o then K else []) s.g g1 ∧ (∀ q ∈ K, ∀ z ∈ Opt.poleRegs q, z < g1.re ∧ (z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z)) ∧
      StOK s' ∧ s'.soft = s.soft ∧ s'.g = { g1 with bo := s'.g.bo } ∧ s.g.bo ≤ s'.g.bo ∧
      HoonMap.get s'.sofp e.o = none ∧
      (∀ l, l < s.g.bo → l ≠ e.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      (∀ l q, s.g.bo ≤ l → HoonMap.get s'.sofp l = some q →
        q.o = p.o ∧ l < s'.g.bo ∧ ∃ b ∈ bd ++ out, b.o = l) ∧
      (∀ b ∈ bd ++ out, s.g.bo ≤ b.o ∧ b.o < s'.g.bo ∧ b.way = e.way ∧
        ∃ q, HoonMap.get s'.sofp b.o = some q ∧ q.o = p.o) ∧
      ((bd ++ out).map (·.o)).Nodup ∧
      (∀ b ∈ bd ++ out, noLax b.sure.ned = true ∧
        ∀ z ∈ flattenNeed b.sure.ned, z < g1.re ∧ (z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z)) ∧
      ∀ c, HoonMap.get s.soft p.o = some c →
        (∀ z ∈ c.req, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed z.2.1) →
        ∀ (J : Jmp → Prop), (c.kin ≠ 1 → J (jmp0 c.out)) →
          (∀ x, edit? axe d r = some x →
            Hook.RespK O scry s.g.re P J K
              (softX O scry s ((⟨e.o, e.sure, x, f⟩ : Req) :: R))
              (softX O scry s' (bd.map (fun b => (⟨b.o, b.sure, d, fd⟩ : Req)) ++
                out.map (fun b => (⟨b.o, b.sure, r, fr⟩ : Req)) ++ R)) p.o) ∧
          (edit? axe d r = Option.none → ∀ m,
            softFill s' (bd.map (fun b => (⟨b.o, b.sure, d, fd⟩ : Req)) ++
                out.map (fun b => (⟨b.o, b.sure, r, fr⟩ : Req)) ++ R) p.o c m =
              (takenAt s' (bd.map (fun b => (⟨b.o, b.sure, d, fd⟩ : Req)) ++
                out.map (fun b => (⟨b.o, b.sure, r, fr⟩ : Req)) ++ R) p.o c m).map fun _ => Option.none) := by
  obtain ⟨p, g1, K, Lf, hg, ha, hprep, hmk, hPl, hperm, hK, hLf, hcut, hcrash, _, _, _, hIN, _⟩ :=
    softInto_gate h hok hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl, hsure⟩ :=
    mk_ok hok hg hprep (fun q hq x hx => (hK q hq x hx).1) hIN.pure hmk hPl hperm
  have hpc : ∀ b ∈ bd ++ out, noLax b.sure.ned = true ∧
      ∀ z ∈ flattenNeed b.sure.ned, z < g1.re ∧ (z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z) := by
    intro b hb
    obtain ⟨y, hy, ey⟩ := hsure b hb
    rw [ey]; exact hLf y hy
  refine ⟨p, K, g1, hg, ha, hprep, hK, hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl, hpc, ?_⟩
  intro c hc hreq0 J hJ
  have hcond : s'.g.cond = s.g.cond := by
    rw [hgg]; show g1.cond = _; rw [hprep.rest]
  have hpR : pend s' R p.o = pend s R p.o :=
    pend_congr_sofp R (fun q hq => hkeep q.o (hRo q hq).2 (hRo q hq).1) p.o
  have hp : ∀ x, pend s ((⟨e.o, e.sure, x, f⟩ : Req) :: R) p.o = (pend s R p.o).map fun R' =>
      [(⟨x, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩ : Taken)] ++ R' := by
    intro x
    have e0 : ((⟨e.o, e.sure, x, f⟩ : Req) :: R) = [(⟨e.o, e.sure, x, f⟩ : Req)] ++ R := rfl
    have hq : HoonMap.get s.sofp (⟨e.o, e.sure, x, f⟩ : Req).o = some p := hg
    rw [e0, pend_append, pend_one, atBond_at hq, takePend_at hq]
    simp only [beq_self_eq_true, if_true]
    rw [if_pos hnl]
    cases pend s R p.o <;> rfl
  have hp' : pend s' (bd.map (fun b => (⟨b.o, b.sure, d, fd⟩ : Req)) ++
      out.map (fun b => (⟨b.o, b.sure, r, fr⟩ : Req)) ++ R) p.o = (pend s R p.o).map fun R' =>
      (softG s' p.o d bd ++ softG s' p.o r out) ++ R' := by
    rw [pend_append, pend_append,
      pend_entries s' p.o d fd bd (fun b hb _ _ => (hpc b (List.mem_append_left _ hb)).1),
      pend_entries s' p.o r fr out (fun b hb _ _ => (hpc b (List.mem_append_right _ hb)).1), hpR]
    cases pend s R p.o <;> rfl
  have hG : ∀ x z, TReg [(⟨x, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩ : Taken)] z →
      z ∈ flattenNeed e.sure.ned := by
    intro x z ⟨t, ht, hz⟩
    rw [List.mem_singleton.1 ht] at hz; exact hz
  have hG' : ∀ z, TReg (softG s' p.o d bd ++ softG s' p.o r out) z →
      z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z := by
    intro z ⟨t, ht, hz⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨b, hb, _, _, _, hzb⟩ := softG_treg ⟨t, ht, hz⟩
      exact ((hpc b (List.mem_append_left _ hb)).2 z hzb).2
    · obtain ⟨b, hb, _, _, _, hzb⟩ := softG_treg ⟨t, ht, hz⟩
      exact ((hpc b (List.mem_append_right _ hb)).2 z hzb).2
  have hRreg : ∀ R', pend s R p.o = some R' → ∀ t ∈ R', ∃ q ∈ R, t.ned = q.sur.ned := by
    intro R' hR' t ht
    obtain ⟨q, hq, e1⟩ := pend_regs hR' t ht
    exact ⟨q, (List.mem_filter.1 hq).1, e1⟩
  have hW : ∀ (m : Regs) (z : Nat) (v : Noun), P m → (z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z) →
      P (HoonMap.put m z (some v)) := by
    intro m z v hm hz
    rcases hz with h1 | h1
    · exact hP _ _ hm (Above.put _ m z (some v) (hreg z h1))
    · exact hPw m z v hm h1
  constructor
  · intro x he
    have hGG : ∀ z, TReg [(⟨x, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩ : Taken)] z ∨
        TReg (softG s' p.o d bd ++ softG s' p.o r out) z → z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z := by
      intro z hz
      rcases hz with hz | hz
      · exact Or.inl (hG x z hz)
      · exact hG' z hz
    refine softX_respKS hP O scry (pend s R p.o) hc (by rw [hsoft]; exact hc) (fun z _ => by rw [hcond]) (hp x) hp'
      ?_ (hok.soft.regs p.o c hc).1 (hok.soft.regs p.o c hc).2 (fun z hz => (hok.soft.req p.o c hc z hz).2)
      ?_ (fun z hz => hreg z (hG x z hz)) (hcut σ O scry P hW c.sur c.b.less d r x he) ?_ ?_ ?_ J hJ
    · intro z hz
      have h1 := (hok.soft.req p.o c hc z hz).1
      unfold unproxy
      cases hcz : HoonMap.get s.g.cond z.1 with
      | none => exact h1
      | some w => exact (hok.cond _ w hcz).2
    · intro R' hR' t ht r' hr
      obtain ⟨q, hq, e1⟩ := hRreg R' hR' t ht
      rw [e1] at hr
      exact (hRr q hq r' hr).1
    · intro m z v hm hz
      exact hW m z v hm (hG' z hz)
    · intro z hz w hw hzw
      rcases hGG z hz with h1 | h1
      · exact hreq0 w hw z h1 hzw
      · have := (hok.soft.req p.o c hc w hw).2 z hzw
        omega
    · intro R' hR' z hz ⟨t, ht, hzt⟩
      obtain ⟨q, hq, e1⟩ := hRreg R' hR' t ht
      rw [e1] at hzt
      have h2 := hRr q hq z hzt
      rcases hGG z hz with h1 | h1
      · exact h2.2 h1
      · omega
  · intro hne m
    unfold softFill
    cases htk : takenAt s' (bd.map (fun b => (⟨b.o, b.sure, d, fd⟩ : Req)) ++
        out.map (fun b => (⟨b.o, b.sure, r, fr⟩ : Req)) ++ R) p.o c m with
    | none => rfl
    | some ts =>
      have htk' : (c.req.reverse.mapM (takeRec (unproxy s'.g.cond) m)).bind (fun a =>
          (pend s' (bd.map (fun b => (⟨b.o, b.sure, d, fd⟩ : Req)) ++
            out.map (fun b => (⟨b.o, b.sure, r, fr⟩ : Req)) ++ R) p.o).map fun b => a ++ b) = some ts := htk
      rw [hp'] at htk'
      cases hrec : c.req.reverse.mapM (takeRec (unproxy s'.g.cond) m) with
      | none => rw [hrec] at htk'; cases htk'
      | some a =>
        rw [hrec] at htk'
        cases hR : pend s R p.o with
        | none => rw [hR] at htk'; cases htk'
        | some R' =>
          rw [hR] at htk'
          have ets : a ++ ((softG s' p.o d bd ++ softG s' p.o r out) ++ R') = ts := Option.some.inj htk'
          show (some ts).map _ = some Option.none
          rw [← ets]
          simp only [Option.map_some]
          rw [cutAll_app, cutAll_app, hcrash c.sur c.b.less d r hne]
          show some ((cutApp (cutAll c.sur c.b.less a) Option.none).map _) = _
          rw [cutApp_none_right]; rfl

end Formalization.SkaModel.RunSpec

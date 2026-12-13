import lemmas.Ska.CompIntoLook
import lemmas.Ska.NommAgree
import lemmas.Ska.SockFacts
import lemmas.Hoon.Axis
import lemmas.Run.Model.Ska.CompLeap

/-! # `+pass` is sound for the semantics of a nomm (track RN1, 2026-12-13)

For a nomm `nm` that returns `y` on the subject `x`, every part `(p, s)` of `(pass nm)` (Hoon 8144 `+pass-both`,
`+pass`, `+pass-then`, `+pass-edit`; the model `passN` of `Model/Ska/CompLeap.lean`) has `slot? p y = slot? s x`
**as options**: the product at `p` is the subject at `s`, and one is absent exactly when the other is.  (Presence
of both is false: `?: c [%0 2] [[%0 4] [%0 5]]` has the part `(2, 4)`, and on a subject whose head is an atom
neither side exists.)

PORTED, not imported: the proofs are those of `lemmas/Ska/CompGenPass.lean` (`passN_nommF`, track B30) with the
facts about lists of parts of `lemmas/Compiler/CompLeapPass.lean` and three facts about axes of
`lemmas/Ska/CompLeapTwice.lean`.  Those files stand on the link files of the old tree (212 files more than this
track builds).  `NoAx0` here is `Bake.NoAx0` of `lemmas/Ska/DatFacts.lean`, which is not built on this track: a
proof-side predicate (no `%10` of the nomm edits at axis `0`), true of every annotated nomm (`annot_noAx0`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization.SkaModel.RunSpec.Pass

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Hoon

/-! ## 1. Axes -/

theorem div_pow_one (b : Nat) (hb : 1 ≤ b) : ∃ k, b / 2 ^ k = 1 := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h1 : b = 1
    · exact ⟨0, by simp [h1]⟩
    · obtain ⟨k, hk⟩ := ih (b / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      exact hk

theorem cap_four {a : Nat} (h : 4 ≤ a) : cap a = cap (a / 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
  rw [cap]

theorem mas_four {a : Nat} (h : 4 ≤ a) : mas a = a % 2 + mas (a / 2) * 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
  rw [mas]

theorem cap_23 (a : Nat) (h : 2 ≤ a) : cap a = 2 ∨ cap a = 3 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | h4
    · simp [cap]
    · simp [cap]
    · rw [cap_four h4]; exact ih (a / 2) (by omega) (by omega)

theorem mas_small {a : Nat} (h : a = 2 ∨ a = 3) : mas a = 1 := by
  rcases h with rfl | rfl <;> simp [mas]

theorem mas_ge2 {a : Nat} (h : 4 ≤ a) : 2 ≤ mas a := by
  rw [mas_four h]; have := mas_pos (a / 2) (by omega); omega

theorem cap_mas_inj : ∀ (a b : Nat), 2 ≤ a → 2 ≤ b → cap a = cap b → mas a = mas b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hc hm
    by_cases h4 : 4 ≤ a
    · by_cases h4' : 4 ≤ b
      · rw [mas_four h4, mas_four h4'] at hm
        rw [cap_four h4, cap_four h4'] at hc
        have e2 : mas (a / 2) = mas (b / 2) := by omega
        have := ih (a / 2) (by omega) (b / 2) (by omega) (by omega) hc e2
        omega
      · have := mas_ge2 h4; rw [mas_small (by omega : b = 2 ∨ b = 3)] at hm; omega
    · by_cases h4' : 4 ≤ b
      · have := mas_ge2 h4'; rw [mas_small (by omega : a = 2 ∨ a = 3)] at hm; omega
      · rcases (by omega : a = 2 ∨ a = 3) with rfl | rfl <;>
          rcases (by omega : b = 2 ∨ b = 3) with rfl | rfl <;> first | rfl | simp [cap] at hc

/-- Under the same `+cap`, `b` under `a` follows from `+mas b` under `+mas a`. -/
theorem mas_div : ∀ (k a b : Nat), 2 ≤ a → 2 ≤ b → cap a = cap b → mas a / 2 ^ k = mas b →
    a / 2 ^ k = b := by
  intro k
  induction k with
  | zero => intro a b ha hb hc hm; simp at hm ⊢; exact cap_mas_inj a b ha hb hc hm
  | succ k ih =>
    intro a b ha hb hc hm
    have hmb := mas_pos b hb
    have h2 : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
    have h4 : 4 ≤ a := by
      refine Decidable.byContradiction fun h => ?_
      rw [mas_small (by omega : a = 2 ∨ a = 3), Nat.div_eq_of_lt (by omega)] at hm
      omega
    have e : mas a / 2 = mas (a / 2) := by rw [mas_four h4]; omega
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, e] at hm
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    exact ih (a / 2) b (by omega) hb (by rw [← cap_four h4]; exact hc) hm


/-! ## 2. Lists of parts with no axis `0` -/

/-- No axis of a list of parts is `0`. -/
def PosL (l : List (Nat × Nat)) : Prop := ∀ e ∈ l, e.1 ≠ 0 ∧ e.2 ≠ 0

theorem gep_pos {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : gep a b = some (gep a b).join := by
  unfold gep
  simp only [ha, hb, ↓reduceIte]
  split <;> (try split) <;> (try split) <;> simp


theorem lq_gep_ss {a l r : Nat} (h : gep a l = some (some r)) : r ≠ 0 := by
  unfold gep at h
  by_cases a0 : a = 0
  · simp [a0] at h
  by_cases l0 : l = 0
  · simp [a0, l0] at h
  by_cases e : a = l
  · simp [a0, l0, e] at h; omega
  by_cases lt : l < a
  · simp [a0, l0, e, lt] at h
  simp only [a0, l0, e, lt, if_false] at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    rw [← h]
    intro h0
    have := (Nat.or_eq_zero_iff.1 h0).2
    have := Nat.two_pow_pos (Hoon.metF 0 l - Hoon.metF 0 a)
    omega


theorem gep_join_pos {a b d : Nat} (h : (gep a b).join = some d) : d ≠ 0 := by
  cases e : gep a b with
  | none => rw [e] at h; simp at h
  | some r =>
    rw [e] at h
    simp only [Option.join_some] at h
    subst h
    exact lq_gep_ss e

/-- The gate `+gep` of `K`, on two positive axes. -/

theorem pegF_ne {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : pegF a b ≠ 0 := by
  have := pegF_pos a (by omega) b (by omega); omega

/-! ## `+turn` and `+murn` over typed lists -/


theorem murnO_some {α β : Type} (f : α → Option (Option β)) (g : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some (g x)) → murnO f l = some (l.filterMap g)
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs := murnO_some f g xs (fun y hy => h y (by simp [hy]))
    simp only [murnO, hx, hxs, Option.bind_some, Option.map_some, List.filterMap_cons]
    cases g x <;> rfl

theorem turnO_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some (g x)) → turnO f l = some (l.map g)
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs := turnO_some f g xs (fun y hy => h y (by simp [hy]))
    simp only [turnO, hx, hxs, Option.bind_some, Option.map_some, List.map_cons]

/-! ## `+pass-bomb` -/

/-- **`+pass-bomb`** is `passBomb` on every nomm. -/

def ptOne (x y : Nat × Nat) : Option (Nat × Nat) :=
  match (gep y.1 x.2).join with
  | some d => some (x.1, pegF y.2 d)
  | Option.none => match (gep x.2 y.1).join with
    | some d => some (pegF x.1 d, y.2)
    | Option.none => Option.none

theorem passThen_pos {a b : List (Nat × Nat)} (ha : PosL a) (hb : PosL b) :
    passThen a b = some (if a.isEmpty then [] else (b.map fun x => a.filterMap (ptOne x)).flatten) := by
  unfold passThen
  by_cases e : a.isEmpty
  · simp [e]
  simp only [e, Bool.false_eq_true, ↓reduceIte]
  rw [turnO_some _ (fun x => a.filterMap (ptOne x)) b (fun x hx => murnO_some _ _ a (fun y hy => by
    obtain ⟨hy1, hy2⟩ := ha y hy
    obtain ⟨hx1, hx2⟩ := hb x hx
    rw [gep_pos hy1 hx2]
    unfold ptOne
    cases e1 : (gep y.1 x.2).join with
    | some d => simp
    | none =>
      simp only [Option.bind_some]
      rw [gep_pos hx2 hy1]
      cases (gep x.2 y.1).join <;> simp))]
  rfl

theorem ptOne_pos {x y e : Nat × Nat} (hx : x.1 ≠ 0 ∧ x.2 ≠ 0) (hy : y.1 ≠ 0 ∧ y.2 ≠ 0)
    (h : ptOne x y = some e) : e.1 ≠ 0 ∧ e.2 ≠ 0 := by
  unfold ptOne at h
  cases e1 : (gep y.1 x.2).join with
  | some d =>
    rw [e1] at h; simp only [Option.some.injEq] at h; subst h
    exact ⟨hx.1, pegF_ne hy.2 (gep_join_pos e1)⟩
  | none =>
    rw [e1] at h
    cases e2 : (gep x.2 y.1).join with
    | some d =>
      rw [e2] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨pegF_ne hx.1 (gep_join_pos e2), hy.2⟩
    | none => rw [e2] at h; simp at h

theorem passThen_posL {a b r : List (Nat × Nat)} (ha : PosL a) (hb : PosL b)
    (h : passThen a b = some r) : PosL r := by
  rw [passThen_pos ha hb] at h
  simp only [Option.some.injEq] at h
  subst h
  split
  · intro e he; simp at he
  · intro e he
    simp only [List.mem_flatten, List.mem_map] at he
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := he
    obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.1 he
    exact ptOne_pos (hb x hx) (ha y hy) hxy

/-- The inner gate of `+pass-then`. -/

def peOne (axe : Nat) (x : Nat × Nat) : List (Nat × Nat) :=
  match (gep axe x.1).join with
  | some _ => []
  | Option.none => match (gep x.1 axe).join with
    | Option.none => [x]
    | some d => editLoop x.1 x.2 d

theorem passEdit_pos {axe : Nat} {don rec : List (Nat × Nat)} (hax : axe ≠ 0) (hr : PosL rec) :
    passEdit axe don rec
      = some (don.map (fun x => (pegF axe x.1, x.2)) ++ (rec.map (peOne axe)).flatten) := by
  unfold passEdit
  rw [turnO_some _ (peOne axe) rec (fun x hx => by
    obtain ⟨hx1, hx2⟩ := hr x hx
    rw [gep_pos hax hx1]
    unfold peOne
    cases (gep axe x.1).join with
    | some d => rfl
    | none =>
      simp only [Option.bind_some]
      rw [gep_pos hx1 hax]
      cases (gep x.1 axe).join <;> rfl)]
  rfl

theorem editLoop_pos : ∀ (d p s : Nat), p ≠ 0 → s ≠ 0 → PosL (editLoop p s d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p s hp hs
    rw [editLoop.eq_def]
    split
    · intro e he; simp at he
    · rename_i h
      intro e he
      simp only [List.mem_cons] at he
      have h3 : ∀ o, o = 2 ∨ o = 3 → pegF p o ≠ 0 ∧ pegF s o ≠ 0 := fun o ho =>
        ⟨pegF_ne hp (by omega), pegF_ne hs (by omega)⟩
      have hk : cap d = 2 ∨ cap d = 3 := cap_23 d (by omega)
      rcases he with rfl | he
      · exact h3 _ (by split <;> omega)
      · exact ih (mas d) (mas_lt d (by omega)) _ _ (h3 _ hk).1 (h3 _ hk).2 e he

theorem peOne_pos {axe : Nat} {x : Nat × Nat} (hx : x.1 ≠ 0 ∧ x.2 ≠ 0) : PosL (peOne axe x) := by
  unfold peOne
  split
  · intro e he; simp at he
  · split
    · intro e he; simp at he; subst he; exact hx
    · exact editLoop_pos _ _ _ hx.1 hx.2

theorem passEdit_posL {axe : Nat} {don rec r : List (Nat × Nat)} (hax : axe ≠ 0) (hd : PosL don)
    (hr : PosL rec) (h : passEdit axe don rec = some r) : PosL r := by
  rw [passEdit_pos hax hr] at h
  simp only [Option.some.injEq] at h
  subst h
  intro e he
  simp only [List.mem_append, List.mem_map, List.mem_flatten] at he
  rcases he with ⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, he⟩
  · exact ⟨pegF_ne hax (hd x hx).1, (hd x hx).2⟩
  · exact peOne_pos (hr x hx) e he

/-- The trap of `+pass-edit`: the parts beside the path `d` from `[p s]`. -/

def pbOne (x y : Nat × Nat) : Option (Nat × Nat) :=
  match (gep x.1 y.1).join with
  | some d => if y.2 = pegF x.2 d then some y else Option.none
  | Option.none => match (gep y.1 x.1).join with
    | some d => if x.2 = pegF y.2 d then some x else Option.none
    | Option.none => Option.none

/-- What `+pass-both` gives on the parts `a`, `b` of two branches that are
not crashes. -/
def pbJoin (a b : List (Nat × Nat)) : List (Nat × Nat) :=
  if a.isEmpty then [] else if b.isEmpty then [] else (a.map fun x => b.filterMap (pbOne x)).flatten

theorem passBothW_pos {bq br : Bool} {a b : List (Nat × Nat)} (ha : PosL a) (hb : PosL b) :
    passBothW bq br (some a) (some b) = some (if bq then b else if br then a else pbJoin a b) := by
  unfold passBothW pbJoin
  cases bq <;> cases br <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some]
  all_goals
    by_cases e1 : a.isEmpty
    · simp [e1]
    by_cases e2 : b.isEmpty
    · simp [e1, e2]
    simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
    rw [turnO_some _ (fun x => b.filterMap (pbOne x)) a (fun x hx => murnO_some _ _ b (fun y hy => by
      obtain ⟨hx1, hx2⟩ := ha x hx
      obtain ⟨hy1, hy2⟩ := hb y hy
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only at hx1 hx2 hy1 hy2 ⊢
      unfold passBothOne pbOne
      rw [gep_pos hx1 hy1, gep_pos hy1 hx1]
      rcases e1 : (gep x1 y1).join with _ | d <;> rcases e2 : (gep y1 x1).join with _ | d' <;>
        simp only [Option.bind_some, Option.map_some] <;> (try split) <;> simp_all))]
    rfl

theorem pbJoin_posL {a b : List (Nat × Nat)} (ha : PosL a) (hb : PosL b) : PosL (pbJoin a b) := by
  unfold pbJoin
  split
  · intro e he; simp at he
  split
  · intro e he; simp at he
  intro e he
  simp only [List.mem_flatten, List.mem_map] at he
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := he
  obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.1 he
  unfold pbOne at hxy
  split at hxy
  · split at hxy
    · exact (Option.some.inj hxy) ▸ hb y hy
    · cases hxy
  · split at hxy
    · split at hxy
      · exact (Option.some.inj hxy) ▸ ha x hx
      · cases hxy
    · cases hxy


/-! ## 3. Edits -/

/-- No `%10` of the nomm has axis `0` (`Bake.NoAx0` of the old tree). -/
def NoAx0 : Nomm → Prop
  | Nomm.cons p q => NoAx0 p ∧ NoAx0 q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q _ => NoAx0 p ∧ NoAx0 q
  | Nomm.n3 p => NoAx0 p
  | Nomm.n4 p => NoAx0 p
  | Nomm.n5 p q => NoAx0 p ∧ NoAx0 q
  | Nomm.n6 p q r => NoAx0 p ∧ NoAx0 q ∧ NoAx0 r
  | Nomm.n7 p q => NoAx0 p ∧ NoAx0 q
  | Nomm.n10 a v q => a ≠ 0 ∧ NoAx0 v ∧ NoAx0 q
  | Nomm.n11s _ q _ => NoAx0 q
  | Nomm.n11d _ h q _ => NoAx0 h ∧ NoAx0 q
  | Nomm.n12 p q => NoAx0 p ∧ NoAx0 q
  | Nomm.mean p _ q _ _ => NoAx0 p ∧ NoAx0 q

theorem pegF_half (a : Nat) {b : Nat} (hb : 2 ≤ b) : Hoon.pegF a b = 2 * Hoon.pegF a (b / 2) + b % 2 := by
  have h1 : Hoon.pegF a 1 = a := by rw [Hoon.pegF_eq]; simp
  rw [Hoon.pegF_eq a b]
  rcases (by omega : b = 2 ∨ b = 3 ∨ 4 ≤ b) with rfl | rfl | h4
  · simp only [show (2 : Nat) / 2 = 1 from rfl, h1]; simp; omega
  · simp only [show (3 : Nat) / 2 = 1 from rfl, h1]; simp; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

/-- A `+gep` answer `[~ d]` read through `join`. -/
theorem gep_join_some {a b d : Nat} (h : (gep a b).join = some d) : 1 ≤ a ∧ 1 ≤ d ∧ b = Hoon.pegF a d := by
  cases e : gep a b with
  | none => rw [e] at h; cases h
  | some o =>
    cases o with
    | none => rw [e] at h; cases h
    | some d' =>
      rw [e] at h
      simp only [Option.join_some, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2, h3, -⟩ := gep_some e
      exact ⟨h1, h2, h3⟩

/-- A `+gep` answer `~` read through `join`: `b` is not under `a`. -/
theorem gep_join_none {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (h : (gep a b).join = Option.none) :
    ∀ k, b / 2 ^ k ≠ a := by
  have e := gep_pos ha hb
  rw [h] at e
  exact gep_none e

/-- **Beside the edited axis the edit changes nothing**: an axis `l` neither under `a` nor above it
holds the same noun before and after the edit at `a`. -/
theorem slot_edit_beside {v : Noun} : ∀ (a : Nat) {t r : Noun} (l : Nat), 1 ≤ a → 1 ≤ l →
    (∀ k, l / 2 ^ k ≠ a) → (∀ k, a / 2 ^ k ≠ l) → edit? a v t = some r → slot? l r = slot? l t := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro t r l ha hl hla hal he
  have a2 : 2 ≤ a := by
    refine Decidable.byContradiction fun h => ?_
    obtain ⟨k, hk⟩ := div_pow_one l hl
    exact hla k (by omega)
  have l2 : 2 ≤ l := by
    refine Decidable.byContradiction fun h => ?_
    obtain ⟨k, hk⟩ := div_pow_one a ha
    exact hal k (by omega)
  rw [edit?_cap a2] at he
  rw [slot?_cap l2, slot?_cap l2]
  cases t with
  | atom => simp at he
  | cell h tl =>
    simp only at he
    have hma := mas_lt a a2
    have hmasa := mas_pos a a2
    have hmasl := mas_pos l l2
    rcases cap_cases a a2 with ca | ca <;> rcases cap_cases l l2 with cl | cl
    · rw [if_pos ca] at he
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [cl, if_true]
      exact ih (mas a) hma (mas l) hmasa hmasl
        (fun k hk => hla k (mas_div k l a l2 a2 (cl.trans ca.symm) hk))
        (fun k hk => hal k (mas_div k a l a2 l2 (ca.trans cl.symm) hk)) e1
    · rw [if_pos ca] at he
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp he
      simp [cl]
    · rw [if_neg (by omega)] at he
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp he
      simp [cl]
    · rw [if_neg (by omega)] at he
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [cl, show ¬ ((3 : Nat) = 2) by omega, if_false]
      exact ih (mas a) hma (mas l) hmasa hmasl
        (fun k hk => hla k (mas_div k l a l2 a2 (cl.trans ca.symm) hk))
        (fun k hk => hal k (mas_div k a l a2 l2 (ca.trans cl.symm) hk)) e1

/-- **An edit at `+peg p d` is an edit at `d` inside the noun at `p`.** -/
theorem edit_peg {p : Nat} (hp : 1 ≤ p) {t : Noun} : ∀ (d : Nat) {v r : Noun}, 1 ≤ d →
    edit? (Hoon.pegF p d) v t = some r →
    ∃ tp rp, slot? p t = some tp ∧ edit? d v tp = some rp ∧ slot? p r = some rp := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro v r hd he
  by_cases d1 : d = 1
  · subst d1
    have h1 : Hoon.pegF p 1 = p := by rw [Hoon.pegF_eq]; simp
    rw [h1] at he
    obtain ⟨hs, hi⟩ := slot_edit he
    obtain ⟨tp, etp⟩ := Option.isSome_iff_exists.mp hi
    exact ⟨tp, v, etp, edit?_one v tp, hs⟩
  have d2 : 2 ≤ d := by omega
  rw [pegF_half p d2, edit?_step _ (by have := Hoon.pegF_pos p hp (d / 2) (by omega); omega)] at he
  have e2 : (2 * Hoon.pegF p (d / 2) + d % 2) / 2 = Hoon.pegF p (d / 2) := by omega
  have e3 : (2 * Hoon.pegF p (d / 2) + d % 2) % 2 = d % 2 := by omega
  rw [e2, e3] at he
  obtain ⟨old, hs, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v', hg, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨tp, rp, etp, erp, err⟩ := ih (d / 2) (by omega) (by omega) he
  refine ⟨tp, rp, etp, ?_, err⟩
  rw [Hoon.slot_pegF p hp t (d / 2) (by omega), etp, Option.bind_some] at hs
  rw [edit?_step d d2, hs, Option.bind_some, hg, Option.bind_some, erp]

/-- **The parts `+pass-edit` takes beside the edited path** (`editLoop p s d`, the edit at
`+peg p d`): where the noun at `p` is the subject at `s`, each of them is too. -/
theorem editLoop_sound {v x : Noun} : ∀ (d : Nat) {p s : Nat} {tp rp t r : Noun}, 1 ≤ p → 1 ≤ s →
    slot? p t = some tp → edit? d v tp = some rp → slot? p r = some rp → slot? p t = slot? s x →
    ∀ e ∈ editLoop p s d, slot? e.1 r = slot? e.2 x := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro p s tp rp t r hp hs etp erp err hps e he
  rw [editLoop.eq_def] at he
  split at he
  · cases he
  rename_i hd
  have d2 : 2 ≤ d := by omega
  rw [edit?_cap d2] at erp
  cases tp with
  | atom => simp at erp
  | cell h tl =>
    simp only at erp
    have s2 : ∀ u w : Noun, slot? 2 (C u w) = some u := fun u w => by rw [Hoon.slot_two]; rfl
    have s3 : ∀ u w : Noun, slot? 3 (C u w) = some w := fun u w => by rw [Hoon.slot_three]; rfl
    have hmd := mas_pos d d2
    rcases cap_cases d d2 with cd | cd
    · rw [if_pos cd] at erp
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp erp
      simp only [cd, if_true, List.mem_cons] at he
      rcases he with rfl | he
      · simp only
        rw [Hoon.slot_pegF p hp r 3 (by omega), Hoon.slot_pegF s hs x 3 (by omega), err, ← hps, etp]
        rfl
      · refine ih (mas d) (mas_lt d d2) (tp := h) (rp := w) (t := t) (r := r) (Hoon.pegF_pos p hp 2 (by omega))
          (Hoon.pegF_pos s hs 2 (by omega)) ?_ e1 ?_ ?_ e he
        · rw [Hoon.slot_pegF p hp t 2 (by omega), etp, Option.bind_some, s2]
        · rw [Hoon.slot_pegF p hp r 2 (by omega), err, Option.bind_some, s2]
        · rw [Hoon.slot_pegF p hp t 2 (by omega), Hoon.slot_pegF s hs x 2 (by omega), hps]
    · rw [if_neg (by omega)] at erp
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp erp
      simp only [cd, show ¬ ((3 : Nat) = 2) by omega, if_false, List.mem_cons] at he
      rcases he with rfl | he
      · simp only
        rw [Hoon.slot_pegF p hp r 2 (by omega), Hoon.slot_pegF s hs x 2 (by omega), err, ← hps, etp]
        rfl
      · refine ih (mas d) (mas_lt d d2) (tp := tl) (rp := w) (t := t) (r := r) (Hoon.pegF_pos p hp 3 (by omega))
          (Hoon.pegF_pos s hs 3 (by omega)) ?_ e1 ?_ ?_ e he
        · rw [Hoon.slot_pegF p hp t 3 (by omega), etp, Option.bind_some, s3]
        · rw [Hoon.slot_pegF p hp r 3 (by omega), err, Option.bind_some, s3]
        · rw [Hoon.slot_pegF p hp t 3 (by omega), Hoon.slot_pegF s hs x 3 (by omega), hps]

/-! ## The parts have no axis `0` -/

/-- **`+pass` gives parts with no axis `0`** on a nomm with no `%10` at axis `0`. -/
theorem passN_posL : ∀ nm : Nomm, NoAx0 nm → ∃ l, passN nm = some l ∧ PosL l
  | Nomm.cons p q, h => by
    obtain ⟨lp, ep, pp⟩ := passN_posL p h.1
    obtain ⟨lq, eq, pq⟩ := passN_posL q h.2
    refine ⟨lp.map (fun e => (Hoon.pegF 2 e.1, e.2)) ++ lq.map (fun e => (Hoon.pegF 3 e.1, e.2)),
      by simp only [passN, ep, eq, Option.bind_some, Option.map_some], fun e he => ?_⟩
    simp only [List.mem_append, List.mem_map] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨pegF_ne (by omega) (pp x hx).1, (pp x hx).2⟩
    · exact ⟨pegF_ne (by omega) (pq x hx).1, (pq x hx).2⟩
  | Nomm.n0 a, _ => by
    by_cases a0 : a = 0
    · exact ⟨[], by simp [passN, a0], fun e he => by cases he⟩
    · exact ⟨[(1, a)], by simp [passN, a0], fun e he => by simp at he; subst he; exact ⟨by omega, a0⟩⟩
  | Nomm.n1 _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n2 _ _ _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n3 _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n4 _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n5 _ _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n6 c q r, h => by
    obtain ⟨lq, eq, pq⟩ := passN_posL q h.2.1
    obtain ⟨lr, er, pr⟩ := passN_posL r h.2.2
    refine ⟨_, by simp only [passN, eq, er]; exact passBothW_pos pq pr, ?_⟩
    split
    · exact pr
    · split
      · exact pq
      · exact pbJoin_posL pq pr
  | Nomm.n7 p q, h => by
    obtain ⟨lp, ep, pp⟩ := passN_posL p h.1
    obtain ⟨lq, eq, pq⟩ := passN_posL q h.2
    have e := passThen_pos pp pq
    exact ⟨_, by simp only [passN, ep, eq, Option.bind_some]; exact e, passThen_posL pp pq e⟩
  | Nomm.n10 a v q, h => by
    obtain ⟨lv, ev, pv⟩ := passN_posL v h.2.1
    obtain ⟨lq, eq, pq⟩ := passN_posL q h.2.2
    have e := passEdit_pos (don := lv) h.1 pq
    exact ⟨_, by simp only [passN, ev, eq, Option.bind_some]; exact e, passEdit_posL h.1 pv pq e⟩
  | Nomm.n11s _ q _, h => passN_posL q h
  | Nomm.n11d _ _ q _, h => passN_posL q h.2
  | Nomm.n12 _ _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.mean _ _ _ _ _, _ => ⟨[], rfl, fun e he => by cases he⟩

/-- **An annotated nomm has no `%10` at axis `0`.** -/
theorem annot_noAx0 {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : Annot lib code P f nm) : NoAx0 nm := by
  induction h with
  | cons _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n0 => trivial
  | n1 => trivial
  | indirect _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | direct _ _ _ _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | inline _ _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n3 _ ih => exact ih
  | n4 _ ih => exact ih
  | n5 _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n6 _ _ _ ihp ihq ihr => exact ⟨ihp, ihq, ihr⟩
  | n7 _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n8 _ _ ihp ihq => exact ⟨⟨ihp, trivial⟩, ihq⟩
  | n9 _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n10 ha _ _ ihp ihq => exact ⟨ha, ihp, ihq⟩
  | n11s _ ih => exact ih
  | n11d _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n11c _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | mean _ _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n12 _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | bare _ => exact ⟨trivial, trivial⟩
  | memo _ _ ih => exact ih
  | crash _ => trivial
  | fold _ => trivial
  | six0 _ _ ih => exact ih
  | six1 _ _ ih => exact ih
  | n8g _ _ _ ihp ihr ihq => exact ⟨⟨ihp, ihr⟩, ihq⟩
  | n8l _ _ ihq => exact ⟨trivial, ihq⟩
  | bareLit _ _ => exact ⟨trivial, trivial⟩

/-! ## Soundness -/

/-- **`+pass-bomb` crashes**: a nomm it answers yes for never returns. -/
theorem passBomb_nommF (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) :
    ∀ (n : Nat) (t : Trace) (x : Noun) (nm : Nomm) (y : Noun), passBomb nm = true →
      nommF lib gul code n t x nm ≠ some (Tone.zero y) := by
  intro n
  induction n with
  | zero => intro t x nm y _ h; simp [nommF] at h
  | succ n ih =>
    intro t x nm y hb h
    simp only [nommF] at h
    cases nm with
    | n0 a =>
      simp only [passBomb, beq_iff_eq] at hb
      subst hb
      simp [nommStep, show slot? 0 x = Option.none from rfl] at h
    | n11s tag q body =>
      simp only [passBomb] at hb
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨p, hq, -⟩ | ⟨hq, hz⟩
      · exact ih t x q p hb hq
      · exact hz y rfl
    | n11d tag hh q body =>
      simp only [passBomb] at hb
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨c, -, h⟩ | ⟨-, hz⟩
      · rcases tbind_eq_some h with ⟨p, hq, -⟩ | ⟨hq, hz⟩
        · exact ih _ x q p hb hq
        · exact hz y rfl
      · exact hz y rfl
    | _ => simp [passBomb] at hb

/-- **`+pass` is sound for `nommF`**: on a nomm with no `%10` at axis `0` that returns `y` on `x`,
every part `(p, s)` of `+pass` has the product at `p` equal to the subject at `s`. -/
theorem passN_nommF (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) :
    ∀ (n : Nat) (t : Trace) (x : Noun) (nm : Nomm) (y : Noun) (l : List (Nat × Nat)), NoAx0 nm →
      nommF lib gul code n t x nm = some (Tone.zero y) → passN nm = some l →
      ∀ e ∈ l, slot? e.1 y = slot? e.2 x := by
  intro n
  induction n with
  | zero => intro t x nm y l _ h; simp [nommF] at h
  | succ n ih =>
    intro t x nm y l h0 h hl
    simp only [nommF] at h
    cases nm with
    | cons p q =>
      obtain ⟨lp, ep, pp⟩ := passN_posL p h0.1
      obtain ⟨lq, eq, pq⟩ := passN_posL q h0.2
      simp only [passN, ep, eq, Option.bind_some, Option.map_some, Option.some.injEq] at hl
      subst hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨a, ha, h⟩ | ⟨-, hz⟩
      · rcases tbind_eq_some h with ⟨b, hb, h⟩ | ⟨-, hz⟩
        · simp only [Option.some.injEq, Tone.zero.injEq] at h
          subst h
          intro e he
          simp only [List.mem_append, List.mem_map] at he
          rcases he with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
          · simp only
            rw [Hoon.slot_pegF 2 (by omega) _ z.1 (by have := (pp z hz).1; omega), Hoon.slot_two]
            exact ih t x p a lp h0.1 ha ep z hz
          · simp only
            rw [Hoon.slot_pegF 3 (by omega) _ z.1 (by have := (pq z hz).1; omega), Hoon.slot_three]
            exact ih t x q b lq h0.2 hb eq z hz
        · exact absurd rfl (hz y)
      · exact absurd rfl (hz y)
    | n0 a =>
      simp only [nommStep] at h
      split at h
      · cases h
      · rename_i p hs
        simp only [Option.some.injEq, Tone.zero.injEq] at h
        subst h
        by_cases a0 : a = 0
        · simp only [passN, a0, if_true, Option.some.injEq] at hl; subst hl; intro e he; cases he
        · simp only [passN, a0, if_false, Option.some.injEq] at hl
          subst hl
          intro e he
          simp only [List.mem_singleton] at he
          subst he
          simp [hs]
    | n6 c q r =>
      obtain ⟨lq, eq, pq⟩ := passN_posL q h0.2.1
      obtain ⟨lr, er, pr⟩ := passN_posL r h0.2.2
      simp only [passN, eq, er, passBothW_pos pq pr, Option.some.injEq] at hl
      subst hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨tt, -, h⟩ | ⟨-, hz⟩
      · -- the branch that ran
        have br : (nommF lib gul code n t x q = some (Tone.zero y)) ∨
            (nommF lib gul code n t x r = some (Tone.zero y)) := by
          split at h
          · exact Or.inl h
          · exact Or.inr h
          · cases h
        have Sq := fun hq => ih t x q y lq h0.2.1 hq eq
        have Sr := fun hr => ih t x r y lr h0.2.2 hr er
        intro e he
        rcases br with hq | hr
        · have Bq : passBomb q = false := Bool.eq_false_iff.mpr fun hb => passBomb_nommF lib gul code n t x q y hb hq
          rw [Bq] at he
          simp only [Bool.false_eq_true, if_false] at he
          split at he
          · exact Sq hq e he
          · -- both: `pbJoin`
            simp only [pbJoin] at he
            split at he
            · cases he
            split at he
            · cases he
            simp only [List.mem_flatten, List.mem_map] at he
            obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := he
            obtain ⟨w, hw, hxy⟩ := List.mem_filterMap.1 he
            unfold pbOne at hxy
            split at hxy
            · rename_i d hd
              split at hxy
              · rename_i hs
                obtain rfl := Option.some.inj hxy
                obtain ⟨h1, h2, h3⟩ := gep_join_some hd
                rw [h3, hs, Hoon.slot_pegF _ h1 _ _ h2,
                  Hoon.slot_pegF _ (by have := (pq u hu).2; omega) _ _ h2, Sq hq u hu]
              · cases hxy
            · split at hxy
              · split at hxy
                · obtain rfl := Option.some.inj hxy; exact Sq hq _ hu
                · cases hxy
              · cases hxy
        · have Br : passBomb r = false := Bool.eq_false_iff.mpr fun hb => passBomb_nommF lib gul code n t x r y hb hr
          split at he
          · exact Sr hr e he
          · rw [Br] at he
            simp only [Bool.false_eq_true, if_false] at he
            simp only [pbJoin] at he
            split at he
            · cases he
            split at he
            · cases he
            simp only [List.mem_flatten, List.mem_map] at he
            obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := he
            obtain ⟨w, hw, hxy⟩ := List.mem_filterMap.1 he
            unfold pbOne at hxy
            split at hxy
            · split at hxy
              · obtain rfl := Option.some.inj hxy; exact Sr hr _ hw
              · cases hxy
            · rename_i hd0
              split at hxy
              · rename_i d hd
                split at hxy
                · rename_i hs
                  obtain rfl := Option.some.inj hxy
                  obtain ⟨h1, h2, h3⟩ := gep_join_some hd
                  rw [h3, hs, Hoon.slot_pegF _ h1 _ _ h2,
                    Hoon.slot_pegF _ (by have := (pr w hw).2; omega) _ _ h2, Sr hr w hw]
                · cases hxy
              · cases hxy
      · exact absurd rfl (hz y)
    | n7 p q =>
      obtain ⟨lp, ep, pp⟩ := passN_posL p h0.1
      obtain ⟨lq, eq, pq⟩ := passN_posL q h0.2
      simp only [passN, ep, eq, Option.bind_some, passThen_pos pp pq, Option.some.injEq] at hl
      subst hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨m, hm, h⟩ | ⟨-, hz⟩
      · have Sp := ih t x p m lp h0.1 hm ep
        have Sq := ih t m q y lq h0.2 h eq
        intro e he
        split at he
        · cases he
        simp only [List.mem_flatten, List.mem_map] at he
        obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := he
        obtain ⟨w, hw, hxy⟩ := List.mem_filterMap.1 he
        unfold ptOne at hxy
        split at hxy
        · rename_i d hd
          obtain rfl := Option.some.inj hxy
          obtain ⟨h1, h2, h3⟩ := gep_join_some hd
          simp only
          rw [Sq u hu, h3, Hoon.slot_pegF _ h1 _ _ h2, Sp w hw,
            Hoon.slot_pegF _ (by have := (pp w hw).2; omega) _ _ h2]
        · split at hxy
          · rename_i d hd
            obtain rfl := Option.some.inj hxy
            obtain ⟨h1, h2, h3⟩ := gep_join_some hd
            simp only
            rw [Hoon.slot_pegF _ (by have := (pq u hu).1; omega) _ _ h2, Sq u hu,
              ← Hoon.slot_pegF _ h1 _ _ h2, ← h3, Sp w hw]
          · cases hxy
      · exact absurd rfl (hz y)
    | n10 a v q =>
      obtain ⟨lv, ev, pv⟩ := passN_posL v h0.2.1
      obtain ⟨lq, eq, pq⟩ := passN_posL q h0.2.2
      have a0 := h0.1
      simp only [passN, ev, eq, Option.bind_some, passEdit_pos (don := lv) a0 pq,
        Option.some.injEq] at hl
      subst hl
      simp only [nommStep, a0, if_false] at h
      rcases tbind_eq_some h with ⟨tt, ht, h⟩ | ⟨-, hz⟩
      · rcases tbind_eq_some h with ⟨vv, hv, h⟩ | ⟨-, hz⟩
        · split at h
          · cases h
          rename_i rr hed
          simp only [Option.some.injEq, Tone.zero.injEq] at h
          subst h
          have Sv := ih t x v vv lv h0.2.1 hv ev
          have Sq := ih t x q tt lq h0.2.2 ht eq
          have a1 : 1 ≤ a := by omega
          intro e he
          simp only [List.mem_append, List.mem_map, List.mem_flatten] at he
          rcases he with ⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, he⟩
          · simp only
            rw [Hoon.slot_pegF _ a1 _ _ (by have := (pv u hu).1; omega), (slot_edit hed).1, Option.bind_some,
              Sv u hu]
          · have u1 := (pq u hu).1
            have u2 := (pq u hu).2
            unfold peOne at he
            split at he
            · cases he
            · rename_i hd0
              split at he
              · rename_i hd1
                simp only [List.mem_singleton] at he
                subst he
                rw [slot_edit_beside a _ a1 (by omega) (gep_join_none a0 u1 hd0) (gep_join_none u1 a0 hd1) hed,
                  Sq _ hu]
              · rename_i d hd
                obtain ⟨h1, h2, h3⟩ := gep_join_some hd
                rw [h3] at hed
                obtain ⟨tp, rp, etp, erp, err⟩ := edit_peg h1 d h2 hed
                exact editLoop_sound d h1 (by omega) etp erp err (Sq u hu) _ he
        · exact absurd rfl (hz y)
      · exact absurd rfl (hz y)
    | n11s tag q body =>
      simp only [passN] at hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨p, hq, h⟩ | ⟨-, hz⟩
      · simp only [Option.some.injEq, Tone.zero.injEq] at h
        subst h
        exact ih t x q p l h0 hq hl
      · exact absurd rfl (hz y)
    | n11d tag hh q body =>
      simp only [passN] at hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨c, -, h⟩ | ⟨-, hz⟩
      · rcases tbind_eq_some h with ⟨p, hq, h⟩ | ⟨-, hz⟩
        · simp only [Option.some.injEq, Tone.zero.injEq] at h
          subst h
          exact ih _ x q p l h0.2 hq hl
        · exact absurd rfl (hz y)
      · exact absurd rfl (hz y)
    | n1 _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n2 _ _ _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n3 _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n4 _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n5 _ _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n12 _ _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | mean _ _ _ _ _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he

end Formalization.SkaModel.RunSpec.Pass

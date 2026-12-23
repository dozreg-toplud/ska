import lemmas.Link.State.Jug

/-!
# The laws of the jug operations (track ST, run two, 2026-12-23)

`lemmas/Link/State/Jug.lean` has the operations of the Hoon's jugs on treaps (`getJu`, `putJu`, `gasJu`, `uniIn`,
`uniJu`, `difJu`, `invJu`).  Here what each does to MEMBERSHIP, for every treap instance:

* `memJu a k v`: `v` is in the set under `k`;
* `memJu_putJu`, **`memJu_gasJu`** (`+put:ju` under a fold: a pair is in the result when it was in the jug or is in
  the list), `get_uniIn`, **`memJu_uniJu`**, **`memJu_invJu`** (the inverse jug of a map has `k` under `v` exactly
  when the map has `v` at `k`: `back.cole` of `call.cole`);
* `get_dif` (`+dif:by` / `+dif:in`: the keys of `a` that `b` does not have);

* **`memJu_difJu`** (`+dif-ju`: a pair is in the difference when it is in `a` and not in `b`).

NOT here: the round trip `jugNoun (jugOf n) = n` under `JugOK`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Jug

open Nock Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Ana Formalization.SkaModel.Total

section Generic

variable {M : Type → Type → Type} [Treap M] {κ ν : Type} [DecidableEq κ] [TKey κ] [DecidableEq ν] [TKey ν]

/-- `v` is in the set under `k`. -/
def memJu (a : M κ (M ν Unit)) (k : κ) (v : ν) : Prop := Treap.get (getJu a k) v = some ()

theorem not_memJu_empty (k : κ) (v : ν) : ¬ memJu (Treap.empty : M κ (M ν Unit)) k v := by
  simp [memJu, getJu, Treap.get_empty]

/-- `+get:ju` after `+put:ju`. -/
theorem getJu_putJu (a : M κ (M ν Unit)) (k : κ) (v : ν) (k' : κ) :
    getJu (putJu a k v) k' = if k' = k then Treap.put (getJu a k) v () else getJu a k' := by
  show (Treap.get (Treap.put a k (Treap.put (getJu a k) v ())) k').getD Treap.empty = _
  rw [Treap.get_put]
  by_cases h : k' = k <;> simp [h, getJu]

/-- **`+put:ju`**: the pair put, and what was there. -/
theorem memJu_putJu {a : M κ (M ν Unit)} {k k' : κ} {v v' : ν} :
    memJu (putJu a k v) k' v' ↔ memJu a k' v' ∨ (k' = k ∧ v' = v) := by
  unfold memJu
  rw [getJu_putJu]
  by_cases h : k' = k
  · subst h
    rw [if_pos rfl, Treap.get_put]
    by_cases hv : v' = v <;> simp [hv]
  · simp [h]

/-- **`+put:ju` under a fold** (`+gas:ju`): a pair is in the result when it was in the jug or is in the list. -/
theorem memJu_gasJu {k : κ} {v : ν} : ∀ (l : List (κ × ν)) (a : M κ (M ν Unit)),
    memJu (gasJu a l) k v ↔ memJu a k v ∨ (k, v) ∈ l
  | [], a => by simp [gasJu]
  | p :: l, a => by
    have ih := memJu_gasJu (k := k) (v := v) l (putJu a p.1 p.2)
    unfold gasJu at ih ⊢
    rw [List.foldl_cons, ih, memJu_putJu]
    constructor
    · rintro ((h | ⟨rfl, rfl⟩) | h)
      · exact Or.inl h
      · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr h

/-- **The inverse jug of a map** has `k` under `v` exactly when the map has `v` at `k`. -/
theorem memJu_invJu (c : M κ ν) (k : κ) (v : ν) : memJu (invJu c) v k ↔ Treap.get c k = some v := by
  have e : invJu c = gasJu Treap.empty ((Treap.rap c).map fun p => (p.2, p.1)) := by
    unfold invJu gasJu
    rw [List.foldl_map]
  rw [e, memJu_gasJu]
  constructor
  · rintro (h | h)
    · exact absurd h (not_memJu_empty _ _)
    · obtain ⟨p, hp, e⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact (Treap.mem_rap c p.1 p.2).mp hp
  · intro h
    exact Or.inr (List.mem_map.mpr ⟨(k, v), (Treap.mem_rap c k v).mpr h, rfl⟩)

/-- A fold of `+put:in`. -/
theorem get_insFold (v : ν) : ∀ (l : List (ν × Unit)) (a : M ν Unit),
    Treap.get (l.foldl (fun s p => Treap.put s p.1 ()) a) v = some () ↔
      Treap.get a v = some () ∨ ∃ p ∈ l, p.1 = v
  | [], a => by simp
  | p :: l, a => by
    rw [List.foldl_cons, get_insFold v l, Treap.get_put]
    by_cases h : v = p.1
    · subst h
      simp
    · have h' : ¬ p.1 = v := fun e => h e.symm
      simp [h, h']

/-- **`+uni:in`.** -/
theorem get_uniIn (a b : M ν Unit) (v : ν) :
    Treap.get (uniIn a b) v = some () ↔ Treap.get a v = some () ∨ Treap.get b v = some () := by
  unfold uniIn
  rw [get_insFold]
  constructor
  · rintro (h | ⟨p, hp, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ((Treap.mem_rap b p.1 p.2).mp hp)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨(v, ()), (Treap.mem_rap b v ()).mpr h, rfl⟩

/-- The fold of `+uni-ju`. -/
theorem memJu_uniFold (k : κ) (v : ν) : ∀ (l : List (κ × M ν Unit)) (a : M κ (M ν Unit)),
    memJu (l.foldl (fun a p => Treap.put a p.1 (uniIn (getJu a p.1) p.2)) a) k v ↔
      memJu a k v ∨ ∃ p ∈ l, p.1 = k ∧ Treap.get p.2 v = some ()
  | [], a => by simp
  | p :: l, a => by
    rw [List.foldl_cons, memJu_uniFold k v l]
    have e : memJu (Treap.put a p.1 (uniIn (getJu a p.1) p.2)) k v ↔
        memJu a k v ∨ (p.1 = k ∧ Treap.get p.2 v = some ()) := by
      unfold memJu
      show Treap.get ((Treap.get (Treap.put a p.1 (uniIn (getJu a p.1) p.2)) k).getD Treap.empty) v = some () ↔ _
      rw [Treap.get_put]
      by_cases h : k = p.1
      · subst h
        rw [if_pos rfl]
        simp [get_uniIn]
      · have h' : ¬ p.1 = k := fun e => h e.symm
        simp [h, h', getJu]
    rw [e]
    constructor
    · rintro ((h | h) | ⟨q, hq, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, List.mem_cons_self, h⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
    · rintro (h | ⟨q, hq, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨q, hq, h⟩

/-- **`+uni-ju`**: a pair is in the union when it is in one of the two. -/
theorem memJu_uniJu (a b : M κ (M ν Unit)) (k : κ) (v : ν) :
    memJu (uniJu a b) k v ↔ memJu a k v ∨ memJu b k v := by
  unfold uniJu
  rw [memJu_uniFold]
  have e : (∃ p ∈ Treap.rap b, p.1 = k ∧ Treap.get p.2 v = some ()) ↔ memJu b k v := by
    unfold memJu getJu
    constructor
    · rintro ⟨p, hp, rfl, h⟩
      rw [(Treap.mem_rap b p.1 p.2).mp hp]
      exact h
    · intro h
      cases e : Treap.get b k with
      | none => rw [e] at h; simp [Treap.get_empty] at h
      | some s => rw [e] at h; exact ⟨(k, s), (Treap.mem_rap b k s).mpr e, rfl, h⟩
  rw [e]

/-- A fold of `+del:by`. -/
theorem get_delFold {ν₁ μ : Type} (k : κ) : ∀ (l : List (κ × μ)) (a : M κ ν₁),
    (Treap.get (l.foldl (fun s p => Treap.del s p.1) a) k = none ∧ ∃ p ∈ l, p.1 = k) ∨
      (Treap.get (l.foldl (fun s p => Treap.del s p.1) a) k = Treap.get a k ∧ ¬ ∃ p ∈ l, p.1 = k)
  | [], a => Or.inr ⟨rfl, by simp⟩
  | p :: l, a => by
    rw [List.foldl_cons]
    rcases get_delFold k l (Treap.del a p.1) with ⟨h1, q, hq, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, q, List.mem_cons_of_mem _ hq, h2⟩
    · rw [Treap.get_del] at h1
      by_cases h : k = p.1
      · rw [if_pos h] at h1
        exact Or.inl ⟨h1, p, List.mem_cons_self, h.symm⟩
      · rw [if_neg h] at h1
        refine Or.inr ⟨h1, ?_⟩
        rintro ⟨q, hq, e⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h e.symm
        · exact h2 ⟨q, hq, e⟩

/-- **`+dif:by`, `+dif:in`**: the entries of `a` at the keys that `b` does not have. -/
theorem get_dif {ν₁ μ : Type} (a : M κ ν₁) (b : M κ μ) (k : κ) :
    Treap.get (Treap.dif a b) k = if (Treap.get b k).isSome then none else Treap.get a k := by
  unfold Treap.dif
  rcases get_delFold k (Treap.tap b) a with ⟨h1, p, hp, rfl⟩ | ⟨h1, h2⟩
  · rw [h1, (Treap.mem_tap b p.1 p.2).mp hp]
    rfl
  · rw [h1]
    cases e : Treap.get b k with
    | none => rfl
    | some x => exact absurd ⟨(k, x), (Treap.mem_tap b k x).mpr e, rfl⟩ h2

/-! ## `+dif-ju` -/

/-- The step of the fold of `+dif-ju`. -/
def difStep (b : M κ (M ν Unit)) (c : M κ (M ν Unit)) (p : κ × M ν Unit) : M κ (M ν Unit) :=
  match Treap.get b p.1 with
  | none => c
  | some r =>
    let s := Treap.dif p.2 r
    if (Treap.tap s).isEmpty then c else Treap.put c p.1 s

theorem difJu_eq (a b : M κ (M ν Unit)) : difJu a b = (Treap.rap a).foldl (difStep b) (Treap.dif a b) := rfl

/-- The entry `p` of `a` writes at the key `k`: its key is `k`, `b` has `k`, and a member is left. -/
def ActAt (b : M κ (M ν Unit)) (k : κ) (p : κ × M ν Unit) : Prop :=
  p.1 = k ∧ ∃ r, Treap.get b k = some r ∧ (Treap.tap (Treap.dif p.2 r)).isEmpty = false

theorem get_difStep_other {b c : M κ (M ν Unit)} {p : κ × M ν Unit} {k : κ} (h : ¬ ActAt b k p) :
    Treap.get (difStep b c p) k = Treap.get c k := by
  unfold difStep
  cases e : Treap.get b p.1 with
  | none => rfl
  | some r =>
    dsimp only
    by_cases hE : (Treap.tap (Treap.dif p.2 r)).isEmpty = true
    · rw [if_pos hE]
    · rw [if_neg hE, Treap.get_put]
      by_cases hk : k = p.1
      · exact absurd ⟨hk.symm, r, by rw [hk]; exact e, by simpa using hE⟩ h
      · rw [if_neg hk]

theorem get_difStep_act {b c : M κ (M ν Unit)} {p : κ × M ν Unit} {k : κ} {r : M ν Unit} (hk : p.1 = k)
    (hb : Treap.get b k = some r) (hE : (Treap.tap (Treap.dif p.2 r)).isEmpty = false) :
    Treap.get (difStep b c p) k = some (Treap.dif p.2 r) := by
  subst hk
  simp [difStep, hb, hE, Treap.get_put]

theorem get_difFold_none (b : M κ (M ν Unit)) (k : κ) : ∀ (l : List (κ × M ν Unit)) (c : M κ (M ν Unit)),
    (∀ p ∈ l, ¬ ActAt b k p) → Treap.get (l.foldl (difStep b) c) k = Treap.get c k
  | [], c, _ => rfl
  | p :: l, c, h => by
    rw [List.foldl_cons, get_difFold_none b k l _ (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      get_difStep_other (h p List.mem_cons_self)]

theorem get_difFold_act (a b : M κ (M ν Unit)) (k : κ) : ∀ (l : List (κ × M ν Unit)) (c : M κ (M ν Unit)),
    (∀ p ∈ l, Treap.get a p.1 = some p.2) → (∃ p ∈ l, ActAt b k p) →
    ∃ r s, Treap.get b k = some r ∧ Treap.get a k = some s ∧
      (Treap.tap (Treap.dif s r)).isEmpty = false ∧
      Treap.get (l.foldl (difStep b) c) k = some (Treap.dif s r)
  | [], c, _, h => by obtain ⟨p, hp, _⟩ := h; cases hp
  | p :: l, c, ha, h => by
    rw [List.foldl_cons]
    by_cases hl : ∃ q ∈ l, ActAt b k q
    · exact get_difFold_act a b k l _ (fun q hq => ha q (List.mem_cons_of_mem _ hq)) hl
    · have hp : ActAt b k p := by
        obtain ⟨q, hq, hact⟩ := h
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hact
        · exact absurd ⟨q, hq, hact⟩ hl
      obtain ⟨hk, r, hb, hE⟩ := hp
      refine ⟨r, p.2, hb, by rw [← hk]; exact ha p List.mem_cons_self, hE, ?_⟩
      rw [get_difFold_none b k l _ (fun q hq hact => hl ⟨q, hq, hact⟩)]
      exact get_difStep_act hk hb hE

/-- **`+dif-ju`**: a pair is in the difference when it is in `a` and not in `b`. -/
theorem memJu_difJu (a b : M κ (M ν Unit)) (k : κ) (v : ν) :
    memJu (difJu a b) k v ↔ memJu a k v ∧ ¬ memJu b k v := by
  have hall : ∀ p ∈ Treap.rap a, Treap.get a p.1 = some p.2 := fun p hp => (Treap.mem_rap a p.1 p.2).mp hp
  unfold memJu getJu
  rw [difJu_eq]
  by_cases hact : ∃ p ∈ Treap.rap a, ActAt b k p
  · obtain ⟨r, s, hb, has, hE, hg⟩ := get_difFold_act a b k _ (Treap.dif a b) hall hact
    rw [hg, has, hb]
    simp only [Option.getD_some]
    rw [get_dif]
    cases er : Treap.get r v with
    | none => simp
    | some u => simp
  · rw [get_difFold_none b k _ _ (fun p hp h => hact ⟨p, hp, h⟩), get_dif]
    cases hb : Treap.get b k with
    | none => simp [Treap.get_empty]
    | some r =>
      have e0 : Treap.get ((if (some r : Option (M ν Unit)).isSome = true then (none : Option (M ν Unit))
          else Treap.get a k).getD Treap.empty) v = none := by
        simp [Treap.get_empty]
      rw [e0]
      constructor
      · intro h; cases h
      · rintro ⟨h1, h2⟩
        exfalso
        cases has : Treap.get a k with
        | none => rw [has] at h1; simp [Treap.get_empty] at h1
        | some s =>
          rw [has] at h1
          apply hact
          refine ⟨(k, s), (Treap.mem_rap a k s).mpr has, rfl, r, hb, ?_⟩
          have hv : Treap.get (Treap.dif s r) v = some () := by
            rw [get_dif]
            cases er : Treap.get r v with
            | none => simpa using h1
            | some u => exact absurd (show Treap.get ((some r : Option (M ν Unit)).getD Treap.empty) v = some () from er) h2
          have hm := (Treap.mem_tap (Treap.dif s r) v ()).mpr hv
          cases et : Treap.tap (Treap.dif s r) with
          | nil => rw [et] at hm; cases hm
          | cons x xs => rfl

end Generic

end Jug
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Jug.memJu_gasJu
#print axioms Formalization.SkaModel.Jug.memJu_uniJu
#print axioms Formalization.SkaModel.Jug.memJu_invJu
#print axioms Formalization.SkaModel.Jug.get_dif
#print axioms Formalization.SkaModel.Jug.memJu_difJu

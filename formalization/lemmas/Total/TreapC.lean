import lemmas.Ska.Analysis
import lemmas.Run.Model.Hoon.Treap
import lemmas.Run.Model.Hoon.Mug

/-!
# A computable lawful instance of `Treap` (track TOT, run nineteen, task 3)

The laws of the class `Treap` (`lemmas/Ska/Analysis.lean`) had one instance, `Compiler.FinMap`
(`lemmas/Compiler/TreapKey.lean`): a function with a finite support that exists, so its listings choose
(noncomputable).  The rows of the poke ran over a scratch instance whose law fields were a scratch axiom.

`CMap κ ν` is an association list UP TO THE LOOKUP: the quotient of `List (κ × ν)` by "the same first match at
every key" (`Same`, stated with no instance on `κ`, so the type needs none).  Every operation is a `Quot.lift`:

* `get` is the first match, `put` and `del` erase the key first (a list made by them has no key twice);
* `tap`, `rap`, `toNoun`, `setNoun` go through `canon`: the entries decorated with `(mug, noun)` of the key and
  sorted by `+gor`, the first match of a key kept.  `canon` is a function of the lookup (`canon_same`: a strictly
  sorted list is determined by its members, `sortedK_ext`), so the lifts are well defined.
  `tap` is descending `+gor` (what `+tap:by` gives on a treap ordered by `+gor`), `rap` the pre-order of the treap
  (the root is the `+mor`-first key, the left part the `+gor`-smaller keys), `toNoun` and `setNoun` that treap.

**All six laws are proved** (`get_empty`, `get_put`, `get_del`, `mem_tap`, `mem_rap`, `ext`): the instance is
computable and stands on `propext` and `Quot.sound` alone.  What is NOT proved: that the ORDER of `tap` and `rap`
and the nouns of `toNoun` and `setNoun` are the Hoon's (the class has no law about them).  The rows execute that
against the dumps of the real Hoon.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.Hoon

/-! ## The order of the listings: `+gor` on a key decorated with its mug -/

/-- A key as the listings compare it: the mug of its noun, and the noun. -/
abbrev GK := Nat × Noun

/-- `+gor` on decorated keys. -/
def leK (a b : GK) : Bool := if a.1 = b.1 then dorF a.2 b.2 else decide (a.1 < b.1)

theorem leK_total (a b : GK) : leK a b = true ∨ leK b a = true := by
  unfold leK
  by_cases e : a.1 = b.1
  · rw [if_pos e, if_pos e.symm]; exact dorF_total a.2 b.2
  · rw [if_neg e, if_neg (fun h => e h.symm)]
    simp only [decide_eq_true_eq]; omega

theorem leK_antisymm {a b : GK} (h1 : leK a b = true) (h2 : leK b a = true) : a = b := by
  unfold leK at h1 h2
  by_cases e : a.1 = b.1
  · rw [if_pos e] at h1; rw [if_pos e.symm] at h2
    exact Prod.ext e (dorF_antisymm h1 h2)
  · rw [if_neg e] at h1; rw [if_neg (fun h => e h.symm)] at h2
    simp only [decide_eq_true_eq] at h1 h2; omega

theorem leK_trans {a b c : GK} (h1 : leK a b = true) (h2 : leK b c = true) : leK a c = true := by
  unfold leK at *
  by_cases e1 : a.1 = b.1 <;> by_cases e2 : b.1 = c.1
  · rw [if_pos e1] at h1; rw [if_pos e2] at h2; rw [if_pos (e1.trans e2)]; exact dorF_trans h1 h2
  · rw [if_pos e1] at h1; rw [if_neg e2] at h2; simp only [decide_eq_true_eq] at h2
    have : ¬ a.1 = c.1 := by omega
    rw [if_neg this]; simp only [decide_eq_true_eq]; omega
  · rw [if_neg e1] at h1; rw [if_pos e2] at h2; simp only [decide_eq_true_eq] at h1
    have : ¬ a.1 = c.1 := by omega
    rw [if_neg this]; simp only [decide_eq_true_eq]; omega
  · rw [if_neg e1] at h1; rw [if_neg e2] at h2; simp only [decide_eq_true_eq] at h1 h2
    have : ¬ a.1 = c.1 := by omega
    rw [if_neg this]; simp only [decide_eq_true_eq]; omega

/-- Strictly ascending in `+gor`. -/
abbrev SortedK {β : Type} (l : List (GK × β)) : Prop := l.Pairwise fun a b => leK a.1 b.1 = true ∧ a.1 ≠ b.1

/-- Insert into a sorted list; an entry with the same key is replaced. -/
def insR {β : Type} (x : GK × β) : List (GK × β) → List (GK × β)
  | [] => [x]
  | y :: ys => if x.1 = y.1 then x :: ys else if leK x.1 y.1 = true then x :: y :: ys else y :: insR x ys

theorem mem_insR {β : Type} (x : GK × β) : ∀ (l : List (GK × β)), SortedK l →
    ∀ z, z ∈ insR x l ↔ z = x ∨ (z ∈ l ∧ z.1 ≠ x.1)
  | [], _, z => by simp [insR]
  | y :: ys, hs, z => by
    have hs' := List.pairwise_cons.mp hs
    simp only [insR]
    by_cases e : x.1 = y.1
    · rw [if_pos e]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, fun hz => (hs'.1 z h).2 (e.symm.trans hz.symm)⟩
      · rintro (h | ⟨h | h, hz⟩)
        · exact Or.inl h
        · exact absurd (by rw [h]; exact e.symm) hz
        · exact Or.inr h
    · rw [if_neg e]
      by_cases hle : leK x.1 y.1 = true
      · rw [if_pos hle]
        simp only [List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl h, by rw [h]; exact fun hh => e hh.symm⟩
          · refine Or.inr ⟨Or.inr h, fun hz => ?_⟩
            have h1 := hs'.1 z h
            exact h1.2 (leK_antisymm h1.1 (by rw [hz]; exact hle))
        · rintro (h | ⟨h | h, _⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · rw [if_neg hle]
        simp only [List.mem_cons]
        rw [mem_insR x ys hs'.2 z]
        constructor
        · rintro (h | h | ⟨h, hz⟩)
          · exact Or.inr ⟨Or.inl h, by rw [h]; exact fun hh => e hh.symm⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h, hz⟩
        · rintro (h | ⟨h | h, hz⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h, hz⟩)

theorem sorted_insR {β : Type} (x : GK × β) : ∀ (l : List (GK × β)), SortedK l → SortedK (insR x l)
  | [], _ => by simp [insR]
  | y :: ys, hs => by
    have hs' := List.pairwise_cons.mp hs
    simp only [insR]
    by_cases e : x.1 = y.1
    · rw [if_pos e]
      exact List.pairwise_cons.mpr ⟨fun z hz => by rw [e]; exact hs'.1 z hz, hs'.2⟩
    · rw [if_neg e]
      by_cases hle : leK x.1 y.1 = true
      · rw [if_pos hle]
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hs⟩
        rcases List.mem_cons.mp hz with hzy | hz
        · rw [hzy]; exact ⟨hle, e⟩
        · have h1 := hs'.1 z hz
          refine ⟨leK_trans hle h1.1, fun hxz => ?_⟩
          exact h1.2 (leK_antisymm h1.1 (by rw [← hxz]; exact hle))
      · rw [if_neg hle]
        have hyx : leK y.1 x.1 = true := (leK_total x.1 y.1).resolve_left hle
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, sorted_insR x ys hs'.2⟩
        rcases (mem_insR x ys hs'.2 z).mp hz with hzx | ⟨hz, -⟩
        · rw [hzx]; exact ⟨hyx, fun h => e h.symm⟩
        · exact hs'.1 z hz

/-- **A strictly sorted list is determined by its members.** -/
theorem sortedK_ext {β : Type} : ∀ (l1 l2 : List (GK × β)), SortedK l1 → SortedK l2 →
    (∀ z, z ∈ l1 ↔ z ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by
    have := (h y).mpr (List.mem_cons.mpr (Or.inl rfl))
    simp at this
  | x :: xs, [], _, _, h => by
    have := (h x).mp (List.mem_cons.mpr (Or.inl rfl))
    simp at this
  | x :: xs, y :: ys, h1, h2, h => by
    have a1 := List.pairwise_cons.mp h1
    have a2 := List.pairwise_cons.mp h2
    have hxy : x = y := by
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons.mpr (Or.inl rfl))) with e | hx
      · exact e
      · rcases List.mem_cons.mp ((h y).mpr (List.mem_cons.mpr (Or.inl rfl))) with e | hy
        · exact e.symm
        · exact absurd (leK_antisymm (a1.1 y hy).1 (a2.1 x hx).1) (a1.1 y hy).2
    subst hxy
    congr 1
    refine sortedK_ext xs ys a1.2 a2.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.mp ((h z).mp (List.mem_cons.mpr (Or.inr hz))) with e | hz'
      · exact absurd (congrArg Prod.fst e).symm (a1.1 z hz).2
      · exact hz'
    · rcases List.mem_cons.mp ((h z).mpr (List.mem_cons.mpr (Or.inr hz))) with e | hz'
      · exact absurd (congrArg Prod.fst e).symm (a2.1 z hz).2
      · exact hz'

/-! ## The treap of a sorted list: the `+mor`-first key is the root -/

/-- `+mor` on decorated keys. -/
def morK (a b : GK) : Bool :=
  let c := mugF (A a.1); let d := mugF (A b.1)
  if c = d then dorF a.2 b.2 else decide (c < d)

/-- A list cut at its `+mor`-first entry: the entries before it, the entry, the entries after it. -/
def splitMin {β : Type} : List (GK × β) → Option (List (GK × β) × (GK × β) × List (GK × β))
  | [] => none
  | x :: xs =>
    match splitMin xs with
    | none => some ([], x, xs)
    | some (b, y, a) => if morK y.1 x.1 = true then some (x :: b, y, a) else some ([], x, xs)

theorem splitMin_eq {β : Type} : ∀ (l : List (GK × β)) b y a, splitMin l = some (b, y, a) → l = b ++ y :: a
  | [], _, _, _, h => by simp [splitMin] at h
  | x :: xs, b, y, a, h => by
    simp only [splitMin] at h
    cases hs : splitMin xs with
    | none => rw [hs] at h; cases h; rfl
    | some r =>
      obtain ⟨b', y', a'⟩ := r
      rw [hs] at h
      simp only at h
      by_cases hm : morK y'.1 x.1 = true
      · rw [if_pos hm] at h; cases h
        rw [splitMin_eq xs b' y a hs]; rfl
      · rw [if_neg hm] at h; cases h; rfl

theorem splitMin_some {β : Type} (x : GK × β) (xs : List (GK × β)) : ∃ r, splitMin (x :: xs) = some r := by
  simp only [splitMin]
  cases splitMin xs with
  | none => exact ⟨_, rfl⟩
  | some r =>
    obtain ⟨b, y, a⟩ := r
    simp only
    split <;> exact ⟨_, rfl⟩

/-- The pre-order (node, left, right) of the treap of a list in ascending `+gor`. -/
def preT {β : Type} : Nat → List (GK × β) → List (GK × β)
  | 0, _ => []
  | n + 1, l =>
    match splitMin l with
    | none => []
    | some (b, y, a) => y :: (preT n b ++ preT n a)

theorem mem_preT {β : Type} : ∀ (n : Nat) (l : List (GK × β)), l.length < n → ∀ z, z ∈ preT n l ↔ z ∈ l
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, l, h, z => by
    simp only [preT]
    cases hs : splitMin l with
    | none =>
      cases l with
      | nil => simp
      | cons x xs =>
        obtain ⟨r, hr⟩ := splitMin_some x xs
        rw [hr] at hs; cases hs
    | some r =>
      obtain ⟨b, y, a⟩ := r
      have e := splitMin_eq l b y a hs
      subst e
      simp only [List.length_append, List.length_cons] at h
      simp only [List.mem_cons, List.mem_append]
      rw [mem_preT n b (by omega) z, mem_preT n a (by omega) z]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

/-- The treap as a noun: `[n l r]`. -/
def treeT {β : Type} (f : GK × β → Noun) : Nat → List (GK × β) → Noun
  | 0, _ => A 0
  | n + 1, l =>
    match splitMin l with
    | none => A 0
    | some (b, y, a) => C (f y) (C (treeT f n b) (treeT f n a))

/-! ## Association lists up to the lookup -/

section
variable {κ ν : Type}

/-- The first match of a key in an association list. -/
inductive First : List (κ × ν) → κ → ν → Prop
  | here {k : κ} {v : ν} {l : List (κ × ν)} : First ((k, v) :: l) k v
  | there {k k' : κ} {v v' : ν} {l : List (κ × ν)} : k ≠ k' → First l k v → First ((k', v') :: l) k v

/-- The same first match at every key. -/
def Same (a b : List (κ × ν)) : Prop := ∀ k v, First a k v ↔ First b k v

def look [DecidableEq κ] : List (κ × ν) → κ → Option ν
  | [], _ => none
  | p :: l, k => if k = p.1 then some p.2 else look l k

theorem look_iff [DecidableEq κ] : ∀ (l : List (κ × ν)) (k : κ) (v : ν), look l k = some v ↔ First l k v
  | [], k, v => by
    simp only [look]
    constructor
    · intro h; cases h
    · intro h; cases h
  | (k', v') :: l, k, v => by
    simp only [look]
    by_cases e : k = k'
    · rw [if_pos e]
      subst e
      constructor
      · intro h; cases h; exact First.here
      · intro h
        cases h with
        | here => rfl
        | there hne _ => exact absurd rfl hne
    · rw [if_neg e, look_iff l k v]
      constructor
      · exact fun h => First.there e h
      · intro h
        cases h with
        | here => exact absurd rfl e
        | there _ h' => exact h'

theorem same_look [DecidableEq κ] {a b : List (κ × ν)} (h : Same a b) (k : κ) : look a k = look b k := by
  apply Option.ext
  intro v
  rw [look_iff, look_iff]
  exact h k v

theorem same_of_look [DecidableEq κ] {a b : List (κ × ν)} (h : ∀ k, look a k = look b k) : Same a b :=
  fun k v => by rw [← look_iff, ← look_iff, h k]

/-- The entries of a key erased. -/
def eraseK [DecidableEq κ] (k : κ) : List (κ × ν) → List (κ × ν)
  | [] => []
  | p :: l => if p.1 = k then eraseK k l else p :: eraseK k l

theorem look_eraseK [DecidableEq κ] (k : κ) : ∀ (l : List (κ × ν)) (k' : κ),
    look (eraseK k l) k' = if k' = k then none else look l k'
  | [], k' => by simp [eraseK, look]
  | p :: l, k' => by
    simp only [eraseK]
    by_cases e : p.1 = k
    · rw [if_pos e, look_eraseK k l k']
      simp only [look]
      by_cases e' : k' = k
      · simp only [if_pos e']
      · have : ¬ k' = p.1 := by rw [e]; exact e'
        simp only [if_neg e', if_neg this]
    · rw [if_neg e]
      simp only [look]
      rw [look_eraseK k l k']
      by_cases e2 : k' = p.1
      · have : ¬ k' = k := by rw [e2]; exact e
        simp only [if_pos e2, if_neg this]
      · simp only [if_neg e2]

theorem look_put [DecidableEq κ] (l : List (κ × ν)) (k : κ) (v : ν) (k' : κ) :
    look ((k, v) :: eraseK k l) k' = if k' = k then some v else look l k' := by
  simp only [look, look_eraseK]
  by_cases e : k' = k
  · simp only [if_pos e]
  · simp only [if_neg e]

/-- An entry decorated with the key of the listings. -/
def decK [TKey κ] (p : κ × ν) : GK × (κ × ν) := ((mugF (TKey.enc p.1), TKey.enc p.1), p)

theorem decK_key [TKey κ] (p q : κ × ν) : (decK p).1 = (decK q).1 ↔ p.1 = q.1 :=
  ⟨fun h => TKey.enc_inj _ _ (congrArg Prod.snd h), fun h => by simp only [decK, h]⟩

/-- **The canonical listing**: the first matches, decorated, in ascending `+gor`. -/
def canon [TKey κ] (l : List (κ × ν)) : List (GK × (κ × ν)) := l.foldr (fun p acc => insR (decK p) acc) []

theorem canon_sorted [TKey κ] : ∀ l : List (κ × ν), SortedK (canon l)
  | [] => List.Pairwise.nil
  | _ :: l => sorted_insR _ _ (canon_sorted l)

theorem mem_canon [TKey κ] : ∀ (l : List (κ × ν)) (z : GK × (κ × ν)),
    z ∈ canon l ↔ ∃ k v, First l k v ∧ z = decK (k, v)
  | [], z => by
    simp only [canon, List.foldr_nil, List.not_mem_nil, false_iff]
    rintro ⟨k, v, h, -⟩
    cases h
  | (k', v') :: l, z => by
    show z ∈ insR (decK (k', v')) (canon l) ↔ _
    rw [mem_insR _ _ (canon_sorted l), mem_canon l z]
    constructor
    · rintro (h | ⟨⟨k, v, hf, rfl⟩, hne⟩)
      · exact ⟨k', v', First.here, h⟩
      · exact ⟨k, v, First.there (fun e => hne ((decK_key (k, v) (k', v')).mpr e)) hf, rfl⟩
    · rintro ⟨k, v, hf, rfl⟩
      cases hf with
      | here => exact Or.inl rfl
      | there hne hf' => exact Or.inr ⟨⟨k, v, hf', rfl⟩, fun e => hne ((decK_key (k, v) (k', v')).mp e)⟩

/-- **The canonical listing is a function of the lookup.** -/
theorem canon_same [TKey κ] {a b : List (κ × ν)} (h : Same a b) : canon a = canon b :=
  sortedK_ext _ _ (canon_sorted a) (canon_sorted b) fun z => by
    rw [mem_canon, mem_canon]
    exact ⟨fun ⟨k, v, hf, e⟩ => ⟨k, v, (h k v).mp hf, e⟩,
      fun ⟨k, v, hf, e⟩ => ⟨k, v, (h k v).mpr hf, e⟩⟩

theorem mem_canon_snd [TKey κ] (l : List (κ × ν)) (k : κ) (v : ν) :
    (∃ z, z ∈ canon l ∧ z.2 = (k, v)) ↔ First l k v := by
  constructor
  · rintro ⟨z, hz, e⟩
    obtain ⟨k', v', hf, rfl⟩ := (mem_canon l z).mp hz
    have e' : (k', v') = (k, v) := e
    cases e'
    exact hf
  · exact fun hf => ⟨decK (k, v), (mem_canon l _).mpr ⟨k, v, hf, rfl⟩, rfl⟩

end

/-! ## The maps -/

/-- **A finite map, computable**: an association list up to the lookup. -/
def CMap (κ ν : Type) : Type := Quot (@Same κ ν)

namespace CMap

variable {κ ν : Type}

def empty : CMap κ ν := Quot.mk _ []

def get [DecidableEq κ] (m : CMap κ ν) (k : κ) : Option ν :=
  Quot.lift (fun l => look l k) (fun _ _ h => same_look h k) m

def put [DecidableEq κ] (m : CMap κ ν) (k : κ) (v : ν) : CMap κ ν :=
  Quot.lift (fun l => (Quot.mk _ ((k, v) :: eraseK k l) : CMap κ ν))
    (fun a b h => Quot.sound (same_of_look fun k' => by rw [look_put, look_put, same_look h k'])) m

def del [DecidableEq κ] (m : CMap κ ν) (k : κ) : CMap κ ν :=
  Quot.lift (fun l => (Quot.mk _ (eraseK k l) : CMap κ ν))
    (fun a b h => Quot.sound (same_of_look fun k' => by rw [look_eraseK, look_eraseK, same_look h k'])) m

/-- `~(tap by ..)`: descending `+gor`. -/
def tap [TKey κ] (m : CMap κ ν) : List (κ × ν) :=
  Quot.lift (fun l => ((canon l).map Prod.snd).reverse) (fun _ _ h => by simp only [canon_same h]) m

/-- The order of `~(rep by ..)`: the pre-order of the treap. -/
def rap [TKey κ] (m : CMap κ ν) : List (κ × ν) :=
  Quot.lift (fun l => (preT ((canon l).length + 1) (canon l)).map Prod.snd)
    (fun _ _ h => by simp only [canon_same h]) m

def toNoun [TKey κ] (f : ν → Noun) (m : CMap κ ν) : Noun :=
  Quot.lift (fun l => treeT (fun x => C x.1.2 (f x.2.2)) ((canon l).length + 1) (canon l))
    (fun _ _ h => by simp only [canon_same h]) m

def setNoun [TKey κ] (m : CMap κ Unit) : Noun :=
  Quot.lift (fun l => treeT (fun x => x.1.2) ((canon l).length + 1) (canon l))
    (fun _ _ h => by simp only [canon_same h]) m

theorem get_put [DecidableEq κ] (m : CMap κ ν) (k : κ) (v : ν) (k' : κ) :
    get (put m k v) k' = if k' = k then some v else get m k' := by
  induction m using Quot.ind with
  | mk l => exact look_put l k v k'

theorem get_del [DecidableEq κ] (m : CMap κ ν) (k k' : κ) :
    get (del m k) k' = if k' = k then none else get m k' := by
  induction m using Quot.ind with
  | mk l => exact look_eraseK k l k'

theorem mem_tap [DecidableEq κ] [TKey κ] (m : CMap κ ν) (k : κ) (v : ν) :
    (k, v) ∈ tap m ↔ get m k = some v := by
  induction m using Quot.ind with
  | mk l =>
    show (k, v) ∈ ((canon l).map Prod.snd).reverse ↔ look l k = some v
    rw [List.mem_reverse, List.mem_map, look_iff]
    exact mem_canon_snd l k v

theorem mem_rap [DecidableEq κ] [TKey κ] (m : CMap κ ν) (k : κ) (v : ν) :
    (k, v) ∈ rap m ↔ get m k = some v := by
  induction m using Quot.ind with
  | mk l =>
    show (k, v) ∈ (preT ((canon l).length + 1) (canon l)).map Prod.snd ↔ look l k = some v
    rw [List.mem_map, look_iff, ← mem_canon_snd l k v]
    constructor
    · rintro ⟨z, hz, e⟩
      exact ⟨z, (mem_preT _ _ (Nat.lt_succ_self _) z).mp hz, e⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, (mem_preT _ _ (Nat.lt_succ_self _) z).mpr hz, e⟩

theorem ext [DecidableEq κ] (a b : CMap κ ν) (h : ∀ k, get a k = get b k) : a = b := by
  induction a using Quot.ind with
  | mk la =>
    induction b using Quot.ind with
    | mk lb => exact Quot.sound (same_of_look h)

end CMap

/-- **The computable lawful instance of `Treap`.** -/
instance treapCMap : Treap CMap where
  empty := CMap.empty
  get m k := CMap.get m k
  put m k v := CMap.put m k v
  del m k := CMap.del m k
  tap m := CMap.tap m
  rap m := CMap.rap m
  toNoun f m := CMap.toNoun f m
  setNoun m := CMap.setNoun m
  get_empty _ := rfl
  get_put m k v k' := CMap.get_put m k v k'
  get_del m k k' := CMap.get_del m k k'
  mem_tap m k v := CMap.mem_tap m k v
  mem_rap m k v := CMap.mem_rap m k v
  ext a b h := CMap.ext a b h

end Formalization.SkaModel.Total

import lemmas.Ska.NommAgree
import lemmas.Ska.MinkExec

/-!
# Link generator, part 1: the noun store and knowledge of a noun (track LG1, a prototype)

The check of a dumped analysis (`Check.lean`) never compares nouns: every noun it names is an id
of a `Store`, and two equal ids are the same noun.  A store gives, for some ids, the two parts of
the cell (`kids`), and for every id the noun (`env`); `Store.OK` says the two agree.  `mkStore`
builds one from a table of cells (a `Tr`, a binary trie by id, which the kernel reads in
logarithmic time) and a function for the ids it does not take apart: `mkStore_ok` holds of any
table, because an entry whose parts are not below its id is ignored.

`K` is what is known of a noun: nothing, an atom, a noun of the store, a cell of two knowledges,
or that there is no such noun (`void`, the product of a crash).  `den st k y`: the noun `y` is one
of those `k` describes.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- A noun of a store: an atom, or the cell with an id. -/
inductive Ref where
  | a (n : Nat)
  | r (i : Nat)
  deriving DecidableEq, Repr

structure Store where
  kids : Nat → Option (Ref × Ref)
  env : Nat → Noun
  /-- **Weak kids**: the ids of the parts of `env i` IF it is a cell (it need not be one).  A store made from
  a table has none; a store extended with the parts of a subject (`lemmas/Link/Vars.lean`) has them at the
  ids that stand for those parts: this is how a knowledge keeps "the same noun as that part of the subject". -/
  kidsW : Nat → Option (Ref × Ref) := fun _ => none

def Store.val (st : Store) : Ref → Noun
  | .a n => A n
  | .r i => st.env i

/-- The parts of an id are the parts of its noun. -/
def Store.OK (st : Store) : Prop :=
  (∀ i h t, st.kids i = some (h, t) → st.env i = C (st.val h) (st.val t)) ∧
  (∀ i h t, st.kidsW i = some (h, t) → ∀ a b, st.env i = C a b → a = st.val h ∧ b = st.val t)

/-- The parts of a noun of the store, when the store has them. -/
def Store.cell? (st : Store) : Ref → Option (Ref × Ref)
  | .a _ => none
  | .r i => st.kids i

theorem Store.cell?_sound {st : Store} (hS : st.OK) {r h t : Ref} (e : st.cell? r = some (h, t)) :
    st.val r = C (st.val h) (st.val t) := by
  cases r with
  | a n => cases e
  | r i => exact hS.1 i h t e

/-! ## A binary trie by id -/

inductive Tr (α : Type) where
  | nil
  | node (v : Option α) (l r : Tr α)

/-- `0` is the root, an odd id goes left, an even one right. -/
def Tr.get {α : Type} : Tr α → Nat → Option α
  | .nil, _ => none
  | .node v l r, n =>
      bif n == 0 then v else bif n % 2 == 1 then l.get (n / 2) else r.get (n / 2 - 1)

/-! ## A store from a table -/

inductive Ent where
  | cell (h t : Ref)
  | ext (n : Noun)

def Ref.lt : Ref → Nat → Bool
  | .a _, _ => true
  | .r j, i => Nat.blt j i

/-- The parts of `i` by the table: an entry counts only if its parts are below it. -/
def kidsOf (tr : Tr Ent) (i : Nat) : Option (Ref × Ref) :=
  match tr.get i with
  | some (Ent.cell h t) => bif h.lt i && t.lt i then some (h, t) else none
  | _ => none

/-- The noun of `i` with `k` levels of the table. -/
def envF (tr : Tr Ent) : Nat → Nat → Noun
  | 0, _ => A 0
  | k + 1, i =>
      match tr.get i with
      | some (Ent.ext n) => n
      | some (Ent.cell h t) =>
          bif h.lt i && t.lt i then
            C (match h with | .a n => A n | .r j => envF tr k j)
              (match t with | .a n => A n | .r j => envF tr k j)
          else A 0
      | none => A 0

def mkStore (tr : Tr Ent) : Store := { kids := kidsOf tr, env := fun i => envF tr (i + 1) i }

theorem envF_stable (tr : Tr Ent) : ∀ i k, i < k → envF tr k i = envF tr (i + 1) i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show (match tr.get i with
      | some (Ent.ext n) => n
      | some (Ent.cell h t) =>
          bif h.lt i && t.lt i then
            C (match h with | .a n => A n | .r j => envF tr k j)
              (match t with | .a n => A n | .r j => envF tr k j)
          else A 0
      | none => A 0) = (match tr.get i with
      | some (Ent.ext n) => n
      | some (Ent.cell h t) =>
          bif h.lt i && t.lt i then
            C (match h with | .a n => A n | .r j => envF tr i j)
              (match t with | .a n => A n | .r j => envF tr i j)
          else A 0
      | none => A 0)
    cases hg : tr.get i with
    | none => rfl
    | some e =>
      cases e with
      | ext n => rfl
      | cell h t =>
        cases hb : (h.lt i && t.lt i) with
        | false => simp [hb]
        | true =>
          simp only [hb, cond_true]
          have hh : h.lt i = true := by cases hx : h.lt i <;> simp [hx] at hb; rfl
          have ht : t.lt i = true := by cases hx : t.lt i <;> simp [hx] at hb; rfl
          congr 1
          · cases h with
            | a n => rfl
            | r j =>
              have hj : j < i := by simpa [Ref.lt, Nat.blt_eq] using hh
              show envF tr k j = envF tr i j
              rw [ih j hj k (by omega), ih j hj i hj]
          · cases t with
            | a n => rfl
            | r j =>
              have hj : j < i := by simpa [Ref.lt, Nat.blt_eq] using ht
              show envF tr k j = envF tr i j
              rw [ih j hj k (by omega), ih j hj i hj]

theorem mkStore_ok (tr : Tr Ent) : (mkStore tr).OK := by
  refine ⟨?_, fun i h t e => by cases e⟩
  intro i h t e
  have e' : kidsOf tr i = some (h, t) := e
  unfold kidsOf at e'
  cases hg : tr.get i with
  | none => rw [hg] at e'; cases e'
  | some en =>
    rw [hg] at e'
    cases en with
    | ext n => cases e'
    | cell h' t' =>
      simp only at e'
      cases hb : (h'.lt i && t'.lt i) with
      | false => rw [hb] at e'; cases e'
      | true =>
        rw [hb] at e'
        cases e'
        have hh : h.lt i = true := by cases hx : h.lt i <;> simp [hx] at hb; rfl
        have ht : t.lt i = true := by cases hx : t.lt i <;> simp [hx] at hb; rfl
        show envF tr (i + 1) i = _
        show (match tr.get i with
          | some (Ent.ext n) => n
          | some (Ent.cell h t) =>
              bif h.lt i && t.lt i then
                C (match h with | .a n => A n | .r j => envF tr i j)
                  (match t with | .a n => A n | .r j => envF tr i j)
              else A 0
          | none => A 0) = _
        rw [hg]
        simp only [hb, cond_true]
        congr 1
        · cases h with
          | a n => rfl
          | r j =>
            have hj : j < i := by simpa [Ref.lt, Nat.blt_eq] using hh
            exact envF_stable tr j i hj
        · cases t with
          | a n => rfl
          | r j =>
            have hj : j < i := by simpa [Ref.lt, Nat.blt_eq] using ht
            exact envF_stable tr j i hj

/-! ## Knowledge -/

inductive K where
  | any
  | void
  | atom (n : Nat)
  | lit (i : Nat)
  | cell (a b : K)
  deriving Repr

def K.ofRef : Ref → K
  | .a n => .atom n
  | .r i => .lit i

def den (st : Store) : K → Noun → Prop
  | .any, _ => True
  | .void, _ => False
  | .atom n, y => y = A n
  | .lit i, y => y = st.env i
  | .cell a b, y => ∃ h t, y = C h t ∧ den st a h ∧ den st b t

theorem den_ofRef {st : Store} {r : Ref} {y : Noun} : den st (K.ofRef r) y ↔ y = st.val r := by
  cases r <;> exact Iff.rfl

/-- A cell of two knowledges; no noun if one part has none. -/
def K.mkCell : K → K → K
  | .void, _ => .void
  | _, .void => .void
  | a, b => .cell a b

theorem den_mkCell {st : Store} {a b : K} {h t : Noun} (ha : den st a h) (hb : den st b t) :
    den st (K.mkCell a b) (C h t) := by
  unfold K.mkCell
  split
  · exact ha
  · exact hb
  · exact ⟨h, t, rfl, ha, hb⟩

theorem den_mkCell_inv {st : Store} {a b : K} {y : Noun} (hy : den st (K.mkCell a b) y) :
    ∃ h t, y = C h t ∧ den st a h ∧ den st b t := by
  unfold K.mkCell at hy
  split at hy
  · exact hy.elim
  · exact hy.elim
  · exact hy

/-- The two parts, when the knowledge says the noun is a cell. -/
def K.split (st : Store) : K → Option (K × K)
  | .cell a b => some (a, b)
  | .lit i => (st.kids i).map fun p => (K.ofRef p.1, K.ofRef p.2)
  | _ => none

theorem split_sound {st : Store} (hS : st.OK) {k a b : K} {y : Noun}
    (e : k.split st = some (a, b)) (hy : den st k y) :
    ∃ h t, y = C h t ∧ den st a h ∧ den st b t := by
  cases k with
  | any => cases e
  | void => cases e
  | atom n => cases e
  | cell a' b' => cases e; exact hy
  | lit i =>
    simp only [K.split] at e
    cases hk : st.kids i with
    | none => rw [hk] at e; cases e
    | some p =>
      obtain ⟨h, t⟩ := p
      rw [hk] at e
      cases e
      exact ⟨st.val h, st.val t, hy.trans (hS.1 i h t hk), den_ofRef.mpr rfl, den_ofRef.mpr rfl⟩

/-- The two parts, as far as known.  A literal that is not known to be a cell gives its weak kids, when the
store has them. -/
def K.parts (st : Store) (k : K) : K × K :=
  match k.split st with
  | some p => p
  | none => match k with
    | .void => (.void, .void)
    | .atom _ => (.void, .void)
    | .lit i => match st.kidsW i with
      | some p => (K.ofRef p.1, K.ofRef p.2)
      | none => (.any, .any)
    | _ => (.any, .any)

theorem parts_sound {st : Store} (hS : st.OK) {k : K} {h t : Noun} (hy : den st k (C h t)) :
    den st (k.parts st).1 h ∧ den st (k.parts st).2 t := by
  unfold K.parts
  cases e : k.split st with
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨h', t', e', ha, hb⟩ := split_sound hS e hy
    cases e'
    exact ⟨ha, hb⟩
  | none =>
    cases k with
    | any => exact ⟨trivial, trivial⟩
    | void => exact hy.elim
    | atom n => cases hy
    | lit i =>
      show den st (match st.kidsW i with | some p => (K.ofRef p.1, K.ofRef p.2) | none => (K.any, K.any)).1 h ∧
        den st (match st.kidsW i with | some p => (K.ofRef p.1, K.ofRef p.2) | none => (K.any, K.any)).2 t
      cases hw : st.kidsW i with
      | none => exact ⟨trivial, trivial⟩
      | some p =>
        obtain ⟨a, b⟩ := p
        obtain ⟨e1, e2⟩ := hS.2 i a b hw h t hy.symm
        exact ⟨den_ofRef.mpr e1, den_ofRef.mpr e2⟩
    | cell a b => cases e

/-- The part at a path, as far as known. -/
def K.slotP (st : Store) : List Bool → K → K
  | [], k => k
  | b :: rest, k => K.slotP st rest (bif b then (k.parts st).2 else (k.parts st).1)

theorem slotP_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (k : K) (x y : Noun),
    den st k x → slotAtPath x p = some y → den st (K.slotP st p k) y := by
  intro p
  induction p with
  | nil => intro k x y hx e; cases x <;> (cases e; exact hx)
  | cons b rest ih =>
    intro k x y hx e
    cases x with
    | atom n => cases e
    | cell h t =>
      obtain ⟨hh, ht⟩ := parts_sound hS hx
      cases b with
      | false => exact ih _ h y hh e
      | true => exact ih _ t y ht e

/-- The part at a path that every noun of the knowledge has. -/
def K.slotD (st : Store) : List Bool → K → Option K
  | [], k => some k
  | b :: rest, k =>
      match k.split st with
      | some p => K.slotD st rest (bif b then p.2 else p.1)
      | none => none

theorem slotD_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (k r : K) (x : Noun),
    K.slotD st p k = some r → den st k x → ∃ y, slotAtPath x p = some y ∧ den st r y := by
  intro p
  induction p with
  | nil => intro k r x e hx; cases e; exact ⟨x, by cases x <;> rfl, hx⟩
  | cons b rest ih =>
    intro k r x e hx
    simp only [K.slotD] at e
    cases es : k.split st with
    | none => rw [es] at e; cases e
    | some q =>
      obtain ⟨a, c⟩ := q
      rw [es] at e
      obtain ⟨h, t, rfl, ha, hc⟩ := split_sound hS es hx
      cases b with
      | false => exact ih _ r h e ha
      | true => exact ih _ r t e hc

/-- The noun with a part replaced, as far as known. -/
def K.editP (st : Store) : List Bool → K → K → K
  | [], v, _ => v
  | b :: rest, v, k =>
      bif b then K.mkCell (k.parts st).1 (K.editP st rest v (k.parts st).2)
      else K.mkCell (K.editP st rest v (k.parts st).1) (k.parts st).2

theorem editP_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (v k : K) (w x y : Noun),
    den st k x → den st v w → editAtPath p w x = some y → den st (K.editP st p v k) y := by
  intro p
  induction p with
  | nil => intro v k w x y hx hw e; cases e; exact hw
  | cons b rest ih =>
    intro v k w x y hx hw e
    cases x with
    | atom n => cases b <;> cases e
    | cell h t =>
      obtain ⟨hh, ht⟩ := parts_sound hS hx
      cases b with
      | false =>
        simp only [editAtPath] at e
        cases e1 : editAtPath rest w h with
        | none => rw [e1] at e; cases e
        | some h' =>
          rw [e1] at e
          cases e
          exact den_mkCell (ih v _ w h h' hh hw e1) ht
      | true =>
        simp only [editAtPath] at e
        cases e1 : editAtPath rest w t with
        | none => rw [e1] at e; cases e
        | some t' =>
          rw [e1] at e
          cases e
          exact den_mkCell hh (ih v _ w t t' ht hw e1)

/-- The noun with a part replaced, when every noun of the knowledge has that part. -/
def K.editD (st : Store) : List Bool → K → K → Option K
  | [], v, _ => some v
  | b :: rest, v, k =>
      match k.split st with
      | some p =>
          bif b then (K.editD st rest v p.2).map fun r => K.mkCell p.1 r
          else (K.editD st rest v p.1).map fun r => K.mkCell r p.2
      | none => none

theorem editD_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (v k r : K) (w x : Noun),
    K.editD st p v k = some r → den st k x → den st v w →
      ∃ y, editAtPath p w x = some y ∧ den st r y := by
  intro p
  induction p with
  | nil => intro v k r w x e hx hw; cases e; exact ⟨w, rfl, hw⟩
  | cons b rest ih =>
    intro v k r w x e hx hw
    simp only [K.editD] at e
    cases es : k.split st with
    | none => rw [es] at e; cases e
    | some q =>
      obtain ⟨a, c⟩ := q
      rw [es] at e
      obtain ⟨h, t, rfl, ha, hc⟩ := split_sound hS es hx
      cases b with
      | false =>
        simp only [cond_false] at e
        cases e1 : K.editD st rest v a with
        | none => rw [e1] at e; cases e
        | some r1 =>
          rw [e1] at e
          cases e
          obtain ⟨y, ey, hy⟩ := ih v a r1 w h e1 ha hw
          exact ⟨C y t, by simp [editAtPath, ey], den_mkCell hy hc⟩
      | true =>
        simp only [cond_true] at e
        cases e1 : K.editD st rest v c with
        | none => rw [e1] at e; cases e
        | some r1 =>
          rw [e1] at e
          cases e
          obtain ⟨y, ey, hy⟩ := ih v c r1 w t e1 hc hw
          exact ⟨C h y, by simp [editAtPath, ey], den_mkCell ha hy⟩

/-- The knowledge is exactly one noun of the store. -/
def K.isRef (st : Store) : K → Ref → Bool
  | .void, _ => true
  | .atom n, .a m => n == m
  | .lit j, .r i => j == i
  | .cell a b, .r i =>
      match st.kids i with
      | some p => a.isRef st p.1 && b.isRef st p.2
      | none => false
  | _, _ => false

theorem isRef_sound {st : Store} (hS : st.OK) : ∀ (k : K) (r : Ref) (y : Noun),
    k.isRef st r = true → den st k y → y = st.val r := by
  intro k
  induction k with
  | any => intro r y e; cases r <;> cases e
  | void => intro r y _ hy; exact hy.elim
  | atom n =>
    intro r y e hy
    cases r with
    | a m => simp [K.isRef] at e; subst e; exact hy
    | r i => cases e
  | lit j =>
    intro r y e hy
    cases r with
    | a m => cases e
    | r i => simp [K.isRef] at e; subst e; exact hy
  | cell a b iha ihb =>
    intro r y e hy
    cases r with
    | a m => cases e
    | r i =>
      simp only [K.isRef] at e
      cases hk : st.kids i with
      | none => rw [hk] at e; cases e
      | some p =>
        obtain ⟨h, t⟩ := p
        rw [hk] at e
        simp only [Bool.and_eq_true] at e
        obtain ⟨y1, y2, rfl, h1, h2⟩ := hy
        rw [iha h y1 e.1 h1, ihb t y2 e.2 h2]
        exact (hS.1 i h t hk).symm

/-- Every noun of the first knowledge is one of the second (a sufficient test). -/
def K.le (st : Store) : K → K → Bool
  | _, .any => true
  | .void, _ => true
  | _, .void => false
  | a, .atom n => a.isRef st (.a n)
  | a, .lit i => a.isRef st (.r i)
  | a, .cell b1 b2 =>
      match a.split st with
      | some p => K.le st p.1 b1 && K.le st p.2 b2
      | none => false

theorem le_sound {st : Store} (hS : st.OK) : ∀ (b a : K) (y : Noun),
    K.le st a b = true → den st a y → den st b y := by
  intro b
  induction b with
  | any => intro a y _ _; trivial
  | void =>
    intro a y e hy
    cases a <;> first | exact hy.elim | (simp [K.le] at e)
  | atom n =>
    intro a y e hy
    cases a with
    | void => exact hy.elim
    | _ => exact isRef_sound hS _ (.a n) y (by simpa [K.le] using e) hy
  | lit i =>
    intro a y e hy
    cases a with
    | void => exact hy.elim
    | _ => exact isRef_sound hS _ (.r i) y (by simpa [K.le] using e) hy
  | cell b1 b2 ih1 ih2 =>
    intro a y e hy
    cases a with
    | void => exact hy.elim
    | any => simp [K.le, K.split] at e
    | atom n => simp [K.le, K.split] at e
    | lit j =>
      simp only [K.le] at e
      cases es : (K.lit j).split st with
      | none => rw [es] at e; cases e
      | some p =>
        obtain ⟨a1, a2⟩ := p
        rw [es] at e
        simp only [Bool.and_eq_true] at e
        obtain ⟨h, t, rfl, h1, h2⟩ := split_sound hS es hy
        exact ⟨h, t, rfl, ih1 a1 h e.1 h1, ih2 a2 t e.2 h2⟩
    | cell a1 a2 =>
      simp only [K.le, K.split, Bool.and_eq_true] at e
      obtain ⟨h, t, rfl, h1, h2⟩ := hy
      exact ⟨h, t, rfl, ih1 a1 h e.1 h1, ih2 a2 t e.2 h2⟩

/-- A noun of the store against a knowledge: what both know.  The parts of the noun are read from the store
(its strong kids), so a built cell keeps its shape against a literal. -/
def K.joinL (st : Store) : Ref → K → K
  | r, .void => K.ofRef r
  | _, .any => .any
  | .a n, .atom m => bif n == m then .atom m else .any
  | .r _, .atom _ => .any
  | .r i, .lit j => bif i == j then .lit j else .any
  | .a _, .lit _ => .any
  | r, .cell b1 b2 =>
      match st.cell? r with
      | some p => K.mkCell (K.joinL st p.1 b1) (K.joinL st p.2 b2)
      | none => .any

theorem joinL_sound {st : Store} (hS : st.OK) : ∀ (b : K) (r : Ref) (y : Noun),
    (y = st.val r ∨ den st b y) → den st (K.joinL st r b) y := by
  intro b
  induction b with
  | any => intro r y _; cases r <;> trivial
  | void =>
    intro r y h
    rcases h with h | h
    · cases r <;> exact h
    · exact h.elim
  | atom m =>
    intro r y h
    cases r with
    | a n =>
      simp only [K.joinL]
      cases e : (n == m) with
      | false => trivial
      | true =>
        have : n = m := by simpa using e
        subst this
        rcases h with h | h <;> exact h
    | r i => trivial
  | lit j =>
    intro r y h
    cases r with
    | a n => trivial
    | r i =>
      simp only [K.joinL]
      cases e : (i == j) with
      | false => trivial
      | true =>
        have : i = j := by simpa using e
        subst this
        rcases h with h | h <;> exact h
  | cell b1 b2 ih1 ih2 =>
    intro r y h
    have e : K.joinL st r (.cell b1 b2) = (match st.cell? r with
        | some p => K.mkCell (K.joinL st p.1 b1) (K.joinL st p.2 b2)
        | none => .any) := by cases r <;> rfl
    rw [e]
    cases hc : st.cell? r with
    | none => trivial
    | some p =>
      obtain ⟨p1, p2⟩ := p
      have hv := Store.cell?_sound hS hc
      rcases h with h | ⟨h1, t1, rfl, x1, x2⟩
      · subst h
        rw [hv]
        exact den_mkCell (ih1 p1 _ (Or.inl rfl)) (ih2 p2 _ (Or.inl rfl))
      · exact den_mkCell (ih1 p1 h1 (Or.inr x1)) (ih2 p2 t1 (Or.inr x2))

/-- What both know.  A literal of the store against a built cell is joined part by part (`K.joinL`). -/
def K.join (st : Store) : K → K → K
  | .void, b => b
  | a, .void => a
  | .cell a1 a2, .cell b1 b2 => K.mkCell (K.join st a1 b1) (K.join st a2 b2)
  | .atom n, .atom m => bif n == m then .atom n else .any
  | .lit i, .lit j => bif i == j then .lit i else .any
  | .lit i, .cell b1 b2 => K.joinL st (.r i) (.cell b1 b2)
  | .cell a1 a2, .lit j => K.joinL st (.r j) (.cell a1 a2)
  | _, _ => .any

theorem join_sound {st : Store} (hS : st.OK) : ∀ (a b : K) (y : Noun),
    (den st a y ∨ den st b y) → den st (K.join st a b) y := by
  intro a
  induction a with
  | any => intro b y _; cases b <;> first | trivial | (rename_i h; rcases h with h | h <;> first | exact h | exact h.elim | trivial)
  | void =>
    intro b y h
    rcases h with h | h
    · exact h.elim
    · cases b <;> exact h
  | atom n =>
    intro b y h
    cases b with
    | void => rcases h with h | h; exact h; exact h.elim
    | atom m =>
      simp only [K.join]
      cases e : (n == m) with
      | false => trivial
      | true =>
        have : n = m := by simpa using e
        subst this
        rcases h with h | h <;> exact h
    | _ => trivial
  | lit i =>
    intro b y h
    cases b with
    | void => rcases h with h | h; exact h; exact h.elim
    | lit j =>
      simp only [K.join]
      cases e : (i == j) with
      | false => trivial
      | true =>
        have : i = j := by simpa using e
        subst this
        rcases h with h | h <;> exact h
    | cell b1 b2 => exact joinL_sound hS (.cell b1 b2) (.r i) y h
    | _ => trivial
  | cell a1 a2 ih1 ih2 =>
    intro b y h
    cases b with
    | void => rcases h with h | h; exact h; exact h.elim
    | cell b1 b2 =>
      simp only [K.join]
      rcases h with ⟨h1, t1, rfl, x1, x2⟩ | ⟨h1, t1, rfl, x1, x2⟩
      · exact den_mkCell (ih1 b1 h1 (Or.inl x1)) (ih2 b2 t1 (Or.inl x2))
      · exact den_mkCell (ih1 b1 h1 (Or.inr x1)) (ih2 b2 t1 (Or.inr x2))
    | lit j => exact joinL_sound hS (.cell a1 a2) (.r j) y (h.elim Or.inr Or.inl)
    | _ => trivial

end Link
end Formalization

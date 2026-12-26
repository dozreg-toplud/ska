import proofs.Sound.Analysis.NommAgree
import proofs.Sound.Interpreter.MinkExec

/-!
# The checker, part 1: the noun store and knowledge of a noun

The check of a dumped analysis (`Check.lean`) never compares nouns: every noun it names is an id
of a `Store`, and two equal ids are the same noun.  A store gives, for some ids, the two parts of
the cell (`kids`), and for every id the noun (`env`); `Store.OK` says the two agree.  `mkStore`
builds one from a table of cells (a `Tr`, a binary trie by id, which the kernel reads in
logarithmic time) and a function for the ids it does not take apart: `mkStore_ok` holds of any
table, because an entry whose parts are not below its id is ignored.

`Knowledge` is what is known of a noun: nothing, an atom, a noun of the store, a cell of two knowledges,
or that there is no such noun (`void`, the product of a crash).  `fits st k y`: the noun `y` is one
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
  a table has none; a store extended with the parts of a subject (`proofs/Link/Checker/Vars.lean`) has them at the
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

/-- The lookup as a program: `0` is the root, an odd id goes left, an even one right.  This is the form that is
compiled, and the one that reads well; the proofs use `Tr.get`, which computes the same (`Tr.get_eq_getC`). -/
def Tr.getC {α : Type} : Tr α → Nat → Option α
  | .nil, _ => none
  | .node v l r, n =>
      bif n == 0 then v else bif n % 2 == 1 then l.getC (n / 2) else r.getC (n / 2 - 1)

/-- **The lookup, in the form the kernel evaluates fast**: `0` is the root, an odd id goes left, an even one right.

The generated tables are checked by the kernel evaluating the checker on them (`kernel_rfl`), and four fifths of
its steps there were lookups in a trie: the noun store and the table of rows are tries.  The usual way to write
the function (`Tr.getC` above) costs the kernel about 32 unfoldings per level: the recursion goes through an
auxiliary structure, `n == 0` goes through `BEq`, `decide` and `Nat.decEq`, `bif` through `cond` and its `match`,
`%` and `/` through their classes.  Written with the recursor of `Tr`, the recursor of `Bool` and the functions of
`Nat` that the kernel has built in for number literals (`Nat.beq`, `Nat.mod`, `Nat.div`, `Nat.sub`), a level costs
three.  Measured on a thousand lookups in the store of the table `RunTrap`, in one theorem: 1.03 s
before, 0.13 s after.

A recursor has no compiled code, so the definition is `noncomputable`; `Tr.get_eq_getC` is marked `csimp`, which
makes the compiler use `Tr.getC` wherever a definition calls `Tr.get`. -/
noncomputable def Tr.get {α : Type} (t : Tr α) : Nat → Option α :=
  Tr.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun v _ _ getL getR n =>
      Bool.rec (motive := fun _ => Option α)
        (Bool.rec (motive := fun _ => Option α) (getR (Nat.sub (Nat.div n 2) 1)) (getL (Nat.div n 2))
          (Nat.beq (Nat.mod n 2) 1))
        v (Nat.beq n 0)) t

theorem Tr.get_nil {α : Type} (n : Nat) : (Tr.nil : Tr α).get n = none := rfl

/-- `Tr.get` at a node, as the program reads. -/
theorem Tr.get_node {α : Type} (v : Option α) (l r : Tr α) (n : Nat) :
    (Tr.node v l r).get n = bif n == 0 then v else bif n % 2 == 1 then l.get (n / 2) else r.get (n / 2 - 1) := by
  have eb : ∀ a b : Nat, Nat.beq a b = (a == b) := by
    intro a b
    cases h : Nat.beq a b with
    | true => have := Nat.eq_of_beq_eq_true h; simp [this]
    | false => have := Nat.ne_of_beq_eq_false h; simp [this]
  have e : (Tr.node v l r).get n = Bool.rec (motive := fun _ => Option α)
      (Bool.rec (motive := fun _ => Option α) (r.get (Nat.sub (Nat.div n 2) 1)) (l.get (Nat.div n 2))
        (Nat.beq (Nat.mod n 2) 1))
      v (Nat.beq n 0) := rfl
  rw [e, eb n 0, eb (Nat.mod n 2) 1]
  cases (n == 0) <;> cases (Nat.mod n 2 == 1) <;> rfl

@[csimp] theorem Tr.get_eq_getC : @Tr.get = @Tr.getC := by
  funext α t
  induction t with
  | nil => funext n; rfl
  | node v l r ihl ihr =>
    funext n
    rw [Tr.get_node, ihl, ihr]
    rfl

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
          simp only [hb, Bool.cond_true]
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
        simp only [hb, Bool.cond_true]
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

inductive Knowledge where
  | any
  | void
  | atom (n : Nat)
  | lit (i : Nat)
  | cell (a b : Knowledge)
  /-- conditional: if the noun `i` of the store is a cell, the noun is in `k`; no claim otherwise -/
  | when (i : Nat) (k : Knowledge)
  deriving Repr

/-- `K` is the short name of `Knowledge` in the tables that the link scripts write (the files under
`proofs/generated/Link`), where a value such as `K.cell (K.lit 4552) k311` stands hundreds of thousands of times.
Hand-written files write `Knowledge`. -/
abbrev K := Knowledge

namespace K
export Knowledge (any void atom lit cell when)
end K

def Knowledge.ofRef : Ref → Knowledge
  | .a n => .atom n
  | .r i => .lit i

def fits (st : Store) : Knowledge → Noun → Prop
  | .any, _ => True
  | .void, _ => False
  | .atom n, y => y = A n
  | .lit i, y => y = st.env i
  | .cell a b, y => ∃ h t, y = C h t ∧ fits st a h ∧ fits st b t
  | .when i k, y => (∃ h t, st.env i = C h t) → fits st k y

theorem fits_ofRef {st : Store} {r : Ref} {y : Noun} : fits st (Knowledge.ofRef r) y ↔ y = st.val r := by
  cases r <;> exact Iff.rfl

/-- A cell of two knowledges; no noun if one part has none. -/
def Knowledge.mkCell : Knowledge → Knowledge → Knowledge
  | .void, _ => .void
  | _, .void => .void
  | a, b => .cell a b

theorem fits_mkCell {st : Store} {a b : Knowledge} {h t : Noun} (ha : fits st a h) (hb : fits st b t) :
    fits st (Knowledge.mkCell a b) (C h t) := by
  unfold Knowledge.mkCell
  split
  · exact ha
  · exact hb
  · exact ⟨h, t, rfl, ha, hb⟩

/-- A conditional knowledge in normal form: one that knows nothing is `any`, and a key the store knows to be
a cell is no condition. -/
def Knowledge.mkWhen (st : Store) (i : Nat) : Knowledge → Knowledge
  | .any => .any
  | .void => .any
  | k => bif (st.kids i).isSome then k else .when i k

theorem fits_mkWhen {st : Store} (hS : st.OK) {i : Nat} {k : Knowledge} {y : Noun}
    (h : (∃ h t, st.env i = C h t) → fits st k y) : fits st (Knowledge.mkWhen st i k) y := by
  unfold Knowledge.mkWhen
  split
  · trivial
  · trivial
  · cases hk : st.kids i with
    | none => exact h
    | some p => exact h ⟨_, _, hS.1 i p.1 p.2 hk⟩

/-- A knowledge read where the noun `i` is a cell: its conditions on `i` are met, and `i` itself is the cell
of its weak kids. -/
def Knowledge.strip (st : Store) (i : Nat) : Knowledge → Knowledge
  | .when j k => bif j == i then Knowledge.strip st i k else .when j (Knowledge.strip st i k)
  | .cell a b => .cell (Knowledge.strip st i a) (Knowledge.strip st i b)
  | .lit j => bif j == i then
      (match st.kidsW j with
       | some p => .cell (Knowledge.ofRef p.1) (Knowledge.ofRef p.2)
       | none => .lit j)
      else .lit j
  | k => k

theorem strip_sound {st : Store} (hS : st.OK) {i : Nat} (hc : ∃ h t, st.env i = C h t) :
    ∀ {k : Knowledge} {y : Noun}, fits st k y → fits st (Knowledge.strip st i k) y := by
  intro k
  induction k with
  | any => intro y h; exact h
  | void => intro y h; exact h
  | atom n => intro y h; exact h
  | lit j =>
    intro y h
    simp only [Knowledge.strip]
    cases e : (j == i) with
    | false => exact h
    | true =>
      have : j = i := by simpa using e
      subst this
      simp only [Bool.cond_true]
      cases hw : st.kidsW j with
      | none => exact h
      | some p =>
        obtain ⟨a, b, hab⟩ := hc
        obtain ⟨e1, e2⟩ := hS.2 j p.1 p.2 hw a b hab
        exact ⟨a, b, h.trans hab, fits_ofRef.mpr e1, fits_ofRef.mpr e2⟩
  | cell a b iha ihb =>
    rintro y ⟨h, t, e, h1, h2⟩
    exact ⟨h, t, e, iha h1, ihb h2⟩
  | when j k ih =>
    intro y h
    simp only [Knowledge.strip]
    cases e : (j == i) with
    | false => exact fun hj => ih (h hj)
    | true =>
      have : j = i := by simpa using e
      subst this
      exact ih (h hc)

/-- `Knowledge.mkWhen` of the stripped knowledge. -/
def Knowledge.mkWhenS (st : Store) (i : Nat) (k : Knowledge) : Knowledge := Knowledge.mkWhen st i (Knowledge.strip st i k)

theorem fits_mkWhenS {st : Store} (hS : st.OK) {i : Nat} {k : Knowledge} {y : Noun}
    (h : (∃ h t, st.env i = C h t) → fits st k y) : fits st (Knowledge.mkWhenS st i k) y :=
  fits_mkWhen hS fun hc => strip_sound hS hc (h hc)

/-- The two parts, when the knowledge says the noun is a cell. -/
def Knowledge.split (st : Store) : Knowledge → Option (Knowledge × Knowledge)
  | .cell a b => some (a, b)
  | .lit i => (st.kids i).map fun p => (Knowledge.ofRef p.1, Knowledge.ofRef p.2)
  | _ => none

theorem split_sound {st : Store} (hS : st.OK) {k a b : Knowledge} {y : Noun}
    (e : k.split st = some (a, b)) (hy : fits st k y) :
    ∃ h t, y = C h t ∧ fits st a h ∧ fits st b t := by
  cases k with
  | any => cases e
  | void => cases e
  | atom n => cases e
  | cell a' b' => cases e; exact hy
  | when j k' => cases e
  | lit i =>
    simp only [Knowledge.split] at e
    cases hk : st.kids i with
    | none => rw [hk] at e; cases e
    | some p =>
      obtain ⟨h, t⟩ := p
      rw [hk] at e
      cases e
      exact ⟨st.val h, st.val t, hy.trans (hS.1 i h t hk), fits_ofRef.mpr rfl, fits_ofRef.mpr rfl⟩

/-- The two parts, as far as known.  A literal that is not known to be a cell gives its weak kids, when the
store has them; a conditional knowledge gives conditional parts. -/
def Knowledge.parts (st : Store) : Knowledge → Knowledge × Knowledge
  | .cell a b => (a, b)
  | .lit i =>
      match st.kids i with
      | some p => (Knowledge.ofRef p.1, Knowledge.ofRef p.2)
      | none =>
        match st.kidsW i with
        | some p => (Knowledge.ofRef p.1, Knowledge.ofRef p.2)
        | none => (.any, .any)
  | .void => (.void, .void)
  | .atom _ => (.void, .void)
  | .any => (.any, .any)
  | .when i k => (Knowledge.mkWhen st i (Knowledge.parts st k).1, Knowledge.mkWhen st i (Knowledge.parts st k).2)

theorem parts_sound {st : Store} (hS : st.OK) : ∀ {k : Knowledge} {h t : Noun}, fits st k (C h t) →
    fits st (k.parts st).1 h ∧ fits st (k.parts st).2 t := by
  intro k
  induction k with
  | any => intro h t _; exact ⟨trivial, trivial⟩
  | void => intro h t hy; exact hy.elim
  | atom n => intro h t hy; cases hy
  | cell a b _ _ =>
    rintro h t ⟨h', t', e, ha, hb⟩
    cases e
    exact ⟨ha, hb⟩
  | lit i =>
    intro h t hy
    simp only [Knowledge.parts]
    cases hk : st.kids i with
    | some p =>
      have e : C h t = C (st.val p.1) (st.val p.2) := hy.trans (hS.1 i p.1 p.2 hk)
      cases e
      exact ⟨fits_ofRef.mpr rfl, fits_ofRef.mpr rfl⟩
    | none =>
      cases hw : st.kidsW i with
      | none => exact ⟨trivial, trivial⟩
      | some p =>
        obtain ⟨e1, e2⟩ := hS.2 i p.1 p.2 hw h t hy.symm
        exact ⟨fits_ofRef.mpr e1, fits_ofRef.mpr e2⟩
  | when i k ih =>
    intro h t hy
    exact ⟨fits_mkWhen hS fun hc => (ih (hy hc)).1, fits_mkWhen hS fun hc => (ih (hy hc)).2⟩

/-- The part at a path, as far as known. -/
def Knowledge.slotP (st : Store) : List Bool → Knowledge → Knowledge
  | [], k => k
  | b :: rest, k => Knowledge.slotP st rest (bif b then (k.parts st).2 else (k.parts st).1)

theorem slotP_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (k : Knowledge) (x y : Noun),
    fits st k x → slotAtPath x p = some y → fits st (Knowledge.slotP st p k) y := by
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
def Knowledge.slotD (st : Store) : List Bool → Knowledge → Option Knowledge
  | [], k => some k
  | b :: rest, k =>
      match k.split st with
      | some p => Knowledge.slotD st rest (bif b then p.2 else p.1)
      | none => none

theorem slotD_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (k r : Knowledge) (x : Noun),
    Knowledge.slotD st p k = some r → fits st k x → ∃ y, slotAtPath x p = some y ∧ fits st r y := by
  intro p
  induction p with
  | nil => intro k r x e hx; cases e; exact ⟨x, by cases x <;> rfl, hx⟩
  | cons b rest ih =>
    intro k r x e hx
    simp only [Knowledge.slotD] at e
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
def Knowledge.editP (st : Store) : List Bool → Knowledge → Knowledge → Knowledge
  | [], v, _ => v
  | b :: rest, v, k =>
      bif b then Knowledge.mkCell (k.parts st).1 (Knowledge.editP st rest v (k.parts st).2)
      else Knowledge.mkCell (Knowledge.editP st rest v (k.parts st).1) (k.parts st).2

theorem editP_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (v k : Knowledge) (w x y : Noun),
    fits st k x → fits st v w → editAtPath p w x = some y → fits st (Knowledge.editP st p v k) y := by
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
          exact fits_mkCell (ih v _ w h h' hh hw e1) ht
      | true =>
        simp only [editAtPath] at e
        cases e1 : editAtPath rest w t with
        | none => rw [e1] at e; cases e
        | some t' =>
          rw [e1] at e
          cases e
          exact fits_mkCell hh (ih v _ w t t' ht hw e1)

/-- The noun with a part replaced, when every noun of the knowledge has that part. -/
def Knowledge.editD (st : Store) : List Bool → Knowledge → Knowledge → Option Knowledge
  | [], v, _ => some v
  | b :: rest, v, k =>
      match k.split st with
      | some p =>
          bif b then (Knowledge.editD st rest v p.2).map fun r => Knowledge.mkCell p.1 r
          else (Knowledge.editD st rest v p.1).map fun r => Knowledge.mkCell r p.2
      | none => none

theorem editD_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (v k r : Knowledge) (w x : Noun),
    Knowledge.editD st p v k = some r → fits st k x → fits st v w →
      ∃ y, editAtPath p w x = some y ∧ fits st r y := by
  intro p
  induction p with
  | nil => intro v k r w x e hx hw; cases e; exact ⟨w, rfl, hw⟩
  | cons b rest ih =>
    intro v k r w x e hx hw
    simp only [Knowledge.editD] at e
    cases es : k.split st with
    | none => rw [es] at e; cases e
    | some q =>
      obtain ⟨a, c⟩ := q
      rw [es] at e
      obtain ⟨h, t, rfl, ha, hc⟩ := split_sound hS es hx
      cases b with
      | false =>
        simp only [Bool.cond_false] at e
        cases e1 : Knowledge.editD st rest v a with
        | none => rw [e1] at e; cases e
        | some r1 =>
          rw [e1] at e
          cases e
          obtain ⟨y, ey, hy⟩ := ih v a r1 w h e1 ha hw
          exact ⟨C y t, by simp [editAtPath, ey], fits_mkCell hy hc⟩
      | true =>
        simp only [Bool.cond_true] at e
        cases e1 : Knowledge.editD st rest v c with
        | none => rw [e1] at e; cases e
        | some r1 =>
          rw [e1] at e
          cases e
          obtain ⟨y, ey, hy⟩ := ih v c r1 w t e1 hc hw
          exact ⟨C h y, by simp [editAtPath, ey], fits_mkCell ha hy⟩

/-- The knowledge is exactly one noun of the store. -/
def Knowledge.isRef (st : Store) : Knowledge → Ref → Bool
  | .void, _ => true
  | .atom n, .a m => n == m
  | .lit j, .r i => j == i
  | .cell a b, .r i =>
      match st.kids i with
      | some p => a.isRef st p.1 && b.isRef st p.2
      | none => false
  | _, _ => false

theorem isRef_sound {st : Store} (hS : st.OK) : ∀ (k : Knowledge) (r : Ref) (y : Noun),
    k.isRef st r = true → fits st k y → y = st.val r := by
  intro k
  induction k with
  | any => intro r y e; cases r <;> cases e
  | void => intro r y _ hy; exact hy.elim
  | atom n =>
    intro r y e hy
    cases r with
    | a m => simp [Knowledge.isRef] at e; subst e; exact hy
    | r i => cases e
  | lit j =>
    intro r y e hy
    cases r with
    | a m => cases e
    | r i => simp [Knowledge.isRef] at e; subst e; exact hy
  | when j k' _ => intro r y e; cases r <;> cases e
  | cell a b iha ihb =>
    intro r y e hy
    cases r with
    | a m => cases e
    | r i =>
      simp only [Knowledge.isRef] at e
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
def Knowledge.le (st : Store) : Knowledge → Knowledge → Bool
  | _, .any => true
  | .void, _ => true
  | _, .void => false
  | a, .atom n => a.isRef st (.a n)
  | a, .lit i => a.isRef st (.r i)
  | a, .cell b1 b2 =>
      match a.split st with
      | some p => Knowledge.le st p.1 b1 && Knowledge.le st p.2 b2
      | none => false
  | a, .when i k => Knowledge.le st (Knowledge.strip st i a) k

theorem le_sound {st : Store} (hS : st.OK) : ∀ (b a : Knowledge) (y : Noun),
    Knowledge.le st a b = true → fits st a y → fits st b y := by
  intro b
  induction b with
  | any => intro a y _ _; trivial
  | void =>
    intro a y e hy
    cases a <;> first | exact hy.elim | (simp [Knowledge.le] at e)
  | atom n =>
    intro a y e hy
    cases a with
    | void => exact hy.elim
    | _ => exact isRef_sound hS _ (.a n) y (by simpa [Knowledge.le] using e) hy
  | lit i =>
    intro a y e hy
    cases a with
    | void => exact hy.elim
    | _ => exact isRef_sound hS _ (.r i) y (by simpa [Knowledge.le] using e) hy
  | cell b1 b2 ih1 ih2 =>
    intro a y e hy
    cases a with
    | void => exact hy.elim
    | any => simp [Knowledge.le, Knowledge.split] at e
    | atom n => simp [Knowledge.le, Knowledge.split] at e
    | when j k' => simp [Knowledge.le, Knowledge.split] at e
    | lit j =>
      simp only [Knowledge.le] at e
      cases es : (Knowledge.lit j).split st with
      | none => rw [es] at e; cases e
      | some p =>
        obtain ⟨a1, a2⟩ := p
        rw [es] at e
        simp only [Bool.and_eq_true] at e
        obtain ⟨h, t, rfl, h1, h2⟩ := split_sound hS es hy
        exact ⟨h, t, rfl, ih1 a1 h e.1 h1, ih2 a2 t e.2 h2⟩
    | cell a1 a2 =>
      simp only [Knowledge.le, Knowledge.split, Bool.and_eq_true] at e
      obtain ⟨h, t, rfl, h1, h2⟩ := hy
      exact ⟨h, t, rfl, ih1 a1 h e.1 h1, ih2 a2 t e.2 h2⟩
  | when i k ih =>
    intro a y e hy
    cases a with
    | void => exact hy.elim
    | _ => exact fun hc => ih _ y (by simpa [Knowledge.le] using e) (strip_sound hS hc hy)

/-- A noun of the store against a knowledge: what both know.  The parts of the noun are read from the store
(its strong kids), so a built cell keeps its shape against a literal.  A noun with weak kids only (a variable)
against a cell is a conditional cell: a cell if the variable is one. -/
def Knowledge.joinL (st : Store) : Ref → Knowledge → Knowledge
  | r, .void => Knowledge.ofRef r
  | _, .any => .any
  | .a n, .atom m => bif n == m then .atom m else .any
  | .r _, .atom _ => .any
  | .r i, .lit j => bif i == j then .lit j else .any
  | .a _, .lit _ => .any
  | .a _, .cell _ _ => .any
  | .r i, .cell b1 b2 =>
      match st.kids i with
      | some p => Knowledge.mkCell (Knowledge.joinL st p.1 b1) (Knowledge.joinL st p.2 b2)
      | none =>
        match st.kidsW i with
        | some p => Knowledge.mkWhenS st i (Knowledge.mkCell (Knowledge.joinL st p.1 b1) (Knowledge.joinL st p.2 b2))
        | none => .any
  | r, .when i k => Knowledge.mkWhenS st i (Knowledge.joinL st r k)

theorem joinL_sound {st : Store} (hS : st.OK) : ∀ (b : Knowledge) (r : Ref) (y : Noun),
    (y = st.val r ∨ fits st b y) → fits st (Knowledge.joinL st r b) y := by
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
      simp only [Knowledge.joinL]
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
      simp only [Knowledge.joinL]
      cases e : (i == j) with
      | false => trivial
      | true =>
        have : i = j := by simpa using e
        subst this
        rcases h with h | h <;> exact h
  | cell b1 b2 ih1 ih2 =>
    intro r y h
    cases r with
    | a n => trivial
    | r i =>
      simp only [Knowledge.joinL]
      cases hk : st.kids i with
      | some p =>
        have hv : st.env i = C (st.val p.1) (st.val p.2) := hS.1 i p.1 p.2 hk
        rcases h with h | ⟨h1, t1, rfl, x1, x2⟩
        · have hy : y = C (st.val p.1) (st.val p.2) := h.trans hv
          subst hy
          exact fits_mkCell (ih1 p.1 _ (Or.inl rfl)) (ih2 p.2 _ (Or.inl rfl))
        · exact fits_mkCell (ih1 p.1 h1 (Or.inr x1)) (ih2 p.2 t1 (Or.inr x2))
      | none =>
        cases hw : st.kidsW i with
        | none => trivial
        | some p =>
          refine fits_mkWhenS hS fun hcell => ?_
          obtain ⟨a, b, hab⟩ := hcell
          obtain ⟨e1, e2⟩ := hS.2 i p.1 p.2 hw a b hab
          rcases h with h | ⟨h1, t1, rfl, x1, x2⟩
          · have hy : y = C a b := h.trans hab
            subst hy
            exact fits_mkCell (ih1 p.1 _ (Or.inl e1)) (ih2 p.2 _ (Or.inl e2))
          · exact fits_mkCell (ih1 p.1 h1 (Or.inr x1)) (ih2 p.2 t1 (Or.inr x2))
  | when i k ih =>
    intro r y h
    have e : Knowledge.joinL st r (.when i k) = Knowledge.mkWhenS st i (Knowledge.joinL st r k) := by cases r <;> rfl
    rw [e]
    exact fits_mkWhenS hS fun hc => ih r y (h.imp id fun hw => hw hc)

/-- What both know.  A literal of the store against a built cell is joined part by part (`Knowledge.joinL`); a
conditional knowledge against another gives a conditional one (`Knowledge.mkWhenS`). -/
def Knowledge.join (st : Store) : Knowledge → Knowledge → Knowledge
  | .void, b => b
  | .any, _ => .any
  | .atom n, b => Knowledge.joinL st (.a n) b
  | .lit i, b => Knowledge.joinL st (.r i) b
  | .when i k, b =>
      match b with
      | .void => .when i k
      | _ => Knowledge.mkWhenS st i (Knowledge.join st k b)
  | .cell a1 a2, b =>
      match b with
      | .void => .cell a1 a2
      | .cell b1 b2 => Knowledge.mkCell (Knowledge.join st a1 b1) (Knowledge.join st a2 b2)
      | .lit j => Knowledge.joinL st (.r j) (.cell a1 a2)
      | .when i k =>
          (match k.split st with
           | some p => Knowledge.mkWhenS st i (Knowledge.mkCell (Knowledge.join st a1 p.1) (Knowledge.join st a2 p.2))
           | none => .any)
      | _ => .any

theorem join_sound {st : Store} (hS : st.OK) : ∀ (a b : Knowledge) (y : Noun),
    (fits st a y ∨ fits st b y) → fits st (Knowledge.join st a b) y := by
  intro a
  induction a with
  | any => intro b y _; trivial
  | void =>
    intro b y h
    rcases h with h | h
    · exact h.elim
    · exact h
  | atom n => intro b y h; exact joinL_sound hS b (.a n) y h
  | lit i => intro b y h; exact joinL_sound hS b (.r i) y h
  | when i k ih =>
    intro b y h
    have hgen : fits st (Knowledge.mkWhenS st i (Knowledge.join st k b)) y :=
      fits_mkWhenS hS fun hc => ih b y (h.imp (fun hw => hw hc) id)
    cases b with
    | void => rcases h with h | h; exact h; exact h.elim
    | any => exact hgen
    | atom m => exact hgen
    | lit j => exact hgen
    | cell b1 b2 => exact hgen
    | when j k' => exact hgen
  | cell a1 a2 ih1 ih2 =>
    intro b y h
    cases b with
    | void => rcases h with h | h; exact h; exact h.elim
    | any => trivial
    | atom m => trivial
    | cell b1 b2 =>
      simp only [Knowledge.join]
      rcases h with ⟨h1, t1, rfl, x1, x2⟩ | ⟨h1, t1, rfl, x1, x2⟩
      · exact fits_mkCell (ih1 b1 h1 (Or.inl x1)) (ih2 b2 t1 (Or.inl x2))
      · exact fits_mkCell (ih1 b1 h1 (Or.inr x1)) (ih2 b2 t1 (Or.inr x2))
    | lit j => exact joinL_sound hS (.cell a1 a2) (.r j) y (h.elim Or.inr Or.inl)
    | when j k' =>
      simp only [Knowledge.join]
      cases hk : k'.split st with
      | none => trivial
      | some p =>
        refine fits_mkWhenS hS fun hc => ?_
        rcases h with ⟨h1, t1, rfl, x1, x2⟩ | hw
        · exact fits_mkCell (ih1 p.1 h1 (Or.inl x1)) (ih2 p.2 t1 (Or.inl x2))
        · obtain ⟨h1, t1, rfl, x1, x2⟩ := split_sound hS hk (hw hc)
          exact fits_mkCell (ih1 p.1 h1 (Or.inr x1)) (ih2 p.2 t1 (Or.inr x2))

/-! ## A part that is a cell -/

/-- The knowledge says the noun is a cell. -/
def Knowledge.isCell (st : Store) : Knowledge → Bool
  | .cell _ _ => true
  | .lit i => (st.kids i).isSome
  | _ => false

theorem isCell_sound {st : Store} (hS : st.OK) {k : Knowledge} {y : Noun} (h : k.isCell st = true)
    (hy : fits st k y) : ∃ a b, y = C a b := by
  cases k with
  | cell a b => obtain ⟨h1, t1, e, _, _⟩ := hy; exact ⟨h1, t1, e⟩
  | lit i =>
    simp only [Knowledge.isCell] at h
    cases hk : st.kids i with
    | none => rw [hk] at h; cases h
    | some p => exact ⟨_, _, hy.trans (hS.1 i p.1 p.2 hk)⟩
  | _ => cases h

/-- Every noun of the knowledge has a cell at the path. -/
def Knowledge.cellAt (st : Store) (p : List Bool) (k : Knowledge) : Bool :=
  match Knowledge.slotD st p k with
  | some d => d.isCell st
  | none => false

theorem cellAt_sound {st : Store} (hS : st.OK) {p : List Bool} {k : Knowledge} {x : Noun}
    (h : Knowledge.cellAt st p k = true) (hx : fits st k x) : ∃ a b, slotAtPath x p = some (C a b) := by
  unfold Knowledge.cellAt at h
  cases hd : Knowledge.slotD st p k with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    obtain ⟨y, hy, hdy⟩ := slotD_sound hS p k d x hd hx
    obtain ⟨a, b, rfl⟩ := isCell_sound hS h hdy
    exact ⟨a, b, hy⟩

/-- The noun whose being a cell a knowledge may hang on: a literal, or the key of a condition. -/
def Knowledge.keyOf : Knowledge → Option Nat
  | .lit m => some m
  | .when m _ => some m
  | _ => none

def Knowledge.isVoid : Knowledge → Bool
  | .void => true
  | _ => false

end Link
end Formalization

import lemmas.Hoon.Canon
import lemmas.Total.ColRank
import lemmas.Total.PesShape
import lemmas.Total.ShapeRun
import lemmas.Run.Model.Ska.CompCall

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The algebra under the way-sum (track FIN, run twelve)

Two facts that "related by blocks => `WaySum`" stands on.

1. **A set of the model is read through its canonical list alone.**  `LS` is a raw list; `HoonSet.toList` of it is
   `canonKeys`, the keys of the canonical treap.  Two lists with the same members have the same `canonKeys`
   (`canonKeys_ext`, from `preorder_ext`: a treap is fixed by its pairs).  So "the same set" is `toList a = toList b`
   (`toList_ext`), which is what the Hoon's `=` of two sets is.
2. **`+uni-need-ord`**: commutative on every shape (`uniOrd_comm`); and for two shapes that are APART (nowhere do
   both need something: `Apart`) and normal (`NormO`), `uniOrd x (uniOrd u c) = uniOrd (uniOrd x u) c` for EVERY
   `c` (`uniOrd_assoc_apart`).  In general `uniOrd` is NOT associative once a `%lax` is among the three
   (`[%lax this none]`, `[%pair none q]`, `this`); the pieces that `+soft-into` makes of one soft entry are apart,
   and that is all the way-sum needs.  Executed first: `fin/r12/Alg1.lean` (0 false of 309,750 with `x`, `u` normal
   and apart and `c` any shape of depth two; false without the normal form of `x`, `u`).
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler Formalization.Hoon
open Formalization.SkaModel.Total

/-! ## Sets -/

theorem tset_keys_ext (m1 m2 : TSet) (h : ∀ k, TreapMap.get m1 k = TreapMap.get m2 k) : m1.keys = m2.keys := by
  let f : Unit → Noun := fun _ => A 0
  have hg : ∀ (m : TSet) (k v : Noun), Get (m.1.toNoun f) k v ↔ ∃ k', k = A k' ∧ v = A 0 ∧ TreapMap.get m k' = some () := by
    intro m k v
    have h1 := mem_preorder (m.2 f) (C k v)
    rw [Tr.preorder_toNoun] at h1
    constructor
    · intro hG
      have h2 := h1.2 ⟨k, v, rfl, hG⟩
      obtain ⟨⟨k', u⟩, hm, he⟩ := List.mem_map.1 h2
      simp only [Tr.pairNoun, C, Noun.cell.injEq] at he
      exact ⟨k', he.1.symm, he.2.symm, (TreapMap.mem_rap m k' u).1 hm⟩
    · rintro ⟨k', rfl, rfl, hk⟩
      have hm : (k', ()) ∈ m.1.pre := (TreapMap.mem_rap m k' ()).2 hk
      have h2 : C (A k') (A 0) ∈ (m.1.pre).map (Tr.pairNoun f) := List.mem_map.2 ⟨(k', ()), hm, rfl⟩
      obtain ⟨k2, v2, e, hG⟩ := h1.1 h2
      simp only [C, Noun.cell.injEq] at e
      rw [e.1, e.2]; exact hG
  have he := preorder_ext (m1.2 f) (m2.2 f) (fun k v => by
    rw [hg m1, hg m2]
    constructor
    · rintro ⟨k', a, b, c⟩; exact ⟨k', a, b, by rw [← h]; exact c⟩
    · rintro ⟨k', a, b, c⟩; exact ⟨k', a, b, by rw [h]; exact c⟩)
  rw [Tr.preorder_toNoun, Tr.preorder_toNoun] at he
  have inj : ∀ (l1 l2 : List (Nat × Unit)), l1.map (Tr.pairNoun f) = l2.map (Tr.pairNoun f) → l1 = l2 := by
    intro l1
    induction l1 with
    | nil => intro l2 e; cases l2 with
      | nil => rfl
      | cons _ _ => cases e
    | cons x r ih => intro l2 e; cases l2 with
      | nil => cases e
      | cons y r2 =>
        simp only [List.map_cons, List.cons.injEq] at e
        have e1 : x = y := by
          have := e.1
          simp only [Tr.pairNoun, C, A, Noun.cell.injEq, Noun.atom.injEq] at this
          exact Prod.ext this.1 rfl
        rw [e1, ih r2 e.2]
  have hp := inj _ _ he
  show (TreapMap.rap m1).map Prod.fst = (TreapMap.rap m2).map Prod.fst
  unfold TreapMap.rap
  rw [hp]

/-- **Two lists with the same members have the same canonical list.** -/
theorem canonKeys_ext {l l' : List Nat} (h : ∀ y, y ∈ l ↔ y ∈ l') : canonKeys l = canonKeys l' := by
  unfold canonKeys
  apply tset_keys_ext
  intro k
  have a := TSet.mem_keys (TSet.ofList l) k
  have b := TSet.mem_keys (TSet.ofList l') k
  have a' := mem_canonKeys l k
  have b' := mem_canonKeys l' k
  unfold canonKeys at a' b'
  have e : TreapMap.get (TSet.ofList l) k = some () ↔ TreapMap.get (TSet.ofList l') k = some () := by
    rw [← a, ← b, a', b']; exact h k
  cases h1 : TreapMap.get (TSet.ofList l) k <;> cases h2 : TreapMap.get (TSet.ofList l') k
  · rfl
  · exact absurd (e.2 h2) (by rw [h1]; simp)
  · exact absurd (e.1 h1) (by rw [h2]; simp)
  · rfl

/-- Two sets of the model with the same members. -/
def SetEq (a b : LS) : Prop := ∀ y, y ∈ HoonSet.toList a ↔ y ∈ HoonSet.toList b

/-- **The same members, the same list**: `+rep:in` visits two equal sets in one order. -/
theorem toList_ext {a b : LS} (h : SetEq a b) : HoonSet.toList a = HoonSet.toList b := by
  show TSet.keys a.t = TSet.keys b.t
  apply tset_keys_ext
  intro k
  have e : TreapMap.get a.t k = some () ↔ TreapMap.get b.t k = some () := by
    rw [← TSet.mem_keys, ← TSet.mem_keys]; exact h k
  cases h1 : TreapMap.get a.t k <;> cases h2 : TreapMap.get b.t k
  · rfl
  · exact absurd (e.2 h2) (by rw [h1]; simp)
  · exact absurd (e.1 h1) (by rw [h2]; simp)
  · rfl

theorem SetEq.of_toList {a b : LS} (h : HoonSet.toList a = HoonSet.toList b) : SetEq a b := fun y => by rw [h]

theorem SetEq.rfl' (a : LS) : SetEq a a := fun _ => Iff.rfl
theorem SetEq.symm {a b : LS} (h : SetEq a b) : SetEq b a := fun y => (h y).symm
theorem SetEq.trans {a b c : LS} (h : SetEq a b) (h' : SetEq b c) : SetEq a c := fun y => (h y).trans (h' y)

theorem SetEq.uni {a a' b b' : LS} (h : SetEq a a') (h' : SetEq b b') :
    SetEq (HoonSet.uni a b) (HoonSet.uni a' b') := fun y => by
  rw [HoonSet.mem_uni, HoonSet.mem_uni, h y, h' y]

/-! ## `+uni-need-ord` -/

/-- **`+uni-need-ord` is commutative**, on every shape (a `%lax` included). -/
theorem uniOrd_comm (a : NeedOrd) : ∀ b, uniOrd a b = uniOrd b a := by
  induction a with
  | none => intro b; rw [uni_none_l, uni_none_r]
  | this =>
    intro b
    cases b with
    | none => rw [uni_none_l, uni_none_r]
    | this => rfl
    | pair p q => rw [uni_this_pair, uni_pair_this]
    | both h t => rw [uni_this_both, uni_both_this]
    | lax h t => rw [uni_this_lax, uni_lax_this]
  | pair p q ihp ihq =>
    intro b
    cases b with
    | none => rw [uni_none_l, uni_none_r]
    | this => rw [uni_this_pair, uni_pair_this]
    | pair p' q' =>
      by_cases e : NeedOrd.pair p q = NeedOrd.pair p' q'
      · rw [e]
      · rw [uni_pair_pair e, uni_pair_pair (Ne.symm e), ihp, ihq]
    | both h t => rw [uni_pair_both, uni_both_pair, ihp, ihq]
    | lax h t => rw [uni_pair_lax, uni_lax_pair]
  | both h t ihh iht =>
    intro b
    cases b with
    | none => rw [uni_none_l, uni_none_r]
    | this => rw [uni_this_both, uni_both_this]
    | pair p q => rw [uni_pair_both, uni_both_pair, ihh, iht]
    | both h' t' =>
      by_cases e : NeedOrd.both h t = NeedOrd.both h' t'
      · rw [e]
      · rw [uni_both_both e, uni_both_both (Ne.symm e), ihh, iht]
    | lax p q => rw [uni_both_lax, uni_lax_both]
  | lax h t ihh iht =>
    intro b
    cases b with
    | none => rw [uni_none_l, uni_none_r]
    | this => rw [uni_this_lax, uni_lax_this]
    | pair p q => rw [uni_pair_lax, uni_lax_pair]
    | both h' t' => rw [uni_both_lax, uni_lax_both]
    | lax h' t' =>
      by_cases e : NeedOrd.lax h t = NeedOrd.lax h' t'
      · rw [e]
      · rw [uni_lax_lax e, uni_lax_lax (Ne.symm e), ihh, iht]

/-- Two shapes that nowhere both need something: a `%none` against anything, two cells apart by halves. -/
def Apart : NeedOrd → NeedOrd → Prop
  | NeedOrd.none, _ => True
  | _, NeedOrd.none => True
  | NeedOrd.pair p q, NeedOrd.pair p' q' => Apart p p' ∧ Apart q q'
  | _, _ => False

theorem Apart.none_l (b : NeedOrd) : Apart NeedOrd.none b := by cases b <;> simp [Apart]
theorem Apart.none_r (a : NeedOrd) : Apart a NeedOrd.none := by cases a <;> simp [Apart]

theorem Apart.symm : ∀ {a b : NeedOrd}, Apart a b → Apart b a
  | NeedOrd.none, b, _ => Apart.none_r b
  | NeedOrd.this, NeedOrd.none, _ => Apart.none_l _
  | NeedOrd.pair _ _, NeedOrd.none, _ => Apart.none_l _
  | NeedOrd.both _ _, NeedOrd.none, _ => Apart.none_l _
  | NeedOrd.lax _ _, NeedOrd.none, _ => Apart.none_l _
  | NeedOrd.pair p q, NeedOrd.pair p' q', h => by
    simp only [Apart] at h ⊢
    exact ⟨Apart.symm h.1, Apart.symm h.2⟩
  | NeedOrd.this, NeedOrd.this, h => by simp [Apart] at h
  | NeedOrd.this, NeedOrd.pair _ _, h => by simp [Apart] at h
  | NeedOrd.this, NeedOrd.both _ _, h => by simp [Apart] at h
  | NeedOrd.this, NeedOrd.lax _ _, h => by simp [Apart] at h
  | NeedOrd.pair _ _, NeedOrd.this, h => by simp [Apart] at h
  | NeedOrd.pair _ _, NeedOrd.both _ _, h => by simp [Apart] at h
  | NeedOrd.pair _ _, NeedOrd.lax _ _, h => by simp [Apart] at h
  | NeedOrd.both _ _, NeedOrd.this, h => by simp [Apart] at h
  | NeedOrd.both _ _, NeedOrd.pair _ _, h => by simp [Apart] at h
  | NeedOrd.both _ _, NeedOrd.both _ _, h => by simp [Apart] at h
  | NeedOrd.both _ _, NeedOrd.lax _ _, h => by simp [Apart] at h
  | NeedOrd.lax _ _, NeedOrd.this, h => by simp [Apart] at h
  | NeedOrd.lax _ _, NeedOrd.pair _ _, h => by simp [Apart] at h
  | NeedOrd.lax _ _, NeedOrd.both _ _, h => by simp [Apart] at h
  | NeedOrd.lax _ _, NeedOrd.lax _ _, h => by simp [Apart] at h

/-- The cases of two shapes apart. -/
theorem Apart.cases {a b : NeedOrd} (h : Apart a b) :
    a = NeedOrd.none ∨ b = NeedOrd.none ∨
      ∃ p q p' q', a = NeedOrd.pair p q ∧ b = NeedOrd.pair p' q' ∧ Apart p p' ∧ Apart q q' := by
  cases a <;> cases b <;> simp only [Apart] at h <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact h.elim
    | exact Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩)

theorem uni_eq_none {a b : NeedOrd} (ha : NormO a) (hb : NormO b) (h : uniOrd a b = NeedOrd.none) :
    a = NeedOrd.none ∧ b = NeedOrd.none := by
  by_cases e : a = NeedOrd.none
  · subst e; rw [uni_none_l] at h; exact ⟨rfl, h⟩
  · exact absurd h (uniOrd_ne_none ha hb e)

/-- Two normal cells: `+uni-need-ord` is the cell of the unions of the halves (also when they are one shape). -/
theorem uni_pair_pair' {p q p' q' : NeedOrd} (hn : ¬(p = NeedOrd.none ∧ q = NeedOrd.none)) :
    uniOrd (NeedOrd.pair p q) (NeedOrd.pair p' q') = consOrd (uniOrd p p') (uniOrd q q') := by
  by_cases e : NeedOrd.pair p q = NeedOrd.pair p' q'
  · injection e with e1 e2
    subst e1; subst e2
    rw [uni_same, uni_same, uni_same, cons_pair_of hn]
  · exact uni_pair_pair e

/-- The union of two normal shapes apart: a cell of the unions where both are cells. -/
theorem uni_apart_pair {p q p' q' : NeedOrd} (hx : NormO (NeedOrd.pair p q)) (hu : NormO (NeedOrd.pair p' q')) :
    uniOrd (NeedOrd.pair p q) (NeedOrd.pair p' q') = NeedOrd.pair (uniOrd p p') (uniOrd q q') ∧
      ¬(uniOrd p p' = NeedOrd.none ∧ uniOrd q q' = NeedOrd.none) := by
  have hx' := hx; have hu' := hu
  simp only [NormO] at hx' hu'
  have hne : ¬(uniOrd p p' = NeedOrd.none ∧ uniOrd q q' = NeedOrd.none) := fun ⟨a, b⟩ =>
    hx'.1 ⟨(uni_eq_none hx'.2.1 hu'.2.1 a).1, (uni_eq_none hx'.2.2 hu'.2.2 b).1⟩
  exact ⟨by rw [uni_pair_pair' hx'.1, cons_pair_of hne], hne⟩

/-- A PIECE: a normal shape with no `%lax` (what `+soft-into` and `+soft-split` make of the need of a callee). -/
def Pc : NeedOrd → Prop
  | NeedOrd.pair p q => ¬(p = NeedOrd.none ∧ q = NeedOrd.none) ∧ Pc p ∧ Pc q
  | NeedOrd.both h t => Pc h ∧ Pc t
  | NeedOrd.lax _ _ => False
  | _ => True

theorem Pc.norm : ∀ {x : NeedOrd}, Pc x → NormO x
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, _ => trivial
  | NeedOrd.pair _ _, h => ⟨h.1, Pc.norm h.2.1, Pc.norm h.2.2⟩
  | NeedOrd.both _ _, h => ⟨Pc.norm h.1, Pc.norm h.2⟩
  | NeedOrd.lax _ _, h => h.elim

theorem uniBoth_ne_none (x y : NeedOrd) : uniBoth x y ≠ NeedOrd.none := by
  unfold uniBoth; split <;> simp

/-- A piece united with ANY shape is `%none` only if the piece is. -/
theorem uni_none_of : ∀ {x : NeedOrd} (a : NeedOrd), Pc x → uniOrd x a = NeedOrd.none → x = NeedOrd.none := by
  intro x
  induction x with
  | none => intro _ _ _; rfl
  | this =>
    intro a _ h
    cases a with
    | none => rw [uni_none_r] at h; exact h
    | this => rw [uni_same] at h; exact h
    | pair p q => rw [uni_this_pair] at h; cases h
    | both p q => rw [uni_this_both] at h; cases h
    | lax p q => rw [uni_this_lax] at h; cases h
  | both s t _ _ =>
    intro a _ h
    cases a with
    | none => rw [uni_none_r] at h; exact h
    | this => rw [uni_both_this] at h; cases h
    | pair p q => rw [uni_both_pair] at h; exact absurd h (uniBoth_ne_none _ _)
    | both p q =>
      by_cases e : NeedOrd.both s t = NeedOrd.both p q
      · rw [e, uni_same] at h; cases h
      · rw [uni_both_both e] at h; exact absurd h (uniBoth_ne_none _ _)
    | lax p q => rw [uni_both_lax] at h; cases h
  | lax s t _ _ => intro a hx _; exact hx.elim
  | pair p q ihp ihq =>
    intro a hx h
    have hx' := hx
    simp only [Pc] at hx'
    cases a with
    | none => rw [uni_none_r] at h; exact h
    | this => rw [uni_pair_this] at h; cases h
    | pair a1 a2 =>
      rw [uni_pair_pair' hx'.1] at h
      have := consOrd_none h
      exact absurd ⟨ihp a1 hx'.2.1 this.1, ihq a2 hx'.2.2 this.2⟩ hx'.1
    | both a1 a2 => rw [uni_pair_both] at h; exact absurd h (uniBoth_ne_none _ _)
    | lax a1 a2 =>
      rw [uni_pair_lax] at h
      have := consOrd_none h
      rw [uniOrd_comm a1 p, uniOrd_comm a2 q] at this
      exact absurd ⟨ihp a1 hx'.2.1 this.1, ihq a2 hx'.2.2 this.2⟩ hx'.1

/-- **`+uni-need-ord` is associative at two pieces apart**, whatever the third shape is. -/
theorem uniOrd_assoc_apart : ∀ (x u : NeedOrd), Apart x u → Pc x → Pc u →
    ∀ c, uniOrd x (uniOrd u c) = uniOrd (uniOrd x u) c := by
  intro x
  induction x with
  | none => intro u _ _ _ c; rw [uni_none_l, uni_none_l]
  | this =>
    intro u h _ _ c
    rcases h.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l, uni_none_r]
    · cases e
  | both a b _ _ =>
    intro u h _ _ c
    rcases h.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l, uni_none_r]
    · cases e
  | lax a b _ _ =>
    intro u h _ _ c
    rcases h.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l, uni_none_r]
    · cases e
  | pair p q ihp ihq =>
    intro u h hx hu c
    rcases h.cases with e | e | ⟨p0, q0, p', q', e, e', hp, hq⟩
    · cases e
    · subst e; rw [uni_none_l, uni_none_r]
    · injection e with e1 e2
      subst e1; subst e2; subst e'
      have hx' := hx; have hu' := hu
      simp only [Pc] at hx' hu'
      obtain ⟨hxu, hne⟩ := uni_apart_pair hx.norm hu.norm
      have ip := ihp p' hp hx'.2.1 hu'.2.1
      have iq := ihq q' hq hx'.2.2 hu'.2.2
      have hnc : ∀ a b, ¬(uniOrd p' a = NeedOrd.none ∧ uniOrd q' b = NeedOrd.none) := fun a b ⟨e1, e2⟩ =>
        hu'.1 ⟨uni_none_of a hu'.2.1 e1, uni_none_of b hu'.2.2 e2⟩
      cases c with
      | none => rw [uni_none_r, uni_none_r]
      | this =>
        rw [hxu, uni_pair_this, uni_pair_this, uni_pair_both, uniBoth_of hne]
      | pair a b =>
        rw [hxu, uni_pair_pair' hu'.1, cons_pair_of (hnc a b), uni_pair_pair' hx'.1, uni_pair_pair' hne, ip, iq]
      | both a b =>
        rw [hxu, uni_pair_both, uniBoth_of (hnc a b), uni_pair_both, uni_pair_both, ip, iq]
      | lax a b =>
        rw [hxu, uni_pair_lax, uni_pair_lax, uniOrd_comm a p', uniOrd_comm b q', cons_pair_of (hnc a b),
          uni_pair_pair' hx'.1, ip, iq, uniOrd_comm a, uniOrd_comm b]

/-- The union of two pieces apart is a piece. -/
theorem pc_uni : ∀ (x u : NeedOrd), Apart x u → Pc x → Pc u → Pc (uniOrd x u) := by
  intro x
  induction x with
  | none => intro u _ _ hu; rw [uni_none_l]; exact hu
  | this =>
    intro u h hx _
    rcases h.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_r]; exact hx
    · cases e
  | both a b _ _ =>
    intro u h hx _
    rcases h.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_r]; exact hx
    · cases e
  | lax a b _ _ => intro u _ hx _; exact hx.elim
  | pair p q ihp ihq =>
    intro u h hx hu
    rcases h.cases with e | e | ⟨p0, q0, p', q', e, e', hp, hq⟩
    · cases e
    · subst e; rw [uni_none_r]; exact hx
    · injection e with e1 e2
      subst e1; subst e2; subst e'
      have hx' := hx; have hu' := hu
      simp only [Pc] at hx' hu'
      obtain ⟨hxu, hne⟩ := uni_apart_pair hx.norm hu.norm
      rw [hxu]
      exact ⟨hne, ihp p' hp hx'.2.1 hu'.2.1, ihq q' hq hx'.2.2 hu'.2.2⟩

/-- A shape apart from two pieces apart is apart from their union. -/
theorem apart_uni : ∀ (y x u : NeedOrd), Apart y x → Apart y u → Apart x u → Pc x → Pc u → Apart y (uniOrd x u) := by
  intro y
  induction y with
  | none => intro x u _ _ _ _ _; exact Apart.none_l _
  | this =>
    intro x u h1 h2 _ _ _
    rcases h1.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l]; exact h2
    · cases e
  | both a b _ _ =>
    intro x u h1 h2 _ _ _
    rcases h1.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l]; exact h2
    · cases e
  | lax a b _ _ =>
    intro x u h1 h2 _ _ _
    rcases h1.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l]; exact h2
    · cases e
  | pair y1 y2 ih1 ih2 =>
    intro x u h1 h2 h3 hx hu
    rcases h1.cases with e | e | ⟨a0, b0, p, q, e, e', hp, hq⟩
    · cases e
    · subst e; rw [uni_none_l]; exact h2
    · injection e with e1 e2
      subst e1; subst e2; subst e'
      rcases h2.cases with e | e | ⟨a0, b0, p', q', e, e', hp', hq'⟩
      · cases e
      · subst e; rw [uni_none_r]; exact h1
      · injection e with e1 e2
        subst e1; subst e2; subst e'
        have hx' := hx; have hu' := hu
        simp only [Pc] at hx' hu'
        have h3' := h3
        simp only [Apart] at h3'
        rw [(uni_apart_pair hx.norm hu.norm).1]
        exact ⟨ih1 p p' hp hp' h3'.1 hx'.2.1 hu'.2.1, ih2 q q' hq hq' h3'.2 hx'.2.2 hu'.2.2⟩

/-! ## A block of pieces acts as its union -/

/-- The union of a block of shapes, as `+ways-to-inter1` unites the entries of one way (newest on the left). -/
def blkU (l : List NeedOrd) : NeedOrd := l.foldl (fun a x => uniOrd x a) NeedOrd.none

/-- A block of pieces, pairwise apart. -/
def Pieces (l : List NeedOrd) : Prop := (∀ x ∈ l, Pc x) ∧ l.Pairwise Apart

theorem fold_apart : ∀ (l : List NeedOrd) (u : NeedOrd), Pieces l → Pc u → (∀ x ∈ l, Apart x u) →
    ∀ acc, l.foldl (fun a x => uniOrd x a) (uniOrd u acc) = uniOrd (l.foldl (fun a x => uniOrd x a) u) acc := by
  intro l
  induction l with
  | nil => intro u _ _ _ acc; rfl
  | cons x r ih =>
    intro u hp hu ha acc
    have hxr := List.pairwise_cons.1 hp.2
    have hpx : Pc x := hp.1 x (by simp)
    have hax : Apart x u := ha x (by simp)
    simp only [List.foldl_cons]
    rw [uniOrd_assoc_apart x u hax hpx hu acc]
    exact ih (uniOrd x u) ⟨fun y hy => hp.1 y (by simp [hy]), hxr.2⟩ (pc_uni x u hax hpx hu)
      (fun y hy => apart_uni y x u (Apart.symm (hxr.1 y hy)) (ha y (by simp [hy])) hax hpx hu) acc

/-- **A block of pieces acts on every accumulator as its union does.** -/
theorem blk_acts {l : List NeedOrd} (h : Pieces l) (acc : NeedOrd) :
    l.foldl (fun a x => uniOrd x a) acc = uniOrd (blkU l) acc := by
  have := fold_apart l NeedOrd.none h trivial (fun x _ => Apart.none_r x) acc
  rw [uni_none_l] at this
  exact this

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms canonKeys_ext
open Formalization.SkaModel.RunSpec.Drv in
#print axioms uniOrd_comm
open Formalization.SkaModel.RunSpec.Drv in
#print axioms uniOrd_assoc_apart
open Formalization.SkaModel.RunSpec.Drv in
#print axioms blk_acts

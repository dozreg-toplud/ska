import lemmas.Link.Lib.In
import lemmas.Run.Model.Ska.CompCall

/-!
# The look set of the walk IS the pill's `(set @)` (track SET, run one, 2026-12-23: an EXPERIMENT)

`LS` (`lemmas/Run/Model/Ska/CompCall.lean`), the one instance of `HoonSet` the whole proof runs the model at, is on
this branch the computable canonical treap `Compiler.TSet` (the set twin of `TM`), and its `HoonSet.toNoun` is the
set noun of that tree (`TSet.nodeNoun`: `[n l r]` at a node).  This file states that the noun is the pill's:

* `ls_isSet`: it is a set of the pill (`IsSet mugF`: the invariant of `+apt:in` with the pill's `+mug`);
* `ls_has`, `ls_hasIn`: its members are the members of `toList`, and `+has:in` (the model `hasInF`) decides them;
* `ls_putIn`: `+put:in` (the model `putInF`) on the noun of `s` is the noun of `HoonSet.put s x`;
* `ls_preorder`: the pre-order of the noun (the order of `~(rep in s)`) is `toList s`;
* `ls_tapList`, `ls_tapIn_l2`, `ls_looks_tap`: `~(tap in s)` and `+looks`, the twins of track LIB's `cs_tapList`,
  `tapIn_l2`, `looks_tap`;
* `ls_ext`: two look sets with the same members are EQUAL (a treap is fixed by its members);
* **`ls_toNoun_cs`**, `ls_toList_cs`: a look set and a `CSet` (track LIB's noncomputable set of the theorems,
  `lemmas/Link/Lib/CSet.lean`) with the same members have ONE noun and ONE list.  So every statement proved at
  `CSet` about the noun of a set holds at `LS`; `lsToCS` gives the `CSet` of a look set.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.Ana Compiler

/-- The set noun of a tree, read as a map, is the map noun of the tree with `~` under every key. -/
theorem toMap_nodeNoun : ∀ t : Compiler.Tr Unit, toMap (TSet.nodeNoun t) = t.toNoun (fun _ => A 0)
  | Compiler.Tr.nil => rfl
  | Compiler.Tr.node k v l r => by
    show toMap (C (A k) (C (TSet.nodeNoun l) (TSet.nodeNoun r))) = _
    rw [toMap_node, toMap_nodeNoun l, toMap_nodeNoun r]
    rfl

theorem nodeNoun_inj : ∀ a b : Compiler.Tr Unit, TSet.nodeNoun a = TSet.nodeNoun b → a = b
  | Compiler.Tr.nil, Compiler.Tr.nil, _ => rfl
  | Compiler.Tr.nil, Compiler.Tr.node _ _ _ _, h => by simp [TSet.nodeNoun] at h
  | Compiler.Tr.node _ _ _ _, Compiler.Tr.nil, h => by simp [TSet.nodeNoun] at h
  | Compiler.Tr.node k () l r, Compiler.Tr.node k' () l' r', h => by
    simp only [TSet.nodeNoun, Noun.cell.injEq, Noun.atom.injEq] at h
    obtain ⟨rfl, hl, hr⟩ := h
    rw [nodeNoun_inj l l' hl, nodeNoun_inj r r' hr]

theorem nodeNoun_preorder : ∀ t : Compiler.Tr Unit, preorder (TSet.nodeNoun t) = (t.pre.map Prod.fst).map A
  | Compiler.Tr.nil => rfl
  | Compiler.Tr.node k v l r => by
    show preorder (C (A k) (C (TSet.nodeNoun l) (TSet.nodeNoun r))) = _
    simp [preorder, Compiler.Tr.pre, nodeNoun_preorder l, nodeNoun_preorder r]

theorem nodeNoun_tapList : ∀ t : Compiler.Tr Unit, tapList (TSet.nodeNoun t) = (t.tapL.map Prod.fst).map A
  | Compiler.Tr.nil => rfl
  | Compiler.Tr.node k v l r => by
    show tapList (C (A k) (C (TSet.nodeNoun l) (TSet.nodeNoun r))) = _
    simp [tapList, Compiler.Tr.tapL, nodeNoun_tapList l, nodeNoun_tapList r]

theorem map_A_inj : ∀ l1 l2 : List Nat, l1.map A = l2.map A → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq, Noun.atom.injEq] at h
    rw [h.1, map_A_inj l1 l2 h.2]

theorem ls_toNoun (s : LS) : HoonSet.toNoun s = TSet.nodeNoun s.t.1 := rfl
theorem ls_toList (s : LS) : HoonSet.toList s = (TreapMap.rap s.t).map Prod.fst := rfl
theorem ls_put (s : LS) (x : Nat) : HoonSet.put s x = ⟨TreapMap.put s.t x ()⟩ := rfl
theorem ls_empty : (HoonSet.empty : LS) = ⟨TreapMap.empty⟩ := rfl

/-- The members in the order of `~(tap in s)`: right subtree, node, left subtree. -/
def lsTap (s : LS) : List Nat := (TreapMap.tap s.t).map Prod.fst

/-- **The noun of a look set is a set of the pill** (the invariant of `+in`, with the pill's `+mug`). -/
theorem ls_isSet (s : LS) : IsSet mugF (HoonSet.toNoun s) := by
  unfold IsSet
  rw [ls_toNoun, toMap_nodeNoun]
  exact s.t.2 _

/-- The members of the noun are the members of the list. -/
theorem ls_has (s : LS) (kn : Noun) : Has (HoonSet.toNoun s) kn ↔ ∃ k, k ∈ HoonSet.toList s ∧ kn = A k := by
  unfold Has
  rw [ls_toNoun, toMap_nodeNoun, Compiler.Tr.Get_toNoun_iff _ s.t.1 (s.t.2 _)]
  constructor
  · rintro ⟨k, u, rfl, hg, -⟩
    exact ⟨k, (TSet.mem_keys s.t k).2 hg, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, (), rfl, (TSet.mem_keys s.t k).1 hk, rfl⟩

/-- **`+has:in` on the noun of a look set** decides the membership in `toList`. -/
theorem ls_hasIn (s : LS) (x : Nat) :
    hasInF mugF (A x) (HoonSet.toNoun s) = some (decide (x ∈ HoonSet.toList s)) := by
  obtain ⟨t, ht, hh⟩ := hasInF_spec mugF (HoonSet.toNoun s) (A x) (ls_isSet s)
  rw [ht]
  congr 1
  rw [ls_has] at hh
  by_cases hx : x ∈ HoonSet.toList s
  · rw [decide_eq_true hx]; exact hh.2 ⟨x, hx, rfl⟩
  · rw [decide_eq_false hx]
    cases t with
    | false => rfl
    | true =>
      obtain ⟨k, hk, e⟩ := hh.1 rfl
      cases e
      exact absurd hk hx

/-- **`+put:in` on the noun of a look set** is the noun of the set with the key. -/
theorem ls_putIn (s : LS) (x : Nat) :
    putInF mugF (A x) (HoonSet.toNoun s) = some (HoonSet.toNoun (HoonSet.put s x)) := by
  obtain ⟨out, hp, hs, hh⟩ := putInF_spec mugF (HoonSet.toNoun s) (A x) (ls_isSet s)
  rw [hp, isSet_ext hs (ls_isSet (HoonSet.put s x))]
  intro kn
  rw [hh, ls_has, ls_has]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨x, (HoonSet.mem_put s x x).2 (Or.inl rfl), rfl⟩
    · exact ⟨k, (HoonSet.mem_put s x k).2 (Or.inr hk), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    rcases (HoonSet.mem_put s x k).1 hk with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨k, h, rfl⟩

/-- **`~(rep in s)` on the noun**: the pre-order of the noun of a look set is `toList`. -/
theorem ls_preorder (s : LS) : preorder (HoonSet.toNoun s) = (HoonSet.toList s).map A :=
  nodeNoun_preorder s.t.1

/-- **`~(tap in s)` on the noun**: the tap of the noun of a look set is `lsTap`. -/
theorem ls_tapList (s : LS) : tapList (HoonSet.toNoun s) = (lsTap s).map A :=
  nodeNoun_tapList s.t.1

/-- **`+tap:in`** at a look set (the twin of `tapIn_l2`). -/
theorem ls_tapIn_l2 (lib : Lib) (s : LS) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.battery (C (HoonSet.toNoun s) ctx)) by.tap.arm
      = some (Tone.zero (listNoun A (lsTap s))) := by
  have h := (tap_in (mug := mugF) ctx _ (ls_isSet s)).1
  rw [ls_tapList] at h
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (nock_of_eval h)

/-- **Two look sets with the same members are equal.** -/
theorem ls_ext {a b : LS} (h : ∀ x, x ∈ HoonSet.toList a ↔ x ∈ HoonSet.toList b) : a = b := by
  have e : HoonSet.toNoun a = HoonSet.toNoun b := isSet_ext (ls_isSet a) (ls_isSet b) (fun kn => by
    rw [ls_has, ls_has]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, (h k).1 hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, (h k).2 hk, rfl⟩)
  cases a with
  | mk ta =>
    cases b with
    | mk tb =>
      congr 1
      exact Subtype.ext (nodeNoun_inj _ _ e)

/-- **`=(~ s)` on the noun**: `HoonSet.isEmpty` is the test of the noun against `~`. -/
theorem ls_isEmpty_noun (s : LS) : HoonSet.isEmpty s = true ↔ HoonSet.toNoun s = A 0 := by
  rw [HoonSet.isEmpty_iff]
  constructor
  · intro h
    have e : s = HoonSet.empty := ls_ext (fun x => by
      rw [h]
      have := HoonSet.mem_empty (S := LS) x
      simp [this])
    rw [e]
    rfl
  · intro h
    have e : s.t.1 = Compiler.Tr.nil := nodeNoun_inj s.t.1 Compiler.Tr.nil h
    show (s.t.1.pre).map Prod.fst = []
    rw [e]
    rfl

/-- **`?=(?(~ [%1 ~ ~]) s)` on the noun**: `HoonSet.small` is the test of the noun against `~` and `[1 ~ ~]`. -/
theorem ls_small_noun (s : LS) :
    HoonSet.small s = true ↔ HoonSet.toNoun s = A 0 ∨ HoonSet.toNoun s = C (A 1) (C (A 0) (A 0)) := by
  rw [HoonSet.small_iff]
  constructor
  · intro h
    by_cases he : HoonSet.toList s = []
    · exact Or.inl ((ls_isEmpty_noun s).1 ((HoonSet.isEmpty_iff s).2 he))
    · right
      have h1 : 1 ∈ HoonSet.toList s := by
        cases hl : HoonSet.toList s with
        | nil => exact absurd hl he
        | cons a r =>
          have ha : a = 1 := h a (by rw [hl]; simp)
          rw [ha]
          simp
      have e : s = HoonSet.put HoonSet.empty 1 := ls_ext (fun x => by
        rw [HoonSet.mem_put]
        constructor
        · intro hx; exact Or.inl (h x hx)
        · rintro (rfl | hx)
          · exact h1
          · exact absurd hx (HoonSet.mem_empty x))
      rw [e]
      rfl
  · rintro (h | h)
    · have e : s.t.1 = Compiler.Tr.nil := nodeNoun_inj s.t.1 Compiler.Tr.nil h
      intro x hx
      have hx' : x ∈ (s.t.1.pre).map Prod.fst := hx
      rw [e] at hx'
      simp [Compiler.Tr.pre] at hx'
    · have e : s.t.1 = Compiler.Tr.node 1 () Compiler.Tr.nil Compiler.Tr.nil :=
        nodeNoun_inj s.t.1 (Compiler.Tr.node 1 () Compiler.Tr.nil Compiler.Tr.nil) h
      intro x hx
      have hx' : x ∈ (s.t.1.pre).map Prod.fst := hx
      rw [e] at hx'
      simpa [Compiler.Tr.pre] using hx'

/-- **The bridge to the set of the theorems**: a look set and a `CSet` with the same members are ONE noun. -/
theorem ls_toNoun_cs (s : LS) (c : CSet) (h : ∀ x, x ∈ HoonSet.toList s ↔ x ∈ HoonSet.toList c) :
    HoonSet.toNoun s = HoonSet.toNoun c := by
  apply isSet_ext (ls_isSet s) (cs_isSet c)
  intro kn
  rw [ls_has, cs_toNoun, FinMap.has_setNoun]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, (cs_mem c k).1 ((h k).1 hk), rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, (h k).2 ((cs_mem c k).2 hk), rfl⟩

/-- A look set and a `CSet` with the same members list them in the same order. -/
theorem ls_toList_cs (s : LS) (c : CSet) (h : ∀ x, x ∈ HoonSet.toList s ↔ x ∈ HoonSet.toList c) :
    HoonSet.toList s = HoonSet.toList c := by
  have e := congrArg preorder (ls_toNoun_cs s c h)
  rw [ls_preorder, cs_preorder] at e
  exact map_A_inj _ _ e

theorem mem_foldl_putS {S : Type} [HoonSet S] (y : Nat) : ∀ (l : List Nat) (acc : S),
    y ∈ HoonSet.toList (l.foldl HoonSet.put acc) ↔ y ∈ HoonSet.toList acc ∨ y ∈ l
  | [], acc => by simp
  | x :: r, acc => by
    rw [List.foldl_cons, mem_foldl_putS y r, HoonSet.mem_put]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h

/-- The set of the theorems with the members of a look set. -/
noncomputable def lsToCS (s : LS) : CSet := (HoonSet.toList s).foldl HoonSet.put HoonSet.empty

theorem mem_lsToCS (s : LS) (x : Nat) : x ∈ HoonSet.toList s ↔ x ∈ HoonSet.toList (lsToCS s) := by
  unfold lsToCS
  rw [mem_foldl_putS]
  have := HoonSet.mem_empty (S := CSet) x
  simp [this]

theorem ls_toNoun_toCS (s : LS) : HoonSet.toNoun s = HoonSet.toNoun (lsToCS s) := ls_toNoun_cs s _ (mem_lsToCS s)
theorem ls_toList_toCS (s : LS) : HoonSet.toList s = HoonSet.toList (lsToCS s) := ls_toList_cs s _ (mem_lsToCS s)

/-- The tap of a look set is the tap of its `CSet`. -/
theorem lsTap_toCS (s : LS) : lsTap s = (lsToCS s).tap.map Prod.fst := by
  apply map_A_inj
  rw [← ls_tapList, ← cs_tapList, ls_toNoun_toCS s]

/-- **`+looks` at a look set is the sort by `gth` of its tap** (the twin of `looks_tap`). -/
theorem ls_looks_tap (s : LS) : qsortT (fun a b => decide (b < a)) (lsTap s) = looks s := by
  rw [lsTap_toCS s, looks_tap]
  exact (looks_ext (mem_lsToCS s)).symm

#print axioms ls_isSet
#print axioms ls_hasIn
#print axioms ls_putIn
#print axioms ls_preorder
#print axioms ls_tapIn_l2
#print axioms ls_ext
#print axioms ls_isEmpty_noun
#print axioms ls_small_noun
#print axioms ls_toNoun_cs
#print axioms ls_toList_cs
#print axioms ls_looks_tap

end Link
end Formalization

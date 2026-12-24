import lemmas.Link.ModelEq.SwitchC
import lemmas.Link.Mold.SwitchMold

/-!
# `+switch-chains`: the case lemmas of the twin for the pill link (track L2M, run seven)

The generated layer-two scripts run a PARTIAL model well only when its hypothesis is opened into cases BEFORE the
run (a model with tests between its binds loses the name of its hypothesis at the first bind, and the tests of the
Nock then settle nothing).  This file states, for `testOfU` and for one step of `chainOfU` of `SwitchC.lean` (both
unchanged), the cases as hypotheses a script can read: the blocks that `got:by` finds, the tests that fail or hold,
and the value.  The tail of `test-of` behind its second `got:by` is the TOTAL function `testTailU`, written in the
order and the text of the Nock's tests (`=(a b)` is `a = b`), so that it stands in the goal of the run.
The entries `s5/switch-chains/$/^2/$` and `^3/$` of `tools/linkgen/spec-l2m.txt` apply them in `open`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon
open SkaModel.TotOpt.Opt (STest SPlain SCase hedOf2 immOf2 smallAtom)

/-- The tail of `test-of` behind its two `got:by`: the tests of the block `yb` of the yes side, IN THE ORDER AND THE
TEXT OF THE NOCK (`=(a b)` is `a = b`).  Total: no test is `none`. -/
def testTailU (u : Nat → Nat) (s y n : Nat) (yb : Blob) : Option STest :=
  if yb.par ≠ [] then none else
  match yb.fin with
  | Termin.eqq l r ⟨[], hit⟩ ⟨[], n'⟩ =>
    if n ≠ n' then none else
    match yb.body with
    | [i0, i1] =>
      match hedOf2 i0 i1, immOf2 i0 i1 with
      | some (hs, hd), some (mn, md) =>
        if hs ≠ s then none else
        match smallAtom mn with
        | some c =>
          if ¬ ((l = hd ∧ r = md) ∨ (l = md ∧ r = hd)) then none else
          if ¬ (u hd = 2 ∧ u md = 2) then none else
          some ⟨s, c, hit, n, y, hd, md⟩
        | none => none
      | _, _ => none
    | _ => none
  | _ => none

/-- The model's text behind the second `got:by` is `testTailU`, always returned. -/
theorem testInner_eq (u : Nat → Nat) (s y n : Nat) (yb : Blob) :
    (if yb.par ≠ [] then some none else
      match yb.fin with
      | Termin.eqq l r ⟨[], hit⟩ ⟨[], n'⟩ =>
        if n ≠ n' then some none else
        match yb.body with
        | [i0, i1] =>
          match hedOf2 i0 i1, immOf2 i0 i1 with
          | some (hs, hd), some (mn, md) =>
            if hs ≠ s then some none else
            match smallAtom mn with
            | some c =>
              if ¬ ((l, r) = (hd, md) ∨ (l, r) = (md, hd)) then some none else
              if ¬ (u hd = 2 ∧ u md = 2) then some none else
              some (some ⟨s, c, hit, n, y, hd, md⟩)
            | none => some none
          | _, _ => some none
        | _ => some none
      | _ => some none) = some (testTailU u s y n yb) := by
  unfold testTailU
  obtain ⟨par, body, fin⟩ := yb
  dsimp only
  by_cases hp : par = []
  · subst hp
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases fin with
    | eqq l r z o =>
      obtain ⟨za, hit⟩ := z
      obtain ⟨oa, n'⟩ := o
      cases za with
      | cons _ _ => rfl
      | nil =>
        cases oa with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          by_cases hn : n = n'
          · subst hn
            simp only [not_true_eq_false, ↓reduceIte]
            match body with
            | [] => rfl
            | [_] => rfl
            | _ :: _ :: _ :: _ => rfl
            | [i0, i1] =>
              dsimp only
              generalize hedOf2 i0 i1 = h
              generalize immOf2 i0 i1 = m
              rcases h with _ | ⟨hs, hd⟩ <;> rcases m with _ | ⟨mn, md⟩ <;> try rfl
              dsimp only
              have e1 : ((l, r) = (hd, md) ∨ (l, r) = (md, hd)) = ((l = hd ∧ r = md) ∨ (l = md ∧ r = hd)) := by
                simp only [Prod.mk.injEq]
              simp only [e1]
              by_cases c1 : hs = s
              · simp only [c1, not_true_eq_false, ↓reduceIte]
                cases smallAtom mn with
                | none => rfl
                | some c =>
                  dsimp only
                  by_cases c2 : (l = hd ∧ r = md) ∨ (l = md ∧ r = hd)
                  · by_cases c3 : u hd = 2 ∧ u md = 2
                    · rw [if_neg (fun h => h c2), if_neg (fun h => h c3), if_neg (fun h => h c2), if_neg (fun h => h c3)]
                    · rw [if_neg (fun h => h c2), if_pos c3, if_neg (fun h => h c2), if_pos c3]
                  · rw [if_pos c2, if_pos c2]
              · simp only [c1, not_false_eq_true, ↓reduceIte]
          · simp only [hn, not_false_eq_true, ↓reduceIte]
    | _ => rfl
  · simp only [ne_eq, hp, not_false_eq_true, ↓reduceIte]

/-- **The cases of `test-of`**: the block of `p`; its end is no `%clq` with two bare jumps (no test), or it is and the
yes side `y` is not reached from `p` alone (no test), or it is and the block of `y` decides by `testTailU`. -/
theorem testOfU_cases {u : Nat → Nat} {bl : BlM} {rev : RevM} {p : Nat} {rs : Option STest}
    (he : testOfU u bl rev p = some rs) :
    ∃ b, HoonMap.get bl p = some b ∧
      (((∀ s y n, b.fin ≠ Termin.clq s ⟨[], y⟩ ⟨[], n⟩) ∧ rs = none) ∨
        ∃ s y n, b.fin = Termin.clq s ⟨[], y⟩ ⟨[], n⟩ ∧
          ((Opt.getJa rev y ≠ [p] ∧ rs = none) ∨
            (Opt.getJa rev y = [p] ∧ ∃ yb, HoonMap.get bl y = some yb ∧ rs = testTailU u s y n yb))) := by
  unfold testOfU at he
  obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp he
  refine ⟨b, hb, ?_⟩
  split at he
  · rename_i s y n heq
    refine Or.inr ⟨s, y, n, heq, ?_⟩
    by_cases hj : Opt.getJa rev y = [p]
    · rw [if_neg (fun h => h hj)] at he
      obtain ⟨yb, hyb, he⟩ := Option.bind_eq_some_iff.mp he
      refine Or.inr ⟨hj, yb, hyb, ?_⟩
      exact (Option.some.inj ((testInner_eq u s y n yb).symm.trans he)).symm
    · rw [if_pos hj] at he
      exact Or.inl ⟨hj, (Option.some.inj he).symm⟩
  · rename_i hne
    exact Or.inl ⟨fun s y n h => hne s y n h, (Option.some.inj he).symm⟩

/-- **The cases of one step of `chain-of`.** -/
theorem chainOfU_cases {u : Nat → Nat} {bl : BlM} {rev : RevM} {n p : Nat} {rs : List STest}
    (he : chainOfU u bl rev (n + 1) p = some rs) :
    (testOfU u bl rev p = some none ∧ rs = []) ∨
    ∃ t, testOfU u bl rev p = some (some t) ∧ ∃ nb, HoonMap.get bl t.miss = some nb ∧
      ((¬ (nb.par = [] ∧ nb.body = []) ∧ rs = [t]) ∨
        (nb.par = [] ∧ nb.body = [] ∧
          ((¬ (Opt.getJa rev t.miss = [p, t.y] ∨ Opt.getJa rev t.miss = [t.y, p]) ∧ rs = [t]) ∨
            ((Opt.getJa rev t.miss = [p, t.y] ∨ Opt.getJa rev t.miss = [t.y, p]) ∧
              ((testOfU u bl rev t.miss = some none ∧ rs = [t]) ∨
                ∃ t2, testOfU u bl rev t.miss = some (some t2) ∧
                  ((t2.s ≠ t.s ∧ rs = [t]) ∨
                    (t2.s = t.s ∧ ∃ rest, chainOfU u bl rev n t.miss = some rest ∧ rs = t :: rest))))))) := by
  unfold chainOfU at he
  obtain ⟨t, ht, he⟩ := Option.bind_eq_some_iff.mp he
  cases t with
  | none => exact Or.inl ⟨ht, (Option.some.inj he).symm⟩
  | some t =>
    refine Or.inr ⟨t, ht, ?_⟩
    dsimp only at he
    obtain ⟨r1, he1, rfl⟩ := Option.map_eq_some_iff.mp he
    clear he
    obtain ⟨nb, hnb, he⟩ := Option.bind_eq_some_iff.mp he1
    clear he1
    refine ⟨nb, hnb, ?_⟩
    by_cases h1 : nb.par = [] ∧ nb.body = []
    · rw [if_neg (fun h => h h1)] at he
      refine Or.inr ⟨h1.1, h1.2, ?_⟩
      by_cases h2 : Opt.getJa rev t.miss = [p, t.y] ∨ Opt.getJa rev t.miss = [t.y, p]
      · simp only [h2, not_true_eq_false, ↓reduceIte] at he
        refine Or.inr ⟨h2, ?_⟩
        obtain ⟨t2, ht2, he⟩ := Option.bind_eq_some_iff.mp he
        cases t2 with
        | none => exact Or.inl ⟨ht2, by rw [← Option.some.inj he]⟩
        | some t2 =>
          refine Or.inr ⟨t2, ht2, ?_⟩
          by_cases h3 : t2.s = t.s
          · simp only [h3, ne_eq, not_true_eq_false, ↓reduceIte] at he
            exact Or.inr ⟨h3, r1, he, rfl⟩
          · simp only [ne_eq, h3, not_false_eq_true, ↓reduceIte] at he
            exact Or.inl ⟨h3, by rw [← Option.some.inj he]⟩
      · simp only [h2, not_false_eq_true, ↓reduceIte] at he
        exact Or.inl ⟨h2, by rw [← Option.some.inj he]⟩
    · rw [if_pos h1] at he
      exact Or.inl ⟨h1, by rw [← Option.some.inj he]⟩

/-! ## The two ops of the block of the yes side, in three classes

`test-of` asks each of the two ops whether it is a `%hed` and whether it is an `%imm`.  Split by its constructor an
op gives 25 cases, the two 625, and the script of the bell runs out of its budget.  Three classes are enough: a
`%hed`, an `%imm`, or neither; of the last the run needs the tag of the noun and that it is neither tag. -/

/-- An op that is no `%hed` and no `%imm`. -/
def PoleOth (x : Pole) : Prop := (∀ s d, x ≠ Pole.hed s d) ∧ (∀ n d, x ≠ Pole.imm n d)

theorem poleCls (x : Pole) :
    (∃ s d, x = Pole.hed s d) ∨ (∃ n d, x = Pole.imm n d) ∨
      (PoleOth x ∧ ∃ t r, x.toNoun = C (A t) r ∧ ¬ 6579560 = t ∧ ¬ 7171433 = t) := by
  cases x
  case hed s d => exact Or.inl ⟨s, d, rfl⟩
  case imm n d => exact Or.inr (Or.inl ⟨n, d, rfl⟩)
  all_goals
    refine Or.inr (Or.inr (And.intro ?_ ⟨_, _, rfl, ?_, ?_⟩))
    · unfold PoleOth
      constructor <;> intro _ _ h <;> cases h
    · decide
    · decide

theorem hedOf2_hed (s d : Nat) (y : Pole) : hedOf2 (Pole.hed s d) y = some (s, d) := rfl
theorem hedOf2_imm_hed (n : Noun) (d s' d' : Nat) : hedOf2 (Pole.imm n d) (Pole.hed s' d') = some (s', d') := rfl
theorem hedOf2_imm_imm (n : Noun) (d : Nat) (n' : Noun) (d' : Nat) : hedOf2 (Pole.imm n d) (Pole.imm n' d') = none := rfl
theorem hedOf2_imm_oth (n : Noun) (d : Nat) {y : Pole} (h : PoleOth y) : hedOf2 (Pole.imm n d) y = none := by
  cases y <;> first | rfl | exact absurd rfl (h.1 _ _)
theorem hedOf2_oth_hed {x : Pole} (h : PoleOth x) (s d : Nat) : hedOf2 x (Pole.hed s d) = some (s, d) := by
  cases x <;> first | rfl | exact absurd rfl (h.1 _ _)
theorem hedOf2_oth_imm {x : Pole} (h : PoleOth x) (n : Noun) (d : Nat) : hedOf2 x (Pole.imm n d) = none := by
  cases x <;> first | rfl | exact absurd rfl (h.1 _ _)
theorem hedOf2_oth_oth {x y : Pole} (h : PoleOth x) (h' : PoleOth y) : hedOf2 x y = none := by
  cases x <;> first | exact absurd rfl (h.1 _ _) | (cases y <;> first | rfl | exact absurd rfl (h'.1 _ _))

theorem immOf2_imm (n : Noun) (d : Nat) (y : Pole) : immOf2 (Pole.imm n d) y = some (n, d) := rfl
theorem immOf2_hed_imm (s d : Nat) (n' : Noun) (d' : Nat) : immOf2 (Pole.hed s d) (Pole.imm n' d') = some (n', d') := rfl
theorem immOf2_hed_hed (s d s' d' : Nat) : immOf2 (Pole.hed s d) (Pole.hed s' d') = none := rfl
theorem immOf2_hed_oth (s d : Nat) {y : Pole} (h : PoleOth y) : immOf2 (Pole.hed s d) y = none := by
  cases y <;> first | rfl | exact absurd rfl (h.2 _ _)
theorem immOf2_oth_imm {x : Pole} (h : PoleOth x) (n : Noun) (d : Nat) : immOf2 x (Pole.imm n d) = some (n, d) := by
  cases x <;> first | rfl | exact absurd rfl (h.2 _ _)
theorem immOf2_oth_hed {x : Pole} (h : PoleOth x) (s d : Nat) : immOf2 x (Pole.hed s d) = none := by
  cases x <;> first | rfl | exact absurd rfl (h.2 _ _)
theorem immOf2_oth_oth {x y : Pole} (h : PoleOth x) (h' : PoleOth y) : immOf2 x y = none := by
  cases x <;> first | exact absurd rfl (h.2 _ _) | (cases y <;> first | rfl | exact absurd rfl (h'.2 _ _))

/-- A test of two equations at once (the Nock compares two cells), as two tests: the split of the run then has
an equation or its denial as the hypothesis of a branch, which `simp` reads; the denial of a conjunction it turns
into an implication, which decides nothing in the run. -/
theorem iteAnd2 {α : Sort _} (a b : Prop) [Decidable a] [Decidable b] (x y : α) :
    (if a ∧ b then x else y) = if a then (if b then x else y) else y := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

/-- The test `a < b` of the run in the branch where it failed: the split leaves `b ≤ a` (`simp` turns the denial
around), which does not rewrite the test by itself. -/
theorem ltFalseOfLe {a b : Nat} (h : b ≤ a) : (a < b) = False := eq_false (Nat.not_lt.mpr h)

/-- A list of two labels, compared by the Nock with a cell it built (`=(rev-miss ~[p y.u.t])`). -/
theorem listNoun_eq_two (l : List Nat) (a b : Nat) : (listNoun A l = C (A a) (C (A b) (A 0))) = (l = [a, b]) := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> simp [listNoun, A, C]

theorem two_eq_listNoun (l : List Nat) (a b : Nat) : (C (A a) (C (A b) (A 0)) = listNoun A l) = (l = [a, b]) := by
  rw [← listNoun_eq_two]; exact propext eq_comm

end Link
end Formalization

#print axioms Formalization.Link.testOfU_cases
#print axioms Formalization.Link.chainOfU_cases
#print axioms Formalization.Link.listNoun_eq_two
#print axioms Formalization.Link.poleCls
#print axioms Formalization.Link.hedOf2_oth_oth
#print axioms Formalization.Link.immOf2_oth_oth

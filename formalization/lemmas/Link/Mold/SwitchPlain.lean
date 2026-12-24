import lemmas.Link.ModelEq.SwitchC
import lemmas.Link.Mold.SwitchMold

/-!
# `plain-of`, `plains-of` and the two `del` gates of `+switch-chains`: the case lemmas (helper k31)

The models are track L2M's `plainOfU`, `plainsOfU` (`lemmas/Link/ModelEq/SwitchC.lean`).  Both have tests between
their binds, which the generated scripts do not run (`l2_split_sym` has nothing to settle there).  So:

* `plainOfU_cases`: where `plainOfU` returns, the block is there and the value is `plainTl u b`, a TOTAL function with
  its tests in the order of the Nock (the constant's `?=(@ c)` before the `+lth`; the count stands LEFT in `u md = 2`:
  as `2 = u md` the hypothesis of a branch would rewrite every `2` of the run, axes too; `twoEq` turns the Nock's test);
* `plainsOfU_cases`: one step of `plains-of` as its ways (nine), each with the facts its run reads.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon
open SkaModel.TotOpt.Opt (SPlain immInto smallAtom)

/-- The gates `|=([o=@uwoo acc=_out] (~(del by acc) o))` of the walk (bells `^9/^2`, `^9/^5`). -/
def delBlobC (acc : BlM) (o : Nat) : BlM := HoonMap.del acc o

/-- The Nock's test `=(2 n)`, turned so that the hypothesis of a branch rewrites the count and not the `2`. -/
theorem twoEq (n : Nat) : (2 = n) = (n = 2) := propext eq_comm

/-- One pair compared with itself turned round: as two hypotheses the equations would rewrite each other for ever. -/
theorem swapEq (a b : Nat) : (a = b ∧ b = a) = (a = b) := propext ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩

/-- `plain-of` from the constant `[n d]` found in the body on. -/
def plainImm (u : Nat → Nat) (l r hit miss : Nat) (mn : Noun) (md : Nat) : Option SPlain :=
  match mn with
  | Noun.cell _ _ => none
  | Noun.atom c =>
    if c < 2 ^ 31 then
      if l = r then none else
      if u md = 2 then some ⟨if md = l then r else l, c, hit, miss, md⟩ else none
    else none

/-- `plain-of` at the block `b`, total. -/
def plainTl (u : Nat → Nat) (b : Blob) : Option SPlain :=
  match b.fin with
  | Termin.eqq l r z o =>
    match z.args with
    | [] =>
      match o.args with
      | [] =>
        match immInto l r b.body with
        | none => none
        | some m => plainImm u l r z.there o.there m.1 m.2
      | _ :: _ => none
    | _ :: _ => none
  | _ => none

theorem plainOfU_eq (u : Nat → Nat) (bl : BlM) (p : Nat) :
    plainOfU u bl p = (HoonMap.get bl p).map (plainTl u) := by
  unfold plainOfU
  cases HoonMap.get bl p with
  | none => rfl
  | some b =>
    obtain ⟨par, body, fin⟩ := b
    cases fin with
    | eqq l r z o =>
      obtain ⟨za, zt⟩ := z
      obtain ⟨oa, ot⟩ := o
      cases za with
      | cons _ _ => rfl
      | nil =>
        cases oa with
        | cons _ _ => rfl
        | nil =>
          simp only [Option.bind_some, Option.map_some, plainTl]
          cases immInto l r body with
          | none => rfl
          | some m =>
            obtain ⟨mn, md⟩ := m
            cases mn with
            | cell _ _ => rfl
            | atom c =>
              simp only [smallAtom, plainImm]
              by_cases h1 : c < 2 ^ 31
              · simp only [if_pos h1]
                by_cases h2 : l = r
                · simp only [if_pos h2]
                · simp only [if_neg h2]
                  by_cases h3 : u md = 2
                  · simp [h3]
                  · simp [h3]
              · simp only [if_neg h1]
    | _ => rfl

theorem plainOfU_cases {u : Nat → Nat} {bl : BlM} {p : Nat} {r : Option SPlain} (h : plainOfU u bl p = some r) :
    ∃ b, HoonMap.get bl p = some b ∧ r = plainTl u b := by
  rw [plainOfU_eq] at h
  cases hb : HoonMap.get bl p with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨b, rfl, rfl⟩

/-- `?=([[%imm *] ~] body)`. -/
def isImm1 : List Pole → Bool
  | [Pole.imm _ _] => true
  | _ => false

theorem isImm1_true {l : List Pole} (h : isImm1 l = true) : ∃ m d, l = [Pole.imm m d] := by
  unfold isImm1 at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

/-- The bodies that are not one `%imm`, by their length. -/
theorem isImm1_false {l : List Pole} (h : isImm1 l = false) :
    l = [] ∨ (∃ x y t, l = x :: y :: t) ∨ ∃ op, l = [op] ∧ isImm1 [op] = false := by
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨x, rfl, h⟩)
  · exact Or.inr (Or.inl ⟨x, y, t, rfl⟩)

/-- **One step of `plains-of`**, where it returns. -/
theorem plainsOfU_cases {u : Nat → Nat} {bl : BlM} {rev : RevM} {n p : Nat} {r : List (Nat × SPlain)}
    (h : plainsOfU u bl rev (n + 1) p = some r) :
    (plainOfU u bl p = some none ∧ r = []) ∨
    ∃ t nb tl, plainOfU u bl p = some (some t) ∧ HoonMap.get bl t.miss = some nb ∧ r = (p, t) :: tl ∧
      ((¬ nb.par = [] ∧ tl = []) ∨
       (nb.par = [] ∧ (nb.body = [] ∨ (∃ x y t, nb.body = x :: y :: t) ∨ ∃ op, nb.body = [op] ∧ isImm1 [op] = false) ∧ tl = []) ∨
       (nb.par = [] ∧ (∃ m d, nb.body = [Pole.imm m d]) ∧ ¬ Opt.getJa rev t.miss = [p] ∧ tl = []) ∨
       (nb.par = [] ∧ (∃ m d, nb.body = [Pole.imm m d]) ∧ Opt.getJa rev t.miss = [p] ∧
          plainOfU u bl t.miss = some none ∧ tl = []) ∨
       (nb.par = [] ∧ (∃ m d, nb.body = [Pole.imm m d]) ∧ Opt.getJa rev t.miss = [p] ∧
          ∃ t2, plainOfU u bl t.miss = some (some t2) ∧
            ((¬ t2.d = t.d ∧ tl = []) ∨ (t2.d = t.d ∧ plainsOfU u bl rev n t.miss = some tl)))) := by
  rw [plainsOfU] at h
  cases h1 : plainOfU u bl p with
  | none => rw [h1] at h; cases h
  | some t =>
    rw [h1] at h
    cases t with
    | none => cases h; exact Or.inl ⟨rfl, rfl⟩
    | some t =>
      refine Or.inr ?_
      simp only [Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨tl, h, rfl⟩ := h
      cases h2 : HoonMap.get bl t.miss with
      | none => rw [h2] at h; cases h
      | some nb =>
        rw [h2] at h
        simp only [Option.bind_some] at h
        refine ⟨t, nb, tl, rfl, h2, rfl, ?_⟩
        by_cases hp : nb.par = []
        · rw [if_neg (fun e => e hp)] at h
          by_cases hi : isImm1 nb.body = true
          · obtain ⟨m, d, hb⟩ := isImm1_true hi
            rw [hb] at h
            simp only at h
            by_cases hj : Opt.getJa rev t.miss = [p]
            · rw [if_neg (fun e => e hj)] at h
              cases h3 : plainOfU u bl t.miss with
              | none => rw [h3] at h; cases h
              | some t2 =>
                rw [h3] at h
                cases t2 with
                | none => cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, ⟨m, d, hb⟩, hj, rfl, rfl⟩)))
                | some t2 =>
                  simp only [Option.bind_some] at h
                  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, ⟨m, d, hb⟩, hj, t2, rfl, ?_⟩)))
                  by_cases hd : t2.d = t.d
                  · rw [if_neg (fun e => e hd)] at h; exact Or.inr ⟨hd, h⟩
                  · rw [if_pos hd] at h; cases h; exact Or.inl ⟨hd, rfl⟩
            · rw [if_pos hj] at h; cases h
              exact Or.inr (Or.inr (Or.inl ⟨hp, ⟨m, d, hb⟩, hj, rfl⟩))
          · have hi' : isImm1 nb.body = false := by simpa using hi
            refine Or.inr (Or.inl ⟨hp, isImm1_false hi', ?_⟩)
            split at h
            · next hb => rw [hb] at hi; exact absurd rfl hi
            · cases h; rfl
        · rw [if_pos hp] at h; cases h; exact Or.inl ⟨hp, rfl⟩

end Link
end Formalization

#print axioms Formalization.Link.plainOfU_cases
#print axioms Formalization.Link.plainsOfU_cases

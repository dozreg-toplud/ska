import proofs.Sound.Analysis.Analysis

/-!
# A weight on formulas, for the recursion of `fol-loop` within one run

`folW`: a weight on formulas that counts `%8`, `%9` and `%11` above the `%7`
and `%2` forms that `fol-loop` rewrites them into, so that a recursive
call that stays inside the formula analyses a formula of smaller
weight.

The one call that leaves the formula is inlining (the `%2` case of
`callStep`, on a formula known as `&` that `+inlineable` accepts).  An
inlineable formula has no `%2` and no `%9`, and its rewritten forms make
calls only with `bare-call`, `memo-key` or `defer` set, which never inline.
`NoInl` names those calls, and `inl_cons` and the lemmas `shape_op2` to
`shape_op12` read off the parts of a formula from its shape.  `FolHalts.lean` uses
them to prove that `fol-loop` returns: `folTot_noInl` for the calls that never
inline, by induction on `folW`, and `folTot_all` for every call.

The fuel of a formula that inlines is not bounded by its weight alone: the
inlined formula is the data of a sock, which comes from the subject.  For
example `[9 2 [0 1]]` (weight `8`) against a subject `&+[g 0]` whose battery
`g` is a large inlineable formula analyses `g` inline, with the fuel `g`
needs.
-/

namespace Formalization
namespace SkaModel

open Nock

namespace Ana

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **The weight of a formula**: one per node that `fol-loop` analyses, with
`%8`, `%9` and `%11` above the forms they are rewritten into (a `%11` whose
tag is a cell one above the `%11` with the tag `%$`). -/
def folW : Noun → Nat
  | Noun.cell (Noun.cell a b) q => folW (Noun.cell a b) + folW q + 1
  | Noun.cell (Noun.atom 2) (Noun.cell (Noun.cell a b) q) => folW (Noun.cell a b) + folW q + 1
  | Noun.cell (Noun.atom 3) (Noun.cell a b) => folW (Noun.cell a b) + 1
  | Noun.cell (Noun.atom 4) (Noun.cell a b) => folW (Noun.cell a b) + 1
  | Noun.cell (Noun.atom 5) (Noun.cell (Noun.cell a b) q) => folW (Noun.cell a b) + folW q + 1
  | Noun.cell (Noun.atom 6) (Noun.cell (Noun.cell a b) (Noun.cell q r)) =>
      folW (Noun.cell a b) + folW q + folW r + 1
  | Noun.cell (Noun.atom 7) (Noun.cell (Noun.cell a b) q) => folW (Noun.cell a b) + folW q + 1
  | Noun.cell (Noun.atom 8) (Noun.cell (Noun.cell a b) q) => folW (Noun.cell a b) + folW q + 4
  | Noun.cell (Noun.atom 9) (Noun.cell (Noun.atom _) (Noun.cell a b)) => folW (Noun.cell a b) + 5
  | Noun.cell (Noun.atom 10) (Noun.cell (Noun.cell (Noun.atom _) don) (Noun.cell r1 r2)) =>
      folW don + folW (Noun.cell r1 r2) + 1
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom _) (Noun.cell a b)) => folW (Noun.cell a b) + 4
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom _) (Noun.cell h1 h2)) f) =>
      folW (Noun.cell h1 h2) + folW f + 4
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.cell _ _) (Noun.cell h1 h2)) f) =>
      folW (Noun.cell h1 h2) + folW f + 5
  | Noun.cell (Noun.atom 12) (Noun.cell (Noun.cell a b) q) => folW (Noun.cell a b) + folW q + 1
  | _ => 1

theorem folW_pos (f : Noun) : 1 ≤ folW f := by
  unfold folW; split <;> omega

/-- The calls of `fol-loop` that never inline: an inlineable formula, or a
`%2` on `[0 1]` and an inlineable formula with `bare-call`, `memo-key` or
`defer` set (the forms of `%11 %bare`, `%memo` and `%mean`). -/
def NoInl (fol : Noun) (mk : Option Noun) (bc df : Bool) : Prop :=
  inlineable fol = true ∨
    ∃ x, fol = n3 (A 2) (slot 1) x ∧ inlineable x = true ∧ (bc = true ∨ mk ≠ none ∨ df = true)

/-- What the children of an inlineable formula are: inlineable. -/
theorem inl_cons {a b q : Noun} (h : inlineable (C (C a b) q) = true) :
    inlineable (C a b) = true ∧ inlineable q = true := by
  cases q with
  | atom k => simp [inlineable] at h
  | cell c d => simpa [inlineable] using h

/-- Inverting `shape`. -/
theorem shape_cons {fol a b q : Noun} (h : shape fol = Shape.cons a b q) : fol = C (C a b) q := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op2 {fol a b q : Noun} (h : shape fol = Shape.op2 a b q) : fol = C (A 2) (C (C a b) q) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op3 {fol a b : Noun} (h : shape fol = Shape.op3 a b) : fol = C (A 3) (C a b) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op4 {fol a b : Noun} (h : shape fol = Shape.op4 a b) : fol = C (A 4) (C a b) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op5 {fol a b q : Noun} (h : shape fol = Shape.op5 a b q) : fol = C (A 5) (C (C a b) q) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op6 {fol a b q r : Noun} (h : shape fol = Shape.op6 a b q r) :
    fol = C (A 6) (C (C a b) (C q r)) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op7 {fol a b q : Noun} (h : shape fol = Shape.op7 a b q) : fol = C (A 7) (C (C a b) q) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op8 {fol a b q : Noun} (h : shape fol = Shape.op8 a b q) : fol = C (A 8) (C (C a b) q) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op9 {fol a b : Noun} {p : Nat} (h : shape fol = Shape.op9 p a b) :
    fol = C (A 9) (C (A p) (C a b)) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op10 {fol don r1 r2 : Noun} {ax : Nat} (h : shape fol = Shape.op10 ax don r1 r2) :
    fol = C (A 10) (C (C (A ax) don) (C r1 r2)) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op11s {fol a b : Noun} {p : Nat} (h : shape fol = Shape.op11s p a b) :
    fol = C (A 11) (C (A p) (C a b)) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op11d {fol h1 h2 f : Noun} {tag : Nat} (h : shape fol = Shape.op11d tag h1 h2 f) :
    fol = C (A 11) (C (C (A tag) (C h1 h2)) f) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op11c {fol x y h1 h2 f : Noun} (h : shape fol = Shape.op11c x y h1 h2 f) :
    fol = C (A 11) (C (C (C x y) (C h1 h2)) f) := by
  unfold shape at h; split at h <;> cases h <;> rfl
theorem shape_op12 {fol a b q : Noun} (h : shape fol = Shape.op12 a b q) : fol = C (A 12) (C (C a b) q) := by
  unfold shape at h; split at h <;> cases h <;> rfl

end Ana

end SkaModel
end Formalization

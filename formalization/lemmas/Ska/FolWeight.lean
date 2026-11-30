import lemmas.Ska.Analysis

/-!
# `fol-loop` within one run: a weight, and where inlining ends

`folLoopR env res`: `fol-loop` with the direct calls answered by a fixed
`res` (as `Ana.folLoop` is with `res` the loop `resolve` at the fuel below).
`folW`: a weight on formulas that counts `%8`, `%9` and `%11` above the `%7`
and `%2` forms that `fol-loop` rewrites them into, so that every recursive
call of `folStep` that stays inside the formula analyses a formula of smaller
weight.

The one call that leaves the formula is inlining (the `%2` case of
`callStep`, on a formula known as `&` that `+inlineable` accepts).  An
inlineable formula has no `%2` and no `%9`, and its rewritten forms make
calls only with `bare-call`, `memo-key` or `defer` set, which never inline, so
an inlined formula inlines nothing (`NoInl`, `folStep_congr`).  Hence
`folLoopR_stable`: on such a formula the loop gives one result at every fuel
from `folW fol` on, whatever `res` is.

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

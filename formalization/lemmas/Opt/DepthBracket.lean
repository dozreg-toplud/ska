import lemmas.Glue.SoftHintBr

/-!
# The depth bracket of the trace hints (track OPT, run one; the static half of the prefix form)

`Opt.TrimBr` asks one stack of KEYED frames at the start of every reachable block.  It is false at the join of a
deferred `%mean` of `+soft-emit` (the two sides bring frames with different keys), and `Glue.TrimBrE E` is the
bracket with the hint ops of the keys of `E` read as frames without key; it is monotone in `E`
(`Glue.trimBrE_mono`).  Its weakest instance, `E` every key, forgets every key and keeps only HOW MANY frames are
open.  This file states that instance on its own and proves it is the same thing:

* `frameOp op`: whether `op` pushes (`some true`) or pops (`some false`) a frame: a keyed hint op (`traceKey`), or a
  `%hdp` / `%hde` of a stop tag.
* `depOp`, `depBody`: the count of open frames along a body; a pop at count `0` has no value.
* **`DepthBr bl D`**: a count `D o` at the start of every reachable block, `0` at block `0`, that the body takes to
  the count of every jump target.
* **`depthBr_iff`**: `DepthBr bl D ↔ Glue.TrimBrE (fun _ => true) bl fun o => List.replicate (D o) none`.
* **`trimBrE_all`**: `Glue.TrimBrE E bl K → Glue.TrimBrE (fun _ => true) bl ..` (an instance of `trimBrE_mono`), and
  **`depthBr_of_trimBrE`**: `Glue.TrimBrE E bl K → DepthBr bl fun o => (K o).length`, for every `E`; so
  `depthBr_of_trimBr` from `Opt.TrimBr`.
* **`DepthBr.pop_pos`** ("no pop at depth 0"): in a reachable block, the count before every op that pops a frame is
  positive; `DepthBr.pre` gives the count before any op of the body.

This is the static half only.  That the executor's trace has `D o` frames above the entry's when it starts block `o`
(the prefix form of the trace) is the executor half, the backward track's, not stated here.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Glue

variable {Map : Type → Type} [HoonMap Map]

/-- Whether an op pushes (`some true`) or pops (`some false`) a frame of the trace: a keyed hint op, or a `%hdp` /
`%hde` of a stop tag. -/
def frameOp (op : Pole) : Option Bool :=
  match traceKey op with
  | some (b, _) => some b
  | none =>
    match op with
    | Pole.hdp n _ _ => if stopTag n then some true else none
    | Pole.hde n _ _ => if stopTag n then some false else none
    | _ => none

/-- The count of open frames across an op; a pop at count `0` has no value. -/
def depOp (d : Nat) (op : Pole) : Option Nat :=
  match frameOp op with
  | some true => some (d + 1)
  | some false =>
    match d with
    | 0 => none
    | d' + 1 => some d'
  | none => some d

/-- `depOp` along a body. -/
def depBody : Nat → List Pole → Option Nat
  | d, [] => some d
  | d, op :: l => (depOp d op).bind fun d' => depBody d' l

/-- **The depth bracket**: a count of open frames at the start of every reachable block, `0` at block `0`, that
the body takes to the count of every jump target. -/
def DepthBr (bl : Map Blob) (D : Nat → Nat) : Prop :=
  D 0 = 0 ∧ ∀ o b, Reach bl o → HoonMap.get bl o = some b →
    ∃ d, depBody (D o) b.body = some d ∧ ∀ j ∈ getJmps b.fin, D j.there = d

/-- A step of the bracket with every key erased is a step of the count. -/
theorem brOp_all (d : Nat) (op : Pole) :
    brOp (List.replicate d none) (eraseOp (fun _ => true) op) =
      (depOp d op).map fun d' => List.replicate d' none := by
  unfold eraseOp depOp frameOp
  cases e : traceKey op with
  | some p =>
    obtain ⟨b, k⟩ := p
    cases b with
    | true => simp [brOp_hunk_p, List.replicate_succ]
    | false =>
      cases d with
      | zero => simp [brOp, traceKey_hunk_e, stopTag_hunk]
      | succ d => simp [brOp_hunk_e, List.replicate_succ]
  | none =>
    simp only
    unfold brOp
    rw [e]
    cases op
    case hdp n p f => cases hs : stopTag n <;> simp [hs, List.replicate_succ]
    case hde n p f => cases hs : stopTag n <;> cases d <;> simp [hs, List.replicate_succ]
    all_goals rfl

theorem brBody_all : ∀ (l : List Pole) (d : Nat),
    brBody (List.replicate d none) (l.map (eraseOp fun _ => true)) =
      (depBody d l).map fun d' => List.replicate d' none
  | [], d => rfl
  | op :: l, d => by
    simp only [List.map_cons, brBody, depBody, brOp_all]
    cases depOp d op with
    | none => rfl
    | some d' => simpa using brBody_all l d'

/-- The stack with every key erased is its length. -/
theorem eraseStk_all : ∀ g : List (Option TKey), eraseStk (fun _ => true) g = List.replicate g.length none
  | [] => rfl
  | e :: g => by
    have e1 : eraseStk (fun _ => true) (e :: g) =
        (e.bind fun k => if (fun _ : TKey => true) k then none else some k) :: eraseStk (fun _ => true) g := rfl
    rw [e1, eraseStk_all g, List.length_cons, List.replicate_succ]
    cases e <;> rfl

/-- **The depth bracket is the bracket with every key erased.** -/
theorem depthBr_iff {bl : Map Blob} {D : Nat → Nat} :
    DepthBr bl D ↔ TrimBrE (fun _ => true) bl fun o => List.replicate (D o) none := by
  constructor
  · intro h
    refine ⟨by show List.replicate (D 0) none = []; rw [h.1]; rfl, fun o b hr hb => ?_⟩
    obtain ⟨d, hd, hj⟩ := h.2 o b hr hb
    refine ⟨List.replicate d none, ?_, fun j hjm => by show List.replicate (D j.there) none = _; rw [hj j hjm]⟩
    show brBody (List.replicate (D o) none) _ = _
    rw [brBody_all, hd]
    rfl
  · intro h
    refine ⟨?_, fun o b hr hb => ?_⟩
    · have h0 : List.replicate (D 0) (none : Option TKey) = [] := h.1
      have := congrArg List.length h0
      simpa using this
    · obtain ⟨g, hg, hj⟩ := h.2 o b hr hb
      have hg' : brBody (List.replicate (D o) none) (b.body.map (eraseOp fun _ => true)) = some g := hg
      rw [brBody_all] at hg'
      cases hd : depBody (D o) b.body with
      | none => rw [hd] at hg'; cases hg'
      | some d =>
        rw [hd] at hg'
        simp only [Option.map_some, Option.some.injEq] at hg'
        refine ⟨d, rfl, fun j hjm => ?_⟩
        have hjj : List.replicate (D j.there) (none : Option TKey) = g := hj j hjm
        have := congrArg List.length (hjj.trans hg'.symm)
        simpa using this

/-- **The bracket up to any `E` gives the bracket with every key erased.** -/
theorem trimBrE_all {E : TKey → Bool} {bl : Map Blob} {K : Nat → List (Option TKey)} (h : TrimBrE E bl K) :
    TrimBrE (fun _ => true) bl fun o => List.replicate (K o).length none := by
  have := trimBrE_mono (E' := fun _ => true) (fun _ _ => rfl) h
  simpa only [eraseStk_all] using this

/-- **The depth bracket from the bracket up to any `E`**: the counts are the lengths of the stacks. -/
theorem depthBr_of_trimBrE {E : TKey → Bool} {bl : Map Blob} {K : Nat → List (Option TKey)}
    (h : TrimBrE E bl K) : DepthBr bl fun o => (K o).length :=
  depthBr_iff.mpr (trimBrE_all h)

/-- The depth bracket from `TrimBr`. -/
theorem depthBr_of_trimBr {bl : Map Blob} {K : Nat → List (Option TKey)} (h : TrimBr bl K) :
    DepthBr bl fun o => (K o).length :=
  depthBr_of_trimBrE (trimBrE_false.mpr h)

theorem depBody_append : ∀ (l1 l2 : List Pole) (d : Nat),
    depBody d (l1 ++ l2) = (depBody d l1).bind fun d1 => depBody d1 l2
  | [], l2, d => rfl
  | op :: l1, l2, d => by
    simp only [List.cons_append, depBody]
    cases depOp d op with
    | none => rfl
    | some d' => simpa using depBody_append l1 l2 d'

/-- Under the depth bracket the count before every op of a reachable block has a value. -/
theorem DepthBr.pre {bl : Map Blob} {D : Nat → Nat} (h : DepthBr bl D) {o : Nat} {b : Blob} (hr : Reach bl o)
    (hb : HoonMap.get bl o = some b) {pre post : List Pole} {op : Pole} (hs : b.body = pre ++ op :: post) :
    ∃ d d', depBody (D o) pre = some d ∧ depOp d op = some d' := by
  obtain ⟨d, hd, _⟩ := h.2 o b hr hb
  rw [hs, depBody_append] at hd
  cases h1 : depBody (D o) pre with
  | none => rw [h1] at hd; cases hd
  | some d1 =>
    rw [h1] at hd
    simp only [Option.bind_some, depBody] at hd
    cases h2 : depOp d1 op with
    | none => rw [h2] at hd; cases hd
    | some d2 => exact ⟨d1, d2, rfl, h2⟩

/-- **No pop at depth 0**: under the depth bracket, in a reachable block, the count before an op that pops a frame
is positive. -/
theorem DepthBr.pop_pos {bl : Map Blob} {D : Nat → Nat} (h : DepthBr bl D) {o : Nat} {b : Blob} (hr : Reach bl o)
    (hb : HoonMap.get bl o = some b) {pre post : List Pole} {op : Pole} (hs : b.body = pre ++ op :: post)
    (hp : frameOp op = some false) : ∃ d, depBody (D o) pre = some (d + 1) := by
  obtain ⟨d, d', h1, h2⟩ := h.pre hr hb hs
  unfold depOp at h2
  rw [hp] at h2
  cases d with
  | zero => cases h2
  | succ d => exact ⟨d, h1⟩

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.depthBr_iff
#check @Formalization.SkaModel.Opt.trimBrE_all
#check @Formalization.SkaModel.Opt.depthBr_of_trimBrE
#check @Formalization.SkaModel.Opt.DepthBr.pop_pos
#print axioms Formalization.SkaModel.Opt.depthBr_iff
#print axioms Formalization.SkaModel.Opt.trimBrE_all
#print axioms Formalization.SkaModel.Opt.depthBr_of_trimBrE
#print axioms Formalization.SkaModel.Opt.depthBr_of_trimBr
#print axioms Formalization.SkaModel.Opt.DepthBr.pre
#print axioms Formalization.SkaModel.Opt.DepthBr.pop_pos

import lemmas.Ska.RawInvCLSARunSteps
import lemmas.Ska.GenUp

/-!
# The mid-run fact with no state: the count of a tree's registers

README Gaps 14 (b), track D.  Track G's `KIMid.run` (`Glue/GuardCallsB.lean`)
asks a run from a goal whose sure needs each have distinct registers (`GD`)
to return such a lazy.  That is FALSE (`RawInvCLKIMidW.lean`): with two bonds
at one label, `+copy` merges one sure need of each run's tree with the same
entry of the other, and a register shared by two entries of the goal lands
twice in one sure need.  What holds is the count of `RawInvCLSARunBase.lean`
without the blocks: every register occurs in the result's tree at most as
often as in the goal's, plus once if the run allocated it.  So a goal whose
tree has distinct registers ACROSS its entries, and bonds at distinct labels
(`LG`), returns such a tree.  This file holds the frame of that count; it
asks nothing of the state (no `ATS`, no `SarSt`, no `Fresh`).

* `KUC ri m ro`: `re` and `bo` grow and every register occurs in `ro x` at
  most as often as in `ri`, plus once if fresh (`fr`); `ku_bind`, `ku_pure`,
  `ku_mono`, `ku_re`, `ku_emit`, `ku_addOps`, `ku_setTag`, `ku_get`,
  `ku_proxy`, `ku_fail`, `ku_ite`.
* `RB m`: `re` and `bo` grow (a step whose product carries no tree);
  `ku_ofRB`, `rb_bind`, `rb_pure`, `rb_re`, `rb_emit`, `rb_addOps`,
  `rb_setTag`, `rb_get`, `rb_proxy`, `rb_of`.
* `KURun rp`: every run of `rp` from an `LG` goal returns an `LG` result,
  grows `re` and `bo`, and has the count from `sarG goal` to `sarR x.laz`.
* `KUSteps`: the local steps the induction rests on.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The count of a step -/

/-- **The state-free count of a step**: `re` and `bo` grow, and every
register occurs in the output's trees at most as often as in the input's,
plus once if the step allocated it. -/
def KUC {α : Type} (ri : List Nat) (m : CM Map α) (ro : α → List Nat) : Prop :=
  ∀ (g : Comp.Gen Map) x g', m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧
    ∀ y, (ro x).count y ≤ ri.count y + fr g.re g'.re y

theorem ku_bind {α β : Type} {ri : List Nat} {r1 : α → List Nat} {ro : β → List Nat} {m : CM Map α}
    {f : α → CM Map β} (hm : KUC (Map := Map) ri m r1) (hf : ∀ a, KUC (Map := Map) (r1 a) (f a) ro) :
    KUC (Map := Map) ri (m >>= f) ro := by
  intro g x g' h
  obtain ⟨a, g1, h1, h2⟩ := bind_some h
  obtain ⟨l1, b1, c1⟩ := hm g a g1 h1
  obtain ⟨l2, b2, c2⟩ := hf a g1 x g' h2
  refine ⟨Nat.le_trans l1 l2, Nat.le_trans b1 b2, fun y => ?_⟩
  have := c1 y; have := c2 y; have := fr_add l1 l2 y
  omega

theorem ku_pure {α : Type} {ri : List Nat} {ro : α → List Nat} {a : α} (h : ∀ y, (ro a).count y ≤ ri.count y) :
    KUC (Map := Map) ri (pure a : CM Map α) ro := by
  intro g x g' e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨Nat.le_refl _, Nat.le_refl _, fun y => by have := h y; omega⟩

theorem ku_mono {α : Type} {ri ri' : List Nat} {ro ro' : α → List Nat} {m : CM Map α} (h : KUC (Map := Map) ri m ro)
    (hi : ∀ y, ri.count y ≤ ri'.count y) (ho : ∀ x y, (ro' x).count y ≤ (ro x).count y) :
    KUC (Map := Map) ri' m ro' := by
  intro g x g' e
  obtain ⟨l1, b1, c1⟩ := h g x g' e
  exact ⟨l1, b1, fun y => by have := c1 y; have := hi y; have := ho x y; omega⟩

theorem ku_fail {α : Type} {ri : List Nat} {ro : α → List Nat} :
    KUC (Map := Map) ri (fun _ => Option.none : CM Map α) ro :=
  fun _ _ _ e => by cases e

theorem ku_ite {α : Type} {ri : List Nat} {ro : α → List Nat} (c : Prop) [Decidable c] {a b : CM Map α}
    (ha : KUC (Map := Map) ri a ro) (hb : KUC (Map := Map) ri b ro) : KUC (Map := Map) ri (if c then a else b) ro := by
  split
  · exact ha
  · exact hb

/-! ## Steps whose product carries no tree -/

/-- **`re` and `bo` grow.** -/
def RB {α : Type} (m : CM Map α) : Prop :=
  ∀ (g : Comp.Gen Map) x g', m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo

/-- **`RB` is the relation instance of `Trip` at `re` and `bo`** (track M41): its combinator laws are `Trip`'s. -/
theorem rb_iff {α : Type} {m : CM Map α} : RB (Map := Map) m ↔
    Trip id (fun _ => True) (fun g g' : Comp.Gen Map => g.re ≤ g'.re ∧ g.bo ≤ g'.bo) (fun _ => True) m (fun _ _ => True) :=
  ⟨fun h => Trip.ofRel h, fun h => Trip.rel h⟩

/-- **`RB` is the clauses `re` and `bo` of the order** (`GUp`, `GenUp.lean`, track M41). -/
theorem rb_ofUp {α : Type} {m : CM Map α} (h : UpM m) : RB (Map := Map) m :=
  fun g x g' e => ⟨(UpM.up h g x g' e).re, (UpM.up h g x g' e).bo⟩

/-- A step that grows `re` and `bo` passes any tree through. -/
theorem ku_ofRB {α : Type} {m : CM Map α} (h : RB (Map := Map) m) (ri : List Nat) :
    KUC (Map := Map) ri m (fun _ => ri) := by
  intro g x g' e
  obtain ⟨l, b⟩ := h g x g' e
  exact ⟨l, b, fun y => Nat.le_add_right _ _⟩

theorem rb_of {α : Type} {m : CM Map α} {ri : List Nat} {ro : α → List Nat} (h : KUC (Map := Map) ri m ro) :
    RB (Map := Map) m :=
  fun g x g' e => ⟨(h g x g' e).1, (h g x g' e).2.1⟩

theorem rb_bind {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : RB (Map := Map) m)
    (hf : ∀ a, RB (Map := Map) (f a)) : RB (Map := Map) (m >>= f) :=
  rb_iff.2 (Trip.bind' (fun _ _ _ a b => ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2 b.2⟩) (rb_iff.1 hm) fun a => rb_iff.1 (hf a))

theorem rb_pure {α : Type} (a : α) : RB (Map := Map) (pure a : CM Map α) := rb_ofUp (UpM.pure' a)

theorem rb_fail {α : Type} : RB (Map := Map) (fun _ => Option.none : CM Map α) := rb_ofUp UpM.fail

theorem rb_ite {α : Type} (c : Prop) [Decidable c] {a b : CM Map α}
    (ha : RB (Map := Map) a) (hb : RB (Map := Map) b) : RB (Map := Map) (if c then a else b) :=
  rb_iff.2 (Trip.ite' c (rb_iff.1 ha) (rb_iff.1 hb))

theorem rb_re : RB (Map := Map) (re : CM Map Nat) := rb_ofUp UpM.re'

theorem rb_emit (b : Blob) : RB (Map := Map) (emit b : CM Map Nat) := rb_ofUp (UpM.emit' b)

theorem rb_addOps (o : Nat) (A : List Pole) : RB (Map := Map) (addOps o A : CM Map Unit) := rb_ofUp (UpM.addOps' o A)

theorem rb_setTag (o : Nat) (region : List Nat) : RB (Map := Map) (setTag o region : CM Map Unit) :=
  rb_ofUp (UpM.setTag' o region)

theorem rb_get : RB (Map := Map) (get : CM Map (Comp.Gen Map)) := rb_ofUp UpM.get'

theorem rb_proxy (r o : Nat) : RB (Map := Map) (proxy r o : CM Map Nat) := rb_ofUp (UpM.proxy' r o)

theorem ku_re (ri : List Nat) : KUC (Map := Map) ri (re : CM Map Nat) (fun r => ri ++ [r]) := by
  intro g x g' e
  rw [re_apply] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨Nat.le_succ _, Nat.le_refl _, fun y => ?_⟩
  simp only [List.count_append, List.count_singleton, fr]
  by_cases e : g.re = y
  · subst e; simp
  · have : ¬ (g.re ≤ y ∧ y < g.re + 1) := fun h => e (by omega)
    simp [e, this]

theorem ku_emit (ri : List Nat) (b : Blob) : KUC (Map := Map) ri (emit b) (fun _ => ri) := ku_ofRB (rb_emit b) ri

theorem ku_addOps (ri : List Nat) (o : Nat) (A : List Pole) : KUC (Map := Map) ri (addOps o A) (fun _ => ri) :=
  ku_ofRB (rb_addOps o A) ri

theorem ku_setTag (ri : List Nat) (o : Nat) (region : List Nat) :
    KUC (Map := Map) ri (setTag o region) (fun _ => ri) := ku_ofRB (rb_setTag o region) ri

theorem ku_get (ri : List Nat) : KUC (Map := Map) ri (get : CM Map (Comp.Gen Map)) (fun _ => ri) := ku_ofRB rb_get ri

theorem ku_proxy (ri : List Nat) (r o : Nat) : KUC (Map := Map) ri (proxy r o) (fun _ => ri) := ku_ofRB (rb_proxy r o) ri

/-! ## The statement at run level -/

/-- **What a run owes, with no state**: from an `LG` goal, an `LG` result;
`re` and `bo` grow; every register occurs in the result's tree at most as
often as in the goal's, plus once if the run allocated it. -/
def KURun (rp : CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ (goal : CGoalL S) region (g g' : Comp.Gen Map) (x : NextL S), LG goal g → rp goal region g = some (x, g') →
    LG x.goal g' ∧ g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ ∀ y, (sarR x.laz).count y ≤ (sarG goal).count y + fr g.re g'.re y

end Raw
end SkaModel
end Formalization

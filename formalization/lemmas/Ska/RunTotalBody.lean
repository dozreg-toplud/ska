import lemmas.Ska.RunTotalRun
import lemmas.Ska.RawInvCLPair

/-!
# The body frame of a step (track W26)

The soft run's invariant `SoftHeads` keeps, at every entry, the shapes `+soft-emit` asks
(`SoftEntG`), along the frame `FrOff` of every step (`OkUp`).  `FrOff` lets an untagged old block
gain ops in front (`+add-ops`), so it cannot keep `last`'s empty body, the one item `MemFinS2` still
asks (`Comp.SoftRest`).  W21 section 7.1 (route (a)): a second frame, **`FrB E g g'`**: off a set `E`
of labels, an untagged block below the old label counter stays untagged and keeps its body.

Here the frame and its steps, as partial correctness (an equation of the step, no precondition):

* `FrB.refl`, `FrB.mono`, `FrB.trans` (the second step off labels of the first's set or made by
  the first), `FrB.tagged` (a label tagged before the step leaves the set: the frame reads untagged
  blocks only), `FrB.fresh` (a label not made before the step leaves it), `FrB.of_get`.
* The primitives: `frB_re`, `frB_onlyRe` (so `+sure-require-look`, `frB_sureRequireLook`), `frB_oo`,
  `frB_emit` (off nothing), `frB_emir` (off its label, or at a label with no block), `frB_setTag`
  (likewise), `frB_proxy` (off nothing), `frB_addOps` (off its label, or at a tagged label).
* `frB_walkLazy`: a walk whose gate has the frame off `E` at every entry has it.
* `body_up`: an empty body is kept along the frame at a label off its set.

What is left of route (a), in order (the plan, README Gaps): the frame as a second premise of
`OkUp` (same set `E` as `FrOff`), the `Ret` lemmas of the composite steps (`copyL`, `splitL`,
`intoL`, `forkL`, `+sect`, `pastL`, `lazyBound`, `simpleNextL`, `forl`, `doneBlocks`, `copyAll`,
`kerf`, `+mede`, `+collapse-lazy-atom`, `+crash-need`) with a frame conjunct, and `last.body = []`
in `SoftEntG`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The body frame of a step off a set `E` of labels** (track W26, W21 route (a)): the label
counter grows, and an untagged block below the old label counter, off `E`, stays untagged and keeps
its body.  `FrOff` (the frame of `OkUp`) gives the rest of the block (parameters, end). -/
structure FrB (E : Nat → Prop) (g g' : Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  frm : ∀ x b, ¬ E x → x < g.bo → ¬ HasT g x → HoonMap.get g.blocks x = some b →
    ¬ HasT g' x ∧ ∃ b', HoonMap.get g'.blocks x = some b' ∧ b'.body = b.body

section Frame
variable {E E' : Nat → Prop} {g g1 g' : Gen Map}

theorem FrB.refl (E : Nat → Prop) (g : Gen Map) : FrB E g g :=
  ⟨Nat.le_refl _, fun _ b _ _ ht e => ⟨ht, b, e, rfl⟩⟩

/-- A frame off a set is a frame off any larger set. -/
theorem FrB.mono (h : FrB E g g') (hE : ∀ x, E x → E' x) : FrB E' g g' :=
  ⟨h.bo, fun x b hx => h.frm x b fun h' => hx (hE x h')⟩

/-- **Two steps**: the second off labels of the first's set or made by the first. -/
theorem FrB.trans (h1 : FrB E g g1) (h2 : FrB E' g1 g') (hE : ∀ x, E' x → x < g.bo → E x) : FrB E g g' :=
  ⟨Nat.le_trans h1.bo h2.bo, fun x b hx hlt ht e => by
    obtain ⟨ht1, b1, e1, bb1⟩ := h1.frm x b hx hlt ht e
    obtain ⟨ht2, b2, e2, bb2⟩ := h2.frm x b1 (fun h => hx (hE x h hlt)) (Nat.lt_of_lt_of_le hlt h1.bo) ht1 e1
    exact ⟨ht2, b2, e2, bb2.trans bb1⟩⟩

/-- Two steps off one set. -/
theorem FrB.trans' (h1 : FrB E g g1) (h2 : FrB E g1 g') : FrB E g g' := h1.trans h2 fun _ h _ => h

/-- **A label tagged before the step leaves the set**: the frame reads untagged blocks only. -/
theorem FrB.tagged (h : FrB (fun x => E x ∨ HasT g x) g g') : FrB E g g' :=
  ⟨h.bo, fun x b hx hlt ht e => h.frm x b (fun h' => h'.elim hx ht) hlt ht e⟩

/-- **A label not made before the step leaves the set**: the frame reads old blocks only. -/
theorem FrB.fresh (h : FrB (fun x => E x ∨ g.bo ≤ x) g g') : FrB E g g' :=
  ⟨h.bo, fun x b hx hlt ht e => h.frm x b (fun h' => h'.elim hx fun h'' => absurd hlt (Nat.not_lt.mpr h'')) hlt ht e⟩

/-- **A step that keeps the blocks and the tags below the old counter** has the frame off any set. -/
theorem FrB.of_get (hbo : g.bo ≤ g'.bo) (hb : ∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x)
    (ht : ∀ x, x < g.bo → HasT g' x → HasT g x) : FrB E g g' :=
  ⟨hbo, fun x b _ hlt hnt e => ⟨fun h => hnt (ht x hlt h), b, by rw [hb x hlt]; exact e, rfl⟩⟩

/-- A step that keeps the blocks, the tags and the label counter. -/
theorem FrB.of_eq (hbo : g'.bo = g.bo) (hb : g'.blocks = g.blocks) (ht : g'.tags = g.tags) : FrB E g g' :=
  FrB.of_get (Nat.le_of_eq hbo.symm) (fun x _ => by rw [hb]) (fun x _ h => by unfold HasT at h ⊢; rw [← ht]; exact h)

/-- **An empty body is kept along the frame**, at an untagged old label off its set. -/
theorem body_up (h : FrB E g g') {x : Nat} (hx : ¬ E x) (hlt : x < g.bo) (ht : ¬ HasT g x) (hb : HasB g x)
    (h0 : ∀ b, HoonMap.get g.blocks x = some b → b.body = []) :
    ∀ b', HoonMap.get g'.blocks x = some b' → b'.body = [] := by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨-, b1, e1, bb⟩ := h.frm x b hx hlt ht e
  intro b' e'
  rw [e1] at e'; cases e'
  rw [bb]; exact h0 b e

end Frame

/-! ## The primitives (partial correctness) -/

section Prim
variable {E : Nat → Prop} {g g' : Gen Map}

theorem frB_onlyRe (h : OnlyRe g g') : FrB E g g' := by
  obtain ⟨k, rfl, -⟩ := h
  exact FrB.of_eq rfl rfl rfl

theorem frB_re {r : Nat} (h : (re : CM Map Nat) g = some (r, g')) : FrB E g g' := by
  simp only [re, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact FrB.of_eq rfl rfl rfl

theorem frB_oo {o : Nat} (h : (oo : CM Map Nat) g = some (o, g')) : FrB E g g' := by
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact FrB.of_get (Nat.le_succ _) (fun _ _ => rfl) fun _ _ h => h

/-- `+emit` writes at the label it makes. -/
theorem frB_emit {b : Blob} {o : Nat} (h : (emit b : CM Map Nat) g = some (o, g')) : FrB E g g' := by
  rw [emit_apply] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine FrB.of_get (Nat.le_succ _) (fun x hx => ?_) fun _ _ h => h
  show HoonMap.get (if g.drop then g.blocks else HoonMap.put g.blocks g.bo b) x = _
  split
  · rfl
  · rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hx)]

/-- `+emir` at a label of the set, or at one with no block. -/
theorem frB_emir {o : Nat} {b : Blob} {u : Unit} (h : (emir o b : CM Map Unit) g = some (u, g'))
    (hE : E o ∨ ¬ HasB g o) : FrB E g g' := by
  simp only [emir, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  split
  · exact FrB.refl E g
  · refine ⟨Nat.le_refl _, fun x b0 hx hlt ht e => ⟨ht, ?_⟩⟩
    by_cases hxo : x = o
    · subst hxo
      rcases hE with hE | hE
      · exact absurd hE hx
      · exact absurd (by unfold HasB; rw [e]; rfl) hE
    · exact ⟨b0, by show HoonMap.get (HoonMap.put g.blocks o b) x = _; rw [HoonMap.get_put, if_neg hxo]; exact e, rfl⟩

/-- `+set-tag` at a label of the set, or at one with no block, or one not made yet. -/
theorem frB_setTag {o : Nat} {region : List Nat} {u : Unit} (h : (setTag o region : CM Map Unit) g = some (u, g'))
    (hE : E o ∨ ¬ HasB g o ∨ g.bo ≤ o) : FrB E g g' := by
  simp only [setTag, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  split
  · exact FrB.refl E g
  · refine ⟨Nat.le_refl _, fun x b0 hx hlt ht e => ⟨fun h' => ?_, b0, e, rfl⟩⟩
    unfold HasT at h' ht
    simp only [HoonMap.get_put] at h'
    split at h'
    · rename_i hxo
      subst hxo
      rcases hE with hE | hE | hE
      · exact hx hE
      · exact hE (by unfold HasB; rw [e]; rfl)
      · exact absurd hlt (Nat.not_lt.mpr hE)
    · exact ht h'

/-- `+proxy` writes no block and no tag. -/
theorem frB_proxy {r o p : Nat} (h : (proxy r o : CM Map Nat) g = some (p, g')) : FrB E g g' := by
  by_cases hd : g.drop = true
  · simp only [proxy, hd, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact FrB.of_eq rfl rfl rfl
  · simp only [proxy, hd, Bool.false_eq_true, if_false] at h
    obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact FrB.of_eq rfl rfl rfl

/-- `+add-ops` at a label of the set, or at a tagged one, or at one not made yet. -/
theorem frB_addOps {o : Nat} {ops : List Pole} {u : Unit} (h : addOps o ops g = some (u, g'))
    (hE : E o ∨ HasT g o ∨ g.bo ≤ o) : FrB E g g' := by
  unfold addOps at h
  by_cases hd : g.drop = true
  · rw [if_pos hd] at h; cases h; exact FrB.refl E g
  · rw [if_neg hd] at h
    obtain ⟨b, eb, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨Nat.le_refl _, fun x b0 hx hlt ht e0 => ⟨ht, ?_⟩⟩
    by_cases hxo : x = o
    · subst hxo
      rcases hE with hE | hE | hE
      · exact absurd hE hx
      · exact absurd hE ht
      · exact absurd hlt (Nat.not_lt.mpr hE)
    · exact ⟨b0, by show HoonMap.get (HoonMap.put g.blocks o _) x = _; rw [HoonMap.get_put, if_neg hxo]; exact e0, rfl⟩

/-- `+sure-require-look` grows `re` only. -/
theorem frB_sureRequireLook {sur : Sure S} {ned : Need} (h : sureRequireLook sur g = some (ned, g')) : FrB E g g' := by
  obtain ⟨k, e⟩ := (sureRequireLook_spec h).gen
  rw [e]; exact FrB.of_eq rfl rfl rfl

/-- **A walk whose gate has the frame off `E` at every entry has it.** -/
theorem frB_walkLazy {f : Nat → Sure S → CM Map Unit} {o : Nat} {l : Lazy S}
    (hf : ∀ e ∈ (o, l) :: entries l, ∀ a b, FrB E g a → f e.1 e.2.sure a = some ((), b) → FrB E a b)
    (h : walkLazy f o l g = some ((), g')) : FrB E g g' :=
  Raw.walkLazy_inv (W := fun a => FrB E g a) (fun e he a b ha hb => ha.trans' (hf e he a b ha hb)) (FrB.refl E g) h

end Prim

#check @FrB.trans
#check @FrB.tagged
#check @FrB.fresh
#check @body_up
#check @frB_emit
#check @frB_emir
#check @frB_setTag
#check @frB_proxy
#check @frB_addOps
#check @frB_sureRequireLook
#check @frB_walkLazy
#print axioms frB_addOps
#print axioms frB_walkLazy

end Comp
end SkaModel
end Formalization

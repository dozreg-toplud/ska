import lemmas.Ska.CompModel

/-!
# The triple, once

`Trip π I K P m Q` (track O7): over any `StateT σ Option` whose state projects to a `Gen` by `π`,
from the state invariant `I` and `P`, a run of `m` keeps `I`, relates its two ends by `K` and
meets `Q`.  Its laws are proved here once: `pure'`, `bind'`, `fail`, `ite'`, `conseq`, `monoK`,
`frame`, `atStart`, `ofRuns`, `of_end` (track M38).  Moved here from `RawInvCAT.lean` by track
M41, so that the calculi below that file can be its instances, and with the laws of its RELATION
instances (no invariant, no pre, no post: "every run of `m` relates its ends by `K`"): `rel`,
`ofRel`, `ofSame`, `foldl'`.  The relation calculi `KT` (`CompTagKeep.lean`), `KC` (`CompCond.lean`)
and `QM` (`RawInvCQ.lean`) are such instances, and so is the order `UpM` (`GenUp.lean`); `KD` was one
until track M50 deleted it onto the order.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Comp

/-! ## The triple, once -/

section Trip

variable {Map : Type → Type}

theorem sbind_apply {σ α β : Type} (x : StateT σ Option α) (f : α → StateT σ Option β) (s : σ) :
    (x >>= f) s = (x s).bind fun p => f p.1 p.2 := rfl

/-- **The triple** over any `StateT σ Option` whose state projects to a `Gen` by `π`, with a
state invariant `I` and a relation `K` between the two ends of a run: from `I` and `P`, a run of
`m` keeps `I`, relates its ends by `K` and meets `Q`.  `HT` (`RawInvCAT.lean`) is the instance at
`ATS` (jumps down, closed) and `KP` (no re-pointing); `GTrip` (`RawStRun.lean`) at `RG` and the
frame `Fr T`.  A lemma that needs `K` reflexive or transitive takes it as an argument. -/
structure Trip {σ α : Type} (π : σ → Comp.Gen Map) (I : Comp.Gen Map → Prop)
    (K : Comp.Gen Map → Comp.Gen Map → Prop) (P : σ → Prop) (m : StateT σ Option α) (Q : α → σ → Prop) : Prop where
  run : ∀ s x s', I (π s) → P s → m s = some (x, s') → I (π s') ∧ K (π s) (π s') ∧ Q x s'

namespace Trip

variable {σ : Type} {π : σ → Comp.Gen Map} {I : Comp.Gen Map → Prop} {K : Comp.Gen Map → Comp.Gen Map → Prop}

theorem pure' {α : Type} {P : σ → Prop} {Q : α → σ → Prop} {a : α} (hK : ∀ g, K g g) (h : ∀ s, P s → Q a s) :
    Trip π I K P (pure a : StateT σ Option α) Q :=
  ⟨fun s x s' A p e => by cases e; exact ⟨A, hK _, h s p⟩⟩

theorem bind' {α β : Type} {P : σ → Prop} {R : α → σ → Prop} {Q : β → σ → Prop}
    {m : StateT σ Option α} {f : α → StateT σ Option β} (hK : ∀ g0 g1 g2, K g0 g1 → K g1 g2 → K g0 g2)
    (hm : Trip π I K P m R) (hf : ∀ a, Trip π I K (R a) (f a) Q) : Trip π I K P (m >>= f) Q :=
  ⟨fun s x s' A p h => by
    rw [sbind_apply] at h
    obtain ⟨⟨a, s1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨A1, F1, r1⟩ := hm.run s a s1 A p h1
    obtain ⟨A2, F2, q2⟩ := (hf a).run s1 x s' A1 r1 h2
    exact ⟨A2, hK _ _ _ F1 F2, q2⟩⟩

theorem fail {α : Type} {P : σ → Prop} {Q : α → σ → Prop} : Trip π I K P (fun _ => Option.none : StateT σ Option α) Q :=
  ⟨fun _ _ _ _ _ h => by cases h⟩

theorem ite' {α : Type} {P : σ → Prop} {Q : α → σ → Prop} (c : Prop) [Decidable c] {a b : StateT σ Option α}
    (ha : Trip π I K P a Q) (hb : Trip π I K P b Q) : Trip π I K P (if c then a else b) Q := by
  split
  · exact ha
  · exact hb

theorem conseq {α : Type} {P P' : σ → Prop} {Q Q' : α → σ → Prop} {m : StateT σ Option α}
    (h : Trip π I K P m Q) (hp : ∀ s, P' s → P s) (hq : ∀ x s, Q x s → Q' x s) : Trip π I K P' m Q' :=
  ⟨fun s x s' A p e => by
    obtain ⟨A1, F1, q1⟩ := h.run s x s' A (hp s p) e
    exact ⟨A1, F1, hq x s' q1⟩⟩

theorem monoK {α : Type} {K' : Comp.Gen Map → Comp.Gen Map → Prop} {P : σ → Prop} {Q : α → σ → Prop}
    {m : StateT σ Option α} (h : Trip π I K P m Q) (hK : ∀ g g', K g g' → K' g g') : Trip π I K' P m Q :=
  ⟨fun s x s' A p e => by
    obtain ⟨A1, F1, q1⟩ := h.run s x s' A p e
    exact ⟨A1, hK _ _ F1, q1⟩⟩

/-- A `F` that `K` keeps rides along. -/
theorem frame {α : Type} {P F : σ → Prop} {Q : α → σ → Prop} {m : StateT σ Option α}
    (h : Trip π I K P m Q) (hF : ∀ s s', K (π s) (π s') → F s → F s') :
    Trip π I K (fun s => P s ∧ F s) m (fun x s => Q x s ∧ F s) :=
  ⟨fun s x s' A p e => by
    obtain ⟨A1, F1, q1⟩ := h.run s x s' A p.1 e
    exact ⟨A1, F1, q1, hF s s' F1 p.2⟩⟩

/-- **The start state rides along**: `Q` may name it. -/
theorem atStart {α : Type} {P : σ → Prop} {Q : σ → α → σ → Prop} {m : StateT σ Option α}
    (h : ∀ s0, Trip π I K (fun s => P s ∧ s = s0) m (Q s0)) : Trip π I K P m (fun x s' => ∃ s0, Q s0 x s') :=
  ⟨fun s x s' A p e => by
    obtain ⟨A1, F1, q1⟩ := (h s).run s x s' A ⟨p, rfl⟩ e
    exact ⟨A1, F1, s, q1⟩⟩

/-- **A program whose every run is a run of one of a family** has what the whole family has
(the one case split of a model, proved once on runs). -/
theorem ofRuns {α ι : Type} {P : σ → Prop} {Q : α → σ → Prop} {m : StateT σ Option α}
    {m' : ι → StateT σ Option α} (hr : ∀ s x s', m s = some (x, s') → ∃ i, m' i s = some (x, s'))
    (h : ∀ i, Trip π I K P (m' i) Q) : Trip π I K P m Q :=
  ⟨fun s x s' A hP e => by
    obtain ⟨i, e'⟩ := hr s x s' e
    exact (h i).run s x s' A hP e'⟩

/-- **A step given by its end state** (track M38): when every run of `m` from `s` returns `f s` in
`F s` (a helper's spec, e.g. `forl_eq`), the triple is a fact of `s` and `F s` alone. -/
theorem of_end {α : Type} {P : σ → Prop} {Q : α → σ → Prop} {m : StateT σ Option α} {f : σ → α} {F : σ → σ}
    (hm : ∀ s x s', m s = some (x, s') → x = f s ∧ s' = F s)
    (h : ∀ s, I (π s) → P s → I (π (F s)) ∧ K (π s) (π (F s)) ∧ Q (f s) (F s)) : Trip π I K P m Q :=
  ⟨fun s x s' A p e => by obtain ⟨rfl, rfl⟩ := hm s x s' e; exact h s A p⟩

/-! ### The relation instances (track M41)

`Trip π (fun _ => True) K (fun _ => True) m (fun _ _ => True)`: every run of `m` relates its two
ends by `K`.  The relation calculi are such instances, so `pure'` (at `K` reflexive), `bind'` (at
`K` transitive), `fail`, `ite'` and `monoK` (a weaker relation, e.g. a clause of the order) are
theirs; the four below are the rest of their combinator laws. -/

/-- **The relation of a relation instance**, read off every run. -/
theorem rel {α : Type} {m : StateT σ Option α}
    (h : Trip π (fun _ => True) K (fun _ => True) m (fun _ _ => True)) :
    ∀ s x s', m s = some (x, s') → K (π s) (π s') :=
  fun s x s' e => (h.run s x s' trivial trivial e).2.1

/-- **A relation instance from the runs.** -/
theorem ofRel {α : Type} {P : σ → Prop} {m : StateT σ Option α} (h : ∀ s x s', m s = some (x, s') → K (π s) (π s')) :
    Trip π (fun _ => True) K P m (fun _ _ => True) :=
  ⟨fun s x s' _ _ e => ⟨trivial, h s x s' e, trivial⟩⟩

/-- **A step that keeps the state** (`get`, `liftO`, a read) meets every reflexive `K`. -/
theorem ofSame {α : Type} {P : σ → Prop} {m : StateT σ Option α} (hK : ∀ g, K g g)
    (hm : ∀ s x s', m s = some (x, s') → s' = s) : Trip π I K P m (fun _ _ => True) :=
  ⟨fun s x s' A _ e => by obtain rfl := hm s x s' e; exact ⟨A, hK _, trivial⟩⟩

/-- **A fold of steps** each of which keeps the triple. -/
theorem foldl' {α β : Type} {P : σ → Prop} {Q : α → σ → Prop} (f : StateT σ Option α → β → StateT σ Option α)
    (hf : ∀ acc b, Trip π I K P acc Q → Trip π I K P (f acc b) Q) :
    ∀ (l : List β) (acc : StateT σ Option α), Trip π I K P acc Q → Trip π I K P (l.foldl f acc) Q
  | [], _, h => h
  | b :: l, acc, h => foldl' f hf l (f acc b) (hf acc b h)

end Trip

end Trip

end Raw
end SkaModel
end Formalization

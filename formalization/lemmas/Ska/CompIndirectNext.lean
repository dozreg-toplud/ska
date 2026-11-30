import lemmas.Ska.CompIndirectWrap

/-!
# The indirect call at a `%next` goal: the step from the run's jump

README Gaps 12.13 (sixteenth session), the first step of the indirect call
under the parents of `FragU`.  At a goal `%next laz th` the case `%2` of
`runLC` is the one of the top (`runLC_n2_none`) with `+simple-next` the
identity and the `+kerf` block `out` hopping to `th` after the ops of
`+kern` that take the product register `pro` apart into `laz`'s registers,
instead of the block `don`.  So the code from the run's jump is: the runs of
`p` and `q` (`indirect_mid`'s `RunOKNV` of the cons `[p q]` into the `%nok`
block `o`), the `%nok` block (`goJ_nok`, the oracle at a new state), then
the block `out` at that new state.

The relation for code that calls is `GoalSemCM` (`CompCallStep.lean`), not
a property `Φ` of the code as at the top: at the top the code after the
call is the fixed `mov`, `don`, so a `Φ` naming the whole run to the end is
enough, but under a parent the code goes on at the goal's jump `th`, which
the parent's later parts own, and the parent needs to know at which state
and with which registers (`GoesC`: a state `st'` with `Inv` and bigger
needs, registers holding the goal's need and keeping `K`).  `GoalSemCM` says
that, with `+mink`'s tone for the crash cases, and the pure parts' relations
lift to it at the same state (`goalSemC_of_goalSem`).

`indirect_semN`: from the run of `[p q]` into `o` (its `GoalSem` at the
pair of the products, the oracle untouched), the `%nok` block at `o` and
what the block `out` does with a product in `pro` at every state
(`OutNext`, which `kern_spec` is to give for the block of `+kerf`), the code
from the run's jump meets `GoalSemCM` at the goal `%next laz th` for
`+mink`'s tone on the formula (`MinkN2`, so any `Annot` of `[2 p q]` but the
bare ones).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Any goal -/

section
variable {lib : Lib} {σ : Type} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {c : Straight Map} {gul : Noun}

theorem returnsC_step {st st' : σ} {regs regs' : Map (Option Noun)} {t : Trace} {je je' : Jmp} {r : Tone}
    (hν : ν st ≤ ν st') (e : goJ lib O c gul st regs t je = goJ lib O c gul st' regs' t je')
    (H : ReturnsC lib O c gul Inv ν st' regs' t je' r) : ReturnsC lib O c gul Inv ν st regs t je r := by
  obtain ⟨ton, st'', hI, hle, he, hr⟩ := H
  exact ⟨ton, st'', hI, Needs.le_trans hν hle, e.trans he, hr⟩

theorem goesC_step {K : Nat → Prop} {st st' : σ} {regs regs' : Map (Option Noun)} {t : Trace} {je je' j : Jmp}
    {Q : Map (Option Noun) → Prop} (hν : ν st ≤ ν st')
    (hk : ∀ x, K x → SkaModel.read x regs' = SkaModel.read x regs)
    (e : goJ lib O c gul st regs t je = goJ lib O c gul st' regs' t je')
    (H : GoesC lib O c gul Inv ν K st' regs' t je' j Q) : GoesC lib O c gul Inv ν K st regs t je j Q := by
  obtain ⟨st'', regs'', hI, hle, hq, hk', he⟩ := H
  exact ⟨st'', regs'', hI, Needs.le_trans hν hle, hq, fun x hx => (hk' x hx).trans (hk x hx), e.trans he⟩

/-- **`GoalSemCM` moves back over a step** of the code that goes from
`(st, regs, je)` to `(st', regs', je')` with the needs grown and the kept
registers kept. -/
theorem goalSemCM_step {K : Nat → Prop} {st st' : σ} {regs regs' : Map (Option Noun)} {t tm : Trace}
    {je je' : Jmp} (hν : ν st ≤ ν st') (hk : ∀ x, K x → SkaModel.read x regs' = SkaModel.read x regs)
    (e : goJ lib O c gul st regs t je = goJ lib O c gul st' regs' t je') :
    ∀ (goal : CGoal S) (r : Tone), GoalSemCM lib O c gul Inv ν K st' regs' t tm je' goal r →
      GoalSemCM lib O c gul Inv ν K st regs t tm je goal r
  | CGoal.done, _, H => returnsC_step hν e H
  | CGoal.next _ _, Tone.zero _, H =>
      ⟨fun hf => goesC_step hν hk e (H.1 hf), fun hf => returnsC_step hν e (H.2 hf)⟩
  | CGoal.next _ _, Tone.one _, H => returnsC_step hν e H
  | CGoal.next _ _, Tone.two _, H => returnsC_step hν e H
  | CGoal.pick _ _, Tone.zero _, H =>
      ⟨fun h0 => goesC_step hν hk e (H.1 h0), fun h1 => goesC_step hν hk e (H.2.1 h1),
        fun a b => returnsC_step hν e (H.2.2 a b)⟩
  | CGoal.pick _ _, Tone.one _, H => returnsC_step hν e H
  | CGoal.pick _ _, Tone.two _, H => returnsC_step hν e H

/-- A tone that is no product is returned, for every goal. -/
theorem goalSemCM_ret {K : Nat → Prop} {st : σ} {regs : Map (Option Noun)} {t tm : Trace} {je : Jmp} :
    ∀ (goal : CGoal S) (r : Tone), (∀ p, r ≠ Tone.zero p) → ReturnsC lib O c gul Inv ν st regs t je r →
      GoalSemCM lib O c gul Inv ν K st regs t tm je goal r
  | CGoal.done, _, _, H => H
  | CGoal.next _ _, Tone.zero p, hn, _ => absurd rfl (hn p)
  | CGoal.next _ _, Tone.one _, _, H => H
  | CGoal.next _ _, Tone.two _, _, H => H
  | CGoal.pick _ _, Tone.zero p, hn, _ => absurd rfl (hn p)
  | CGoal.pick _ _, Tone.one _, _, H => H
  | CGoal.pick _ _, Tone.two _, _, H => H

end

/-- **What the block `out` does with a product in `pro`** for any goal, at
every state where `Inv` holds. -/
def OutGoal (lib : Lib) {σ : Type} (O : Oracle σ) (c : Straight Map) (gul : Noun) (Inv : σ → Prop)
    (ν : σ → Needs) (K : Nat → Prop) (pro out : Nat) (goal : CGoal S) : Prop :=
  ∀ (st : σ) (regs : Map (Option Noun)) (ti tm : Trace) (p : Noun), Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
    SkaModel.read pro regs = some p →
    GoalSemCM lib O c gul Inv ν K st regs ti tm (jmp0 out) goal (Tone.zero p)

end Comp
end SkaModel
end Formalization

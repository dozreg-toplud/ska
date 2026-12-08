import lemmas.Ska.RawInvCLKURunS
import lemmas.Ska.OptTrim

/-!
# Why the run calculus cannot carry `RunBrH` yet (track HT2, 2026-12-09: a finding)

`RunBrH` (`Glue/MonoTrim.lean`) is the bracket of the trace hints on the raw blocks after the whole-subject
hinted run and the top `+kerf`.  The natural run invariant is a family over the calculus' goal stack:
`BrAll bl K` (every block's body takes its stack `K x` to the stack of each jump target) with the targets of
each stack element at one level.  The calculus' bundle at the hinted run (`kur_runH`, `KUStepsGS` at the hint
switch `Hh = true`) asks every family, through `KUStepsG.same` (`KUStepsI.neutral` at the class `NCRh true`,
i.e. `NCR`), to survive EVERY neutral step, and `NC.addOps'` puts `addOps o A` with ANY ops `A` in that
class.  An unmatched trace op put in front of a block breaks the bracket for good, so no bracket family meets
the field:

* `BrAll`: the bracket on every block at a stack assignment;
* **`not_neutral_brAll`**: `KUStepsI` at the family `∃ K, BrAll s.g.blocks K` and the class `NCRh true` is
  FALSE (a one-block state bracketed at the empty stack; `addOps` of a `%spot` push in front of it; then no
  `K` brackets it).

The same holds of `KUStepsG.hop` and `tail` (`BlobOk true` admits any body: a hop block whose body pushes a
frame its target's stack does not hold), and of a "reads" family for `LiveUndefH` (an op added in front may
read any register).  What the calculus needs for both (README Gaps, HT2; report section 7): the neutral class,
`hop`, `tail` and `hopJoin` restricted by an op predicate (the run's own neutral steps add only `NoFrame`
ops: `+kern`'s `kernNeed`, `+collapse-lazy-atom`'s and `+mede`'s moves, constants and cell tests), the
hint pair (`%hde` epilogue, the body's run, `+lazy-bound`, `%hdp` prologue) as steps that move the top's ghost
(the frame pushed for the body's run, popped at the prologue), and a frame law `enter`/`leave` that relates
the sub-run's ghost to the caller's (the leave law with an unrelated ghost loses the level).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy Raw

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The trace hints bracketed on every block** at the stack assignment `K` (`TrimBr` without the entry and
the reachability). -/
def BrAll (bl : Map Blob) (K : Nat → List (Option TKey)) : Prop :=
  ∀ x b, HoonMap.get bl x = some b → ∃ g, brBody (K x) b.body = some g ∧ ∀ j ∈ getJmps b.fin, K j.there = g

/-- **The calculus' neutral class at the hinted run is too wide for a bracket family** (track HT2): the field
`KUStepsI.neutral` at the family "some stack assignment brackets every block" and the class `NCRh true` fails at
`addOps 1 [%hdp %spot 0 0]` on the state whose only block `1` hops to itself with an empty body. -/
theorem not_neutral_brAll :
    ¬ KUStepsI S Map GenSf.g (fun m => liftS m) (fun s => ∃ K, BrAll s.g.blocks K) (fun _ m => NCRh true m) False := by
  intro Ki
  let b1 : Blob := ⟨[], [], Termin.hop (jmp0 1)⟩
  let g : Comp.Gen Map := { (gen0 : Comp.Gen Map) with blocks := HoonMap.put HoonMap.empty 1 b1 }
  let ops : List Pole := [Pole.hdp Tag.spot 0 (A 0)]
  have hC : NCRh true (addOps (Map := Map) 1 ops) := ⟨NC.addOps' 1 ops, RGK.ofQM (QM.addOps' 1 ops)⟩
  have hgrow : ∀ (g g' : Comp.Gen Map) x, True → (addOps 1 ops : CM Map Unit) g = some (x, g') →
      g.re ≤ g'.re ∧ g.bo ≤ g'.bo := by
    intro g g' x _ e
    unfold addOps at e
    split at e
    · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.mp e
      cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have K := Ki.neutral (P := fun _ => True) (ri := []) hC (fun g x g' _ e => hgrow g g' x trivial e)
  have hb1 : HoonMap.get g.blocks 1 = some b1 := by simp [g, HoonMap.get_put]
  have e : (liftS (addOps (Map := Map) 1 ops)) (GenSf.ofGen g) =
      some ((), ⟨{ g with blocks := HoonMap.put g.blocks 1 { b1 with body := ops ++ b1.body } }, HoonMap.empty⟩) := by
    simp [liftS, addOps, GenSf.ofGen, g, gen0, hb1]
  have I0 : ∃ K, BrAll (GenSf.ofGen g).g.blocks K := by
    refine ⟨fun _ => [], fun x b hb => ?_⟩
    by_cases hx : x = 1
    · subst hx
      simp only [GenSf.ofGen, hb1, Option.some.injEq] at hb
      subst hb
      exact ⟨[], rfl, fun _ _ => rfl⟩
    · simp [GenSf.ofGen, g, HoonMap.get_put, hx, HoonMap.get_empty] at hb
  have gx : GXD noD (GenSf.ofGen g).g ((fun _ => ([] : List Nat)) (GenSf.ofGen g) ++ []) := by
    intro y; simp only [noD, List.append_nil, List.count_nil]; split <;> omega
  obtain ⟨K1, hK⟩ := K (GenSf.ofGen g) () _ trivial e I0 gx
  obtain ⟨g', hg, hj⟩ := hK 1 ⟨[], ops, Termin.hop (jmp0 1)⟩ (by simp [HoonMap.get_put, b1])
  have hl := hj (jmp0 1) (by simp [getJmps])
  have hk : traceKey (Pole.hdp Tag.spot 0 (A 0)) = some (true, TKey.clue Tag.spot 0) := by simp [traceKey]
  simp only [ops, brBody, brOp, hk, Option.bind_some, Option.some.injEq] at hg
  subst hg
  have := congrArg List.length hl
  simp [jmp0] at this

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.BrAll
open Formalization SkaModel Glue in
#check @Glue.not_neutral_brAll
open Formalization SkaModel Glue in
#print axioms Glue.not_neutral_brAll

import lemmas.Ska.RunAsserts
import lemmas.Ska.SccLoopSoft2

/-!
# Step 1 of `RunAsserts.lean` for the soft run `runLCS2` (track W8, 2026-12-06)

`runLCHR_args` says that `runLCHR` never returns a jump with arguments from a goal with none.
The soft run of the SCC loop's final pass and of the one-bell compile, `runLCS2 env snd`, is a
different function (it threads `soft.gen`, `CMS`), so the same is proved of it here, with the SAME
`Ends` (generalized by this track to every `StateT σ Option`) and the same tactic `ends`, which
gets two more rules: a lifted step (`Ends.liftS`) and a read of `soft.gen` (`Ends.withSoft`).

* `sixNextLCS_ends`, `callLS_ends`: the case `%6` under `%next` and the case `%2` return a fresh
  block whatever the runs of their parts return (every path ends in `+copy`).
* **`runLCS2_args`**: `RunNoArgs` of `runLCS2 env snd sup nm` at every `env`, `snd`, `sup`, nomm.
* **`runLCS2_done_args`**: the `%done` run's result passes no argument (`nex.th.args = []`, the
  item of the fields `run` and `ans`, `MemFinS2` and `OneAnsT`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- A step of `CM` lifted to `CMS` returns what the step returns. -/
theorem Ends.liftS {α : Type} {Q : α → Prop} {m : CM Map α} (h : Ends Q m) :
    Ends Q (Comp.liftS m : CMS Map α) := by
  intro s x s' e
  obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 e
  cases h2
  exact h _ _ _ h1

/-- A step that reads `soft.gen`. -/
theorem Ends.withSoft {α : Type} {Q : α → Prop} {k : (Nat → Bool) → CMS Map α} (h : ∀ sf, Ends Q (k sf)) :
    Ends Q (Comp.withSoft k) := fun s x s' e => h _ s x s' e

macro_rules | `(tactic| ends_step) => `(tactic| refine Ends.withSoft fun _ => ?_)
macro_rules | `(tactic| ends_step) => `(tactic| refine Ends.liftS ?_)

section
variable [HoonMapKeys Map]

theorem sixNextForkCS_ends (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S))
    (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    Ends NoArgs (sixNextForkCS cod rp rq rr p laz th region) := by
  unfold sixNextForkCS; ends

theorem sixNextSimpleCS_ends (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S))
    (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    Ends NoArgs (sixNextSimpleCS cod rp rq rr p laz th region) := by
  unfold sixNextSimpleCS; ends

/-- **The soft case `%6` under `%next` returns a fresh block**, whatever the runs of its parts
return. -/
theorem sixNextLCS_ends (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) (p q r : Nomm) :
    ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
      Ends NoArgs (sixNextLCS cod snd rp rq rr p q r fuel laz th region)
  | 0, _, _, _ => by unfold sixNextLCS; exact Ends.fail
  | fuel + 1, laz, th, region => by
    unfold sixNextLCS
    split
    · exact Ends.fail
    · exact Ends.bindP (sixNextLCS_ends cod snd rp rq rr p q r fuel _ _ _) fun nex h =>
        Ends.liftS (copyAll_ends _ h)
    · split
      · refine Ends.withSoft fun sf => ?_
        split
        · refine Ends.bind' fun x => ?_
          exact sixNextLCS_ends cod snd rp rq rr p q r fuel _ _ _
        · exact sixNextForkCS_ends cod rp rq rr p laz th region
      · exact sixNextSimpleCS_ends cod rp rq rr p laz th region

end

/-- **The soft case `%2` returns a fresh block**, whatever the runs of its parts return. -/
theorem callLS_ends (env : CallEnv) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    Ends NoArgs (callLS env rp rq p q info sup goal region) := by
  unfold callLS; ends

/-- **Step 1 for the soft run**: from a goal whose jumps pass no argument, every run of
`runLCS2 env snd sup nm` returns a jump that passes none, at every `env`, `snd`, `sup` and nomm. -/
theorem runLCS2_args [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunNoArgs (runLCS2 (S := S) (Map := Map) env snd sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup goal region hg
    unfold runLCS2
    ends
  | n0 ax =>
    intro sup goal region hg
    unfold runLCS2
    refine Ends.liftS ?_
    unfold runLC runLCG runLCX
    split
    · exact bombL_ends _
    · refine Ends.bindP (simpleNextL_ends hg) fun nex h => ?_
      split
      · exact Ends.pure' h
      · split
        · exact Ends.pure' h
        · exact Ends.fail
  | n1 k =>
    intro sup goal region hg
    unfold runLCS2
    split
    · ends
    · refine Ends.liftS ?_
      unfold runLC runLCG runLCX
      split
      · ends
      · split
        · exact Ends.pure' hg.1
        · split
          · exact Ends.pure' hg.2
          · exact bombL_ends _
      · ends
  | n2 p q info ihp ihq =>
    intro sup goal region hg
    unfold runLCS2
    exact callLS_ends env _ _ p q info sup goal region
  | n3 p ihp =>
    intro sup goal region hg
    unfold runLCS2
    split
    · split
      · exact ihp sup _ region hg
      · refine Ends.bind' fun a => ?_
        split
        · exact Ends.fail
        · refine Ends.bind' fun x => Ends.bind' fun r' => Ends.bind' fun oc => ?_
          exact ihp sup _ region rfl
    · refine Ends.bind' fun r => Ends.bind' fun oc => ?_
      exact ihp sup _ region rfl
    · refine Ends.bind' fun x => Ends.bind' fun r => Ends.bind' fun oc => ?_
      exact ihp sup _ region rfl
  | n4 p ihp =>
    intro sup goal region hg
    unfold runLCS2
    split
    · refine Ends.bind' fun pro => Ends.bind' fun arg => Ends.bind' fun o => ?_
      exact ihp sup _ region rfl
    · refine Ends.bind' fun pro => Ends.bind' fun arg => Ends.bind' fun o => ?_
      exact ihp sup _ region rfl
    · refine Ends.bind' fun a => Ends.bind' fun x => Ends.bind' fun arg => Ends.bind' fun o => ?_
      exact ihp sup _ region rfl
  | n5 p q ihp ihq =>
    intro sup goal region hg
    unfold runLCS2
    ends
  | n6 p q r ihp ihq ihr =>
    intro sup goal region hg
    unfold runLCS2
    split
    · exact sixNextLCS_ends _ _ _ _ _ p q r 3 _ _ region
    · ends
  | n7 p q ihp ihq =>
    intro sup goal region hg
    unfold runLCS2
    exact Ends.bindP (ihq (some p) goal region hg) fun nex h => ihp sup _ region h
  | n10 a v q ihv ihq =>
    intro sup goal region hg
    unfold runLCS2
    ends
  | n11s tag q body ihq =>
    intro sup goal region hg
    unfold runLCS2
    split
    · exact ihq sup goal region hg
    · ends
  | n11d tag h q body ihh ihq =>
    intro sup goal region hg
    unfold runLCS2
    split
    · refine Ends.bindP (ihq sup goal region hg) fun nexFol hf => ?_
      split
      · exact Ends.pure' hf
      · ends
    · ends
  | n12 p q ihp ihq =>
    intro sup goal region hg
    unfold runLCS2
    ends
  | mean p b q body k ihp ihq =>
    intro sup goal region hg
    unfold runLCS2
    dsimp only
    split
    · exact Ends.fail
    · ends

/-- **The `%done` run's jump passes no argument** (the item `nex.th.args = []` of `MemFinS2` and
`OneAnsT`), from every state. -/
theorem runLCS2_done_args [HoonMapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {sup : Option Nomm} {nm : Nomm} {region : List Nat} {gs gs1 : GenSf Map} {nex : NextL S}
    (h : runLCS2 env snd sup nm (CGoalL.done : CGoalL S) region gs = some (nex, gs1)) : nex.th.args = [] :=
  runLCS2_args env snd nm sup CGoalL.done region trivial gs nex gs1 h

#check @runLCS2_args
#check @runLCS2_done_args

end Comp
end SkaModel
end Formalization

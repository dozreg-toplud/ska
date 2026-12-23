import lemmas.Total.WalkMono

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Where the model's walks read a need: an absent need stops the walk (track TOT, run twenty-seven)

The base cases of the clause "asked" of `Dem.miss` (`DemBridge.lean`): the Nock compiles a callee on demand where
`+callee-need` finds no straight (Hoon 4589); the model's walk of the SAME node, under any environment that has no
need of that bell, does not return.  With the monotony (`WalkMono.lean`: the walks in front of the node return the
same under a larger environment) this gives, node by node up to the member, "the model's compile without the
straight of `k` does not return".

* `SNone f`: the computation returns on no state; `SNone.bind_left`, `SNone.bind_right`.
* mono `|`: `callLS_ask` (a direct call that is not dropped and has no cell key), `runLCS2_two_ask`,
  `runLCS2_mean_ask` (a `%mean` with no constant).
* mono `&`: `callDMR_ask`, `runLCHR_two_ask`.
* `+run-shape`: `runShape_two_ask`, `runShape_mean_ask`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Comp.Lazy

/-- The computation returns on no state. -/
def SNone {σ α : Type} (f : StateT σ Option α) : Prop := ∀ s, f s = Option.none

theorem SNone.crash {σ α : Type} : SNone (fun _ => Option.none : StateT σ Option α) := fun _ => rfl

theorem SNone.bind_left {σ α β : Type} {x : StateT σ Option α} (h : SNone x) (k : α → StateT σ Option β) :
    SNone (x >>= k) := by
  intro s
  rw [stBind_eq, h s]
  rfl

theorem SNone.bind_right {σ α β : Type} (x : StateT σ Option α) {k : α → StateT σ Option β}
    (h : ∀ a, SNone (k a)) : SNone (x >>= k) := by
  intro s
  rw [stBind_eq]
  cases x s with
  | none => rfl
  | some p => exact h p.1 p.2

/-- A walk that returns nowhere is below every walk. -/
theorem SNone.sle {σ α : Type} {f : StateT σ Option α} (h : SNone f) (g : StateT σ Option α) : SLe f g :=
  fun s r hr => by rw [h s] at hr; cases hr

section Run

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The direct call at mono `|` with no need of the callee**: not dropped, no cell key. -/
theorem callLS_ask {env : CallEnv} (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm) {b : Bell}
    {key : Option Noun} (sup : Option Nomm) {goal : CGoalL S} (region : List Nat)
    (hn : env.need b = Option.none) (hkey : ∀ x y, key ≠ some (Noun.cell x y))
    (hdrop : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && noneEquivalentL laz) = false) :
    SNone (callLS env rp rq p q (some (b, key)) sup goal region) := by
  have hk' : key = Option.none ∨ ∃ a, key = some (Noun.atom a) := by
    cases key with
    | none => exact Or.inl rfl
    | some k =>
      cases k with
      | atom a => exact Or.inr ⟨a, rfl⟩
      | cell x y => exact absurd rfl (hkey x y)
  unfold callLS
  dsimp only
  cases goal with
  | next laz th =>
    dsimp only
    rw [hdrop laz th rfl]
    simp only [Bool.false_eq_true, if_false]
    rcases hk' with rfl | ⟨a, rfl⟩ <;> rw [hn] <;> exact SNone.crash
  | pick z o =>
    dsimp only
    rcases hk' with rfl | ⟨a, rfl⟩ <;> rw [hn] <;> exact SNone.crash
  | done =>
    dsimp only
    rcases hk' with rfl | ⟨a, rfl⟩ <;> rw [hn] <;> exact SNone.crash

/-- The case `%2` of `+run` at mono `|` with no need of the callee. -/
theorem runLCS2_two_ask {env : CallEnv} (snd : Nomm → NeedOrd → Bool) (p q : Nomm) {b : Bell} {key : Option Noun}
    (sup : Option Nomm) {goal : CGoalL S} (region : List Nat)
    (hn : env.need b = Option.none) (hkey : ∀ x y, key ≠ some (Noun.cell x y))
    (hdrop : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && noneEquivalentL laz) = false) :
    SNone (runLCS2 (Map := Map) env snd sup (Nomm.n2 p q (some (b, key))) goal region) := by
  rw [runLCS2.eq_def]
  exact callLS_ask _ _ p q sup region hn hkey hdrop

/-- The case `%mean` of `+run` at mono `|` with no constant and no need of the trap's bell. -/
theorem runLCS2_mean_ask {env : CallEnv} (snd : Nomm → NeedOrd → Bool) (p : Nomm) {b : Bell} (q : Nomm) (body : Noun)
    (k : Option Noun) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat)
    (hk : env.konst b = Option.none) (hn : env.need b = Option.none) :
    SNone (runLCS2 (Map := Map) env snd sup (Nomm.mean p b q body k) goal region) := by
  rw [runLCS2.eq_def]
  dsimp only
  have e : meanKonst env b = Option.none := hk
  rw [e]
  dsimp only
  rw [hn]
  exact SNone.crash

/-- **The direct call at mono `&` with no need of the callee**: not dropped, no cell key. -/
theorem callDMR_ask {env : CallEnv} (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm) {b : Bell}
    {key : Option Noun} {goal : CGoalL S} (region : List Nat)
    (hn : env.need b = Option.none) (hkey : ∀ x y, key ≠ some (Noun.cell x y))
    (hdrop : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && noneEquivalentL laz) = false) :
    SNone (callDMR env rp rq p q b key goal region) := by
  have hm : memoNeed key (env.need b) = Option.none := by
    rw [hn]
    cases key with
    | none => rfl
    | some k =>
      cases k with
      | atom a => rfl
      | cell x y => exact absurd rfl (hkey x y)
  unfold callDMR
  dsimp only
  cases goal with
  | next laz th =>
    dsimp only
    rw [hdrop laz th rfl]
    simp only [Bool.false_eq_true, if_false]
    rw [hm]
    exact SNone.crash
  | pick z o =>
    dsimp only
    rw [hm]
    exact SNone.crash
  | done =>
    dsimp only
    rw [hm]
    exact SNone.crash

/-- The case `%2` of `+run` at mono `&` with no need of the callee. -/
theorem runLCHR_two_ask {env : CallEnv} (snd : Nomm → NeedOrd → Bool) (p q : Nomm) {b : Bell} {key : Option Noun}
    (sup : Option Nomm) {goal : CGoalL S} (region : List Nat)
    (hn : env.need b = Option.none) (hkey : ∀ x y, key ≠ some (Noun.cell x y))
    (hdrop : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && noneEquivalentL laz) = false) :
    SNone (runLCHR (Map := Map) env snd true sup (Nomm.n2 p q (some (b, key))) goal region) := by
  unfold runLCHR runLCHG
  rw [runLCX.eq_def]
  exact callDMR_ask _ _ p q region hn hkey hdrop

end Run

section Shape

variable {S : Type} [HoonSet S]

theorem shLiftS_none {α : Type} : SNone (shLiftS (S := S) (Option.none : Option α)) := fun _ => rfl

theorem shLiftS_some_bind {α β : Type} (a : α) (k : α → SM S β) : (shLiftS (some a) >>= k) = k a := rfl

/-- **The case `%2` of `+run-shape` with no need of the callee**: not dropped, no cell key. -/
theorem runShape_two_ask {env : ShapeEnv} (p q : Nomm) {b : Bell} {k : Option Noun} (sup : Option Nomm)
    {goal : GoalS S} (hn : env.need b = Option.none) (hkey : ∀ x y, k ≠ some (Noun.cell x y))
    (hdrop : ∀ l, goal = GoalS.next l → env.pure b = some true → noneEq l = false) :
    SNone (runShape (S := S) env sup (Nomm.n2 p q (some (b, k))) goal) := by
  have hk' : k = Option.none ∨ ∃ a, k = some (Noun.atom a) := by
    cases k with
    | none => exact Or.inl rfl
    | some k =>
      cases k with
      | atom a => exact Or.inr ⟨a, rfl⟩
      | cell x y => exact absurd rfl (hkey x y)
  cases hp : env.pure b with
  | none =>
    rw [runShape.eq_def]
    dsimp only
    rw [hp]
    exact SNone.bind_left shLiftS_none _
  | some pu =>
    have hx : ∀ l, goal = GoalS.next l → (pu && noneEq l) = false := fun l hl => by
      cases pu with
      | false => rfl
      | true => rw [hdrop l hl hp]; rfl
    rw [runShape.eq_def]
    dsimp only
    rw [hp, shLiftS_some_bind]
    refine SNone.bind_right _ (fun lf => ?_)
    refine SNone.bind_right _ (fun lf' => ?_)
    refine SNone.bind_left ?_ _
    cases goal with
    | next l =>
      dsimp only
      rw [hx l rfl]
      simp only [Bool.false_eq_true, if_false]
      refine SNone.bind_left ?_ _
      rcases hk' with rfl | ⟨a, rfl⟩ <;> (try dsimp only) <;> rw [hn] <;> exact shLiftS_none
    | pick =>
      dsimp only
      simp only [Bool.and_false, Bool.false_eq_true, if_false]
      refine SNone.bind_left ?_ _
      rcases hk' with rfl | ⟨a, rfl⟩ <;> (try dsimp only) <;> rw [hn] <;> exact shLiftS_none
    | done =>
      dsimp only
      simp only [Bool.and_false, Bool.false_eq_true, if_false]
      refine SNone.bind_left ?_ _
      rcases hk' with rfl | ⟨a, rfl⟩ <;> (try dsimp only) <;> rw [hn] <;> exact shLiftS_none

/-- **The case `%mean` of `+run-shape` with no constant and no need of the trap's bell.** -/
theorem runShape_mean_ask {env : ShapeEnv} (p : Nomm) {b : Bell} (q : Nomm) (x : Noun) (k : Option Noun)
    (sup : Option Nomm) (goal : GoalS S) (hk : env.konst b = some false) (hn : env.need b = Option.none) :
    SNone (runShape (S := S) env sup (Nomm.mean p b q x k) goal) := by
  rw [runShape.eq_def]
  dsimp only
  refine SNone.bind_right _ (fun gol => ?_)
  refine SNone.bind_right _ (fun lf => ?_)
  refine SNone.bind_right _ (fun i => ?_)
  have e : Comp.meanKonstS env b = some false := hk
  rw [e, shLiftS_some_bind]
  refine SNone.bind_left ?_ _
  simp only [Bool.false_eq_true, if_false]
  rw [hn]
  exact shLiftS_none

end Shape

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.runLCS2_two_ask
#print axioms Formalization.SkaModel.Total.runLCS2_mean_ask
#print axioms Formalization.SkaModel.Total.runLCHR_two_ask
#print axioms Formalization.SkaModel.Total.runShape_two_ask
#print axioms Formalization.SkaModel.Total.runShape_mean_ask

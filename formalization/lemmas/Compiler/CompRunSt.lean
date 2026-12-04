import lemmas.Compiler.CompRunRClass

/-! # One text for the two shapes of the run link: the state of the model as a parameter (track K14)

The pill link of `+run` has two shapes.  `CompRunAtXT` (`CompCalleeComp.lean`) is against a model
in `CM` (the state is the `Gen`), from a rest with no soft key.  `CompRunAtXTS`
(`CompSccLoopSoft.lean`) is against a model in `CMS` (the state is the `Gen` and the soft map),
from a rest whose `soft` is the noun of the model's soft map.  A case of `+run` that does not
itself read `soft.gen` (a hint, `%7`, the constant `%mean`) has the same proof in both.  So such
a case is stated ONCE, against a `RunSt`:

* `RunSt`: the state type `σ` of a model with its `Gen` (`g`, `up`), what the link asks of the
  rest at a state (`pre`) and the rest it gives back at the final state (`out`);
* `RunSt.lift`: a step of `CM` in the model's monad (`liftS` at `MS`, the step itself at `MT`);
* `MT`: the instance of `CompRunAtXT` (`MS`, the instance of `CompRunAtXTS`, is in
  `CompRunSoftChain2.lean`, above the soft model);
* `LinkM`: the link; `linkM_T`: at `MT` it is `CompRunAtXT`, by `Iff.rfl`;
* `YOkM`: what the threading asks of `X` and `Y` (`YOk` at `MT`, `YOkS` at `MS`);
  `YOkM.step`: the three facts a case needs after a sub-run. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

/-- The state of a model of `+run`, with its `Gen`. -/
structure RunSt where
  σ : Type
  g : σ → Gen (TreapMap mugF)
  up : σ → Gen (TreapMap mugF) → σ
  pre : σ → GenRest → Prop
  out : σ → GenRest → GenRest
  g_up : ∀ s g', g (up s g') = g'
  up_up : ∀ s g' g'', up (up s g') g'' = up s g''
  pre_up : ∀ s g' x, pre (up s g') x = pre s x
  out_up : ∀ s g' x, out (up s g') x = out s x

/-- The monad of the model. -/
abbrev RunSt.M (M : RunSt) := StateT M.σ Option

/-- A step on the `Gen` alone, in the model's monad. -/
def RunSt.lift (M : RunSt) {α : Type} (n : CM (TreapMap mugF) α) : M.M α := fun s =>
  (n (M.g s)).map fun p => (p.1, M.up s p.2)

theorem RunSt.lift_apply (M : RunSt) {α : Type} (n : CM (TreapMap mugF) α) (s : M.σ) :
    M.lift n s = (n (M.g s)).map fun p => (p.1, M.up s p.2) := rfl

/-- The state of `CompRunAtXT`: the `Gen`, a rest with no soft key, the rest as it is. -/
abbrev MT : RunSt := ⟨Gen (TreapMap mugF), id, fun _ g => g, fun _ x => x.NoSoft, fun _ x => x, fun _ _ => rfl,
  fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem lift_T {α : Type} (n : CM (TreapMap mugF) α) : MT.lift n = n := by
  funext s; show Option.map _ (n s) = n s; cases n s <;> rfl

/-- **The run link against a model with the state `M`.** -/
def LinkM (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)) (ctx : Noun)
    (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) (n : Nomm) (goal : CGoalL CSet)
    (region : List Nat) (s : M.σ) : Prop :=
  ∀ (x : GenRest) (mono sup : Noun), M.pre s x → X x mono sup → ∃ x', Y x x' ∧
    nock (crSubj mono n.toNoun goal.toNoun (listNoun A region) sup (compCore (M.g s) x ctx)) crDol
      = (R n goal region s).map fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x'))

theorem linkM_T {ctx : Noun} {R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {g : Gen (TreapMap mugF)} :
    LinkM MT R ctx X Y n goal region g ↔ CompRunAtXT R ctx X Y n goal region g := Iff.rfl

/-- The link depends on the model only at its state. -/
theorem linkM_congr {M : RunSt} {ctx : Noun} {R R' : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {s : M.σ} (he : R n goal region s = R' n goal region s)
    (h : LinkM M R ctx X Y n goal region s) : LinkM M R' ctx X Y n goal region s := by
  intro x mono sup hs hX
  obtain ⟨x', hy, hr⟩ := h x mono sup hs hX
  exact ⟨x', hy, by rw [hr, he]⟩

/-- **What the threading asks of `X` and `Y` at the state `M`**: `YOk` at `MT`, `YOkS` at `MS`. -/
structure YOkM (M : RunSt) (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) : Prop where
  refl : ∀ x, Y x x
  trans : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z
  pres : ∀ {x y : GenRest} {mono sup : Noun}, X x mono sup → Y x y → X y mono sup
  keep : ∀ {s : M.σ} {x y : GenRest} (s' : M.σ), M.pre s x → Y x y → M.pre s' (M.out s' y)
  outY : ∀ {x y : GenRest} (s : M.σ), Y x y → Y x (M.out s y)
  outX : ∀ {x : GenRest} {mono sup : Noun} (s : M.σ), X x mono sup → X (M.out s x) mono sup

theorem yOkM_T {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (h : YOk X Y) : YOkM MT X Y :=
  ⟨h.refl, h.trans, h.pres, fun _ hx hy => h.soft hx hy, fun _ hy => hy, fun _ hX => hX⟩

/-- After a sub-run that left the state `s'` and the rest `y`: the rest the next step starts from
is `M.out s' y`, which `pre` and `X` admit and `Y` relates to the start. -/
theorem YOkM.step {M : RunSt} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (h : YOkM M X Y)
    {s : M.σ} {x y : GenRest} {mono sup : Noun} (s' : M.σ) (hx : M.pre s x) (hX : X x mono sup) (hy : Y x y) :
    M.pre s' (M.out s' y) ∧ X (M.out s' y) mono sup ∧ Y x (M.out s' y) :=
  ⟨h.keep s' hx hy, h.outX s' (h.pres hX hy), h.outY s' hy⟩

end Compiler
end Formalization

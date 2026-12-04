import lemmas.Compiler.CompCopyLink

/-! # The state of a run model as a parameter: `RunSt` (track K14; moved here by track K19)

The definition half of `CompRunSt.lean`, placed under the helper arms (`CompMedeLink.lean`), so
that an arm that reads `soft.gen` (`+mede`, `+collapse-lazy-atom`) is stated ONCE for the model
on the `Gen` (`MT`) and for the soft model on `GenSf` (`MS`, `CompKernSoft.lean`).

* `RunSt`: the state type `σ` of a model with its `Gen` (`g`, `up`), what the link asks of the
  rest at a state (`pre`) and the rest it gives back at the final state (`out`);
* `RunSt.lift`: a step of `CM` in the model's monad (`liftS` at `MS`, the step itself at `MT`);
* `MT`: the instance of `CompRunAtXT`; `lift_T`. -/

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

/-- The state of `CompRunAtXT`: the `Gen`, a rest with no soft key (`GenRest.NoSoft`, defined
later in `CompRunLink.lean`, unfolded here), the rest as it is. -/
abbrev MT : RunSt := ⟨Gen (TreapMap mugF), id, fun _ g => g, fun _ x => ∀ o, x.SoftOut o, fun _ x => x, fun _ _ => rfl,
  fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem lift_T {α : Type} (n : CM (TreapMap mugF) α) : MT.lift n = n := by
  funext s; show Option.map _ (n s) = n s; cases n s <;> rfl

end Compiler
end Formalization

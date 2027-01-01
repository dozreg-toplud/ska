import proofs.Sound.Compile.FinShapeLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `ShEnv` does not read `mine`

As `proofs/Sound/Run/RunMine.lean`, for what the law of `+run-shape` takes of its environment.
-/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- `ShEnv` of the environment with `mine` set. -/
theorem ShEnv.withMine {env : ShapeEnv} (h : ShEnv (gul := gul) env) (r : Rets) :
    ShEnv (gul := gul) (env.withMine r) := by
  cases h; constructor <;> assumption

@[simp] theorem shEnv_withMine (env : ShapeEnv) (r : Rets) :
    ShEnv (gul := gul) (env.withMine r) ↔ ShEnv (gul := gul) env :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => h.withMine r⟩

end Drv
end Formalization.SkaModel.RunSpec

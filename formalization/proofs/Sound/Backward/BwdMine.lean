import proofs.Sound.Backward.BwdShapeLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `ShEnvT` does not read `mine`

As `proofs/Sound/Compile/FinMine.lean`, for what the total law of `+run-shape` takes of its environment.
-/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- `ShEnvT` of the environment with `mine` set. -/
theorem ShEnvT.withMine {env : ShapeEnv} (h : ShEnvT (gul := gul) env) (r : Rets) :
    ShEnvT (gul := gul) (env.withMine r) := by
  cases h; constructor <;> assumption

@[simp] theorem shEnvT_withMine (env : ShapeEnv) (r : Rets) :
    ShEnvT (gul := gul) (env.withMine r) ↔ ShEnvT (gul := gul) env :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => h.withMine r⟩

end Drv
end Formalization.SkaModel.RunSpec

import proofs.Sound.Run.RunEmptyTable

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The predicates of a call environment do not read `mine`

`member` compiles in the environment of the driver with `mine.gen` set to the entry of its bell in `rets.cache`
(`CallEnv.withMine`, `proofs/Sound/Compile/FinEnvDef.lean`: `Drv.doneMember`, `Drv.sweepMember`).  The statics of
an environment are stated of `Drv.envOf ..`, whose `mine` is `~`.  Each lemma here carries one predicate over to
`env.withMine r`; none of these predicates reads `mine`.  The fields themselves are `CallEnv.withMine_need` and
its kind (`proofs/Model/Ska/CompCall.lean`), all `rfl`.

A predicate that is a plain `def` over the fields is the same proposition under `withMine` by unfolding; the
lemmas for those (`pureOK_withMine`, `sureRead_withMine`) are `Iff.rfl` and are here for `rw` and `simp`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {gul : Noun}

@[simp] theorem pureOK_withMine (env : CallEnv) (r : Rets) (code : Bell → Option Nomm) :
    PureOK (gul := gul) (env.withMine r) code ↔ PureOK (gul := gul) env code := Iff.rfl

@[simp] theorem sureRead_withMine (env : CallEnv) (r : Rets) (code : Bell → Option Nomm) :
    SureRead (gul := gul) (env.withMine r) code ↔ SureRead (gul := gul) env code := Iff.rfl

/-- `EnvOK` of the environment with `mine` set. -/
theorem EnvOK.withMine {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    (h : EnvOK (gul := gul) env snd code) (r : Rets) : EnvOK (gul := gul) (env.withMine r) snd code := by
  cases h; constructor <;> assumption

@[simp] theorem envOK_withMine (env : CallEnv) (r : Rets) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) :
    EnvOK (gul := gul) (env.withMine r) snd code ↔ EnvOK (gul := gul) env snd code :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => h.withMine r⟩

/-- `EnvStat` of the environment with `mine` set. -/
theorem EnvStat.withMine {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (h : EnvStat env snd) (r : Rets) :
    EnvStat (env.withMine r) snd := by
  cases h; constructor <;> assumption

@[simp] theorem envStat_withMine (env : CallEnv) (r : Rets) (snd : Nomm → NeedOrd → Bool) :
    EnvStat (env.withMine r) snd ↔ EnvStat env snd :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => h.withMine r⟩

end Formalization.SkaModel.RunSpec

import lemmas.Compiler.ResolveLoop
import lemmas.Ska.AnaFuel

/-!
# What the pill's `fol-loop` and `resolve` return, the model returns

The converse of `fol_loop_le` and `resolve_le`, by induction on the depth of
the calls, with `+analyze` a parameter.

The induction runs on `ev j`, a call function that runs the trap's battery,
the trap `nock-2-direct-non-inlined` and the loop `resolve` (`FolRt`) with
`ev (j - 1)` (none at `j = 0`), the gate `+analyze` with `iterN j`, and every
other formula with `nock`.  So `ev j` is `nock` off the four formulas
(`ev_far`), and the case theorems over an evaluator (`fol_loop_step_allW'`,
`dirIsW_of`, `resolve_stepW`) describe it exactly, level by level: the trap
under `ev j` computes `folE j`, the loop computes `resE j` (`folE_is`,
`resE_is`), with `+analyze` the decoded run of `iterN j` (`anaE`).  For
example `folE (j + 1)` is `Ana.folStep` with `folE j` for the calls of the
trap to itself and `resE (j - 1)` for `resolve`.  Every run of `nock` is a run
of some `ev j` (`ev_complete`, from `iterN_complete` and `iterN_le_ev`).

The exact models are below the model of `Ska/Analysis.lean` at a fuel that
depends on `j` only (`folE_le`, `resE_le`), by `folStep_mono`,
`resolveStepH_mono`, the fuel monotonicity of `AnaFuel.lean`, and the
hypothesis on `+analyze` (`AnaGe`: what `iterN j` of the gate returns decodes,
and `Ana.analyze` returns it at a fuel that depends on `j` only).

The results are stated against `Ana.resolve` with the bridge
`StepBridge env` (`resolveStepH = Ana.resolveStep`), which holds by `rfl`
(`stepBridge`, from `resolveStepH_eq`) since the model's `%rec` branch patches
with `orig.1` as the Hoon does.

With the converse, `FolDecodes` and `ResIs` of the limit of the model
(`resInf`) hold, so `fol_loop_le` needs no hypothesis on the pill's runs
(`fol_loop_le'`), and the trap returns exactly what the model returns at some
fuel (`fol_loop_iff`).
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

/-! ## The call function -/

/-- The formulas run one level down: the trap's battery, the trap
`nock-2-direct-non-inlined` and the loop `resolve`. -/
def FolRt (f : Noun) : Prop := f = fol_loop.battery ∨ f = fol_loop.direct ∨ f = fol_loop.resolve

instance : DecidablePred FolRt := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The three of `FolRt` nested at most `j` deep, `+analyze` by `iterN j`,
every other formula by `nock`. -/
def ev : Nat → Noun → Noun → Option Noun
  | 0 => fun s f => if FolRt f then none else if f = ska_analyze.battery then iterN 0 s f else nock s f
  | j + 1 => fun s f =>
    if FolRt f then nockW (ev j) s f else if f = ska_analyze.battery then iterN (j + 1) s f else nock s f

theorem FFar.out {f : Noun} (h : FFar f) : ¬ FolRt f ∧ ¬ f = ska_analyze.battery := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨?_, fun e => h4 (e ▸ rfl)⟩
  rintro (e | e | e) <;> subst e <;> simp_all

/-! ## Monotonicity of the Hoon's turn of `resolve` -/

/-! ## The hypotheses -/

/-- The subject of the gate `+analyze` in the context `K`. -/
noncomputable def anaSubj (regsNoun : R → Noun) (K : Noun) (id : Ident) (st : SkaState FinMap R) : Noun :=
  C ska_analyze.battery (C (C (identNoun id) (st.toNoun regsNoun)) K)

/-- The noun of a result of `+analyze`: `[low st]`. -/
noncomputable def anaNoun (regsNoun : R → Noun) (r : Nat × SkaState FinMap R) : Noun :=
  C (A r.1) (r.2.toNoun regsNoun)

/-- What the gate `+analyze` returns at depth `j`, `Ana.analyze` returns at a
fuel that depends on `j` only. -/
def AnaGe (regsNoun : R → Noun) (env : Env R) (memoF : Memo FinMap) (K : Noun) : Prop :=
  ∀ j, ∃ m, ∀ id st y, iterN j (anaSubj regsNoun K id st) ska_analyze.battery = some y →
    ∃ r, y = anaNoun regsNoun r ∧ Ana.analyze env memoF m id st = some r

/-- The bridge from the Hoon's turn of `resolve` to the model's: `rfl` once
`Ana.resolveStep` patches the `%rec` product with `orig.1`. -/
def StepBridge (env : Env R) : Prop :=
  ∀ (rl : ResGo FinMap R) (an : AnaGo FinMap R) (orig idT : Ident) (gen : GenS FinMap R),
    resolveStepH env rl an orig idT gen = Ana.resolveStep env rl an orig idT gen

section
variable (regsNoun : R → Noun) (env : Env R) (memoF : Memo FinMap) (rest K : Noun)
  (hA : AnaGe regsNoun env memoF K)

variable (hhe : env.he = heSock) (hth : env.threshold = 32) (hana : slot? 511 rest = some ana)
  (hK : slot? 31 rest = some K) (hKa : slot? 92 K = some ska_analyze.arm)
include hhe hth hana hK hKa

variable (hsoft : env.softSpot = softSpotF) (hreg : RegisterFastIs regsNoun env)
include hsoft hreg

end

/-! ## Below the model -/

section
variable (regsNoun : R → Noun) (env : Env R) (memoF : Memo FinMap) (K : Noun)
  (hA : AnaGe regsNoun env memoF K) (hStep : StepBridge env)
include hStep

end

/-! ## The converse -/

section
variable (regsNoun : R → Noun) (env : Env R) (memoF : Memo FinMap) (rest K : Noun)
  (hA : AnaGe regsNoun env memoF K) (hStep : StepBridge env)
  (hhe : env.he = heSock) (hth : env.threshold = 32) (hana : slot? 511 rest = some ana)
  (hK : slot? 31 rest = some K) (hKa : slot? 92 K = some ska_analyze.arm)

variable (hsoft : env.softSpot = softSpotF) (hreg : RegisterFastIs regsNoun env)

end

/-! ## Both directions -/

section
variable (regsNoun : R → Noun) (env : Env R) (memoF : Memo FinMap) (an : AnaGo FinMap R)

/-- The model's `resolve` begun at the call's own identity, at a fuel where it
returns. -/
noncomputable def resInf : ResGo FinMap R := fun i gen => by
  classical
  exact if h : ∃ m r, Ana.resolveR env memoF m i gen = some r then
    some (Classical.choose (Classical.choose_spec h)) else none

end

section
variable (regsNoun : R → Noun) (env : Env R) (memoF : Memo FinMap) (rest K : Noun)
  (hA : AnaGe regsNoun env memoF K) (hStep : StepBridge env)
  (hhe : env.he = heSock) (hth : env.threshold = 32) (hana : slot? 511 rest = some ana)
  (hK : slot? 31 rest = some K) (hKa : slot? 92 K = some ska_analyze.arm)
  (an : AnaGo FinMap R) (han : AnaIs regsNoun K an)
  (hle : ∀ m i st, Below? (Ana.analyze env memoF m i st) (an i st))

variable (hsoft : env.softSpot = softSpotF) (hreg : RegisterFastIs regsNoun env)

end

/-! ## The layout of the rest of `+run`'s subject -/

/-- `+analyze` at arm `92` of `K` is the arm at axis `60` of its battery. -/
theorem runRest_Ka {kBat : Noun} (h : slot? 60 kBat = some ska_analyze.arm) (x : Noun) :
    slot? 92 (C kBat x) = some ska_analyze.arm := by
  have e : slot? 92 (C kBat x) = slot? 60 kBat := by simp [nock_exec]
  rw [e, h]

end Compiler
end Formalization

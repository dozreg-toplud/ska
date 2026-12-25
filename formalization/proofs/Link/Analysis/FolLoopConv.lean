import proofs.Link.Analysis.ResolveLoop
import proofs.Sound.Analysis.AnaFuel

/-!
# The pill's `fol-loop` and `resolve` over a call function that is not `nock`

The definitions for the induction on the depth of the calls by which `SkaJointConv.lean` shows that what the pill's trap and
its loop `resolve` return, the model returns.  The call function of the induction runs the trap's battery, the trap
`nock-2-direct-non-inlined` and the loop `resolve` (`FolRt`), the gate `+analyze`, and every other formula with
`nock`.

* `AnaGe`: the hypothesis on `+analyze`: what the gate returns decodes, and `Ana.analyze` returns it at a fuel that
  depends on the depth only.
* `StepBridge env`: `resolveStepH = Ana.resolveStep`.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

/-! ## The call function -/

/-! ## Monotonicity of the Hoon's turn of `resolve` -/

variable {M : Type → Type → Type} [Treap M] in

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

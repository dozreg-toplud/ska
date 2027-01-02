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
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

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

/-! ## The layout of the rest of `+run`'s subject -/

/-- `+analyze` at arm `92` of `K` is the arm at axis `60` of its battery. -/
theorem runRest_Ka {kBat : Noun} (h : slot? 60 kBat = some ska_analyze.arm) (x : Noun) :
    slot? 92 (C kBat x) = some ska_analyze.arm := by
  have e : slot? 92 (C kBat x) = slot? 60 kBat := by simp [nock_exec]
  rw [e, h]

end Compiler
end Formalization

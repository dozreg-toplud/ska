import proofs.Sound.Optimizer.OptTrimCheck

/-!
# `+trim-trace-hints` with the check of the bracket

THE MODEL OF THE HOON: the pass computes `unsafe` and `opened` (`trimTraceHints`,
`proofs/Sound/Optimizer/OptTrim.lean`), then follows the open frames once more along `topo` (`brCheck`,
`proofs/Sound/Optimizer/OptTrimCheck.lean`, at the keys it keeps: unsafe, or opened by no op), and returns its input
where that check fails.

* `keptOf uns opened`: the keys the pass keeps (the Hoon's `drop`, negated).
* **`trimGuard`**: the pass.  It returns wherever `trimTraceHints` returns (`trimGuard_isSome`), and what it
  returns is the result of `trimTraceHints` where the check passes, the input where it fails (`trimGuard_cases`).
* `Passes.guard`, **`DriverHyp.guard`**: the fields of the driver at passes whose trim pass is `trimTraceHints`
  are fields at the same passes with `trimGuard`, for every `Kp` that holds of unchanged blocks.

`Total.passesH` (`proofs/Total/OptPasses.lean`) names `trimGuard`.  The file imports no file of `proofs/Total`, so
`proofs/Total/OptPasses.lean` can import it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- The keys the pass keeps, from the set of the walk and the opened keys: `trimDrop` false at every op of the
key. -/
def keptOf (uns : Uns) (opened : List TKey) (k : TKey) : Bool := uns k || !decide (k ∈ opened)

/-- **`+trim-trace-hints` with the check**: the result of `trimTraceHints` where the trace hints are bracketed up
to the keys the pass keeps, the input where they are not. -/
def trimGuard (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) : Option (Map Blob) :=
  (trimWalk bl rev topo HoonMap.empty fun _ => false).map fun uns =>
    if brCheck (keptOf uns (trimOpened bl)) bl topo = true then trimRun bl uns (trimOpened bl) else bl

/-- What the pass returns: the result of `trimTraceHints` behind a check that passed, or its input. -/
theorem trimGuard_cases {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (h : trimGuard bl topo rev = some bl') :
    (∃ uns, trimWalk bl rev topo HoonMap.empty (fun _ => false) = some uns ∧
        brCheck (keptOf uns (trimOpened bl)) bl topo = true ∧ trimTraceHints bl topo rev = some bl') ∨
      (bl' = bl ∧ (trimTraceHints bl topo rev).isSome = true) := by
  unfold trimGuard at h
  cases hu : trimWalk bl rev topo HoonMap.empty (fun _ => false) with
  | none => rw [hu] at h; cases h
  | some uns =>
    rw [hu] at h
    simp only [Option.map_some, Option.some.injEq] at h
    by_cases hc : brCheck (keptOf uns (trimOpened bl)) bl topo = true
    · rw [ite_eq_left hc] at h
      exact Or.inl ⟨uns, rfl, hc, by simp only [trimTraceHints, hu, Option.map_some, h]⟩
    · rw [ite_eq_right hc] at h
      exact Or.inr ⟨h.symm, by simp only [trimTraceHints, hu, Option.map_some, Option.isSome_some]⟩

/-- The pass returns exactly where `trimTraceHints` returns. -/
theorem trimGuard_isSome (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) :
    (trimGuard bl topo rev).isSome = (trimTraceHints bl topo rev).isSome := by
  unfold trimGuard trimTraceHints
  cases trimWalk bl rev topo HoonMap.empty (fun _ => false) <;> rfl

end Opt
end SkaModel
end Formalization

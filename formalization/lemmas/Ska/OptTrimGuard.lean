import lemmas.Ska.OptTrimCheck

/-!
# `+trim-trace-hints` with the check of the bracket (track OPT, run five, 2026-12-23)

THE MODEL OF THE HOON SINCE THE EIGHTH HOON ROUND (2026-12-23; `opt/round/round8.diff` of the scratch of the track,
approved by the author and applied in run six): the pass computes `unsafe` and `opened` as before the round
(`trimTraceHints`, `lemmas/Ska/OptTrim.lean`), then follows the open frames once more along `topo` (`brCheck`,
`lemmas/Ska/OptTrimCheck.lean`, at the keys it keeps: unsafe, or opened by no op), and returns its input where
that check fails.

* `keptOf uns opened`: the keys the pass keeps (the Hoon's `drop`, negated).
* **`trimGuard`**: the pass.  It returns wherever `trimTraceHints` returns (`trimGuard_isSome`), and what it
  returns is the result of `trimTraceHints` where the check passes, the input where it fails (`trimGuard_cases`).
* `Passes.guard`, **`DriverHyp.guard`**: the fields of the driver at passes whose trim pass is `trimTraceHints`
  are fields at the same passes with `trimGuard`, for every `Kp` that holds of unchanged blocks.

`Total.passesH` (`lemmas/Total/OptPasses.lean`) names `trimGuard` since run six.  The file imports no file of
track TOT, so `lemmas/Total/OptPasses.lean` can import it.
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
    · rw [if_pos hc] at h
      exact Or.inl ⟨uns, rfl, hc, by simp only [trimTraceHints, hu, Option.map_some, h]⟩
    · rw [if_neg hc] at h
      exact Or.inr ⟨h.symm, by simp only [trimTraceHints, hu, Option.map_some, Option.isSome_some]⟩

/-- The pass returns exactly where `trimTraceHints` returns. -/
theorem trimGuard_isSome (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) :
    (trimGuard bl topo rev).isSome = (trimTraceHints bl topo rev).isSome := by
  unfold trimGuard trimTraceHints
  cases trimWalk bl rev topo HoonMap.empty (fun _ => false) <;> rfl

/-- The passes with the checked trim pass in the place of the trim pass. -/
def Passes.guard (P : Passes Map) : Passes Map := ⟨P.alias, trimGuard, P.switch⟩

/-- **The fields of the driver survive the check**: at passes whose trim pass is `trimTraceHints`, every field of
`DriverHyp` holds with `trimGuard` in its place, when `Kp` holds of unchanged blocks (the checked pass returns
the result of `trimTraceHints` or its input). -/
theorem DriverHyp.guard {fuel : Nat} {P : Passes Map} {BInv : Map Blob → Prop}
    {TInv : Map Blob → List Nat → Map (List Nat) → Prop} {Kp : Map Blob → Map Blob → Prop}
    (D : DriverHyp fuel P BInv TInv Kp) (ht : P.trim = trimTraceHints) (hK : ∀ bl, Kp bl bl) :
    DriverHyp fuel P.guard BInv TInv Kp :=
  { topo := D.topo, hops := D.hops, rub := D.rub, middle := D.middle, alias := D.alias, dead := D.dead
    switch := D.switch
    trim := fun bl topo rev bl' hb hi h => by
      have h : trimGuard bl topo rev = some bl' := h
      rcases trimGuard_cases h with ⟨_, _, _, h'⟩ | ⟨e, -⟩
      · exact D.trim bl topo rev bl' hb hi (ht ▸ h')
      · subst e
        exact ⟨hK _, hb, hi⟩ }

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.trimGuard
#check @Formalization.SkaModel.Opt.DriverHyp.guard
#print axioms Formalization.SkaModel.Opt.DriverHyp.guard
#print axioms Formalization.SkaModel.Opt.trimGuard_cases
#print axioms Formalization.SkaModel.Opt.trimGuard_isSome

import proofs.Total.NaryWire
import proofs.Total.FinishWire

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The number of arguments of a straight against its need

The two fields `one` and `fit` of `QRetO.CacheOpt` (`OptStepInst.lean`) compare the number of arguments of an entry of
the two caches with what the split of a subject by its need gives.  Both come from ONE fact of a straight, that
`+count-args` of its need is its number of arguments:

    NeedCount c  :=  countArgs c.need = some c.nargs

* `split_count`: `split need s = some args` gives `countArgs need = some args.length` (the split has one value per
  leaf that `+count-args` counts);
* `fit_of_count`: **the field `fit`** of a straight with `NeedCount`, as an equality;

The invariants of the states (`InvXN.nary`, `InvXO.mono`) speak of `OptOK` alone, which says nothing of the need.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **`+count-args` of the need of a straight is its number of arguments.** -/
def NeedCount (c : Straight TM) : Prop := countArgs c.need = some c.nargs

/-- **The split of a subject by a need has one value per leaf that `+count-args` counts.** -/
theorem split_count : ∀ (n : NeedOrd) (s : Noun) (args : List Noun), split n s = some args →
    countArgs n = some args.length
  | NeedOrd.none, _, args, h => by
    simp only [split, Option.some.injEq] at h
    subst h
    rfl
  | NeedOrd.this, s, args, h => by
    simp only [split, Option.some.injEq] at h
    subst h
    rfl
  | NeedOrd.pair p q, Noun.cell a b, args, h => by
    simp only [split] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [countArgs, split_count p a x hx, split_count q b y hy]
  | NeedOrd.both p q, Noun.cell a b, args, h => by
    simp only [split] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [countArgs, split_count p a x hx, split_count q b y hy]
  | NeedOrd.pair _ _, Noun.atom _, _, h => by simp [split] at h
  | NeedOrd.both _ _, Noun.atom _, _, h => by simp [split] at h
  | NeedOrd.lax _ _, _, _, h => by simp [split] at h

/-- **The field `fit` of `CacheOpt`, of a straight with `NeedCount`**: the split of a subject by its need gives
exactly its number of arguments. -/
theorem fit_of_count {c : Straight TM} (h : NeedCount c) {s : Noun} {args : List Noun}
    (hs : split c.need s = some args) : c.nargs = args.length := by
  have e := split_count c.need s args hs
  unfold NeedCount at h
  rw [h] at e
  exact Option.some.inj e

end Opt
end SkaModel
end Formalization

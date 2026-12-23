import lemmas.Ska.Contract

/-!
# The bare clause of the oracle (track BWD, run eight; ruled by "main")

The code of a bell whose formula is under `%bare` AT ITS ROOT is one indirect call of the formula itself
(`fol-loop`, Hoon 2666 to 2673: the nomm `[%2 [%0 1] [%1 fol] ~]`), so it asks the oracle AT THE FUEL OF THE
WHOLE RUN.  A bell with a bare root and an entry by subject exists in a reachable state (the callee of a `%memo`
call with a cell key, called by `%csm`; the root of an outer `%full` poke), and its code is RIGHT: the real
`%nok` goes to `+eval-top`, which hands a bare formula to `+mink` at every fuel (Hoon 10087).  An oracle that
answers `+mink` below `n` and anything at `n` would refute the forward contract of such a bell at slack `0`.

So the clause `nok` of `OracleFwdAt` (`lemmas/Ska/Contract.lean`) has the disjunct `isBare f = true ∧ j < n + 1`
(the form of the repair ruled by "main").  This file names that disjunct:

* `NokBare lib Inv ν O n`: the oracle answers an indirect call of a formula under `%bare` as `+mink` does, below
  `n + 1`.
* `nokBare_of_fwd`: it is a clause of `OracleFwdAt`, at every slack.

A neutral file: it imports the contract only.
-/

namespace Formalization
namespace SkaModel

open Nock

section
variable {σ : Type}

/-- **The bare clause**: `O` answers, as `+mink` does, every indirect call of a formula under `%bare` that
`+mink` runs with less than `n + 1` fuel, from states where `Inv` holds. -/
def NokBare (lib : Lib) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (n : Nat) : Prop :=
  ∀ st u f gul j r, Inv st → isBare f = true → j < n + 1 → minkF lib gul j [] u f = some r →
    ∃ ton st', O.nok st u f gul = some (ton, st') ∧ ToneRel lib (ν st') ton r

/-- Fewer states, a smaller bound. -/
theorem NokBare.weaken {lib : Lib} {Inv Inv' : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {n n' : Nat}
    (h : NokBare lib Inv ν O n) (hI : ∀ x, Inv' x → Inv x) (hn : n' ≤ n) : NokBare lib Inv' ν O n' :=
  fun st u f gul j r hst hb hj => h st u f gul j r (hI _ hst) hb (by omega)

/-- **The bare clause is a clause of `OracleFwdAt`**, at every slack. -/
theorem nokBare_of_fwd {lib : Lib} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {n k : Nat}
    (h : OracleFwdAt lib Inv ν O n k) : NokBare lib Inv ν O n :=
  fun st u f gul j r hst hb hj => h.nok st u f gul j r hst (Or.inr ⟨hb, hj⟩)

end

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.nokBare_of_fwd

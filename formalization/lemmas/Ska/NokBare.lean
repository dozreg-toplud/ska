import lemmas.Ska.Contract

/-!
# The bare clause of the oracle, and the forward contract with it (track BWD, run eight; ruled by "main")

`OracleFwdAt lib Inv ν O n k` (`lemmas/Ska/Contract.lean`) answers an indirect call below `n + k`.  The code of a
bell whose formula is under `%bare` AT ITS ROOT is one indirect call of the formula itself (`fol-loop`, Hoon 2666
to 2673: the nomm `[%2 [%0 1] [%1 fol] ~]`), so it asks the oracle AT THE FUEL OF THE WHOLE RUN.  At slack `k = 1`
(code by arguments) that is below `n + k`.  At slack `0` (code by subject) it is not, and the forward contract of
such a bell is false as `ContractFwdAt .. 0` states it: an oracle that answers `+mink` below `n` and anything at
`n` is `OracleFwdAt .. n 0`.  A bell with a bare root and an entry by subject exists in a reachable state (the
callee of a `%memo` call with a cell key, called by `%csm`; the root of an outer `%full` poke), and its code is
RIGHT: the real `%nok` goes to `+eval-top`, which hands a bare formula to `+mink` at every fuel (Hoon 10087).

So the clause is stated BESIDE `OracleFwdAt`, which does not change:

* `NokBare lib Inv ν O n`: the oracle answers an indirect call of a formula under `%bare` as `+mink` does, below
  `n + 1`.
* `ContractFwdB lib N k s f args c`: the text of `ContractFwdAt` with `NokBare` beside `OracleFwdAt`.
  `ContractFwdAt.toB`: it is the weaker statement.  `ContractFwdB.toAt`: at a slack `1 ≤ k` the two are one
  (`nokBare_of_fwd`: `OracleFwdAt.nok` already answers below `n + 1`).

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

/-- **At a slack `1 ≤ k` the bare clause is a clause of `OracleFwdAt`.** -/
theorem nokBare_of_fwd {lib : Lib} {Inv : σ → Prop} {ν : σ → Needs} {O : Oracle σ} {n k : Nat}
    (h : OracleFwdAt lib Inv ν O n k) (hk : 1 ≤ k) : NokBare lib Inv ν O n :=
  fun st u f gul j r hst _ hj => h.nok st u f gul j r hst (by omega)

end

section
variable {Map : Type → Type} [HoonMap Map]

/-- **The forward half of the contract, with the bare clause**: the text of `ContractFwdAt`
(`lemmas/Ska/Contract.lean`) for the oracles that also answer the indirect calls of a formula under `%bare` below
`n + 1`. -/
def ContractFwdB (lib : Lib) (N : Needs) (k : Nat) (s f : Noun) (args : List Noun) (c : Straight Map) :
    Prop :=
  ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (n : Nat) (gul : Noun)
    (ti tm : Trace) (r : Tone),
    (∀ st, Inv st → N ≤ ν st) → OracleSteps Inv ν O → OracleFwdAt lib Inv ν O n k → NokBare lib Inv ν O n →
    minkF lib gul n tm s f = some r →
    ∀ st, Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
    ∃ ton st', execEntry lib O st c args ti gul = some (ton, st') ∧ ToneRel lib (ν st') ton r

/-- The contract without the clause gives the contract with it. -/
theorem ContractFwdAt.toB {lib : Lib} {N : Needs} {k : Nat} {s f : Noun} {args : List Noun} {c : Straight Map}
    (h : ContractFwdAt lib N k s f args c) : ContractFwdB lib N k s f args c :=
  fun σ Inv ν O n gul ti tm r hN hS hF _ => h σ Inv ν O n gul ti tm r hN hS hF

/-- **At a slack `1 ≤ k` the two are one.** -/
theorem ContractFwdB.toAt {lib : Lib} {N : Needs} {k : Nat} {s f : Noun} {args : List Noun} {c : Straight Map}
    (h : ContractFwdB lib N k s f args c) (hk : 1 ≤ k) : ContractFwdAt lib N k s f args c :=
  fun σ Inv ν O n gul ti tm r hN hS hF => h σ Inv ν O n gul ti tm r hN hS hF (nokBare_of_fwd hF hk)

/-- A larger slack is a weaker contract. -/
theorem ContractFwdB.mono {lib : Lib} {N : Needs} {k k' : Nat} {s f : Noun} {args : List Noun}
    {c : Straight Map} (h : ContractFwdB lib N k s f args c) (hk : k ≤ k') :
    ContractFwdB lib N k' s f args c :=
  fun σ Inv ν O n gul ti tm r hN hS hF =>
    h σ Inv ν O n gul ti tm r hN hS (hF.weaken (fun _ hx => hx) (Nat.le_refl _) (by omega))

end

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.nokBare_of_fwd
#print axioms Formalization.SkaModel.ContractFwdAt.toB
#print axioms Formalization.SkaModel.ContractFwdB.toAt

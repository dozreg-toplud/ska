import lemmas.Total.OptCarry.OptAliasField

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasSound.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# The transfer function of `+alias` is sound (step (b))

The state of the body walk (`ABody`: `old`, `loc`, `imml`) against the
values `R` of the code before at the same place (`R x` the value register `x`
holds, `none` for a missing or poisoned register), with `Done` the registers
whose definition has run: **`AOK st R Done`** is clauses 1 to 3 of `InfoOK`
(header of `OptAliasField.lean`): every register of `imml n` holds `n`, the
facts of `loc r` hold of the value of `r` (`InfoHolds`), and `old d` holds the
value of `d` once `d` is done.

`OpSem op R R2`: the op ran without a crash and its destination got the value
the op computes (`updA R d w`); ops without a destination keep `R`.  The
interpreter meets it: an op of `execPole` that returns `%0` gives `OpSem` on
the values `read x regs` before and after (`as_sem`, through `as_sem_local`
for the local ops and `as_after` for the calls).

**`as_op`**: one step of `aliasOp` keeps `AOK`, with the destination of the
op added to `Done`, given that the op's sources are read through `old`
correctly (`R (old x) = R x`, and `old x` is not the destination) and that the
destination is fresh (`AFresh`: no immediate, no fact names it, its own
facts are empty, it is not done, no done register is renamed to it).  The
destination becomes done when the op is dropped or keeps its own name in
`old` (a dead fill walked earlier may have renamed a register that is never
read, `OptAliasBody.lean`).  These are what single assignment gives along a path:
the destination is written once, after every fact about the registers before
it.  Every dropped op is justified by a fact: a dropped `%imm` by a register
of `imml n`, a dropped `%inc` by `decOf`, `%con` by `hedOf ∩ telOf`, `%hed`
and `%tal` by `hasHed`, `hasTel`, a dropped `%mov` by the source's own
`old`.
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt
open Nock

/-- `i` names the register `e`. -/
def ANames (i : InfoReg) (e : Nat) : Prop :=
  i.hasHed = some e ∨ i.hasTel = some e ∨ e ∈ i.hedOf ∨ e ∈ i.telOf ∨ i.decOf = some e

/-- The registers an op reads through `old` in the model. -/
def asSrc : Pole → List Nat
  | Pole.mov s _ => [s]
  | Pole.inc s _ => [s]
  | Pole.con h t _ => [h, t]
  | Pole.hed s _ => [s]
  | Pole.tal s _ => [s]
  | Pole.cel p => [p]
  | Pole.lob p => [p]
  | _ => []

section
variable {R : Nat → Option Noun} {e : Nat} {w : Option Noun}

theorem as_upd_self {α : Type} (f : Nat → α) (k : Nat) (v : α) : updA f k v k = v := by simp [updA]
theorem as_upd_other {α : Type} (f : Nat → α) {k k' : Nat} (v : α) (h : k' ≠ k) : updA f k v k' = f k' := by
  simp [updA, h]

variable {st : ABody} {Done : Nat → Prop}

theorem as_jab {m m2 : AInfo} {k : Nat} {g : InfoReg → InfoReg} (h : jabA m k g = some m2) :
    ∃ i, m k = some i ∧ m2 = updA m k (some (g i)) := by
  unfold jabA at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, hi, rfl⟩

/-! ## Facts added by a kept op -/

end

/-! ## The ops of the interpreter meet `OpSem` -/

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

end

end Opt
end TotOpt
end SkaModel
end Formalization

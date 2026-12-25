import proofs.Link.Poke.Roll
import proofs.Link.Poke.JugRead
import proofs.generated.Link.UniJu.SecondFact
import proofs.generated.Link.DifJu.SecondFact

/-!
# `+dif-ju` and `+uni-ju` on `pend.jets` in a `%fast` poke with no reset

```hoon
pend.jets  ((uni-ju pend.jets.long-ska.state) ((dif-ju core.reg) old))
```

`+uni-ju` and `+dif-ju` (Hoon 1071, 1080) are WET gates that return a wet gate: the arm (1404, 766 of the compiler's
core `ana`) builds `[outer-battery ~ ana]`, the outer battery on the sample `a` builds the inner gate `[inner-battery
a [outer-battery a ana]]`, and the inner battery on `b` computes.  The rows of the inner batteries exist
(`Gen.DifJu.«s8/dif-ju/$».link` against `Jug.difJu`, `Gen.UniJu.«s8/uni-ju/$».link` against `Jug.uniJu`); the arm that
makes the gate has no row.  Here, in plain `nock` at the pill's `ana` (GATE's G10):

* `djFol`, `ujFol`: the outer batteries; **`djOuter`**, **`ujOuter`**: the outer battery on any sample builds the
  inner gate (two kernel facts and a run of four Nock steps);
* **`djInner`**, **`ujInner`**: the rows at `ana`, their `fits` and `hl2` premises proved by the kernel;
* **`pend_fast`**: on NOUNS that are jugs (`Total.JugOK`), the two inner gates compute `Jug.pendNext` of a
  `%fast` poke with no reset: the rows speak of the nouns of treaps, `pendNext` of `Jug.jugOf` of the nouns, and
  the round trip `jugNoun_jugOf` (`JugRead.lean`) ties them;
* `jugOK_core0`, `jugOK_core'`: the two side conditions on `core.jets` (before and after the roll) from the
  invariant of the state; `JugOK pend` is a premise of `PokeLinkAtRings`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Fast

open Nock Pill Hoon SkaModel Formalization.SkaModel.Total Formalization.Compiler
open Formalization.Compiler.FastC Formalization.Compiler.FastM
open Formalization.SkaModel.Frame Formalization.SkaModel.Top Formalization.SkaModel.Jug
open Formalization.SkaModel.Glue (libP)

/-! ## The arms and their outer batteries -/

/-- The arm `+dif-ju` of the compiler's core `ana`. -/
noncomputable def djArm : Noun := (slot? 766 ana).getD (A 0)
/-- The battery of the gate that `+dif-ju` builds (`|*  a=(jug)`). -/
noncomputable def djFol : Noun := (slot? 29 djArm).getD (A 0)
/-- The arm `+uni-ju` of the compiler's core `ana`. -/
noncomputable def ujArm : Noun := (slot? 1404 ana).getD (A 0)
/-- The battery of the gate that `+uni-ju` builds (`|*  a=(jug)`). -/
noncomputable def ujFol : Noun := (slot? 29 ujArm).getD (A 0)

theorem ana_djArm : slot? 766 ana = some djArm := by kernel_rfl
theorem ana_ujArm : slot? 1404 ana = some ujArm := by kernel_rfl

/-- The arm `+dif-ju` builds the gate `[djFol ~ core]`. -/
theorem djArm_eq : djArm = gateArmS (A 0) djFol := by kernel_rfl
/-- The arm `+uni-ju` builds the gate `[ujFol ~ core]`. -/
theorem ujArm_eq : ujArm = gateArmS (A 0) ujFol := by kernel_rfl

/-- The outer battery of `+dif-ju`: the inner gate `|*  b=_a`, its battery the formula of row 1 of table
`DifJu`. -/
theorem djFol_eq : djFol = C (A 8) (C (C (A 0) (A 6)) (C (C (A 1) Gen.DifJu.formula1) (C (A 0) (A 1)))) := by kernel_rfl
/-- The outer battery of `+uni-ju`: the inner gate `|*  b=_a`, its battery the formula of row 1 of table
`UniJu`. -/
theorem ujFol_eq : ujFol = C (A 8) (C (C (A 0) (A 6)) (C (C (A 1) Gen.UniJu.formula1) (C (A 0) (A 1)))) := by kernel_rfl

/-- **`(dif-ju a)`**: the outer battery on the sample `a` builds the inner gate, its sample `a`, its context the
outer gate. -/
theorem djOuter (a c : Noun) :
    nock (C djFol (C a c)) djFol = some (C Gen.DifJu.formula1 (C a (C djFol (C a c)))) := by
  conv => lhs; arg 2; rw [djFol_eq]
  simp [nock_exec]

/-- **`(uni-ju a)`**: the outer battery on the sample `a` builds the inner gate. -/
theorem ujOuter (a c : Noun) :
    nock (C ujFol (C a c)) ujFol = some (C Gen.UniJu.formula1 (C a (C ujFol (C a c)))) := by
  conv => lhs; arg 2; rw [ujFol_eq]
  simp [nock_exec]

/-! ## The rows at the pill's core -/

/-- The pill's core `ana` fits what the bell of the inner gate of `+dif-ju` knows of its context. -/
theorem fits_ana_dj : fits Gen.DifJu.store Gen.DifJu.dif_ju_inner_context ana := by
  prove_fits_constant

/-- The outer battery of `+dif-ju` fits what the bell of the inner gate knows of it. -/
theorem fits_djFol : fits Gen.DifJu.store
    (Knowledge.slotP Gen.DifJu.store [true, true, false] Gen.DifJu.«s8/dif-ju/$/$».row.k) djFol := by
  prove_fits_constant

/-- The pill's core `ana` fits what the bell of the inner gate of `+uni-ju` knows of its context. -/
theorem fits_ana_uj : fits Gen.UniJu.store Gen.UniJu.uni_ju_inner_context ana := by
  prove_fits_constant

/-- The outer battery of `+uni-ju` fits what the bell of the inner gate knows of it. -/
theorem fits_ujFol : fits Gen.UniJu.store
    (Knowledge.slotP Gen.UniJu.store [true, true, false] Gen.UniJu.«s8/uni-ju/$/$».row.k) ujFol := by
  prove_fits_constant

/-- **`((dif-ju a) b)` at the pill's core**: the inner gate on the nouns of two jugs returns the noun of
`Jug.difJu a b`. -/
theorem djInner (a b : FinMap Noun (FinMap Noun Unit)) :
    nock (C Gen.DifJu.formula1 (C (jugNoun b) (C djFol (C (jugNoun a) ana)))) Gen.DifJu.formula1 =
      some (jugNoun (difJu a b)) :=
  nock_of_minkR (Gen.DifJu.«s8/dif-ju/$».link libP b a FastC.ana_layer2 fits_djFol _ _ fits_ana_dj rfl rfl (A 0) [])

/-- **`((uni-ju a) b)` at the pill's core**: the inner gate on the nouns of two jugs returns the noun of
`Jug.uniJu a b`. -/
theorem ujInner (a b : FinMap Noun (FinMap Noun Unit)) :
    nock (C Gen.UniJu.formula1 (C (jugNoun b) (C ujFol (C (jugNoun a) ana)))) Gen.UniJu.formula1 =
      some (jugNoun (uniJu a b)) :=
  nock_of_minkR (Gen.UniJu.«s8/uni-ju/$».link libP b a FastC.ana_layer2 fits_ujFol _ _ fits_ana_uj rfl rfl (A 0) [])

/-! ## `pend.jets` after a `%fast` poke with no reset -/

/-- **THE TWO INNER GATES COMPUTE `Jug.pendNext`** (GATE's G10): on nouns that are jugs, `((dif-ju core') core)`
returns a noun `DIF` and `((uni-ju pend) DIF)` returns `pend.jets` of the frame after a `%fast` poke with no
reset. -/
theorem pend_fast {Map : Type → Type} (pend core core' : Noun) (hp : JugOK pend) (hc : JugOK core)
    (hc' : JugOK core') (p : Noun) (pr : Prod Map) :
    ∃ DIF, nock (C Gen.DifJu.formula1 (C core (C djFol (C core' ana)))) Gen.DifJu.formula1 = some DIF ∧
      nock (C Gen.UniJu.formula1 (C DIF (C ujFol (C pend ana)))) Gen.UniJu.formula1 =
        some (pendNext pend core core' (Ovum.fast false p) pr) := by
  refine ⟨jugNoun (difJu (jugOf core') (jugOf core)), ?_, ?_⟩
  · have h := djInner (jugOf core') (jugOf core)
    rw [jugNoun_jugOf hc, jugNoun_jugOf hc'] at h
    exact h
  · have h := ujInner (jugOf pend) (difJu (jugOf core') (jugOf core))
    rw [jugNoun_jugOf hp] at h
    exact h

/-- `core.jets` of a state with the invariant is a jug. -/
theorem jugOK_core0 {st : SX} (hI : InvP st) : JugOK st.jets.reg.core :=
  (rgn_fastReg0 hI false).core

/-- `core` of the registrations that the roll returns is a jug. -/
theorem jugOK_core' {st : SX} (hI : InvP st) (rs : Bool) {p : Noun} {reg' : Regs}
    (h : fastRoll p (fastReg0 st rs) = some reg') : JugOK reg'.core :=
  (rgn_roll hI rs h).core

end Fast
end Link
end Formalization

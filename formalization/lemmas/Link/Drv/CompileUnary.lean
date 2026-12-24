import lemmas.Link.Drv.CompileScc

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The gate `+compile-unary` is `road-pure` of its trap (track DRV, run three; level 5)

```hoon
++  compile-unary
  ~%  %compile-unary  ..ride  ~
  |=  [func=bell scc=(set bell) long-ska=.. jets-hot=jets-comp cache=comp-cache]
  ^-  [[straight (map bell straight)] cache=comp-cache]
  =/  args  +<
  %-  road-pure  |.
  ..
```

The formula of the gate (read off the dump of the current pill, bell `s6/compile-unary/$`):
`[8 [0 6] 8 [0 4094] 9 2 10 [6 7 [0 3] [1 TB] 0 1] 0 2]`, `TB` the battery of the trap: it pushes `args` (the
sample), takes `road-pure` (axis 510 of the context) and slams it on the trap `[TB args core]`.

* `compileUnary_minkR`: where the trap's battery, on `[TB sam core]`, returns `y` under `minkR` with no scry gate,
  the gate returns `y`, from any trace and with any scry gate (`roadPure_minkR`).
* At the pill's core `drvK`: the arm `+compile-unary` is the gate of `cuFolOf cuTrapBat` (`drvCu_shape`, a kernel
  fact; `cuTrapBat` is the battery of the trap, kept whole), `compileUnary_pill`.

What the trap computes (`+compile-scc-in`, then `+run`, `+kerf`, `+to-straight` in the door `comp`) is not linked
here: it is the hypothesis `htrap`, to be paid with the link of `+run` (item 4 of the brief, `DemU.mk`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.Drv

/-- The formula of the gate `+compile-unary`, over the battery `TB` of its trap:
`[8 [0 6] 8 [0 4094] 9 2 10 [6 7 [0 3] [1 TB] 0 1] 0 2]`. -/
def cuFolOf (TB : Noun) : Noun :=
  C (A 8) (C (C (A 0) (A 6))
    (C (A 8) (C (C (A 0) (A 4094))
      (C (A 9) (C (A 2) (C (A 10)
        (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) TB) (C (A 0) (A 1))))))
          (C (A 0) (A 2)))))))))

/-- A trap, kicked, runs its battery on itself. -/
theorem kick_nock (TB P : Noun) : nock (C TB P) rpK = nock (C TB P) TB := by
  unfold rpK
  simp [nock_exec]

/-- The gate `+compile-unary` is `road-pure` slammed on its trap `[TB args core]`. -/
theorem cuGate_nock {TB sam ctx rpS rpC : Noun} (hrp : slot? 510 ctx = some (C rpBat (C rpS rpC))) :
    nock (C (cuFolOf TB) (C sam ctx)) (cuFolOf TB) =
      nock (C rpBat (C (C TB (C sam (C (cuFolOf TB) (C sam ctx)))) rpC)) rpBat := by
  conv => lhs; arg 2; unfold cuFolOf
  generalize cuFolOf TB = F
  generalize rpBat = RB at hrp ⊢
  simp [nock_exec, hrp]

/-- **`+compile-unary` in the `minkR` form**: where the trap's battery on `[TB sam core]` returns `y` (with no
scry gate), the gate returns `y`, from any trace and with any scry gate. -/
theorem compileUnary_minkR (lib : Lib) {TB sam ctx rpS rpC L5 y : Noun}
    (hrp : slot? 510 ctx = some (C rpBat (C rpS rpC))) (hl4 : slot? 63 rpC = some layer4)
    (hl5 : slot? 31 rpC = some L5) (hmean : slot? 2558 L5 = some rpMeanArm)
    (htrap : minkR lib (A 0) [] (C TB (C sam (C (cuFolOf TB) (C sam ctx)))) TB = some (Tone.zero y))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C (cuFolOf TB) (C sam ctx)) (cuFolOf TB) = some (Tone.zero y) := by
  have hn := nock_of_minkR htrap
  have ht : minkR lib (A 0) [] (C TB (C sam (C (cuFolOf TB) (C sam ctx)))) rpK = some (Tone.zero y) :=
    minkR_of_nock lib (A 0) [] ((kick_nock _ _).trans hn)
  have hr := roadPure_minkR lib hl4 hl5 hmean ht (A 0) []
  exact minkR_of_nock lib gul tr ((cuGate_nock hrp).trans (nock_of_minkR hr))

/-! ## At the pill's core -/

theorem drvK_cu : slot? armtab.«s6/compile-unary».cax drvK = some armtab.«s6/compile-unary».arm := by kernel_rfl

/-- The sample bunt of `+compile-unary`, kept whole. -/
noncomputable def drvCuBunt : Noun := (slot? 53 armtab.«s6/compile-unary».arm).getD (A 0)

/-- The clue of the `%fast` hint of `+compile-unary`, kept whole. -/
noncomputable def drvCuClue : Noun := (slot? 123 armtab.«s6/compile-unary».arm).getD (A 0)

/-- The battery of the trap of `+compile-unary` (bell `s6/compile-unary/$/^0/$`), kept whole. -/
noncomputable def cuTrapBat : Noun := (slot? 901085 armtab.«s6/compile-unary».arm).getD (A 0)

/-- **The arm `+compile-unary` of the pill is the gate of `cuFolOf cuTrapBat`**, under its `%fast` hint. -/
theorem drvCu_shape : armtab.«s6/compile-unary».arm =
    C (A 7) (C (C (A 8) (C (C (A 1) drvCuBunt) (C (C (A 1) (cuFolOf cuTrapBat)) (C (A 0) (A 1)))))
      (C (A 11) (C (C (A 0x74736166) (C (A 1) drvCuClue)) (C (A 0) (A 1))))) := by kernel_rfl

/-- The arm `+compile-unary`, pulled from the pill's core, is the gate `[cuFolOf cuTrapBat bunt core]`. -/
theorem drvK_cu_gate : nock drvK armtab.«s6/compile-unary».arm =
    some (C (cuFolOf cuTrapBat) (C drvCuBunt drvK)) := by
  rw [drvCu_shape]
  exact gateArm_nock _ _ _ _

/-- **`+compile-unary` of the pill**: the gate returns what its trap returns. -/
theorem compileUnary_pill (lib : Lib) {sam y : Noun}
    (htrap : minkR lib (A 0) [] (C cuTrapBat (C sam (C (cuFolOf cuTrapBat) (C sam drvK)))) cuTrapBat =
      some (Tone.zero y)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C (cuFolOf cuTrapBat) (C sam drvK)) (cuFolOf cuTrapBat) = some (Tone.zero y) :=
  compileUnary_minkR lib drvK_rp rp_l4 rp_l5 rp_mean_at htrap gul tr

end Formalization.Link

#print axioms Formalization.Link.compileUnary_minkR
#print axioms Formalization.Link.drvCu_shape
#print axioms Formalization.Link.compileUnary_pill

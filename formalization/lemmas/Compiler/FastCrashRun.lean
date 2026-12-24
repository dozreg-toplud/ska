import lemmas.Compiler.OvumMoldFast
import lemmas.Hoon.RollUni

/-!
# The `%fast` branch of the pill's `+poke` up to the roll, in plain Nock (track RT, run one, 2026-12-23)

`PokeOwed.fastCrash`, part (c): a `%fast` poke whose list is well shaped and whose roll is `none` in the model
does not return in the Nock.  This file is the Nock side that does not depend on any state encoding: on a core
`[b2 b6 [z [[r1 r2 r3 r4 j5] lr] hot cache] vcore]` with the pill's battery, a `%fast` poke whose list is
`listN l` and well shaped (`FastM.fastShape`), where the fold of the step gate's own Nock (`stepN`: the gate of
`+register-template` slammed on `[pax tem ~ reg]`) over `l` from the start registrations is `none`, does not
return: **`pokeN_fast_none`**.

What runs, in order (Hoon `+poke`, the `%fast` branch): `+validate-ovum` returns its input (`FastM.vovum_fast_run`
of track CC); the dispatch `?-  -.ovo` takes the `%fast` branch (`ipokeR_fast`); `=/  old  core.jets.long-ska.state`
and `=/  reg  ?:(reset.ovo *regs [root core batt arms ~]:jets..)` are slot reads and one test of the ovum's own
flag (`fsB_run`: nothing here reads the state beyond its shape, nothing can crash); then the `+roll` (`fsRoll_none`:
the bunt of the step gate's sample either crashes, and then the roll's formula does, or gives `[e reg]`; the roll
itself is `Hoon.roll_gate_M`, the fold of the gate's Nock, which stops at the first crash); the branch is
`[7 [10 [2 roll] 0 1] rest]`, so it is `none` where the roll is (`fsT_none`).  Whatever follows the roll
(`+ska-cole-restore`, the caches) is not reached.

RESTATED FROM `lemmas/Compiler/PokeLinkFast.lean` (track P; that file does NOT build at this line: its imports
`lemmas/Ska/CompModel.lean` and `lemmas/Compiler/FolLoopLink.lean` fail): the cut `fsB`, `fsOld`, `fsReg`, `fsT`,
`fsRoll`, `fsGate`, `fsBunt`, `fsStep` with its equations, `fsB_run`, `fsStep_run`, `ipokeR_fast`, and the use of
`roll_gate_M` in `fsRoll_run`.  New here: the cut is taken from `ipokeR` (`lemmas/Compiler/Validate.lean`), the
bunt is not evaluated (`fsBunt_shape`), the statements are the one-way ones a crash needs.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace Compiler
namespace FastC

open Nock Pill Hoon SkaModel
open Formalization.Compiler.FastM (fastShape vovum_fast_run)

/-! ## The cut -/

/-- The `%jets` branch of the dispatch of `+poke`. -/
noncomputable def fsJets : Noun := (slot? 14 ipokeR).getD (A 0)
/-- The `%fast` branch. -/
noncomputable def fsB : Noun := (slot? 126 ipokeR).getD (A 0)
/-- The dispatch past the `%fast` test (`%full`, `%dire`). -/
noncomputable def fsOther : Noun := (slot? 127 ipokeR).getD (A 0)
/-- `=/  old  core.jets.long-ska.state`: axis 6 of `fsB`. -/
noncomputable def fsOld : Noun := (slot? 6 fsB).getD (A 0)
/-- `=/  reg  ?:(reset.ovo *regs [root core batt arms ~]:jets..)`: axis 30 of `fsB`. -/
noncomputable def fsReg : Noun := (slot? 30 fsB).getD (A 0)
/-- The branch past `reg`: axis 31 of `fsB`. -/
noncomputable def fsT : Noun := (slot? 31 fsB).getD (A 0)
/-- The `+roll` of `p.ovo` with the gate of `+register-template`: axis 53 of `fsT`. -/
noncomputable def fsRoll : Noun := (slot? 53 fsT).getD (A 0)
/-- The branch past the roll: axis 7 of `fsT`. -/
noncomputable def fsU : Noun := (slot? 7 fsT).getD (A 0)
/-- The step gate: axis 507 of `fsRoll`. -/
noncomputable def fsGate : Noun := (slot? 507 fsRoll).getD (A 0)
/-- The bunt of its sample: axis 30 of `fsGate`. -/
noncomputable def fsBunt : Noun := (slot? 30 fsGate).getD (A 0)
/-- Its battery, `(register-template pax tem ~ reg)`: axis 125 of `fsGate`. -/
noncomputable def fsStep : Noun := (slot? 125 fsGate).getD (A 0)
/-- The arm `+register-template` of the compiler's core `ana`. -/
noncomputable def rtArm : Noun := (slot? 5503 ana).getD (A 0)
/-- The bunt of the sample of its gate. -/
noncomputable def rtSam : Noun := (slot? 13 rtArm).getD (A 0)
/-- The battery of its gate. -/
noncomputable def rtBat : Noun := (slot? 29 rtArm).getD (A 0)

theorem ipokeR_cut : ipokeR =
    C (A 6) (C (C (A 5) (C (C (A 1) (A Tag.jets)) (C (A 0) (A 4)))) (C fsJets
    (C (A 6) (C (C (A 5) (C (C (A 1) (A Tag.fast)) (C (A 0) (A 4)))) (C fsB fsOther))))) := by kernel_rfl
theorem fsB_eq : fsB = C (A 8) (C fsOld (C (A 8) (C fsReg fsT))) := by kernel_rfl
theorem fsOld_eq : fsOld = C (A 0) (A 4050) := by kernel_rfl
theorem fsReg_eq : fsReg = C (A 6) (C (C (A 0) (A 26)) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))
    (C (A 7) (C (C (A 0) (A 2036)) (C (C (A 0) (A 2)) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (C (A 0) (A 30))
      (C (A 1) (A 0)))))))))) := by kernel_rfl
theorem fsT_eq : fsT = C (A 7) (C (C (A 10) (C (C (A 2) fsRoll) (C (A 0) (A 1)))) fsU) := by kernel_rfl
theorem fsRoll_eq : fsRoll = C (A 8) (C (C (A 9) (C (A 0x2fbdfc) (C (A 0) (A 0x3ffffff))))
    (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 123)) fsGate)) (C (A 0) (A 2))))))) := by kernel_rfl
theorem fsGate_eq : fsGate = C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C fsBunt (C (C (A 1) fsStep) (C (A 0) (A 1)))))) := by
  kernel_rfl
theorem fsBunt_cell : ∃ x y, fsBunt = C (C (C (A 7) x) (C (A 7) y)) (C (A 0) (A 2)) :=
  ⟨(slot? 9 fsBunt).getD (A 0), (slot? 11 fsBunt).getD (A 0), by kernel_rfl⟩
theorem fsStep_eq : fsStep = C (A 8) (C (C (A 9) (C (A 5503) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 2) (C (A 10)
    (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 57)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 29))))))
      (C (A 0) (A 2))))))) := by kernel_rfl
theorem ana_rtArm : slot? 5503 ana = some rtArm := by kernel_rfl
theorem rtArm_eq : rtArm = C (A 8) (C (C (A 1) rtSam) (C (C (A 1) rtBat) (C (A 0) (A 1)))) := by kernel_rfl
theorem roll_axis : roll.axis = 0x2fbdfc := by kernel_rfl

/-! ## The library under the core -/

theorem vcore_ana : slot? 63 vcore = some ana := by kernel_rfl
theorem vcore_layer2 : slot? 0x3ffff vcore = some layer2 := by kernel_rfl

/-! ## The step gate -/

/-- **The step of the roll, as the Nock of the pill computes it**: the gate of `+register-template` (battery
`rtBat`, context `ana`) on the sample `[pax tem ~ acc]`; a crash on an element that is an atom. -/
noncomputable def stepN (x acc : Noun) : Option Noun :=
  match x with
  | Noun.cell pax tem => nock (C rtBat (C (C pax (C tem (C (A 0) acc))) ana)) rtBat
  | Noun.atom _ => none

set_option maxHeartbeats 2000000 in
/-- **The battery of the step gate is `stepN`.** -/
theorem fsStep_run (x acc S2 : Noun) (hA : slot? 0x3fff S2 = some ana) :
    nock (C fsStep (C (C x acc) S2)) fsStep = stepN x acc := by
  conv => lhs; arg 2; rw [fsStep_eq]
  cases x with
  | atom a => simp [nock_exec, stepN]
  | cell pax tem => simp [nock_exec, stepN, hA, ana_rtArm, rtArm_eq]

/-- The bunt of the step gate's sample, where it returns, is `[e reg]` with `reg` the head of the subject. -/
theorem fsBunt_shape (S2 reg : Noun) (h2 : slot? 2 S2 = some reg) :
    nock S2 fsBunt = none ∨ ∃ e, nock S2 fsBunt = some (C e reg) := by
  obtain ⟨x, y, e⟩ := fsBunt_cell
  rw [e]
  cases hx : nock S2 (C (A 7) x) with
  | none => left; simp [nock_exec, hx, h2]
  | some a =>
    cases hy : nock S2 (C (A 7) y) with
    | none => left; simp [nock_exec, hx, hy, h2]
    | some b => right; exact ⟨C a b, by simp [nock_exec, hx, hy, h2]⟩

set_option maxHeartbeats 2000000 in
/-- **The roll does not return where the fold of the step gate's Nock is `none`.** -/
theorem fsRoll_none (S2 reg : Noun) (l : List Noun) (hA : slot? 0x3fff S2 = some ana)
    (hL : slot? 0x3ffffff S2 = some layer2) (h2 : slot? 2 S2 = some reg) (hp : slot? 59 S2 = some (listN l))
    (hfold : l.foldlM (fun acc x => stepN x acc) reg = none) : nock S2 fsRoll = none := by
  rw [fsRoll_eq]
  rcases fsBunt_shape S2 reg h2 with hb | ⟨e, hb⟩
  · simp [nock_exec, hL, ← roll_axis, roll.arm_at, roll_arm, fsGate_eq, hb]
  · have hr := roll_gate_M layer2 fsStep e reg S2 stepN l (fun x _ acc => fsStep_run x acc S2 hA)
    simp [nock_exec, hL, ← roll_axis, roll.arm_at, roll_arm, fsGate_eq, hb, hr, hp, hfold]

/-! ## The branch on the core written out -/

/-- The subject of the `%fast` branch: the validated ovum, the battery of the gate, the ovum, the core
`[b2 b6 [z [[r1 r2 r3 r4 j5] lr] hN cc] vcore]`. -/
def fsS (ovo ib b2 b6 z r1 r2 r3 r4 j5 lr hN cc : Noun) : Noun :=
  C ovo (C ib (C ovo (C b2 (C b6 (C (C z (C (C (C r1 (C r2 (C r3 (C r4 j5)))) lr) (C hN cc))) vcore)))))

/-- The registrations the roll starts from, as the Nock builds them. -/
def reg0N (rs : Bool) (r1 r2 r3 r4 : Noun) : Noun :=
  if rs then C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))) else C r1 (C r2 (C r3 (C r4 (A 0))))

/-- **`old` and `reg`**: the branch is `fsT` on `[reg old subject]`.  Nothing of the state is read but its shape;
the one test is the flag `reset` of the ovum. -/
theorem fsB_run (rs : Bool) (p ib b2 b6 z r1 r2 r3 r4 j5 lr hN cc : Noun) :
    nock (fsS (C (A Tag.fast) (C (flag rs) p)) ib b2 b6 z r1 r2 r3 r4 j5 lr hN cc) fsB =
      nock (C (reg0N rs r1 r2 r3 r4)
        (C r2 (fsS (C (A Tag.fast) (C (flag rs) p)) ib b2 b6 z r1 r2 r3 r4 j5 lr hN cc))) fsT := by
  rw [fsB_eq]
  cases rs <;> simp [nock_exec, fsOld_eq, fsReg_eq, fsS, flag, reg0N]

/-- **The branch past `reg` does not return where the roll does not.** -/
theorem fsT_none (S2 : Noun) (h : nock S2 fsRoll = none) : nock S2 fsT = none := by
  rw [fsT_eq]
  simp [nock_exec, h]

/-- The dispatch sends a `%fast` to the `%fast` branch. -/
theorem ipokeR_fast (tl ib ovo cr : Noun) :
    nock (C (C (A Tag.fast) tl) (C ib (C ovo cr))) ipokeR = nock (C (C (A Tag.fast) tl) (C ib (C ovo cr))) fsB := by
  rw [ipokeR_cut]
  simp [nock_exec, pick_eqCode, Tag.fast, Tag.jets]

/-- **`+validate-ovum` in the poke**, on a `%fast` with a well shaped list: the push of the validated ovum. -/
theorem ipokeB_fast {cr : Noun} (h15 : slot? 15 cr = some vcore) (r : Bool) {p : Noun} (hs : fastShape p = true) :
    nock (C ipokeBat (C (C (A Tag.fast) (C (flag r) p)) cr)) ipokeB = some (C (A Tag.fast) (C (flag r) p)) := by
  have hv := vovum_fast_run r p
  rw [hs, if_pos rfl] at hv
  have hv' : nock (C vovumBat (C (C (A Tag.fast) (C (flag r) p)) vcore)) vovumBat =
      some (C (A Tag.fast) (C (flag r) p)) := hv
  unfold ipokeB
  simp [nock_exec, h15, vcore_ovum, gateArm_run, hv']

/-- **A `%FAST` POKE DOES NOT RETURN WHERE THE FOLD OF THE STEP GATE'S NOCK IS `none`**: on a core with the pill's
battery and library around a state `[z [[r1 r2 r3 r4 j5] lr] hN cc]`, with a well shaped list `listN l`. -/
theorem pokeN_fast_none (rs : Bool) (l : List Noun) (b2 b6 z r1 r2 r3 r4 j5 lr hN cc : Noun)
    (hb : slot? 2 (C b2 (C b6 (C (C z (C (C (C r1 (C r2 (C r3 (C r4 j5)))) lr) (C hN cc))) vcore))) = slot? 2 cor)
    (hs : fastShape (listN l) = true)
    (hfold : l.foldlM (fun acc x => stepN x acc) (reg0N rs r1 r2 r3 r4) = none) :
    pokeN (C b2 (C b6 (C (C z (C (C (C r1 (C r2 (C r3 (C r4 j5)))) lr) (C hN cc))) vcore)))
      (Ovum.fast rs (listN l)).toNoun = none := by
  have hov : (Ovum.fast rs (listN l)).toNoun = C (A Tag.fast) (C (flag rs) (listN l)) := rfl
  rw [hov, pokeN_eq hb, nock_eight ipokeBat_eq, ipokeB_fast (by simp [nock_exec]) rs hs, Option.bind_some,
    ipokeR_fast]
  have hS : C (C (A Tag.fast) (C (flag rs) (listN l))) (C ipokeBat (C (C (A Tag.fast) (C (flag rs) (listN l)))
      (C b2 (C b6 (C (C z (C (C (C r1 (C r2 (C r3 (C r4 j5)))) lr) (C hN cc))) vcore))))) =
      fsS (C (A Tag.fast) (C (flag rs) (listN l))) ipokeBat b2 b6 z r1 r2 r3 r4 j5 lr hN cc := rfl
  rw [hS, fsB_run]
  apply fsT_none
  apply fsRoll_none _ (reg0N rs r1 r2 r3 r4) l
  · simp [fsS, nock_exec]
  · simp [fsS, nock_exec]
  · simp [nock_exec]
  · simp [fsS, nock_exec]
  · exact hfold

end FastC
end Compiler
end Formalization

#print axioms Formalization.Compiler.FastC.fsStep_run
#print axioms Formalization.Compiler.FastC.fsRoll_none
#print axioms Formalization.Compiler.FastC.pokeN_fast_none

import lemmas.Ska.ExecPath
import lemmas.Ska.CompSimOps
import lemmas.Ska.SockFacts
import lemmas.Hoon.Axis
import lemmas.Hoon.Bits
import lemmas.Run.Model.Ska.CompUnproxyTop

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/CompFrame.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# The semantic frame lemma on paths

An execution keeps every register that no block on its path writes.  The
write footprint of `CompFootRun.lean` (`poleWr`, `BlobWr`) is about the
blocks; this file says what it means for the paths of `ExecPath.lean`.

* `stepWr x`: the registers the next step of `x` writes.  A step that passes
  arguments writes the parameters of the block (`+eval-pass` moves a register
  or poison into each), a step that runs an op writes its destination
  (`poleWr`), and a jump writes nothing (its arguments are passed by the next
  step, at the block it enters).
* `step_frame`: a step changes only registers of `stepWr x` (`HoonMap.get`
  is unchanged elsewhere, so a value stays that value and poison stays
  poison), from `evalPass_frame` and `execPole_frame`.
* `TakenIn L f`: every jump the terminator `f` can take goes to a label of
  `L`.  `steps_frame`: if every block of the program at a label of `L` writes
  only registers of `Q` and takes only jumps into `L`, and so does what is left
  of the block of `x`, then along every path from `x` the registers outside
  `Q` keep their values, and every label the path enters is in `L`.
* `run_frame`, `execEntry_frame`: the same for the path that `run_iff_path`
  and `execEntry_iff_path` give for a run that returns; `steps_reads_frame`:
  a real read of a register outside `Q` on a path of a run that returns reads
  the value the register had at the start, so a register outside `Q` that is
  poisoned at the start is never read for real.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Comp
open Formalization.SkaModel.Comp

open Nock Path

section Frame
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-! ## The registers one step writes -/

theorem get_poison_other {r d : Nat} {regs : Map (Option Noun)} (h : r ≠ d) :
    HoonMap.get (poison d regs) r = HoonMap.get regs r := by
  simp [poison, HoonMap.get_put, h]

theorem get_move_other {s d r : Nat} {regs R : Map (Option Noun)} (hm : move s d regs = some R) (h : r ≠ d) :
    HoonMap.get R r = HoonMap.get regs r := by
  unfold move at hm
  obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  simp [HoonMap.get_put, h]

/-- **The loop of `+eval-pass` changes only the parameters.** -/
theorem evalPassLoop_frame : ∀ (args : List (Option Nat)) (par : List Nat) (regs R : Map (Option Noun)),
    evalPassLoop args par regs = some R → ∀ r, r ∉ par → HoonMap.get R r = HoonMap.get regs r
  | [], par, regs, R, h, r, _ => by
    simp only [evalPassLoop] at h
    by_cases hp : par = []
    · rw [if_pos hp, Option.some.injEq] at h; rw [h]
    · rw [if_neg hp] at h; cases h
  | _ :: _, [], _, _, h, _, _ => by simp [evalPassLoop] at h
  | a :: args, p :: par, regs, R, h, r, hr => by
    simp only [evalPassLoop] at h
    obtain ⟨R1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hrp : r ≠ p := fun e => hr (by simp [e])
    have hrq : r ∉ par := fun e => hr (by simp [e])
    rw [evalPassLoop_frame args par R1 R h2 r hrq]
    cases a with
    | none =>
      simp only [Option.some.injEq] at h1
      rw [← h1]; exact get_poison_other hrp
    | some s => exact get_move_other h1 hrp

/-! ## Steps and paths -/

variable {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun}

/-! ## Runs -/

end Frame

end Comp
end TotOpt
end SkaModel
end Formalization

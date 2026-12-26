import proofs.Sound.Run.ExecPath
import proofs.Sound.Interpreter.Contract
import proofs.Sound.Interpreter.MinkTrace
import proofs.Sound.Analysis.NommAgree
import proofs.Sound.Analysis.SockFacts
import proofs.Link.Hoon.Axis
import proofs.Link.Hoon.Bits
import proofs.Model.Ska.CompUnproxyTop

/-!
# The semantic frame lemma on paths

A step that passes arguments writes the parameters of the block (`+eval-pass` moves a register
or poison into each) and no other register: `get_poison_other`, `get_move_other`, `evalPassLoop_frame`.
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
    · rw [ite_eq_left hp, Option.some.injEq] at h; rw [h]
    · rw [ite_eq_right hp] at h; cases h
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

end Frame

end Comp
end TotOpt
end SkaModel
end Formalization

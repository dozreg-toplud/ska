import proofs.generated.Link.RemoveDeadCode.SecondFact.Common

/-
Table `RemoveDeadCode`, arm `s7/jmp-regs/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RemoveDeadCode
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s7/jmp-regs/$` knows of the context of its gate. -/
noncomputable abbrev jmp_regs_context : Knowledge := Knowledge.slotP store [true, true] «s7/jmp-regs/$».row.k

theorem jmp_regs_formula : store.env «s7/jmp-regs/$».row.f = formula0 := bell0_formula

theorem jmp_regs_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/jmp-regs/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s7/jmp-regs/$».nomm := jmp_regs_formula ▸ «s7/jmp-regs/$».runs_nomm lib gul t hx

/-- **The second fact of `+jmp-regs`** (generated): on the gate with the sample `[j]`, the Nock of the pill is `Opt.jmpRegs`. -/
theorem «s7/jmp-regs».link (lib : Lib) {ctx : Noun} (hctx : fits store jmp_regs_context ctx) (j : Jmp) (hl2 : slot? 32767 ctx = some Pill.layer2) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C j.toNoun ctx)) formula0
      = some (Tone.zero (listNoun A (Opt.jmpRegs j))) := by
  link_no_info (
  unfold Opt.jmpRegs; intros
  all_goals (try link_norm [Jmp.toNoun_mk, listNoun, murnSame_link, formula7, slotLit])
  all_goals (try rw [jmp_regs_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s7/jmp-regs/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, Jmp.toNoun_mk, listNoun, murnSame_link, formula7, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s7/jmp-regs/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, Jmp.toNoun_mk, listNoun, murnSame_link, formula7, slotLit] | (link_peek <;> (try link_norm [Jmp.toNoun_mk, listNoun, murnSame_link, formula7, slotLit]) <;> try link_simp [«s7/jmp-regs/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, Jmp.toNoun_mk, listNoun, murnSame_link, formula7, slotLit]) | link_context | link_split_if | (link_stuck [Jmp.toNoun_mk, listNoun, murnSame_link, formula7, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Jmp.toNoun_mk, listNoun, murnSame_link, formula7, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveDeadCode
end Link
end Formalization

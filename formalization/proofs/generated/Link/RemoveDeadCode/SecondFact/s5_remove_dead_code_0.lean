import proofs.generated.Link.RemoveDeadCode.SecondFact.Common
import proofs.generated.Link.RemoveDeadCode.SecondFact.s7_get_regs
import proofs.generated.Link.RemoveDeadCode.SecondFact.s5_remove_dead_code_0_0

/-
Table `RemoveDeadCode`, arm `s5/remove-dead-code/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/remove-dead-code/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev remove_dead_code_walk_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s5/remove-dead-code/$/^0/$».row.k

theorem remove_dead_code_walk_formula : store.env «s5/remove-dead-code/$/^0/$».row.f = formula3 := bell3_formula

theorem remove_dead_code_walk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-dead-code/$/^0/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s5/remove-dead-code/$/^0/$».nomm := remove_dead_code_walk_formula ▸ «s5/remove-dead-code/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `walk` of `+remove-dead-code`** (generated), in the call form: on its subject with the variables
`rev_topo new saw blocks` any nouns that are their encodings, where the model `deadWalkC` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-dead-code/$/^0».link (lib : Lib) {ctx : Noun} (rev_topo : List Nat) (new : TreapMap Hoon.mugF Blob) (saw : FinMap Nat Unit) (blocks : TreapMap Hoon.mugF Blob) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (rs : TreapMap Hoon.mugF Blob) (x_rev_topo x_new x_saw x_blocks : Noun),
      fits store remove_dead_code_walk_context ctx → deadWalkC blocks rev_topo new saw = some rs →
      x_rev_topo = (listNoun A rev_topo) → x_new = (HoonMap.toNoun Blob.toNoun new) → x_saw = (Ana.Treap.setNoun saw) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C x_saw (C x_new (C formula4 (C (C x_blocks x_rev_topo) ctx))))) formula3
        = some (Tone.zero (HoonMap.toNoun Blob.toNoun rs)) := by
  link_no_info (
  fun_induction deadWalkC blocks rev_topo new saw <;> intro rs x_rev_topo x_new x_saw x_blocks hctx he hx_rev_topo hx_new hx_saw hx_blocks gul tr <;> subst hx_rev_topo hx_new hx_saw hx_blocks
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (
    have h_gf : ∀ (fin : Termin) (y : Noun), fits store get_regs_context y → slot? 32767 y = some Pill.layer2 → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C fin.toNoun y)) formula1 = some (Tone.zero (listNoun A (getRegsH (Sum.inr fin)))) := fun fin y hy h2 gul tr => «s7/get-regs».link lib hy (Sum.inr fin) h2 gul tr
    (try (
      have h_get_regs : ∀ (op : Pole ⊕ Termin) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (opNoun op) ctx)) formula1
              = some (Tone.zero (listNoun A (getRegsH op))) :=
          fun op gul tr => «s7/get-regs».link lib (ctx := ctx) (by prove_fits!) op (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [getRegsH, finRegsH, Opt.poleRegs, Opt.finRegs] at h_get_regs)
      skip)))
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [remove_dead_code_walk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-dead-code/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, listNoun, blob_open, getRegsH_fin, gasRegs_link, formula6, gasInT_link, formula9, formula10, flop_link, formula11, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-dead-code/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, listNoun, blob_open, getRegsH_fin, gasRegs_link, formula6, gasInT_link, formula9, formula10, flop_link, formula11, putBy_link, putByT_link, slotLit] | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s7/get-regs».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [opNoun_pole, opNoun_fin, opNoun_wut, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_htp, Pole.toNoun_hcp, Pole.toNoun_hte, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.htp, Tag.hcp, Tag.hte, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.rtl, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, nock_exec, *]; done))) | (link_rw («s5/remove-dead-code/$/^0/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, genNoun_fold, blob_fold]; done))) | (link_rw (h_gf) (first | assumption | prove_fits! | prove_fits_door! | link_part | (simp [nock_exec, *]; done))) | (link_rw (putBlob_link lib) (blob_fin)) | (link_rw («s5/remove-dead-code/$/^0/$/^0».link lib _ ([] : List Pole) _ hl2) (first | assumption | prove_fits | prove_fits_door | rfl | link_part | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [listNoun, blob_open, getRegsH_fin, gasRegs_link, formula6, gasInT_link, formula9, formula10, flop_link, formula11, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s5/remove-dead-code/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, listNoun, blob_open, getRegsH_fin, gasRegs_link, formula6, gasInT_link, formula9, formula10, flop_link, formula11, putBy_link, putByT_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, blob_open, getRegsH_fin, gasRegs_link, formula6, gasInT_link, formula9, formula10, flop_link, formula11, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, blob_open, getRegsH_fin, gasRegs_link, formula6, gasInT_link, formula9, formula10, flop_link, formula11, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveDeadCode
end Link
end Formalization

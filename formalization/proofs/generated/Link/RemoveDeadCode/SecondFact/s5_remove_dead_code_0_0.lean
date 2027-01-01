import proofs.generated.Link.RemoveDeadCode.SecondFact.Common
import proofs.generated.Link.RemoveDeadCode.SecondFact.s7_get_regs

/-
Table `RemoveDeadCode`, arm `s5/remove-dead-code/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/remove-dead-code/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev remove_dead_code_body_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true] «s5/remove-dead-code/$/^0/$/^0/$».row.k

theorem remove_dead_code_body_formula : store.env «s5/remove-dead-code/$/^0/$/^0/$».row.f = formula2 := bell2_formula

theorem remove_dead_code_body_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-dead-code/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s5/remove-dead-code/$/^0/$/^0/$».nomm := remove_dead_code_body_formula ▸ «s5/remove-dead-code/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `body` of `+remove-dead-code`** (generated), in the call form: on its subject with the variables
`old_body new_body saw` any nouns that are their encodings, where the model `deadBodyT` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-dead-code/$/^0/$/^0».link (lib : Lib) {ctx sb snew ssam : Noun} (old_body : List Pole) (new_body : List Pole) (saw : FinMap Nat Unit) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (x_old_body x_new_body x_saw : Noun),
      fits store remove_dead_code_body_context ctx →
      x_old_body = (listNoun Pole.toNoun old_body) → x_new_body = (listNoun Pole.toNoun new_body) → x_saw = (Ana.Treap.setNoun saw) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C x_new_body (C x_old_body (C sb (C formula3 (C x_saw (C snew (C formula4 (C ssam ctx))))))))) formula2
        = some (Tone.zero (C (listNoun Pole.toNoun (deadBodyT old_body new_body saw).1) (Ana.Treap.setNoun (deadBodyT old_body new_body saw).2))) := by
  link_no_info (
  fun_induction deadBodyT old_body new_body saw <;> intro x_old_body x_new_body x_saw hctx hx_old_body hx_new_body hx_saw gul tr <;> subst hx_old_body hx_new_body hx_saw
  all_goals (
    have h_gr : ∀ (op : Pole) (y : Noun), fits store get_regs_context y → slot? 32767 y = some Pill.layer2 → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C op.toNoun y)) formula1 = some (Tone.zero (listNoun A (getRegsH (Sum.inl op)))) := fun op y hy h2 gul tr => «s7/get-regs».link lib hy (Sum.inl op) h2 gul tr
    (try (
      have h_get_regs : ∀ (op : Pole ⊕ Termin) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (opNoun op) ctx)) formula1
              = some (Tone.zero (listNoun A (getRegsH op))) :=
          fun op gul tr => «s7/get-regs».link lib (ctx := ctx) (by prove_fits!) op (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [getRegsH, finRegsH, Opt.poleRegs, Opt.finRegs] at h_get_regs)
      skip)))
  all_goals (try rw [remove_dead_code_body_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-dead-code/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, Opt.safeAssign, getRegsH_pole, gasRegs_link, hasRegs_link, listNoun, formula5, hasIn_link, hasInT_link, formula6, gasInT_link, slotLit])
  link_rounds 120 (any_goals (first | link_simp [«s5/remove-dead-code/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, Opt.safeAssign, getRegsH_pole, gasRegs_link, hasRegs_link, listNoun, formula5, hasIn_link, hasInT_link, formula6, gasInT_link, slotLit] | (link_rw («s7/get-regs».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [opNoun_pole, opNoun_fin, opNoun_wut, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_htp, Pole.toNoun_hcp, Pole.toNoun_hte, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.htp, Tag.hcp, Tag.hte, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.rtl, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, Jmp.toNoun_mk, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (h_gr) (first | assumption | prove_fits! | prove_fits_door! | link_part | (simp [nock_exec, *]; done))) | (exfalso; contradiction) | (link_peek <;> (try link_norm [Opt.safeAssign, getRegsH_pole, gasRegs_link, hasRegs_link, listNoun, formula5, hasIn_link, hasInT_link, formula6, gasInT_link, slotLit]) <;> try link_simp [«s5/remove-dead-code/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula4_fold_nested, Opt.safeAssign, getRegsH_pole, gasRegs_link, hasRegs_link, listNoun, formula5, hasIn_link, hasInT_link, formula6, gasInT_link, slotLit]) | link_context | link_split_if | (link_stuck [Opt.safeAssign, getRegsH_pole, gasRegs_link, hasRegs_link, listNoun, formula5, hasIn_link, hasInT_link, formula6, gasInT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Opt.safeAssign, getRegsH_pole, gasRegs_link, hasRegs_link, listNoun, formula5, hasIn_link, hasInT_link, formula6, gasInT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveDeadCode
end Link
end Formalization

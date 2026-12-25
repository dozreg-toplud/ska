import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.Common
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s7_pole_mid
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s7_get_regs
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_1_0
import proofs.generated.Link.RemoveEmptyMiddle.SecondFact.s5_remove_empty_middle_1_1

/-
Table `RemoveEmptyMiddle`, arm `s5/remove-empty-middle/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RemoveEmptyMiddle
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/remove-empty-middle/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev remove_empty_middle_blk_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s5/remove-empty-middle/$/^1/$».row.k

theorem remove_empty_middle_blk_formula : store.env «s5/remove-empty-middle/$/^1/$».row.f = formula13 := bell13_formula

theorem remove_empty_middle_blk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^1/$».row.k x) :
    minkR lib gul t x formula13 = nommG lib gul t x «s5/remove-empty-middle/$/^1/$».nomm := remove_empty_middle_blk_formula ▸ «s5/remove-empty-middle/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `blk` of `+remove-empty-middle`** (generated), in the call form: on its subject with the variables
`o b acc` any nouns that are their encodings, where the model `rdBlockH` returns, the Nock of the pill returns its value. -/
theorem «s5/remove-empty-middle/$/^1».link (lib : Lib) {ctx sblk : Noun} (o : Nat) (b : Blob) (acc : FinMap Nat (FinMap Nat Unit)) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (x_o x_b x_acc : Noun),
      fits store remove_empty_middle_blk_context ctx →
      x_o = (A o) → x_b = b.toNoun → x_acc = (jugN acc) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula13 (C (C (C x_o x_b) x_acc) (C formula14 (C sblk ctx)))) formula13
        = some (Tone.zero (jugN (rdBlockH o b acc))) := by
  link_no_info (
  intro x_o x_b x_acc hctx hx_o hx_b hx_acc gul tr; subst hx_o hx_b hx_acc; unfold rdBlockH
  all_goals (
    have h_gf : ∀ (y : Noun), fits store get_regs_context y → slot? 32767 y = some Pill.layer2 → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula10 (C b.fin.toNoun y)) formula10 = some (Tone.zero (listNoun A (getRegsH (Sum.inr b.fin)))) := fun y hy h2 gul tr => «s7/get-regs».link lib hy (Sum.inr b.fin) h2 gul tr
    (try (
      have h_pole_mid : ∀ (sam : Noun) (hs : sam = C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0))))) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C sam ctx)) formula1
              = some (Tone.zero (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) :=
          fun sam hs gul tr => «s7/pole@mid».link lib (ctx := ctx) (by prove_fits!) sam hs  gul tr
      skip))
    (try (
      have h_get_regs : ∀ (op : Pole ⊕ Termin) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula10 (C (opNoun op) ctx)) formula10
              = some (Tone.zero (listNoun A (getRegsH op))) :=
          fun op gul tr => «s7/get-regs».link lib (ctx := ctx) (by prove_fits!) op (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [getRegsH, finRegsH, Opt.poleRegs, Opt.finRegs] at h_get_regs)
      skip)))
  all_goals (try rw [remove_empty_middle_blk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/remove-empty-middle/$/^1/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, rdBlockH, rdPutsL, Blob.toNoun, formula28, formula29, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/remove-empty-middle/$/^1/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, rdBlockH, rdPutsL, Blob.toNoun, formula28, formula29, slotLit] | (rw [row15_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s7/pole@mid».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s7/get-regs».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [opNoun_pole, opNoun_fin, opNoun_wut, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp, Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_bom, Termin.toNoun_lti, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, Jmp.toNoun_mk, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (h_gf) (first | assumption | prove_fits! | prove_fits_door! | link_part | (simp [nock_exec, *]; done))) | (link_rw (rollT_link lib A (fun s : FinMap Nat (FinMap Nat Unit) => jugN s) (fun r a => putJuB a r o)) (first | rfl | (intro p hp s gul tr; exact «s5/remove-empty-middle/$/^1/$/^0».link lib p s o hl2 _ _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits_door | prove_fits) rfl rfl rfl gul tr) | (simp [listNoun]; done))) | (link_rw (rollT_link lib Pole.toNoun (fun s : FinMap Nat (FinMap Nat Unit) => jugN s) (fun op a => rdOpL o op a)) (first | rfl | (intro p hp s gul tr; exact «s5/remove-empty-middle/$/^1/$/^1».link lib p s o hl2 (by prove_fits!) _ _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits_door | prove_fits) rfl rfl rfl gul tr) | (simp [listNoun]; done))) | (link_peek <;> (try link_norm [rdBlockH, rdPutsL, Blob.toNoun, formula28, formula29, slotLit]) <;> try link_simp [«s5/remove-empty-middle/$/^1/$».nomm, «row15/».nomm, formula0_fold, formula15_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula8_fold_nested, rdBlockH, rdPutsL, Blob.toNoun, formula28, formula29, slotLit]) | link_context | link_split_if | (link_stuck [rdBlockH, rdPutsL, Blob.toNoun, formula28, formula29, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [rdBlockH, rdPutsL, Blob.toNoun, formula28, formula29, slotLit]))
  all_goals (try grind)
  )

end Gen.RemoveEmptyMiddle
end Link
end Formalization

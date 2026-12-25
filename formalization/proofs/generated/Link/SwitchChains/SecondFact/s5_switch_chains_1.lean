import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s7_get_regs
import proofs.generated.Link.SwitchChains.SecondFact.s7_pole
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_0
import proofs.generated.Link.SwitchChains.SecondFact.s5_switch_chains_1_0

/-
Table `SwitchChains`, arm `s5/switch-chains/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SwitchChains
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/switch-chains/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev switch_chains_blk_context : Knowledge := Knowledge.slotP store [true, true, false, true, true, true, true, true, true] «s5/switch-chains/$/^1/$».row.k

theorem switch_chains_blk_formula : store.env «s5/switch-chains/$/^1/$».row.f = formula11 := bell11_formula

theorem switch_chains_blk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^1/$».row.k x) :
    minkR lib gul t x formula11 = nommG lib gul t x «s5/switch-chains/$/^1/$».nomm := switch_chains_blk_formula ▸ «s5/switch-chains/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `blk` of `+switch-chains`** (generated), in the call form: on its subject with the variables
`o b acc t0 t1` any nouns that are their encodings, where the model `usesBlockC` returns, the Nock of the pill returns its value. -/
theorem «s5/switch-chains/$/^1».link (lib : Lib) {ctx spt srev0 stt0 sgate sblk0 srev stt sblk : Noun} (o : Nat) (b : Blob) (acc : TreapMap Hoon.mugF Nat) (hl2 : slot? 131071 ctx = some Pill.layer2) (hk_spt : fits store (Knowledge.slotP store [true, true, false, true, false] «s5/switch-chains/$/^1/$».row.k) spt) (hk_sgate : fits store (Knowledge.slotP store [true, true, false, true, true, true, true, false] «s5/switch-chains/$/^1/$».row.k) sgate) :
    ∀ (x_o x_b x_acc x_t0 x_t1 : Noun),
      fits store switch_chains_blk_context ctx →
      x_o = (A o) → x_b = b.toNoun → x_acc = (HoonMap.toNoun A acc) → x_t0 = (A 0) → x_t1 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula11 (C (C (C x_o x_b) x_acc) (C (C formula9 (C spt (C srev0 (C (C x_t1 stt0) (C sgate (C sblk0 ctx)))))) (C srev (C (C x_t0 stt) (C sgate (C sblk ctx))))))) formula11
        = some (Tone.zero (HoonMap.toNoun A (usesBlockC b acc))) := by
  link_no_info (
  intro x_o x_b x_acc x_t0 x_t1 hctx hx_o hx_b hx_acc hx_t0 hx_t1 gul tr; subst hx_o hx_b hx_acc hx_t0 hx_t1; unfold usesBlockC
  all_goals (
    have hspt : spt = C (A 0) (A 0) := by first | exact hk_spt | exact cast (by kernel_rfl) hk_spt
    subst hspt
    have h_gf : ∀ (y : Noun), fits store get_regs_context y → slot? 32767 y = some Pill.layer2 → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C b.fin.toNoun y)) formula7 = some (Tone.zero (listNoun A (getRegsH (Sum.inr b.fin)))) := fun y hy h2 gul tr => «s7/get-regs».link lib hy (Sum.inr b.fin) h2 gul tr
    (try (
      have h_get_regs : ∀ (op : Pole ⊕ Termin) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (opNoun op) ctx)) formula7
              = some (Tone.zero (listNoun A (getRegsH op))) :=
          fun op gul tr => «s7/get-regs».link lib (ctx := ctx) (by prove_fits!) op (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      (try simp only [getRegsH, finRegsH, Opt.poleRegs, Opt.finRegs] at h_get_regs)
      skip))
    (try (
      have h_pole : ∀ (sam : Noun) (hs : sam = C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0))))) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C sam ctx)) formula8
              = some (Tone.zero (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) :=
          fun sam hs gul tr => «s7/pole».link lib (ctx := ctx) (by prove_fits!) sam hs  gul tr
      skip)))
  all_goals (try rw [switch_chains_blk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/switch-chains/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, Blob.toNoun, formula45, formula46, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/switch-chains/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, Blob.toNoun, formula45, formula46, slotLit] | (link_rw («s7/get-regs».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [opNoun_pole, opNoun_fin, opNoun_wut, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp, Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_bom, Termin.toNoun_lti, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.bom, Tag.lti, Jmp.toNoun_mk, nock_exec, *]; done))) | (link_rw («s7/pole».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (link_rw (h_gf) (first | assumption | prove_fits! | prove_fits_door! | link_part | (simp [nock_exec, *]; done))) | (link_rw (rollT_link lib A (fun s : TreapMap Hoon.mugF Nat => HoonMap.toNoun A s) (fun r a => usePutC a r)) (first | rfl | (intro p hp s gul tr; exact «s5/switch-chains/$/^0».link lib p s hl2 (by first | assumption | exact cast (by kernel_rfl) hk_sgate | prove_fits!) _ _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits_door | prove_fits) rfl rfl rfl gul tr) | (simp [listNoun]; done))) | (link_rw (rollT_link lib Pole.toNoun (fun s : TreapMap Hoon.mugF Nat => HoonMap.toNoun A s) (fun op a => usesOpC a op)) (first | rfl | (intro p hp s gul tr; exact «s5/switch-chains/$/^1/$/^0».link lib p s hl2 (by first | assumption | prove_fits!) (by first | assumption | exact cast (by kernel_rfl) hk_sgate | prove_fits!) _ _ _ _ (by first | assumption | prove_fits! | prove_fits_door! | prove_fits_door | prove_fits) rfl rfl rfl rfl gul tr) | (simp [listNoun]; done))) | (link_peek <;> (try link_norm [Blob.toNoun, formula45, formula46, slotLit]) <;> try link_simp [«s5/switch-chains/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, Blob.toNoun, formula45, formula46, slotLit]) | link_context | link_split_if | (link_stuck [Blob.toNoun, formula45, formula46, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Blob.toNoun, formula45, formula46, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization

import proofs.generated.Link.NeedOrdRegs.SecondFact.Common
import proofs.generated.Link.NeedOrdRegs.SecondFact.s6_need_ord_regs
import proofs.generated.Link.NeedOrdRegs.SecondFact.s6_uni_need_ord

/-
Table `NeedOrdRegs`, arm `s6/msg-need-ord/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.NeedOrdRegs
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/msg-need-ord/$` knows of the context of its gate. -/
noncomputable abbrev msg_need_ord_context : Knowledge := Knowledge.slotP store [true, true] «s6/msg-need-ord/$».row.k

theorem msg_need_ord_formula : store.env «s6/msg-need-ord/$».row.f = formula3 := bell3_formula

theorem msg_need_ord_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s6/msg-need-ord/$».nomm := msg_need_ord_formula ▸ «s6/msg-need-ord/$».runs_nomm lib gul t hx

/-- **The second fact of `+msg-need-ord`** (generated): on the gate with the sample `[a b less]`, the Nock of the pill is `msgOrd`. -/
theorem «s6/msg-need-ord».link (lib : Lib) {ctx : Noun} (hctx : fits store msg_need_ord_context ctx) (a : NeedOrd) (b : NeedOrd) (less : Cape) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C a.toNoun (C b.toNoun less.toNoun)) ctx)) formula3
      = some (Tone.zero (msgOrd a b less).toNoun) := by
  link_no_info (
  (try (
    have h_need_ord_regs : ∀ (x0 : Noun), OrdIs x0 → ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C formula1 (C (C x0 (A 6)) ctx)) formula1 = some (Tone.zero (A (ordRegs 6 (ordDec x0) 0))) := by
        intro x0 h0 gul tr
        have h := «s6/need-ord-regs».link lib (ctx := ctx) (by prove_fits!) (ordDec x0) (by first | assumption | (simp [nock_exec, *]; done)) gul tr
        rw [show (ordDec x0).toNoun = x0 from h0] at h
        exact h
    skip))
  (try (
    have h_uni_need_ord : ∀ (x0 x1 : Noun), OrdIs x0 → OrdIs x1 → ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C formula2 (C (C x0 x1) ctx)) formula2 = some (Tone.zero (uniOrd (ordDec x0) (ordDec x1)).toNoun) := by
        intro x0 x1 h0 h1 gul tr
        have h := «s6/uni-need-ord».link lib (ctx := ctx) (by prove_fits!) (ordDec x0) (ordDec x1) gul tr
        rw [show (ordDec x0).toNoun = x0 from h0, show (ordDec x1).toNoun = x1 from h1] at h
        exact h
    skip))
  rw [msgOrd_eq]; fun_induction msgOrdH a b less <;> intros; intros
  all_goals (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])
  all_goals (try rw [msg_need_ord_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/msg-need-ord/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])
  link_rounds 40 (any_goals (first | link_simp [«s6/msg-need-ord/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun] | (rw [row6_runs_nomm lib _ _ (by prove_fits)]) | (rw [row7_runs_nomm lib _ _ (by prove_fits)]) | (rw [row8_runs_nomm lib _ _ (by prove_fits)]) | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (rw [row10_runs_nomm lib _ _ (by prove_fits)]) | (rw [row11_runs_nomm lib _ _ (by prove_fits)]) | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/need-ord-regs».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done) | (first | omega | (simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]; done)))) | (link_rw («s6/uni-need-ord».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done) | (first | omega | (simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]; done)))) | (rw [h_need_ord_regs _ (by simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])]) | (rw [h_uni_need_ord _ _ (by simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) (by simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])]) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) <;> try link_simp [«s6/msg-need-ord/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula1_fold_nested, formula3_fold_nested, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]) | link_context | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Cape.toNoun, msgOne, msgNone, msgCap, consOrd, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, splitMax, caHed_capeHed, caTel_capeTel, capeHed, capeTel, formula13, gth_link, slotLit, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun]))
  all_goals (try grind)
  )

end Gen.NeedOrdRegs
end Link
end Formalization

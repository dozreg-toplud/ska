import proofs.generated.Link.NeedOrdRegs.SecondFact.Common
import proofs.generated.Link.NeedOrdRegs.SecondFact.s6_hed_lore
import proofs.generated.Link.NeedOrdRegs.SecondFact.s6_tel_lore
import proofs.generated.Link.NeedOrdRegs.SecondFact.s6_msg_need_ord

/-
Table `NeedOrdRegs`, arm `s6/msg-need-ord-kept/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/msg-need-ord-kept/$` knows of the context of its gate. -/
noncomputable abbrev msg_need_ord_kept_context : Knowledge := Knowledge.slotP store [true, true] «s6/msg-need-ord-kept/$».row.k

theorem msg_need_ord_kept_formula : store.env «s6/msg-need-ord-kept/$».row.f = formula5 := bell5_formula

theorem msg_need_ord_kept_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord-kept/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s6/msg-need-ord-kept/$».nomm := msg_need_ord_kept_formula ▸ «s6/msg-need-ord-kept/$».runs_nomm lib gul t hx

/-- **The second fact of `+msg-need-ord-kept`** (generated): on the gate with the sample `[new old less]`, the Nock of the pill is `msgOrdKept`. -/
theorem «s6/msg-need-ord-kept».link (lib : Lib) {ctx : Noun} (hctx : fits store msg_need_ord_kept_context ctx) (new : NeedOrd) (old : NeedOrd) (less : Lore) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, msgOrdKept new old less = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C (C new.toNoun (C old.toNoun less.toNoun)) ctx)) formula5 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have hm0 := fun (less : Lore) (gul : Noun) (tr : Trace) => «s6/msg-need-ord».link lib (ctx := ctx) (by prove_fits!) NeedOrd.this NeedOrd.none less hl1 gul tr
  have hm1 := fun (p q : NeedOrd) (less : Lore) (gul : Noun) (tr : Trace) => «s6/msg-need-ord».link lib (ctx := ctx) (by prove_fits!) (NeedOrd.pair p q) NeedOrd.none less hl1 gul tr
  have hm2 := fun (p q : NeedOrd) (less : Lore) (gul : Noun) (tr : Trace) => «s6/msg-need-ord».link lib (ctx := ctx) (by prove_fits!) (NeedOrd.both p q) NeedOrd.none less hl1 gul tr
  have hm3 := fun (p q : NeedOrd) (less : Lore) (gul : Noun) (tr : Trace) => «s6/msg-need-ord».link lib (ctx := ctx) (by prove_fits!) NeedOrd.none (NeedOrd.pair p q) less hl1 gul tr
  have hm4 := fun (p q : NeedOrd) (less : Lore) (gul : Noun) (tr : Trace) => «s6/msg-need-ord».link lib (ctx := ctx) (by prove_fits!) NeedOrd.none (NeedOrd.both p q) less hl1 gul tr
  have hm5 := fun (p q : NeedOrd) (less : Lore) (gul : Noun) (tr : Trace) => «s6/msg-need-ord».link lib (ctx := ctx) (by prove_fits!) NeedOrd.this (NeedOrd.pair p q) less hl1 gul tr
  have hm6 := fun (p q : NeedOrd) (less : Lore) (gul : Noun) (tr : Trace) => «s6/msg-need-ord».link lib (ctx := ctx) (by prove_fits!) NeedOrd.this (NeedOrd.both p q) less hl1 gul tr
  simp only [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax] at hm0 hm1 hm2 hm3 hm4 hm5 hm6
  (try (
    have h_hed_lore : ∀ (l : Lore) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C l.toNoun ctx)) formula0
            = some (Tone.zero (Lore.hed l).toNoun) :=
        fun l gul tr => «s6/hed-lore».link lib (ctx := ctx) (by prove_fits!) l (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    (try simp only [Lore.hed, Lore.toNoun, caHed_capeHed, capeHed, Cape.toNoun] at h_hed_lore)
    skip))
  (try (
    have h_tel_lore : ∀ (l : Lore) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C l.toNoun ctx)) formula1
            = some (Tone.zero (Lore.tel l).toNoun) :=
        fun l gul tr => «s6/tel-lore».link lib (ctx := ctx) (by prove_fits!) l (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    (try simp only [Lore.tel, Lore.toNoun, caTel_capeTel, capeTel, Cape.toNoun] at h_tel_lore)
    skip))
  (try (
    have h_msg_need_ord : ∀ (a : NeedOrd) (b : NeedOrd) (less : Lore) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C a.toNoun (C b.toNoun less.toNoun)) ctx)) formula3
            = some (Tone.zero (msgOrd a b less).toNoun) :=
        fun a b less gul tr => «s6/msg-need-ord».link lib (ctx := ctx) (by prove_fits!) a b less (by first | assumption | (simp [nock_exec, *]; done)) gul tr
    (try simp only [msgOne, msgNone, consOrd, Lore.hed, Lore.tel, Lore.toNoun, capeHed, capeTel, caHed_capeHed, caTel_capeTel, ordLax, ordFlat, capeAtom, ordBoth, ordHed, ordTel, msgRes, msgCapL, Cape.toNoun] at h_msg_need_ord)
    skip))
  fun_induction msgOrdKept new old less <;> intros <;> (try simp only [Lore.toNoun, Lore.hed, Lore.tel, capeHed, capeTel] at *); intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [msg_need_ord_kept_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/msg-need-ord-kept/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, link_need_ord_eq, ordHed, ordTel, consOrd, Lore.hed, Lore.tel, capeHed, capeTel, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/msg-need-ord-kept/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, link_need_ord_eq, ordHed, ordTel, consOrd, Lore.hed, Lore.tel, capeHed, capeTel, slotLit] | (rw [row6_runs_nomm lib _ _ (by prove_fits)]) | (rw [row7_runs_nomm lib _ _ (by prove_fits)]) | (rw [row8_runs_nomm lib _ _ (by prove_fits)]) | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (rw [row10_runs_nomm lib _ _ (by prove_fits)]) | (rw [row11_runs_nomm lib _ _ (by prove_fits)]) | (rw [row12_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/hed-lore».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Lore.toNoun, Cape.toNoun, nock_exec, *]; done))) | (link_rw («s6/tel-lore».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Lore.toNoun, Cape.toNoun, nock_exec, *]; done))) | (link_rw («s6/msg-need-ord».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, nock_exec, *]; done) | (first | omega | (simp [OrdIs, ordDec, ordDec_pair, ordDec_toNoun, ordIs_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]; done)))) | (first | rw [hm0] | rw [hm1] | rw [hm2] | rw [hm3] | rw [hm4] | rw [hm5] | rw [hm6]) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, link_need_ord_eq, ordHed, ordTel, consOrd, Lore.hed, Lore.tel, capeHed, capeTel, slotLit]) <;> try link_simp [«s6/msg-need-ord-kept/$».nomm, «row6/».nomm, «row7/».nomm, «row8/».nomm, «row9/».nomm, «row10/».nomm, «row11/».nomm, «row12/».nomm, formula0_fold, formula1_fold, formula2_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula3_fold, formula8_fold, formula4_fold, formula7_fold, formula5_fold, formula4_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, link_need_ord_eq, ordHed, ordTel, consOrd, Lore.hed, Lore.tel, capeHed, capeTel, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, link_need_ord_eq, ordHed, ordTel, consOrd, Lore.hed, Lore.tel, capeHed, capeTel, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, link_need_ord_eq, ordHed, ordTel, consOrd, Lore.hed, Lore.tel, capeHed, capeTel, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Lore.toNoun, Cape.toNoun, link_need_ord_eq, ordHed, ordTel, consOrd, Lore.hed, Lore.tel, capeHed, capeTel, slotLit]))
  all_goals (try grind)
  )

end Gen.NeedOrdRegs
end Link
end Formalization

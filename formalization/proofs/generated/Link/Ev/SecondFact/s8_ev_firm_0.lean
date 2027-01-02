import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_ev_last
import proofs.generated.Link.Ev.SecondFact.s8_ev_built
import proofs.generated.Link.Ev.SecondFact.s8_ev_code_pass
import proofs.generated.Link.Ev.SecondFact.s8_ev_code

/-
Table `Ev`, arm `s8/ev/firm/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Ev
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/ev/firm/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev firm_trap_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s8/ev/firm/$/^0/$».row.k

theorem firm_trap_formula : store.env «s8/ev/firm/$/^0/$».row.f = formula23 := bell23_formula

theorem firm_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/firm/$/^0/$».row.k x) :
    minkR lib gul t x formula23 = nommG lib gul t x «s8/ev/firm/$/^0/$».nomm := firm_trap_formula ▸ «s8/ev/firm/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+firm`** (generated), in the call form: on its subject with the variables
`st l pin` any nouns that are their encodings, where the model `Ana.EvDoor.firmLoop` returns, the Nock of the pill returns its value. -/
theorem «s8/ev/firm/$/^0».link (lib : Lib) {ctx : Noun} (D : Ana.EvDoor) (reg : Total.Regs) (st : Ana.EvSt FinMap) (l : List Nat) (pin : Cape) (hsuk : slot? 12 ctx = some D.suk.toNoun) (hreg : slot? 26 ctx = some reg.toNoun) (hlib : slot? 31 ctx = some Pill.lib) (hchain : D.chain = reg.chainCape) (hl1 : slot? 65535 ctx = some Pill.layer1) (hl2 : slot? 32767 ctx = some Pill.layer2) (hsrc : slot? 222 ctx = some D.src) (hmem : ∀ i ∈ l, i ≠ 0) :
    ∀ (rs : Option Cape) (x_st x_l x_pin : Noun),
      fits store firm_trap_context ctx → D.firmLoop st l pin = some rs →
      x_st = st.toNoun → x_l = (listNoun A l) → x_pin = pin.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula23 (C x_pin (C x_l (C formula24 (C x_st ctx))))) formula23
        = some (Tone.zero (unitNoun Cape.toNoun rs)) := by
  link_no_info (
  fun_induction D.firmLoop st l pin <;> intro rs x_st x_l x_pin hctx he hx_st hx_l hx_pin gul tr <;> subst hx_st hx_l hx_pin
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [firm_trap_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/firm/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, listNoun, Cape.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, capeNo_noun, unitNoun_link_none, unitNoun_link_some, formula55, formula56, formula62, formula65, formula66, caUni_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/firm/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, listNoun, Cape.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, capeNo_noun, unitNoun_link_none, unitNoun_link_some, formula55, formula56, formula62, formula65, formula66, caUni_link, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (piSlot_link lib) (first | omega | assumption | (simp [nock_exec, *]; done))) | (link_rw (soPull_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (caLot_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (caPat_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/ev/built».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rw («s8/ev/code@pass».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, Cape.toNoun, genNoun_fold, blob_fold]; done))) | (rename (∀ i ∈ (_ :: _), i ≠ 0) => hm_; have hi_ := hm_ _ List.mem_cons_self; have ht_ := fun i h => hm_ i (List.mem_cons_of_mem _ h); clear hm_) | (rename ¬ _ = Cape.no => hc_; replace hc_ := capeNo_ne hc_; simp only [hc_]) | (link_rw («s8/ev/last».link lib) (first | assumption | prove_fits! | (simp [nock_exec, *]; done))) | (rename evLast _ _ _ = _ => he_; simp only [he_]) | (rename Sock => s_; cases s_) | (link_rw (caPat_yes_link lib) (assumption)) | (link_rw («s8/ev/code».link lib (D := D) (reg := reg)) (first | assumption | (exact evLast_ne_zero _ _ _ _ (by assumption) (by assumption)) | prove_fits! | (simp [nock_exec, *]; done))) | ev_next | ev_test | ev_bool | (link_peek <;> (try link_norm [listNoun, Cape.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, capeNo_noun, unitNoun_link_none, unitNoun_link_some, formula55, formula56, formula62, formula65, formula66, caUni_link, slotLit]) <;> try link_simp [«s8/ev/firm/$/^0/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, listNoun, Cape.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, capeNo_noun, unitNoun_link_none, unitNoun_link_some, formula55, formula56, formula62, formula65, formula66, caUni_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, Cape.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, capeNo_noun, unitNoun_link_none, unitNoun_link_some, formula55, formula56, formula62, formula65, formula66, caUni_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Cape.toNoun, Sock.toNoun_void, Sock.toNoun_mk, Tag.void, id, capeNo_noun, unitNoun_link_none, unitNoun_link_some, formula55, formula56, formula62, formula65, formula66, caUni_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization

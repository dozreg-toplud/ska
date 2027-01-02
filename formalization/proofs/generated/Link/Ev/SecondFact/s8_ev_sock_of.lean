import proofs.generated.Link.Ev.SecondFact.Common

/-
Table `Ev`, arm `s8/ev/sock-of/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/ev/sock-of/$` knows of the context of its gate. -/
noncomputable abbrev sock_of_context : Knowledge := Knowledge.slotP store [true, true] «s8/ev/sock-of/$».row.k

theorem sock_of_formula : store.env «s8/ev/sock-of/$».row.f = formula30 := bell30_formula

theorem sock_of_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/sock-of/$».row.k x) :
    minkR lib gul t x formula30 = nommG lib gul t x «s8/ev/sock-of/$».nomm := sock_of_formula ▸ «s8/ev/sock-of/$».runs_nomm lib gul t hx

/-- **The second fact of `+sock-of`** (generated): on the gate with the sample `[v]`, the Nock of the pill is `evSockOf`. -/
theorem «s8/ev/sock-of».link (lib : Lib) {ctx : Noun} (hctx : fits store sock_of_context ctx) (D : Ana.EvDoor) (v : EvVal) (hsuk : slot? 12 ctx = some D.suk.toNoun) (hlib : slot? 31 ctx = some Pill.lib) (hl1 : slot? 65535 ctx = some Pill.layer1) :
    ∀ r, evSockOf D.suk v = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula30 (C v.toNoun ctx)) formula30 = some (Tone.zero r.toNoun) := by
  link_no_info (
  fun_induction evSockOf D.suk v <;> intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [sock_of_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/ev/sock-of/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvVal.toNoun, Sock.toNoun_mk, Sock.toNoun_void, Tag.void, capeYes_noun, capeCell_noun, So.knit, formula56, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/ev/sock-of/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvVal.toNoun, Sock.toNoun_mk, Sock.toNoun_void, Tag.void, capeYes_noun, capeCell_noun, So.knit, formula56, slotLit] | (rw [row35_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (soPull_link lib) (first | assumption | (simp [nock_exec, *]; done))) | ev_next | (rename Sock => s_; cases s_) | (link_peek <;> (try link_norm [EvVal.toNoun, Sock.toNoun_mk, Sock.toNoun_void, Tag.void, capeYes_noun, capeCell_noun, So.knit, formula56, slotLit]) <;> try link_simp [«s8/ev/sock-of/$».nomm, «row35/».nomm, «row40/».nomm, «row41/».nomm, «row43/».nomm, «row44/».nomm, «row46/».nomm, «row47/».nomm, formula0_fold, formula2_fold, formula3_fold, formula47_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula46_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula44_fold, formula18_fold, formula19_fold, formula43_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula70_fold, formula71_fold, formula29_fold, formula30_fold, formula41_fold, formula31_fold, formula40_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula48_fold, formula49_fold, formula3_fold_nested, formula7_fold_nested, formula9_fold_nested, formula11_fold_nested, formula14_fold_nested, formula17_fold_nested, formula19_fold_nested, formula43_fold_nested, formula24_fold_nested, formula30_fold_nested, formula31_fold_nested, formula34_fold_nested, EvVal.toNoun, Sock.toNoun_mk, Sock.toNoun_void, Tag.void, capeYes_noun, capeCell_noun, So.knit, formula56, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [EvVal.toNoun, Sock.toNoun_mk, Sock.toNoun_void, Tag.void, capeYes_noun, capeCell_noun, So.knit, formula56, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [EvVal.toNoun, Sock.toNoun_mk, Sock.toNoun_void, Tag.void, capeYes_noun, capeCell_noun, So.knit, formula56, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [EvVal.toNoun, Sock.toNoun_mk, Sock.toNoun_void, Tag.void, capeYes_noun, capeCell_noun, So.knit, formula56, slotLit]))
  all_goals (try grind)
  )

end Gen.Ev
end Link
end Formalization

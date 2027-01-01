import proofs.generated.Link.SoftEmit.SecondFact.Common

/-
Table `SoftEmit`, arm `s6/sure-at/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftEmit
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/sure-at/$` knows of the context of its gate. -/
noncomputable abbrev sure_at_context : Knowledge := Knowledge.slotP store [true, true] «s6/sure-at/$».row.k

theorem sure_at_formula : store.env «s6/sure-at/$».row.f = formula0 := bell0_formula

theorem sure_at_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-at/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s6/sure-at/$».nomm := sure_at_formula ▸ «s6/sure-at/$».runs_nomm lib gul t hx

/-- **The second fact of `+sure-at`** (generated): on the gate with the sample `[axe sur k]`, the Nock of the pill is `sureAt`. -/
theorem «s6/sure-at».link (lib : Lib) {ctx : Noun} (hctx : fits store sure_at_context ctx) (axe : Nat) (sur : NeedOrd) (k : Sock) (hl1 : slot? 131071 ctx = some Pill.layer1) :
    ∀ r, sureAt axe sur k = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C (C (A axe) (C sur.toNoun k.toNoun)) ctx)) formula0 = some (Tone.zero (flag r)) := by
  link_no_info (
  have hc3 : ∀ a, 2 ≤ a → ¬ cap a = 2 → cap a = 3 := fun a h h2 => (Compiler.cap_cases a h).resolve_left h2
  have hcap44 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
        minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula44 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
      rw [← Compiler.capF_eq_cap, show formula44 = Pill.cap.battery by kernel_rfl]
      exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)
  have hmas45 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
        minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula45 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
      obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
      rw [← Compiler.masF_eq_mas, show formula45 = Pill.mas.battery by kernel_rfl]
      exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h)
  fun_induction sureAt axe sur k <;> intros
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [sure_at_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/sure-at/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cellSure, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/sure-at/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cellSure, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit] | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (simp (disch := first | omega | assumption) [hcap44, hmas45, *]) | (link_peek <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cellSure, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit]) <;> try link_simp [«s6/sure-at/$».nomm, «row43/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula43_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula41_fold, formula42_fold, formula4_fold_nested, formula14_fold_nested, formula21_fold_nested, formula22_fold_nested, formula27_fold_nested, formula30_fold_nested, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cellSure, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit]) | link_context | (link_hyp_split <;> (try link_norm [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cellSure, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit]) <;> (try (repeat link_induction_hyp))) | link_split_if | (link_stuck [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cellSure, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, cellSure, ordHed, ordTel, So.hed, So.tel, Sock.dunno, slotLit]))
  all_goals (try grind)
  )

end Gen.SoftEmit
end Link
end Formalization

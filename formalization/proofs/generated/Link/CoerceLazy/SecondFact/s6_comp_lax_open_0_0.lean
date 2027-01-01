import proofs.generated.Link.CoerceLazy.SecondFact.Common

/-
Table `CoerceLazy`, arm `s6/comp/$/lax-open/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CoerceLazy
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/lax-open/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev lax_open_path_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s6/comp/$/lax-open/$/^0/$/^0/$».row.k

theorem lax_open_path_formula : store.env «s6/comp/$/lax-open/$/^0/$/^0/$».row.f = formula28 := bell28_formula

theorem lax_open_path_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lax-open/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula28 = nommG lib gul t x «s6/comp/$/lax-open/$/^0/$/^0/$».nomm := lax_open_path_formula ▸ «s6/comp/$/lax-open/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `path` of `+lax-open`** (generated), in the call form: on its subject with the variables
`axe t lop ned` any nouns that are their encodings, where the model `laxOpenPath` returns, the Nock of the pill returns its value. -/
theorem «s6/comp/$/lax-open/$/^0/$/^0».link (lib : Lib) {ctx sam0 : Noun} (axe : Nat) (t : Need) (lop : List Pole) (ned : Need) (hl2 : slot? 1048575 ctx = some Pill.layer2) (hl1 : slot? 2097151 ctx = some Pill.layer1) :
    ∀ (x_axe x_t x_lop x_ned : Noun),
      fits store lax_open_path_context ctx →
      x_axe = (A axe) → x_t = (needNoun t) → x_lop = (listNoun Pole.toNoun lop) → x_ned = (needNoun ned) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula28 (C formula29 (C (C x_axe (C x_t x_lop)) (C formula30 (C (C x_ned sam0) ctx))))) formula28
        = some (Tone.zero (C (needNoun (laxOpenPath ned t axe lop).1) (listNoun Pole.toNoun (laxOpenPath ned t axe lop).2))) := by
  link_no_info (
  fun_induction laxOpenPath ned t axe lop <;> intro x_axe x_t x_lop x_ned hctx hx_axe hx_t hx_lop hx_ned gul tr <;> subst hx_axe hx_t hx_lop hx_ned
  all_goals (
    try dsimp +zetaDelta only
    have hmas67 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) formula67 = some (Tone.zero (A (mas a))) := fun a gul tr h => by
        obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1
        rw [← Compiler.masF_eq_mas, show formula67 = Pill.mas.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h)
    have hcap68 : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →
          minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) formula68 = some (Tone.zero (A (cap a))) := fun a gul tr h => by
        rw [← Compiler.capF_eq_cap, show formula68 = Pill.cap.battery by kernel_rfl]
        exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h))
  all_goals (try rw [lax_open_path_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/lax-open/$/^0/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, laxParts_fold, formula45, weld_link, formula72, lte_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/lax-open/$/^0/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, laxParts_fold, formula45, weld_link, formula72, lte_link, slotLit] | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row56_runs_nomm lib _ _ (by prove_fits)]) | (rw [row57_runs_nomm lib _ _ (by prove_fits)]) | (rw [row58_runs_nomm lib _ _ (by prove_fits)]) | (rw [row59_runs_nomm lib _ _ (by prove_fits)]) | (rw [row60_runs_nomm lib _ _ (by prove_fits)]) | (rw [row61_runs_nomm lib _ _ (by prove_fits)]) | (rw [row62_runs_nomm lib _ _ (by prove_fits)]) | (rw [row77_runs_nomm lib _ _ (by prove_fits)]) | (rw [row84_runs_nomm lib _ _ (by prove_fits)]) | (rw [row87_runs_nomm lib _ _ (by prove_fits)]) | (rw [row88_runs_nomm lib _ _ (by prove_fits)]) | (rw [row90_runs_nomm lib _ _ (by prove_fits)]) | (rw [row99_runs_nomm lib _ _ (by prove_fits)]) | (simp (disch := omega) [hmas67, hcap68, *]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, laxParts_fold, formula45, weld_link, formula72, lte_link, slotLit]) <;> try link_simp [«s6/comp/$/lax-open/$/^0/$/^0/$».nomm, «row41/».nomm, «row42/».nomm, «row56/».nomm, «row57/».nomm, «row58/».nomm, «row59/».nomm, «row60/».nomm, «row61/».nomm, «row62/».nomm, «row77/».nomm, «row84/».nomm, «row87/».nomm, «row88/».nomm, «row90/».nomm, «row99/».nomm, formula0_fold, formula1_fold, formula56_fold, formula2_fold, formula3_fold, formula42_fold, formula4_fold, formula57_fold, formula58_fold, formula5_fold, formula59_fold, formula6_fold, formula60_fold, formula7_fold, formula61_fold, formula8_fold, formula62_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula41_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula40_fold, formula88_fold, formula89_fold, formula84_fold, formula87_fold, formula104_fold, formula5_canon, formula6_canon, formula7_canon, formula8_canon, formula15_fold_nested, formula27_fold_nested, formula29_fold_nested, needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, laxParts_fold, formula45, weld_link, formula72, lte_link, slotLit]) | link_context | (rw [lax_open_path_runs_nomm lib _ _ (by prove_fits)]) | link_split_if | (link_stuck [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, laxParts_fold, formula45, weld_link, formula72, lte_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [needNoun, needNoun_wut, needNoun_ne_atom, atom_ne_needNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, Pole.toNoun, Tag.mov, Tag.imm, consNeed, laxParts_fold, formula45, weld_link, formula72, lte_link, slotLit]))
  all_goals (try grind)
  )

end Gen.CoerceLazy
end Link
end Formalization

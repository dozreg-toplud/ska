import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_inter2_fix_round
import proofs.generated.Link.Inter.SecondFact.s6_inter2_orig
import proofs.generated.Link.Inter.SecondFact.s6_inter2_collapse_0

/-
Table `Inter`, arm `s6/inter2-collapse/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inter
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/inter2-collapse/$` knows of the context of its gate. -/
noncomputable abbrev inter2_collapse_context : Knowledge := Knowledge.slotP store [true, true] «s6/inter2-collapse/$».row.k

theorem inter2_collapse_formula : store.env «s6/inter2-collapse/$».row.f = formula28 := bell28_formula

theorem inter2_collapse_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inter2-collapse/$».row.k x) :
    minkR lib gul t x formula28 = nommG lib gul t x «s6/inter2-collapse/$».nomm := inter2_collapse_formula ▸ «s6/inter2-collapse/$».runs_nomm lib gul t hx

/-- **The second fact of `+inter2-collapse`** (generated): on the gate with the sample `[intr less]`, the Nock of the pill is `inter2Collapse`. -/
theorem «s6/inter2-collapse».link (lib : Lib) {ctx : Noun} (hctx : fits store inter2_collapse_context ctx) (fuel : Nat) (intr : I2) (less : Lore) (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2) :
    ∀ r, inter2Collapse fuel intr less = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula28 (C (C intr.toNoun less.toNoun) ctx)) formula28 = some (Tone.zero r.toNoun) := by
  link_no_info (
  have h_fr : ∀ (prev : I2) (less : Lore) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula24 (C (C prev.toNoun (C less.les.toNoun less.hel.toNoun)) ctx)) formula24 = some (Tone.zero (fixRound less prev NeedOrd.none).toNoun) := fun prev less gul tr => «s6/inter2-fix-round».link lib (ctx := ctx) (by prove_fits) prev less hl1 hl2 gul tr
  have h_ob : ∀ (N : Nat) (i f : I2) (r : NeedOrd), i.size < N → orig less i f = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula26 (C (C i.toNoun (C f.toNoun (C less.les.toNoun less.hel.toNoun))) ctx)) formula26 = some (Tone.zero r.toNoun) := by intro N; induction N with | zero => intro i f r h; omega | succ N ih => intro i f r hN he gul tr; exact «s6/inter2-orig».link lib (ctx := ctx) (by prove_fits) i f less hl1 (fun i1 f1 r1 hi => ih i1 f1 r1 (by omega)) r he gul tr
  intro r he gul tr; simp only [inter2Collapse, Option.bind_eq_some_iff] at he; obtain ⟨fx, h1, h2⟩ := he; have hb := fun gul tr => «s6/inter2-collapse/$/^0».link lib (ctx := ctx) (intr := intr.toNoun) less fuel intr h_fr fx _ _ (by prove_fits) h1 rfl rfl gul tr; have hc := fun gul tr => h_ob _ intr fx r (Nat.lt_succ_self _) h2 gul tr; clear h1 h2 h_ob h_fr; simp only [Lore.toNoun] at hb hc; intros
  all_goals (try rw [inter2_collapse_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inter2-collapse/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, I2_toNoun_mk, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/inter2-collapse/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, I2_toNoun_mk, slotLit] | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (rw [row47_runs_nomm lib _ _ (by prove_fits)]) | (rw [row48_runs_nomm lib _ _ (by prove_fits)]) | (link_rw («s6/inter2-orig».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Lore.toNoun, Cape.toNoun, nock_exec, *]; done))) | (link_rw («s6/inter2-collapse/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Lore.toNoun, Cape.toNoun, nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, I2_toNoun_mk, slotLit]) <;> try link_simp [«s6/inter2-collapse/$».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, «row47/».nomm, «row48/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula48_fold, formula11_fold, formula44_fold, formula45_fold, formula46_fold, formula47_fold, formula12_fold, formula57_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula43_fold, formula18_fold, formula42_fold, formula19_fold, formula20_fold, formula40_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula38_fold, formula39_fold, formula41_fold, formula10_fold_nested, formula12_fold_nested, formula18_fold_nested, formula24_fold_nested, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, I2_toNoun_mk, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, I2_toNoun_mk, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, I2_toNoun_mk, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Lore.toNoun, Cape.toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, I2_toNoun_mk, slotLit]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization

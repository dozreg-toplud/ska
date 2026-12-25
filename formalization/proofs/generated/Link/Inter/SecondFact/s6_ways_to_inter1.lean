import proofs.generated.Link.Inter.SecondFact.Common
import proofs.generated.Link.Inter.SecondFact.s6_uni_need_ord

/-
Table `Inter`, arm `s6/ways-to-inter1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/ways-to-inter1/$` knows of the context of its gate. -/
noncomputable abbrev ways_to_inter1_context : Knowledge := Knowledge.slotP store [true, true] «s6/ways-to-inter1/$».row.k

theorem ways_to_inter1_formula : store.env «s6/ways-to-inter1/$».row.f = formula12 := bell12_formula

theorem ways_to_inter1_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/ways-to-inter1/$».row.k x) :
    minkR lib gul t x formula12 = nommG lib gul t x «s6/ways-to-inter1/$».nomm := ways_to_inter1_formula ▸ «s6/ways-to-inter1/$».runs_nomm lib gul t hx

/-- **The second fact of `+ways-to-inter1`** (generated): on the gate with the sample `[sur ents]`, the Nock of the pill is `waysToI1`. -/
theorem «s6/ways-to-inter1».link (lib : Lib) {ctx : Noun} (hctx : fits store ways_to_inter1_context ctx) (sur : SureO S) (ents : List ((List (Nat × Bool)) × SureO S)) (hl2 : slot? 65535 ctx = some Pill.layer2) :
    ∀ r, waysToI1 (waysFuel (ents.map fun e => (e.1, e.2.ned, e.2.lok))) sur.ned sur.lok (ents.map fun e => (e.1, e.2.ned, e.2.lok)) = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula12 (C (C (sureONoun sur) (listNoun (fun x => (C (listNoun (fun x => (C (A x.1) (flag x.2))) x.1) (sureONoun x.2))) ents)) ctx)) formula12 = some (Tone.zero (inter1Noun r)) := by
  link_no_info (
  obtain ⟨uf, huf⟩ : ∃ uf : Noun, uf = store.env «s6/uni-need-ord/$».row.f := ⟨_, rfl⟩
  have hu1 := slot_of_fits (mkStore_ok _) hctx 1396 (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (C (C (A 1) uf) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0))))) (C (A 0) (A 1)))))) (by rfl) (by rw [huf]; kernel_rfl)
  have hu3 : ∀ a b : NeedOrd, nock (C uf (C (C a.toNoun b.toNoun) ctx)) uf = some (uniOrd a b).toNoun := fun a b => by rw [huf, uni_need_ord_formula]; exact nock_of_minkR («s6/uni-need-ord».link lib (ctx := ctx) (by prove_fits) a b (A 0) [])
  intro r he gul tr; have h := ways_gate lib hl2 hu1 (ut := C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0))) (by simp [nock_exec]) hu3 _ _ _ _ r he; rw [← listNoun_map_comp] at h; exact minkR_of_nock lib gul tr h -- ; intros
  all_goals (try rw [ways_to_inter1_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/ways-to-inter1/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, inter1Noun, inter1Forks, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/ways-to-inter1/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, inter1Noun, inter1Forks, slotLit] | (rw [row38_runs_nomm lib _ _ (by prove_fits)]) | (rw [row39_runs_nomm lib _ _ (by prove_fits)]) | (rw [row40_runs_nomm lib _ _ (by prove_fits)]) | (rw [row41_runs_nomm lib _ _ (by prove_fits)]) | (rw [row42_runs_nomm lib _ _ (by prove_fits)]) | (rw [row43_runs_nomm lib _ _ (by prove_fits)]) | (rw [row44_runs_nomm lib _ _ (by prove_fits)]) | (rw [row45_runs_nomm lib _ _ (by prove_fits)]) | (rw [row46_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, inter1Noun, inter1Forks, slotLit]) <;> try link_simp [«s6/ways-to-inter1/$».nomm, «row38/».nomm, «row39/».nomm, «row40/».nomm, «row41/».nomm, «row42/».nomm, «row43/».nomm, «row44/».nomm, «row45/».nomm, «row46/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula46_fold, formula11_fold, formula42_fold, formula43_fold, formula44_fold, formula45_fold, formula12_fold, formula55_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula41_fold, formula18_fold, formula40_fold, formula19_fold, formula20_fold, formula38_fold, formula21_fold, formula23_fold, formula22_fold, formula24_fold, formula25_fold, formula26_fold, formula27_fold, formula28_fold, formula29_fold, formula30_fold, formula31_fold, formula32_fold, formula33_fold, formula34_fold, formula35_fold, formula36_fold, formula37_fold, formula39_fold, formula10_fold_nested, formula12_fold_nested, formula16_fold_nested, formula17_fold_nested, formula18_fold_nested, formula24_fold_nested, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, inter1Noun, inter1Forks, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, inter1Noun, inter1Forks, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, inter1Noun, inter1Forks, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [sureONoun_mk, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, listNoun, inter1Noun, inter1Forks, slotLit]))
  all_goals (try grind)
  )

end Gen.Inter
end Link
end Formalization

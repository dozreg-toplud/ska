import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_bb_topo_0_0

/-
Table `SwitchChains`, arm `s5/bb-topo/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/bb-topo/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev bb_topo_dfs_buc_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s5/bb-topo/$/^0/$».row.k

theorem bb_topo_dfs_buc_formula : store.env «s5/bb-topo/$/^0/$».row.f = formula1 := bell1_formula

theorem bb_topo_dfs_buc_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/bb-topo/$/^0/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s5/bb-topo/$/^0/$».nomm := bb_topo_dfs_buc_formula ▸ «s5/bb-topo/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `dfs-buc` of `+bb-topo`** (generated), in the call form: on its subject with the variables
`o out saw blocks` any nouns that are their encodings, where the model `dfsC` returns, the Nock of the pill returns its value. -/
theorem «s5/bb-topo/$/^0».link (lib : Lib) {ctx : Noun} (blocks : TreapMap Hoon.mugF Blob) (n : Nat) (o : Nat) (out : List Nat) (saw : S) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (rs : List Nat × S) (x_o x_out x_saw x_blocks : Noun),
      fits store bb_topo_dfs_buc_context ctx → dfsC blocks n o out saw = some rs →
      x_o = (A o) → x_out = (listNoun A out) → x_saw = (HoonSet.toNoun saw) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C x_o (C x_out (C x_saw (C formula2 (C x_blocks ctx)))))) formula1
        = some (Tone.zero (C (listNoun A rs.1) (HoonSet.toNoun rs.2))) := by
  link_no_info (
  fun_induction dfsC blocks n o out saw <;> intro rs x_o x_out x_saw x_blocks hctx he hx_o hx_out hx_saw hx_blocks gul tr <;> subst hx_o hx_out hx_saw hx_blocks
  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))
  all_goals (try subst he)
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [bb_topo_dfs_buc_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/bb-topo/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula28_fold, formula29_fold, formula2_fold_nested, formula20_fold_nested, listNoun, HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula34, putIn_link, putInT_link, formula35, formula36, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/bb-topo/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula28_fold, formula29_fold, formula2_fold_nested, formula20_fold_nested, listNoun, HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula34, putIn_link, putInT_link, formula35, formula36, slotLit] | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, HoonSet.toNoun_empty, genNoun_fold, blob_fold]; done))) | (link_rw (roll_link lib (pn := fun (p : Jmp) => p.toNoun) (toN := fun s : List Nat × S => C (listNoun A s.1) (HoonSet.toNoun s.2)) (gf := fun (p : Jmp) (s : List Nat × S) => dfsG (fun o1 out1 saw1 => dfsC blocks _ o1 out1 saw1) p.there s.1 s.2) (I := fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro p hp s s' hi h gul tr; exact «s5/bb-topo/$/^0/$/^0».link lib p s.1 s.2 blocks hl2 (by intro o1 out1 saw1 rs1 he1 gul1 tr1; first | (apply_assumption <;> (first | assumption | rfl)) | ((link_rec (first | assumption | rfl)); rfl)) s' _ _ _ _ (by prove_fits_door) h rfl rfl rfl rfl gul tr) | (simp [listNoun, getJmpsH, HoonSet.toNoun_empty]; done))) | (link_peek <;> (try link_norm [listNoun, HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula34, putIn_link, putInT_link, formula35, formula36, slotLit]) <;> try link_simp [«s5/bb-topo/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula28_fold, formula29_fold, formula2_fold_nested, formula20_fold_nested, listNoun, HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula34, putIn_link, putInT_link, formula35, formula36, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula34, putIn_link, putInT_link, formula35, formula36, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula34, putIn_link, putInT_link, formula35, formula36, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization

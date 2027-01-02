import proofs.generated.Link.Alias.SecondFact.Common

/-
Table `Alias`, arm `s5/alias/$/^0/$/^10/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Alias
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/alias/$/^0/$/^10/$` knows of the context of its gate. -/
noncomputable abbrev alias_edge_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s5/alias/$/^0/$/^10/$».row.k

theorem alias_edge_formula : store.env «s5/alias/$/^0/$/^10/$».row.f = formula14 := bell14_formula

theorem alias_edge_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/alias/$/^0/$/^10/$».row.k x) :
    minkR lib gul t x formula14 = nommG lib gul t x «s5/alias/$/^0/$/^10/$».nomm := alias_edge_formula ▸ «s5/alias/$/^0/$/^10/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `edge` of `+alias`** (generated), in the call form: on its subject with the variables
`p` any nouns that are their encodings, where the model `edgeStepT` returns, the Nock of the pill returns its value. -/
theorem «s5/alias/$/^0/$/^10».link (lib : Lib) {ctx sbob simms sinfo spre : Noun} (new : TreapMap Hoon.mugF Blob) (o : Nat) (p : Nat) (hl2 : slot? 2097151 ctx = some Pill.layer2) (hnew : slot? 12 ctx = some (HoonMap.toNoun Blob.toNoun new)) (ho : slot? 494 ctx = some (A o)) :
    ∀ (rs : List (Nat × List (Option Nat))) (x_p : Noun),
      fits store alias_edge_context ctx → edgeStepT new o p = some rs →
      x_p = (A p) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula14 (C x_p (C sbob (C simms (C sinfo (C spre ctx)))))) formula14
        = some (Tone.zero (listNoun (fun x => (C (A x.1) (listNoun (unitNoun A) x.2))) rs)) := by
  link_no_info (
  intro rs x_p hctx he hx_p gul tr; subst hx_p; unfold edgeStepT at he
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [alias_edge_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/alias/$/^0/$/^10/$».nomm, «row29/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula54_fold, formula20_fold, formula29_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, edgeStepT, getJmpsH, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula25, formula42, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/alias/$/^0/$/^10/$».nomm, «row29/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula54_fold, formula20_fold, formula29_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, edgeStepT, getJmpsH, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula25, formula42, slotLit] | (rw [row29_runs_nomm lib _ _ (by prove_fits)]) | (rw [row31_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [genNoun_fold, blob_fold]; done))) | (first | (link_rw (murn_link lib Jmp.toNoun (fun x : Nat × List (Option Nat) => C (A x.1) (listNoun (unitNoun A) x.2)) (fun j : Jmp => if j.there = o then some (p, j.args) else none) (L := [_, _])) (first | rfl | (intro x _ gul tr; obtain ⟨xa, xt⟩ := x; by_cases hto : xt = o <;> link_simp [slotLit, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, hto] <;> done))) | (link_rw (murn_link lib Jmp.toNoun (fun x : Nat × List (Option Nat) => C (A x.1) (listNoun (unitNoun A) x.2)) (fun j : Jmp => if j.there = o then some (p, j.args) else none) (L := [_])) (first | rfl | (intro x _ gul tr; obtain ⟨xa, xt⟩ := x; by_cases hto : xt = o <;> link_simp [slotLit, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, hto] <;> done))) | (link_rw (murn_link lib Jmp.toNoun (fun x : Nat × List (Option Nat) => C (A x.1) (listNoun (unitNoun A) x.2)) (fun j : Jmp => if j.there = o then some (p, j.args) else none) (L := [])) (first | rfl | (intro x _ gul tr; obtain ⟨xa, xt⟩ := x; by_cases hto : xt = o <;> link_simp [slotLit, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, hto] <;> done)))) | (link_peek <;> (try link_norm [listNoun, unitNoun_link_none, unitNoun_link_some, edgeStepT, getJmpsH, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula25, formula42, slotLit]) <;> try link_simp [«s5/alias/$/^0/$/^10/$».nomm, «row29/».nomm, «row31/».nomm, formula0_fold, formula31_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula54_fold, formula20_fold, formula29_fold, formula21_fold, formula32_fold, formula7_fold_nested, formula9_fold_nested, listNoun, unitNoun_link_none, unitNoun_link_some, edgeStepT, getJmpsH, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula25, formula42, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [listNoun, unitNoun_link_none, unitNoun_link_some, edgeStepT, getJmpsH, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula25, formula42, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, unitNoun_link_none, unitNoun_link_some, edgeStepT, getJmpsH, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula25, formula42, slotLit]))
  all_goals (try grind)
  )

end Gen.Alias
end Link
end Formalization

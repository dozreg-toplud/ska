import proofs.generated.Link.SwitchChains.SecondFact.Common
import proofs.generated.Link.SwitchChains.SecondFact.s5_rev_cfg_0_0

/-
Table `SwitchChains`, arm `s5/rev-cfg/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/rev-cfg/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev rev_cfg_blk_context : Knowledge := Knowledge.slotP store [true, true, true, true] «s5/rev-cfg/$/^0/$».row.k

theorem rev_cfg_blk_formula : store.env «s5/rev-cfg/$/^0/$».row.f = formula4 := bell4_formula

theorem rev_cfg_blk_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/rev-cfg/$/^0/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s5/rev-cfg/$/^0/$».nomm := rev_cfg_blk_formula ▸ «s5/rev-cfg/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `blk` of `+rev-cfg`** (generated), in the call form: on its subject with the variables
`o v acc topo_set` any nouns that are their encodings, where the model `revStepO` returns, the Nock of the pill returns its value. -/
theorem «s5/rev-cfg/$/^0».link (lib : Lib) {ctx sbl : Noun} (o : Nat) (v : Blob) (acc : TreapMap Hoon.mugF (List Nat)) (topo_set : S) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (rs : TreapMap Hoon.mugF (List Nat)) (x_o x_v x_acc x_topo_set : Noun),
      fits store rev_cfg_blk_context ctx → revStepO topo_set o v acc = some rs →
      x_o = (A o) → x_v = v.toNoun → x_acc = (HoonMap.toNoun (listNoun A) acc) → x_topo_set = (HoonSet.toNoun topo_set) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C (C (C x_o x_v) x_acc) (C formula5 (C (C sbl x_topo_set) ctx)))) formula4
        = some (Tone.zero (HoonMap.toNoun (listNoun A) rs)) := by
  link_no_info (
  intro rs x_o x_v x_acc x_topo_set hctx he hx_o hx_v hx_acc hx_topo_set gul tr; subst hx_o hx_v hx_acc hx_topo_set; unfold revStepO at he
  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))
  all_goals (try contradiction)
  all_goals (try (repeat link_cases_hyp))
  all_goals (try link_induction_hyp)
  all_goals (try subst_vars)
  all_goals (try rw [rev_cfg_blk_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/rev-cfg/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula28_fold, formula29_fold, formula2_fold_nested, formula20_fold_nested, HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula33, hasIn_link, hasInT_link, formula38, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/rev-cfg/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula28_fold, formula29_fold, formula2_fold_nested, formula20_fold_nested, HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula33, hasIn_link, hasInT_link, formula38, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [HoonSet.toNoun_empty, genNoun_fold, blob_fold]; done))) | (link_rw (roll_link lib (pn := fun (p : Jmp) => p.toNoun) (toN := fun s : TreapMap Hoon.mugF (List Nat) => HoonMap.toNoun (listNoun A) s) (gf := fun (p : Jmp) (s : TreapMap Hoon.mugF (List Nat)) => some (SkaModel.Opt.addJa s p.there o)) (I := fun _ => True)) (first | assumption | rfl | trivial | (intros; trivial) | (intro p hp s s' hi h gul tr; obtain rfl := Option.some.inj h; exact «s5/rev-cfg/$/^0/$/^0».link lib p s o hl2 _ _ _ (by first | prove_fits! | prove_fits_door!) rfl rfl rfl gul tr) | (simp [listNoun, getJmpsH]; done))) | (link_peek <;> (try link_norm [HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula33, hasIn_link, hasInT_link, formula38, slotLit]) <;> try link_simp [«s5/rev-cfg/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula28_fold, formula29_fold, formula2_fold_nested, formula20_fold_nested, HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula33, hasIn_link, hasInT_link, formula38, slotLit]) | link_context | (link_split_sym at he) | (link_stuck [HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula33, hasIn_link, hasInT_link, formula38, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [HoonSet.toNoun_empty, Blob.toNoun, Termin.toNoun, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, listNoun_nil_link, formula33, hasIn_link, hasInT_link, formula38, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization

import proofs.generated.Link.SwitchChains.SecondFact.Common

/-
Table `SwitchChains`, arm `s5/rev-cfg/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/rev-cfg/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev rev_cfg_add_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true] «s5/rev-cfg/$/^0/$/^0/$».row.k

theorem rev_cfg_add_formula : store.env «s5/rev-cfg/$/^0/$/^0/$».row.f = formula3 := bell3_formula

theorem rev_cfg_add_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/rev-cfg/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s5/rev-cfg/$/^0/$/^0/$».nomm := rev_cfg_add_formula ▸ «s5/rev-cfg/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `add` of `+rev-cfg`** (generated), in the call form: on its subject with the variables
`j acc o` any nouns that are their encodings, where the model `SkaModel.Opt.addJa` returns, the Nock of the pill returns its value. -/
theorem «s5/rev-cfg/$/^0/$/^0».link (lib : Lib) {ctx sb sacc ssam : Noun} (j : Jmp) (acc : TreapMap Hoon.mugF (List Nat)) (o : Nat) (hl2 : slot? 131071 ctx = some Pill.layer2) :
    ∀ (x_j x_acc x_o : Noun),
      fits store rev_cfg_add_context ctx →
      x_j = j.toNoun → x_acc = (HoonMap.toNoun (listNoun A) acc) → x_o = (A o) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C x_j x_acc) (C formula4 (C (C (C x_o sb) sacc) (C formula5 (C ssam ctx)))))) formula3
        = some (Tone.zero (HoonMap.toNoun (listNoun A) (SkaModel.Opt.addJa acc j.there o))) := by
  link_no_info (
  intro x_j x_acc x_o hctx hx_j hx_acc hx_o gul tr; subst hx_j hx_acc hx_o; unfold SkaModel.Opt.addJa
  all_goals (try rw [rev_cfg_add_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/rev-cfg/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, Jmp.toNoun_mk, formula37, addJaO_link, addJa_link, addJaT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/rev-cfg/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, Jmp.toNoun_mk, formula37, addJaO_link, addJa_link, addJaT_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Jmp.toNoun_mk, genNoun_fold, blob_fold]; done))) | (link_rw (addJaO_link lib) (first | assumption | rfl)) | (link_peek <;> (try link_norm [Jmp.toNoun_mk, formula37, addJaO_link, addJa_link, addJaT_link, slotLit]) <;> try link_simp [«s5/rev-cfg/$/^0/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula22_fold, formula23_fold, formula24_fold, formula25_fold, formula26_fold, formula29_fold, formula31_fold, formula2_fold_nested, formula20_fold_nested, Jmp.toNoun_mk, formula37, addJaO_link, addJa_link, addJaT_link, slotLit]) | link_context | link_split_if | (link_stuck [Jmp.toNoun_mk, formula37, addJaO_link, addJa_link, addJaT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Jmp.toNoun_mk, formula37, addJaO_link, addJa_link, addJaT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.SwitchChains
end Link
end Formalization

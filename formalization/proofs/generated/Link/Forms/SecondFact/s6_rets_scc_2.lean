import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_rets_scc_1

/-
Table `Forms`, arm `s6/rets-scc/$/^2/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Forms
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/rets-scc/$/^2/$` knows of the context of its gate. -/
noncomputable abbrev rets_scc_loc0_context : Knowledge := Knowledge.slotP store [true, true, false, true, true, true, true, true] «s6/rets-scc/$/^2/$».row.k

theorem rets_scc_loc0_formula : store.env «s6/rets-scc/$/^2/$».row.f = formula18 := bell18_formula

theorem rets_scc_loc0_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^2/$».row.k x) :
    minkR lib gul t x formula18 = nommG lib gul t x «s6/rets-scc/$/^2/$».nomm := rets_scc_loc0_formula ▸ «s6/rets-scc/$/^2/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `loc0` of `+rets-scc`** (generated), in the call form: on its subject with the variables
`b hb1 hb0 hf0 hf1` any nouns that are their encodings, where the model `retsHotOneN` returns, the Nock of the pill returns its value. -/
theorem «s6/rets-scc/$/^2».link (lib : Lib) {ctx memN sccN codeN jetsN callsN jhN cN : Noun} (callm : FinMap Bell Ring) (b : Bell) (hl2 : slot? 65535 ctx = some Pill.layer2) (hcall : slot? 126 jetsN = some (FinMap.toNoun Ring.toNoun callm)) (hjh : jhN = FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) :
    ∀ (x_b x_hb1 x_hb0 x_hf0 x_hf1 : Noun),
      fits store rets_scc_loc0_context ctx →
      x_b = b.toNoun → x_hb1 = (A 1) → x_hb0 = (A 0) → x_hf0 = (A 0) → x_hf1 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula18 (C x_b (C (C formula17 (C (C (C x_hb1 x_hb0) (C x_hf0 x_hf1)) (C memN (C formula22 (C (C sccN (C (C codeN (C jetsN callsN)) (C jhN cN))) ctx))))) (C memN (C formula22 (C (C sccN (C (C codeN (C jetsN callsN)) (C jhN cN))) ctx)))))) formula18
        = some (Tone.zero (unitNoun (fun x => (C x.1.toNoun x.2.toNoun)) (retsHotOneN (inlHotF callm) b))) := by
  link_no_info (
  intro x_b x_hb1 x_hb0 x_hf0 x_hf1 hctx hx_b hx_hb1 hx_hb0 hx_hf0 hx_hf1 gul tr; subst hx_b hx_hb1 hx_hb0 hx_hf0 hx_hf1; unfold retsHotOneN
  all_goals (try rw [rets_scc_loc0_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/rets-scc/$/^2/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, retsHotOneN, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/rets-scc/$/^2/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, retsHotOneN, slotLit] | (link_rw («s6/rets-scc/$/^1».link lib) (first | assumption | prove_fits | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, retsHotOneN, slotLit]) <;> try link_simp [«s6/rets-scc/$/^2/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula27_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, retsHotOneN, slotLit]) | link_context | link_split_if | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, retsHotOneN, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, unitNoun_link_none, unitNoun_link_some, ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, retsHotOneN, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization

import proofs.generated.Link.Forms.SecondFact.Common
import proofs.generated.Link.Forms.SecondFact.s6_form_rets
import proofs.generated.Link.Forms.SecondFact.s6_rets_trim

/-
Table `Forms`, arm `s6/rets-scc/$/^3/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/rets-scc/$/^3/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev rets_scc_one_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, false, true, true, true, true, true] «s6/rets-scc/$/^3/$/^1/$».row.k

theorem rets_scc_one_formula : store.env «s6/rets-scc/$/^3/$/^1/$».row.f = formula20 := bell20_formula

theorem rets_scc_one_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^3/$/^1/$».row.k x) :
    minkR lib gul t x formula20 = nommG lib gul t x «s6/rets-scc/$/^3/$/^1/$».nomm := rets_scc_one_formula ▸ «s6/rets-scc/$/^3/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `one` of `+rets-scc`** (generated), in the call form: on its subject with the variables
`b loc hb1 hb0 hf0 hf1` any nouns that are their encodings, where the model `retsOneN` returns, the Nock of the pill returns its value. -/
theorem «s6/rets-scc/$/^3/$/^1».link (lib : Lib) {ctx anyN fuelN loc0N memN sccN lsN jhN cN : Noun} (b : Bell) (loc : FinMap Bell ProdForm) (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2) :
    ∀ (x_b x_loc x_hb1 x_hb0 x_hf0 x_hf1 : Noun),
      fits store rets_scc_one_context ctx →
      x_b = b.toNoun → x_loc = (FinMap.toNoun ProdForm.toNoun loc) → x_hb1 = (A 1) → x_hb0 = (A 0) → x_hf0 = (A 0) → x_hf1 = (A 0) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula20 (C x_b (C (C anyN x_loc) (C formula21 (C fuelN (C loc0N (C (C formula17 (C (C (C x_hb1 x_hb0) (C x_hf0 x_hf1)) (C memN (C formula22 (C (C sccN (C lsN (C jhN cN))) ctx))))) (C memN (C formula22 (C (C sccN (C lsN (C jhN cN))) ctx)))))))))) formula20
        = some (Tone.zero (C (retsOneN loc b).1.toNoun (retsOneN loc b).2.toNoun)) := by
  link_no_info (
  intro x_b x_loc x_hb1 x_hb0 x_hf0 x_hf1 hctx hx_b hx_loc hx_hb1 hx_hb0 hx_hf0 hx_hf1 gul tr; subst hx_b hx_loc hx_hb1 hx_hb0 hx_hf0 hx_hf1; unfold retsOneN
  all_goals (
    (try (
      have h_form_rets : ∀ (f : ProdForm) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C f.toNoun ctx)) formula4
              = some (Tone.zero (formRets f).toNoun) :=
          fun f gul tr => «s6/form-rets».link lib (ctx := ctx) (by prove_fits!) f  gul tr
      skip))
    (try (
      have h_rets_trim : ∀ (r_ : Rets) (n : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula7 (C (C r_.toNoun (A n)) ctx)) formula7
              = some (Tone.zero (retsTrim r_ n).toNoun) :=
          fun r_ n gul tr => «s6/rets-trim».link lib (ctx := ctx) (by prove_fits!) r_ n (by first | assumption | (simp [nock_exec, *]; done)) gul tr
      skip)))
  all_goals (try rw [rets_scc_one_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/rets-scc/$/^3/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Rets.toNoun, Tag.formC, retsOneN, gutByB_link, gutTop_form, retsMax, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/rets-scc/$/^3/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Rets.toNoun, Tag.formC, retsOneN, gutByB_link, gutTop_form, retsMax, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit] | (link_rw («s6/form-rets».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [ProdForm.toNoun, Tag.formC, Tag.formTop, Tag.formOne, Tag.formA, Tag.formK, Tag.formN, nock_exec, *]; done))) | (link_rw («s6/rets-trim».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Rets.toNoun, Tag.formC, nock_exec, *]; done))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Rets.toNoun, Tag.formC, retsOneN, gutByB_link, gutTop_form, retsMax, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) <;> try link_simp [«s6/rets-scc/$/^3/$/^1/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula13_fold, formula14_fold, formula45_fold, formula46_fold, formula47_fold, formula15_fold, formula22_fold, formula16_fold, formula24_fold, formula17_fold, formula18_fold, formula19_fold, formula20_fold, formula21_fold, formula11_fold_nested, formula13_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Rets.toNoun, Tag.formC, retsOneN, gutByB_link, gutTop_form, retsMax, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]) | link_context | link_split_if | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Rets.toNoun, Tag.formC, retsOneN, gutByB_link, gutTop_form, retsMax, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Rets.toNoun, Tag.formC, retsOneN, gutByB_link, gutTop_form, retsMax, formula42, gutBy_link, gutByT_link, gut_enc, gutT_enc, slotLit]))
  all_goals (try grind)
  )

end Gen.Forms
end Link
end Formalization

import proofs.generated.Link.Inlined.SecondFact.Common

/-
Table `Inlined`, arm `s6/inlined/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Inlined
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/inlined/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev inlined_hot_context : Knowledge := Knowledge.slotP store [true, true, true, true, true] «s6/inlined/$/^0/$».row.k

theorem inlined_hot_formula : store.env «s6/inlined/$/^0/$».row.f = formula5 := bell5_formula

theorem inlined_hot_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inlined/$/^0/$».row.k x) :
    minkR lib gul t x formula5 = nommG lib gul t x «s6/inlined/$/^0/$».nomm := inlined_hot_formula ▸ «s6/inlined/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `hot` of `+inlined`** (generated), in the call form: on its subject with the variables
`c` any nouns that are their encodings, where the model `inlHotF` returns, the Nock of the pill returns its value. -/
theorem «s6/inlined/$/^0».link (lib : Lib) {ctx nN bN codeN jetsN callsN jhN c0N : Noun} (callm : FinMap Bell Ring) (c : Bell) (hl2 : slot? 65535 ctx = some Pill.layer2) (hcall : slot? 126 jetsN = some (FinMap.toNoun Ring.toNoun callm)) (hjh : jhN = FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) :
    ∀ (x_c : Noun),
      fits store inlined_hot_context ctx →
      x_c = c.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C x_c (C nN (C formula7 (C (C bN (C (C codeN (C jetsN callsN)) (C jhN c0N))) ctx))))) formula5
        = some (Tone.zero (flag (inlHotF callm c))) := by
  link_no_info (
  intro x_c hctx hx_c gul tr; subst hx_c; unfold inlHotF
  all_goals (
    subst hjh)
  all_goals (try rw [inlined_hot_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/inlined/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, inlHotF, getByB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, bind_hot_empty, hcall, formula9, getBy_link, getByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s6/inlined/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, inlHotF, getByB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, bind_hot_empty, hcall, formula9, getBy_link, getByT_link, slotLit] | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, genNoun_fold, blob_fold]; done))) | ((simp only [formula15]); link_rw (biff_link lib Ring.toNoun NeedOrd.toNoun (fun r => Ana.Treap.get (Ana.Treap.empty : FinMap Noun NeedOrd) r.toNoun)) (first | rfl | assumption | (intro x hx gul tr; exact getByN_link lib _ _ _ gul tr))) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, inlHotF, getByB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, bind_hot_empty, hcall, formula9, getBy_link, getByT_link, slotLit]) <;> try link_simp [«s6/inlined/$/^0/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula10_fold, formula11_fold, formula12_fold, formula5_fold, formula6_fold, formula7_fold, formula1_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, inlHotF, getByB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, bind_hot_empty, hcall, formula9, getBy_link, getByT_link, slotLit]) | link_context | link_split_if | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, inlHotF, getByB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, bind_hot_empty, hcall, formula9, getBy_link, getByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, inlHotF, getByB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, bind_hot_empty, hcall, formula9, getBy_link, getByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.Inlined
end Link
end Formalization

import proofs.generated.Link.ColeUpdate.SecondFact.Common

/-
Table `ColeUpdate`, arm `s8/cole-put/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.ColeUpdate
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/cole-put/$` knows of the context of its gate. -/
noncomputable abbrev cole_put_context : Knowledge := Knowledge.slotP store [true, true] «s8/cole-put/$».row.k

theorem cole_put_formula : store.env «s8/cole-put/$».row.f = formula4 := bell4_formula

theorem cole_put_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-put/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s8/cole-put/$».nomm := cole_put_formula ▸ «s8/cole-put/$».runs_nomm lib gul t hx

/-- **The second fact of `+cole-put`** (generated): on the gate with the sample `[b r call back]`, the Nock of the pill is `colePutM`. -/
theorem «s8/cole-put».link (lib : Lib) {ctx : Noun} (hctx : fits store cole_put_context ctx) (b : Bell) (r : Noun) (call : FinMap Bell Noun) (back : FinMap Noun (FinMap Bell Unit)) (hl2 : slot? 8191 ctx = some Pill.layer2) :
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C (C b.toNoun (C r (C (Ana.Treap.toNoun id call) (Ana.Treap.toNoun Ana.Treap.setNoun back)))) ctx)) formula4
      = some (Tone.zero (C (Ana.Treap.toNoun id (colePutM b r ⟨call, back⟩).call) (Ana.Treap.toNoun Ana.Treap.setNoun (colePutM b r ⟨call, back⟩).back))) := by
  link_no_info (
  simp only [colePutM_call, colePutM_back]; intros; intros
  all_goals (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, putRing_link, juPutRing_link, formula19, putBy_link, putByT_link, formula20, putJuT_link, slotLit])
  all_goals (try rw [cole_put_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/cole-put/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, putRing_link, juPutRing_link, formula19, putBy_link, putByT_link, formula20, putJuT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/cole-put/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, putRing_link, juPutRing_link, formula19, putBy_link, putByT_link, formula20, putJuT_link, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_peek <;> (try link_norm [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, putRing_link, juPutRing_link, formula19, putBy_link, putByT_link, formula20, putJuT_link, slotLit]) <;> try link_simp [«s8/cole-put/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, putRing_link, juPutRing_link, formula19, putBy_link, putByT_link, formula20, putJuT_link, slotLit]) | link_context | link_split_if | (link_stuck [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, putRing_link, juPutRing_link, formula19, putBy_link, putByT_link, formula20, putJuT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, putRing_link, juPutRing_link, formula19, putBy_link, putByT_link, formula20, putJuT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.ColeUpdate
end Link
end Formalization

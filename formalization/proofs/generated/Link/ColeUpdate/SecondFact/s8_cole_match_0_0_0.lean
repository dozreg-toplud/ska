import proofs.generated.Link.ColeUpdate.SecondFact.Common

/-
Table `ColeUpdate`, arm `s8/cole-match/$/^0/$/^0/$/^0/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/cole-match/$/^0/$/^0/$/^0/$` knows of the context of its gate. -/
noncomputable abbrev cole_match_fol_loop_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true] «s8/cole-match/$/^0/$/^0/$/^0/$».row.k

theorem cole_match_fol_loop_formula : store.env «s8/cole-match/$/^0/$/^0/$/^0/$».row.f = formula0 := bell0_formula

theorem cole_match_fol_loop_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-match/$/^0/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x formula0 = nommG lib gul t x «s8/cole-match/$/^0/$/^0/$/^0/$».nomm := cole_match_fol_loop_formula ▸ «s8/cole-match/$/^0/$/^0/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `fol-loop` of `+cole-match`** (generated), in the call form: on its subject with the variables
`axis tf b` any nouns that are their encodings, where the model `folT` returns, the Nock of the pill returns its value. -/
theorem «s8/cole-match/$/^0/$/^0/$/^0».link (lib : Lib) {ctx nst tem tps cnd sek cor arm hot : Noun} (axis : Nat) (tf : Sock) (b : Bell) (hl1 : slot? 16383 ctx = some Pill.layer1) (hlib : slot? 7 ctx = some Pill.lib) (h0 : 1 ≤ axis) :
    ∀ (x_axis x_tf x_b : Noun),
      fits store cole_match_fol_loop_context ctx →
      x_axis = (A axis) → x_tf = tf.toNoun → x_b = b.toNoun →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C x_axis (C x_tf (C nst (C tem (C formula1 (C tps (C formula2 (C cnd (C formula3 (C (C x_b (C sek (C cor (C arm hot)))) ctx))))))))))) formula0
        = some (Tone.zero (unitNoun A (folT b.fol tf axis))) := by
  link_no_info (
  fun_induction folT b.fol tf axis <;> intro x_axis x_tf x_b hctx hx_axis hx_tf hx_b gul tr <;> subst hx_axis hx_tf hx_b
  all_goals (try rw [cole_match_fol_loop_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/cole-match/$/^0/$/^0/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, formula12, caAll_link, formula13, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/cole-match/$/^0/$/^0/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, formula12, caAll_link, formula13, slotLit] | (rw [row9_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (peg_link lib) (first | omega | assumption | (simp [nock_exec, *]; done) | (first | omega | (have := pegF_pos (by assumption); omega)))) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, genNoun_fold, blob_fold]; done) | (first | omega | (have := pegF_pos (by assumption); omega)))) | (link_peek <;> (try link_norm [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, formula12, caAll_link, formula13, slotLit]) <;> try link_simp [«s8/cole-match/$/^0/$/^0/$/^0/$».nomm, «row9/».nomm, formula0_fold, formula1_fold, formula2_fold, formula3_fold, formula9_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula3_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, formula12, caAll_link, formula13, slotLit]) | link_context | link_split_if | (link_stuck [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, formula12, caAll_link, formula13, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, unitNoun_link_none, unitNoun_link_some, formula12, caAll_link, formula13, slotLit]))
  all_goals (try grind)
  )

end Gen.ColeUpdate
end Link
end Formalization

import proofs.generated.Link.Have.SecondFact.Common
import proofs.generated.Link.Have.SecondFact.s8_eval_finalized_0

/-
Table `Have`, arm `s8/eval-finalized/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Have
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/eval-finalized/$` knows of the context of its gate. -/
noncomputable abbrev eval_finalized_context : Knowledge := Knowledge.slotP store [true, true] «s8/eval-finalized/$».row.k

theorem eval_finalized_formula : store.env «s8/eval-finalized/$».row.f = formula3 := bell3_formula

theorem eval_finalized_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$».row.k x) :
    minkR lib gul t x formula3 = nommG lib gul t x «s8/eval-finalized/$».nomm := eval_finalized_formula ▸ «s8/eval-finalized/$».runs_nomm lib gul t hx

/-- **The second fact of `+eval-finalized`** (generated): on the gate with the sample `[b code]`, the Nock of the pill is `efFin`. -/
theorem «s8/eval-finalized».link (lib : Lib) {ctx : Noun} (hctx : fits store eval_finalized_context ctx) (b : Bell) (code : CodeTab) (hlib : slot? 7 ctx = some Pill.lib) (hl1 : slot? 16383 ctx = some Pill.layer1) (hl2 : slot? 8191 ctx = some Pill.layer2) :
    ∀ r, efFin code b = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C b.toNoun (codeTabNoun code)) ctx)) formula3 = some (Tone.zero (C r.1.toNoun (C (flag r.2.1) (flag r.2.2)))) := by
  link_no_info (
  unfold efFin; intro r he gul tr; simp only [CodeTab.nomm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he; obtain ⟨n, ⟨⟨en, ep, et⟩, hg, rfl⟩, he⟩ := he; intros
  all_goals (try rw [eval_finalized_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/eval-finalized/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, formula9, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/eval-finalized/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, formula9, slotLit] | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s8/eval-finalized/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, nock_exec, *]; done))) | (link_rw (gotCode_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, formula9, slotLit]) <;> try link_simp [«s8/eval-finalized/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, formula9, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, formula9, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, formula9, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, codeEntNoun_mk, formula9, slotLit]))
  all_goals (try grind)
  )

end Gen.Have
end Link
end Formalization

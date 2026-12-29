import proofs.generated.Link.Optimize.SecondFact.Common

/-
Table `Optimize`, arm `s5/finish-ssa/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Optimize
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/finish-ssa/$` knows of the context of its gate. -/
noncomputable abbrev finish_ssa_context : Knowledge := Knowledge.slotP store [true, true] «s5/finish-ssa/$».row.k

theorem finish_ssa_formula : store.env «s5/finish-ssa/$».row.f = formula2 := bell2_formula

theorem finish_ssa_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/finish-ssa/$».row.k x) :
    minkR lib gul t x formula2 = nommG lib gul t x «s5/finish-ssa/$».nomm := finish_ssa_formula ▸ «s5/finish-ssa/$».runs_nomm lib gul t hx

/-- **The second fact of `+finish-ssa`** (generated): on the gate with the sample `[s]`, the Nock of the pill is `finishG`. -/
theorem «s5/finish-ssa».link (lib : Lib) {ctx : Noun} (hctx : fits store finish_ssa_context ctx) (swi : BlM → Option BlM) (s : Straight (TreapMap Hoon.mugF)) (h_swi : ∀ (b : BlM) (r : BlM), swi b = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C (HoonMap.toNoun Blob.toNoun b) ctx)) formula4 = some (Tone.zero (HoonMap.toNoun Blob.toNoun r))) :
    ∀ r, finishG swi s = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C s.toNoun ctx)) formula2 = some (Tone.zero r.toNoun) := by
  link_no_info (
  intro r he gul tr; obtain ⟨nd, na, b⟩ := s; simp only [finishG, Option.map_eq_some_iff] at he; obtain ⟨b2, h2, rfl⟩ := he; intros
  all_goals (try rw [finish_ssa_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/finish-ssa/$».nomm, formula0_fold, formula3_fold, formula1_fold, formula2_fold, formula1_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax])
  link_rounds 40 (any_goals (first | link_simp [«s5/finish-ssa/$».nomm, formula0_fold, formula3_fold, formula1_fold, formula2_fold, formula1_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax] | (link_rec (first | assumption | (simp [nock_exec, *]; done))) | (erw [h_swi b b2 h2 gul tr]; rfl) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]) <;> try link_simp [«s5/finish-ssa/$».nomm, formula0_fold, formula3_fold, formula1_fold, formula2_fold, formula1_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax]))
  all_goals (try grind)
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s5/optimize-ssa/$/^0/$ s5/optimize-ssa/$ s5/finish-ssa/$

end Gen.Optimize
end Link
end Formalization

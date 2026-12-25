import proofs.generated.Link.Optimize.SecondFact.Common
import proofs.generated.Link.Optimize.SecondFact.s5_optimize_0

/-
Table `Optimize`, arm `s5/optimize/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s5/optimize/$` knows of the context of its gate. -/
noncomputable abbrev optimize_context : Knowledge := Knowledge.slotP store [true, true] «s5/optimize/$».row.k

theorem optimize_formula : store.env «s5/optimize/$».row.f = formula1 := bell1_formula

theorem optimize_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/optimize/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s5/optimize/$».nomm := optimize_formula ▸ «s5/optimize/$».runs_nomm lib gul t hx

/-- **The second fact of `+optimize`** (generated): on the gate with the sample `[s]`, the Nock of the pill is `optimizeG`. -/
theorem «s5/optimize».link (lib : Lib) {ctx : Noun} (hctx : fits store optimize_context ctx) (onc : Straight (TreapMap Hoon.mugF) → Option (Bool × Straight (TreapMap Hoon.mugF))) (swi : BlM → Option BlM) (fuel : Nat) (s : Straight (TreapMap Hoon.mugF)) (h_onc : ∀ (s : Straight (TreapMap Hoon.mugF)) (r : Bool × Straight (TreapMap Hoon.mugF)), onc s = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula2 (C s.toNoun ctx)) formula2 = some (Tone.zero (C (flag r.1) r.2.toNoun))) (h_swi : ∀ (b : BlM) (r : BlM), swi b = some r → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (HoonMap.toNoun Blob.toNoun b) ctx)) formula3 = some (Tone.zero (HoonMap.toNoun Blob.toNoun r))) :
    ∀ r, optimizeG onc swi fuel s = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C s.toNoun ctx)) formula1 = some (Tone.zero r.toNoun) := by
  link_no_info (
  intro r he gul tr; simp only [optimizeG, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he; obtain ⟨⟨nd, na, b⟩, h1, b2, h2, rfl⟩ := he; intros
  all_goals (try rw [optimize_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/optimize/$».nomm, formula0_fold, formula2_fold, formula1_fold, formula3_fold, formula1_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])
  link_rounds 40 (any_goals (first | link_simp [«s5/optimize/$».nomm, formula0_fold, formula2_fold, formula1_fold, formula3_fold, formula1_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag] | (link_rw («s5/optimize/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done))) | (link_rec (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (h_swi) (first | assumption)) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]) <;> try link_simp [«s5/optimize/$».nomm, formula0_fold, formula2_fold, formula1_fold, formula3_fold, formula1_fold_nested, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Straight.toNoun_mk, Straight.wut_toNoun, Straight.toNoun_ne_atom, Straight.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, flag]))
  all_goals (try grind)
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s5/optimize/$/^0/$ s5/optimize/$

end Gen.Optimize
end Link
end Formalization

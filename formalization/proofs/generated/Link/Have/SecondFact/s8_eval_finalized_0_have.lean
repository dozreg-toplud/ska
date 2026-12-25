import proofs.generated.Link.Have.SecondFact.Common
import proofs.generated.Link.Have.SecondFact.s8_eval_finalized_0_have_0

/-
Table `Have`, arm `s8/eval-finalized/$/^0/have/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s8/eval-finalized/$/^0/have/$` knows of the context of its gate. -/
noncomputable abbrev have_context : Knowledge := Knowledge.slotP store [true, true] «s8/eval-finalized/$/^0/have/$».row.k

theorem have_formula : store.env «s8/eval-finalized/$/^0/have/$».row.f = formula1 := bell1_formula

theorem have_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s8/eval-finalized/$/^0/have/$».nomm := have_formula ▸ «s8/eval-finalized/$/^0/have/$».runs_nomm lib gul t hx

/-- **The second fact of `+have`** (generated): on the gate with the sample `[sock axe]`, the Nock of the pill is `PokeF.haveO`. -/
theorem «s8/eval-finalized/$/^0/have».link (lib : Lib) {ctx : Noun} (hctx : fits store have_context ctx) (sock : Sock) (axe : Nat) (hlib : slot? 255 ctx = some Pill.lib) (hl1 : slot? 524287 ctx = some Pill.layer1) :
    ∀ r, PokeF.haveO sock axe = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (C sock.toNoun (A axe)) ctx)) formula1 = some (Tone.zero (flag r)) := by
  link_no_info (
  unfold PokeF.haveO; intro r he gul tr
  all_goals (try rw [have_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s8/eval-finalized/$/^0/have/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s8/eval-finalized/$/^0/have/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit] | (link_rw («s8/eval-finalized/$/^0/have/$/^0».link lib) (first | assumption | prove_fits | rfl | (simp [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done) | (first | omega | assumption | (apply hmp; omega)))) | (link_peek <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit]) <;> try link_simp [«s8/eval-finalized/$/^0/have/$».nomm, formula0_fold, formula1_fold, formula2_fold, formula11_fold, formula3_fold, formula4_fold, formula1_fold_nested, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, slotLit]))
  all_goals (try grind)
  )

end Gen.Have
end Link
end Formalization

import proofs.generated.Link.TrimTraceHints.SecondFact.Common

/-
Table `TrimTraceHints`, arm `s5/trim-trace-hints/$/^4/$/^1/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.TrimTraceHints
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s5/trim-trace-hints/$/^4/$/^1/$` knows of the context of its gate. -/
noncomputable abbrev trim_trace_hints_jumps_context : Knowledge := Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, true, true, true] «s5/trim-trace-hints/$/^4/$/^1/$».row.k

theorem trim_trace_hints_jumps_formula : store.env «s5/trim-trace-hints/$/^4/$/^1/$».row.f = formula8 := bell8_formula

theorem trim_trace_hints_jumps_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^4/$/^1/$».row.k x) :
    minkR lib gul t x formula8 = nommG lib gul t x «s5/trim-trace-hints/$/^4/$/^1/$».nomm := trim_trace_hints_jumps_formula ▸ «s5/trim-trace-hints/$/^4/$/^1/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `jumps` of `+trim-trace-hints`** (generated), in the call form: on its subject with the variables
`jumps u0 e stk blocks topo opened uns` any nouns that are their encodings, where the model `jumpsK` returns, the Nock of the pill returns its value. -/
theorem «s5/trim-trace-hints/$/^4/$/^1».link (lib : Lib) {ctx sb stop dk dc sopn suns tb ts tg so srev : Noun} (jumps : List Jmp) (e : List (Option Opt.TKey)) (stk : KStk) (blocks : TreapMap Hoon.mugF Blob) (topo : List Nat) (opened uns : KSet) (hl2 : slot? 131071 ctx = some Pill.layer2) (hk_dk : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, false, true, false] «s5/trim-trace-hints/$/^4/$/^1/$».row.k) dk) (hk_dc : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, false, true, true, true, true] «s5/trim-trace-hints/$/^4/$/^1/$».row.k) dc) (hk_tb : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, false, false] «s5/trim-trace-hints/$/^4/$/^1/$».row.k) tb) (hk_ts : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, false, true, false] «s5/trim-trace-hints/$/^4/$/^1/$».row.k) ts) (hk_tg : fits store (Knowledge.slotP store [true, true, true, true, true, true, true, true, true, true, false, true, true] «s5/trim-trace-hints/$/^4/$/^1/$».row.k) tg) (hrec : ∀ (stk1 : KStk) (gul : Noun) (tr : Trace), minkR lib gul tr (C formula9 (C (HoonMap.toNoun (listNoun (unitNoun tkeyNoun)) stk1) (C (C formula2 (C dk (C (Ana.Treap.setNoun opened) (C (Ana.Treap.setNoun uns) dc)))) (C sopn (C suns (C (C tb (C ts tg)) (C formula16 (C (C (HoonMap.toNoun Blob.toNoun blocks) (C (listNoun A topo) srev)) ctx)))))))) formula9 = some (Tone.zero (flag (nestedC uns opened blocks topo stk1)))) :
    ∀ (x_jumps x_u0 x_e x_stk x_blocks x_topo x_opened x_uns : Noun),
      fits store trim_trace_hints_jumps_context ctx →
      x_jumps = (listNoun Jmp.toNoun jumps) → x_u0 = (A 0) → x_e = (listNoun (unitNoun tkeyNoun) e) → x_stk = (HoonMap.toNoun (listNoun (unitNoun tkeyNoun)) stk) → x_blocks = (HoonMap.toNoun Blob.toNoun blocks) → x_topo = (listNoun A topo) → x_opened = (Ana.Treap.setNoun opened) → x_uns = (Ana.Treap.setNoun uns) →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula8 (C x_jumps (C (C x_u0 x_e) (C sb (C stop (C formula9 (C x_stk (C (C formula2 (C dk (C x_opened (C x_uns dc)))) (C sopn (C suns (C (C tb (C ts tg)) (C formula16 (C (C x_blocks (C (C so x_topo) srev)) ctx))))))))))))) formula8
        = some (Tone.zero (flag (jumpsK (fun stk1 => nestedC uns opened blocks topo stk1) e jumps stk))) := by
  link_no_info (
  fun_induction jumpsK (fun stk1 => nestedC uns opened blocks topo stk1) e jumps stk <;> intro x_jumps x_u0 x_e x_stk x_blocks x_topo x_opened x_uns hctx hx_jumps hx_u0 hx_e hx_stk hx_blocks hx_topo hx_opened hx_uns gul tr <;> subst hx_jumps hx_u0 hx_e hx_stk hx_blocks hx_topo hx_opened hx_uns
  all_goals (try rw [trim_trace_hints_jumps_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s5/trim-trace-hints/$/^4/$/^1/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, stkEnd_inj_iff, formula23, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit])
  link_rounds 40 (any_goals (first | link_simp [«s5/trim-trace-hints/$/^4/$/^1/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, stkEnd_inj_iff, formula23, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit] | (rw [row17_runs_nomm lib _ _ (by prove_fits)]) | (link_rec (first | assumption | prove_fits_door | rfl | (simp [listNoun, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, genNoun_fold, blob_fold]; done))) | (rw [hrec]) | (link_peek <;> (try link_norm [listNoun, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, stkEnd_inj_iff, formula23, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit]) <;> try link_simp [«s5/trim-trace-hints/$/^4/$/^1/$».nomm, «row17/».nomm, formula0_fold, formula17_fold, formula1_fold, formula2_fold, formula3_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula9_fold, formula10_fold, formula11_fold, formula12_fold, formula27_fold, formula13_fold, formula14_fold, formula15_fold, formula16_fold, listNoun, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, stkEnd_inj_iff, formula23, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit]) | link_context | link_split_if | (link_stuck [listNoun, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, stkEnd_inj_iff, formula23, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit])))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [listNoun, Jmp.toNoun_mk, unitNoun_link_none, unitNoun_link_some, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, tkeyNoun_wut, tkeyNoun_ne_atom, atom_ne_tkeyNoun, stkEnd_inj_iff, formula23, getBy_link, getByT_link, formula24, putBy_link, putByT_link, slotLit]))
  all_goals (try grind)
  )

end Gen.TrimTraceHints
end Link
end Formalization

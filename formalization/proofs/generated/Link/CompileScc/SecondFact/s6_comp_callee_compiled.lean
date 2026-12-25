import proofs.generated.Link.CompileScc.SecondFact.Common
import proofs.generated.Link.CompileScc.SecondFact.s6_scc_of_hit
import proofs.generated.Link.CompileScc.SecondFact.s6_compile_scc_in_hit

/-
Table `CompileScc`, arm `s6/comp/$/callee-compiled/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CompileScc
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/callee-compiled/$` knows of the context of its gate. -/
noncomputable abbrev callee_compiled_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/callee-compiled/$».row.k

theorem callee_compiled_formula : store.env «s6/comp/$/callee-compiled/$».row.f = formula4 := bell4_formula

theorem callee_compiled_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/callee-compiled/$».row.k x) :
    minkR lib gul t x formula4 = nommG lib gul t x «s6/comp/$/callee-compiled/$».nomm := callee_compiled_formula ▸ «s6/comp/$/callee-compiled/$».runs_nomm lib gul t hx

/-- **The second fact of `+callee-compiled`** (generated): on the gate with the sample `[b_callee]`, the Nock of the pill is `calleeCompiledM`. -/
theorem «s6/comp/$/callee-compiled».link_continuation (lib : Lib) {bat pay fr' : Noun} (g : Gen (TreapMap Hoon.mugF)) (c : CacheX) (hctx : fits store callee_compiled_context (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay))) (sc : FinMap Bell Unit) (m : FinMap Bell (Straight Raw.RawStGenCheck.TM)) (cT : CacheX) (callsN outC lsN jhN : Noun) (b_callee : Bell) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hcalls : slot? 107 pay = some callsN) (hout : slot? 7 pay = some outC) (hls : slot? 26 pay = some lsN) (hjh : slot? 54 pay = some jhN) (R : CacheX → List Bell → CacheX → Prop) (hR0 : ∀ c, R c [] c) (hRt : ∀ c a c1 b c', R c a c1 → R c1 b c' → R c (a ++ b) c') (P : CacheX → Prop) (hso : Ana.Treap.get c.nary b_callee = none → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (C b_callee.toNoun (C callsN (FinMap.toNoun FinMap.setNoun c.sccs))) outC)) formula1 = some (Tone.zero (C (FinMap.setNoun sc) (FinMap.toNoun FinMap.setNoun c.sccs)))) (hin : P c → Ana.Treap.get c.nary b_callee = none → KontAt R P c cT (fun c' => ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c)))) outC)) formula3 = some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun c'))))) (hP : P c) :
    ∀ r, calleeCompiledM c m b_callee = some r →
    ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
      (∀ c' asks, R c asks c' → P c' → (((Ana.Treap.get c.nary b_callee).isSome = true → c' = c) ∧ (Ana.Treap.get c.nary b_callee = none → c' = cT)) → Q (some (Tone.zero (C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr')))))) →
      Q (minkR lib gul tr (C formula4 (C b_callee.toNoun (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay)))) formula4) := by
  link_no_info (
  unfold calleeCompiledM; intro r he gul tr Q hk
  have hk' : ∀ c' asks (n : Noun), R c asks c' → P c' → (((Ana.Treap.get c.nary b_callee).isSome = true → c' = c) ∧ (Ana.Treap.get c.nary b_callee = none → c' = cT)) → n = C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr')) → Q (some (Tone.zero n)) :=
    fun c' asks n h1 h2 h3 hn => hn ▸ hk c' asks h1 h2 h3
  clear hk
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [callee_compiled_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/callee-compiled/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula11_fold, formula13_fold, formula16_fold, formula21_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gotByB_link, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/callee-compiled/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula11_fold, formula13_fold, formula16_fold, formula21_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gotByB_link, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, blob_fold, genNoun_fold] | (rw [row22_runs_nomm lib _ _ (by prove_fits)]) | (link_rw (gotBy_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw (gotByT_link lib) (first | assumption | (simp [nock_exec, *]; done))) | (link_rw («s6/scc-of@hit».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done))) | (link_rw («s6/compile-scc-in@hit».link lib) (first | assumption | prove_fits! | prove_fits_door! | rfl | link_part | (simp [cacheNoun_mk, cacheNoun_wut, nock_exec, *]; done))) | ((link_continuation (hin) (first | assumption | prove_fits_door | rfl | (simp [nock_exec, *]; done))); intro c' asks hR' hP' hA'; (first | (replace hRc := hRt _ _ _ _ _ hRc hR') | (have hRc := hR'))) | (link_at_end; (first | (refine hk' _ _ _ hRc (by assumption) (by first | (simp_all; done) | fail) ?_) | (refine hk' _ _ _ (hR0 _) hP (by first | (simp_all; done) | fail) ?_))) | (link_peek_continuation <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gotByB_link, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/callee-compiled/$».nomm, «row22/».nomm, formula1_fold, formula26_fold, formula27_fold, formula28_fold, formula2_fold, formula3_fold, formula11_fold, formula13_fold, formula16_fold, formula21_fold, formula4_fold, formula5_fold, formula6_fold, formula7_fold, formula8_fold, formula22_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gotByB_link, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, blob_fold, genNoun_fold]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gotByB_link, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gotByB_link, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gotByB_link, unitNoun_link_none, unitNoun_link_some, formula25, getBy_link, getByT_link, formula30, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

/-- **The second fact of `+callee-compiled` in the final-cache form** (generated, a corollary of `«s6/comp/$/callee-compiled».link_continuation`): ONE cache `c'` for every
scry gate `gul` and trace `tr`.  The continuation theorem is used at the EMPTY scry gate `gul = A 0`: the run
returns `%0` there (the arm asks no scry on this input), a `%0` under the empty scry gate is a product of `nock`
(`nock_of_minkR`), and a product of `nock` is what `minkR` returns under every `gul` (`minkR_of_nock`).  So the
independence of `gul` costs the theorem at `A 0` and nothing else; it is not free of it. -/
theorem «s6/comp/$/callee-compiled».link (lib : Lib) {bat pay fr' : Noun} (g : Gen (TreapMap Hoon.mugF)) (c : CacheX) (hctx : fits store callee_compiled_context (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay))) (sc : FinMap Bell Unit) (m : FinMap Bell (Straight Raw.RawStGenCheck.TM)) (cT : CacheX) (callsN outC lsN jhN : Noun) (b_callee : Bell) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hcalls : slot? 107 pay = some callsN) (hout : slot? 7 pay = some outC) (hls : slot? 26 pay = some lsN) (hjh : slot? 54 pay = some jhN) (R : CacheX → List Bell → CacheX → Prop) (hR0 : ∀ c, R c [] c) (hRt : ∀ c a c1 b c', R c a c1 → R c1 b c' → R c (a ++ b) c') (P : CacheX → Prop) (hso : Ana.Treap.get c.nary b_callee = none → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C (C b_callee.toNoun (C callsN (FinMap.toNoun FinMap.setNoun c.sccs))) outC)) formula1 = some (Tone.zero (C (FinMap.setNoun sc) (FinMap.toNoun FinMap.setNoun c.sccs)))) (hin : P c → Ana.Treap.get c.nary b_callee = none → KontAt R P c cT (fun c' => ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula3 (C (C (FinMap.setNoun sc) (C lsN (C jhN (Frame.cacheNoun c)))) outC)) formula3 = some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun c'))))) :
    P c → ∀ r, calleeCompiledM c m b_callee = some r → ∃ c' asks, R c asks c' ∧ P c' ∧ (((Ana.Treap.get c.nary b_callee).isSome = true → c' = c) ∧ (Ana.Treap.get c.nary b_callee = none → c' = cT)) ∧
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula4 (C b_callee.toNoun (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay)))) formula4 = some (Tone.zero (C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr')))) := by
  link_no_info (
  intro hP r he
  obtain ⟨c', asks, ⟨h1, h2, h3⟩, h⟩ := link_kont_ex lib (fun c' asks => R c asks c' ∧ P c' ∧ (((Ana.Treap.get c.nary b_callee).isSome = true → c' = c) ∧ (Ana.Treap.get c.nary b_callee = none → c' = cT))) (fun c' => C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr')))
    (fun gul tr Q hk => «s6/comp/$/callee-compiled».link_continuation lib g c hctx sc m cT callsN outC lsN jhN b_callee hrun hl2 hcalls hout hls hjh R hR0 hRt P hso hin hP r he gul tr Q (fun c' asks h1 h2 h3 => hk c' asks ⟨h1, h2, h3⟩))
  exact ⟨c', asks, h1, h2, h3, h⟩
  )

end Gen.CompileScc
end Link
end Formalization

import proofs.generated.Link.CalleeNeed.SecondFact.Common

/-
Table `CalleeNeed`, arm `s6/comp/$/callee-need/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.CalleeNeed
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/callee-need/$` knows of the context of its gate. -/
noncomputable abbrev callee_need_context : Knowledge := Knowledge.slotP store [true, true] «s6/comp/$/callee-need/$».row.k

theorem callee_need_formula : store.env «s6/comp/$/callee-need/$».row.f = formula1 := bell1_formula

theorem callee_need_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/callee-need/$».row.k x) :
    minkR lib gul t x formula1 = nommG lib gul t x «s6/comp/$/callee-need/$».nomm := callee_need_formula ▸ «s6/comp/$/callee-need/$».runs_nomm lib gul t hx

/-- **The second fact of `+callee-need`** (generated): on the gate with the sample `[b_callee]`, the Nock of the pill is `calleeNeedG`. -/
theorem «s6/comp/$/callee-need».link_continuation (lib : Lib) {bat pay fr' : Noun} (g : Gen (TreapMap Hoon.mugF)) (c : CacheX) (hctx : fits store callee_need_context (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay))) (callm : FinMap Bell Ring) (scc : FinMap Bell Unit) (ml : FinMap Bell (Straight Raw.RawStGenCheck.TM)) (top : FinMap Bell NeedOrd) (b_callee : Bell) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hcall : slot? 6846 pay = some (FinMap.toNoun Ring.toNoun callm)) (hjh : slot? 54 pay = some (A 0)) (hscc : slot? 12 pay = some (FinMap.setNoun scc)) (hml : slot? 110 pay = some (FinMap.toNoun Straight.toNoun ml)) (htop : slot? 222 pay = some (FinMap.toNoun NeedOrd.toNoun top)) {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop) (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B) (need : ε → Bell → Option NeedOrd) (e0 : ε) (hcc : ∀ (c1 : CacheX) (nd : NeedOrd), P c1 → need e0 b_callee = some nd → ArmGrow R P E B (readM fun e => need e b_callee) g c1 (nd, g) (fun c' => ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C b_callee.toNoun (C bat (C (genNoun g (C (Frame.cacheNoun c1) fr')) pay)))) formula0 = some (Tone.zero (C nd.toNoun (genNoun g (C (Frame.cacheNoun c') fr')))))) (hP : P c) :
    ∀ r, calleeNeedG scc ml top (need e0) b_callee = some r →
    ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
      (∀ c' asks, R c asks c' → P c' → (Grow (readM fun e => calleeNeedG scc ml top (need e) b_callee) g (E c') (B asks c') (r, g)) → Q (some (Tone.zero (C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr')))))) →
      Q (minkR lib gul tr (C formula1 (C b_callee.toNoun (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay)))) formula1) := by
  link_no_info (
  have hhot : slot? 54 pay = some (FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) := by rw [← hot_empty]; exact hjh
  clear hjh
  unfold calleeNeedG; intro r he gul tr Q hk
  have hk' : ∀ c' asks (n : Noun), R c asks c' → P c' → (Grow (readM fun e => calleeNeedG scc ml top (need e) b_callee) g (E c') (B asks c') (r, g)) → n = C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr')) → Q (some (Tone.zero n)) :=
    fun c' asks n h1 h2 h3 hn => hn ▸ hk c' asks h1 h2 h3
  clear hk
  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)
  all_goals (try (simp only [bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] at *))
  all_goals (try link_hyps)
  all_goals (try link_drops)
  all_goals (try rw [callee_need_runs_nomm lib _ _ (by prove_fits)])
  all_goals (try link_simp [«s6/comp/$/callee-need/$».nomm, formula0_fold, formula3_fold, formula4_fold, formula1_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gutByB_link, hasInB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, gutNone_noun, bind_hot_empty, formula2, getBy_link, getByT_link, formula7, hasIn_link, hasInT_link, formula8, gutBy_link, gutByT_link, gut_enc, gutT_enc, blob_fold, genNoun_fold])
  link_rounds 40 (any_goals (first | link_simp [«s6/comp/$/callee-need/$».nomm, formula0_fold, formula3_fold, formula4_fold, formula1_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gutByB_link, hasInB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, gutNone_noun, bind_hot_empty, formula2, getBy_link, getByT_link, formula7, hasIn_link, hasInT_link, formula8, gutBy_link, gutByT_link, gut_enc, gutT_enc, blob_fold, genNoun_fold] | ((simp only [formula6]); link_rw (biff_link lib Ring.toNoun NeedOrd.toNoun (fun r => Ana.Treap.get (Ana.Treap.empty : FinMap Noun NeedOrd) r.toNoun)) (first | rfl | assumption | (intro x hx gul tr; exact getByN_link lib _ _ _ gul tr))) | ((link_continuation (hcc) (first | assumption | prove_fits_door | rfl | (simp [nock_exec, *]; done))); intro c' asks hR' hP' hA'; (first | (replace hRc := L.app _ _ _ _ _ hRc hR') | (have hRc := hR'))) | (link_at_end; (first | (refine hk' _ _ _ hRc (by assumption) (by first | (simp [calleeNeedG, *]; done) | (refine ⟨?_, fun e2 h2 => absurd h2 (L.none _ _)⟩; simp [readM, calleeNeedG, *]; done) | fail) ?_) | (refine hk' _ _ _ (L.nil _) hP (by first | (simp [calleeNeedG, *]; done) | (refine ⟨?_, fun e2 h2 => absurd h2 (L.none _ _)⟩; simp [readM, calleeNeedG, *]; done) | fail) ?_))) | (link_peek_continuation <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gutByB_link, hasInB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, gutNone_noun, bind_hot_empty, formula2, getBy_link, getByT_link, formula7, hasIn_link, hasInT_link, formula8, gutBy_link, gutByT_link, gut_enc, gutT_enc, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true]) <;> try link_simp [«s6/comp/$/callee-need/$».nomm, formula0_fold, formula3_fold, formula4_fold, formula1_fold, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gutByB_link, hasInB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, gutNone_noun, bind_hot_empty, formula2, getBy_link, getByT_link, formula7, hasIn_link, hasInT_link, formula8, gutBy_link, gutByT_link, gut_enc, gutT_enc, blob_fold, genNoun_fold]) | link_context | ((link_split_sym at he) <;> (try link_norm [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gutByB_link, hasInB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, gutNone_noun, bind_hot_empty, formula2, getBy_link, getByT_link, formula7, hasIn_link, hasInT_link, formula8, gutBy_link, gutByT_link, gut_enc, gutT_enc, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true])) | (link_stuck [Option.bind_eq_some_iff, Option.map_eq_some_iff, Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gutByB_link, hasInB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, gutNone_noun, bind_hot_empty, formula2, getBy_link, getByT_link, formula7, hasIn_link, hasInT_link, formula8, gutBy_link, gutByT_link, gut_enc, gutT_enc, blob_fold, genNoun_fold, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Prod.exists, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', true_and, and_true] <;> (try link_drops))))
  all_goals (link_tail 25000 ((repeat' split) <;> simp_all [Bell.toNoun_mk, Bell.toNoun_wut, Bell.toNoun_ne_atom, Bell.atom_ne_toNoun, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, getByB_link, gutByB_link, hasInB_link, getByN_link, unitNoun_link_none, unitNoun_link_some, gutNone_noun, bind_hot_empty, formula2, getBy_link, getByT_link, formula7, hasIn_link, hasInT_link, formula8, gutBy_link, gutByT_link, gut_enc, gutT_enc, blob_fold, genNoun_fold]))
  all_goals (try grind)
  )

/-- **The second fact of `+callee-need` in the final-cache form** (generated, a corollary of `«s6/comp/$/callee-need».link_continuation`): ONE cache `c'` for every
scry gate `gul` and trace `tr`.  The continuation theorem is used at the EMPTY scry gate `gul = A 0`: the run
returns `%0` there (the arm asks no scry on this input), a `%0` under the empty scry gate is a product of `nock`
(`nock_of_minkR`), and a product of `nock` is what `minkR` returns under every `gul` (`minkR_of_nock`).  So the
independence of `gul` costs the theorem at `A 0` and nothing else; it is not free of it. -/
theorem «s6/comp/$/callee-need».link (lib : Lib) {bat pay fr' : Noun} (g : Gen (TreapMap Hoon.mugF)) (c : CacheX) (hctx : fits store callee_need_context (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay))) (callm : FinMap Bell Ring) (scc : FinMap Bell Unit) (ml : FinMap Bell (Straight Raw.RawStGenCheck.TM)) (top : FinMap Bell NeedOrd) (b_callee : Bell) (hrun : g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2) (hcall : slot? 6846 pay = some (FinMap.toNoun Ring.toNoun callm)) (hjh : slot? 54 pay = some (A 0)) (hscc : slot? 12 pay = some (FinMap.setNoun scc)) (hml : slot? 110 pay = some (FinMap.toNoun Straight.toNoun ml)) (htop : slot? 222 pay = some (FinMap.toNoun NeedOrd.toNoun top)) {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop) (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B) (need : ε → Bell → Option NeedOrd) (e0 : ε) (hcc : ∀ (c1 : CacheX) (nd : NeedOrd), P c1 → need e0 b_callee = some nd → ArmGrow R P E B (readM fun e => need e b_callee) g c1 (nd, g) (fun c' => ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula0 (C b_callee.toNoun (C bat (C (genNoun g (C (Frame.cacheNoun c1) fr')) pay)))) formula0 = some (Tone.zero (C nd.toNoun (genNoun g (C (Frame.cacheNoun c') fr')))))) :
    P c → ∀ r, calleeNeedG scc ml top (need e0) b_callee = some r →
      ArmGrow R P E B (readM fun e => calleeNeedG scc ml top (need e) b_callee) g c (r, g) (fun c' => ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C b_callee.toNoun (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay)))) formula1 = some (Tone.zero (C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr'))))) := by
  link_no_info (
  intro hP r he
  show ∃ c' asks, R c asks c' ∧ P c' ∧ (Grow (readM fun e => calleeNeedG scc ml top (need e) b_callee) g (E c') (B asks c') (r, g)) ∧ ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula1 (C b_callee.toNoun (C bat (C (genNoun g (C (Frame.cacheNoun c) fr')) pay)))) formula1 = some (Tone.zero (C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr'))))
  obtain ⟨c', asks, ⟨h1, h2, h3⟩, h⟩ := link_kont_ex lib (fun c' asks => R c asks c' ∧ P c' ∧ (Grow (readM fun e => calleeNeedG scc ml top (need e) b_callee) g (E c') (B asks c') (r, g))) (fun c' => C r.toNoun (genNoun g (C (Frame.cacheNoun c') fr')))
    (fun gul tr Q hk => «s6/comp/$/callee-need».link_continuation lib g c hctx callm scc ml top b_callee hrun hl2 hcall hjh hscc hml htop R P E B L need e0 hcc hP r he gul tr Q (fun c' asks h1 h2 h3 => hk c' asks ⟨h1, h2, h3⟩))
  exact ⟨c', asks, h1, h2, h3, h⟩
  )


-- ASSUMED: a callee with no link yet is a hypothesis of: s6/comp/$/callee-need/$

end Gen.CalleeNeed
end Link
end Formalization

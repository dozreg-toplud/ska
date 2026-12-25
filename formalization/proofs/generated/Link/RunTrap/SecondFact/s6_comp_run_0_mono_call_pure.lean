import proofs.generated.Link.RunTrap.SecondFact.Common1
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_call_pure

/-
Table `RunTrap`, arm `s6/comp/$/run/$/^0/$@mono-call-pure`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.RunTrap
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/run/$/^0/$@mono-call-pure` knows of the context of its gate. -/
noncomputable abbrev run_trap_mono_call_pure_context : Knowledge := Knowledge.slotP store [true, true, true] «s6/comp/$/run/$/^0/$».row.k

theorem run_trap_mono_call_pure_formula : store.env «s6/comp/$/run/$/^0/$».row.f = formula86 := bell86_formula

theorem run_trap_mono_call_pure_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$/^0/$».row.k x) :
    minkR lib gul t x formula86 = nommG lib gul t x «s6/comp/$/run/$/^0/$».nomm := run_trap_mono_call_pure_formula ▸ «s6/comp/$/run/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+run` in the final-cache form** (generated): the call form, in the
continuation text; the cache `c` and `P c` stand inside (the induction hypotheses of `Formalization.SkaModel.Total.runSM` serve at any cache). -/
theorem «s6/comp/$/run/$/^0@mono-call-pure».link_continuation (lib : Lib) {bat pay sofs  : Noun} (p : Nomm) (q : Nomm) (b : Bell) (key : Option Noun) (laz : Lazy S) (th : Jmp) (goal : CGoalL S) (region : List Nat) (sup : Option Nomm) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) (hjh : slot? 54 pay = some (A 0)) {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop) (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B) (env : ε → CallEnv) (e0 : ε) (W : RunLawsM Le P E env e0) (snd : Nomm → NeedOrd → Bool) (cod : CodeTab) (callm : FinMap Bell Noun) (h_code : slot? 52 pay = some (codeTabNoun cod)) (hcall : slot? 6846 pay = some (FinMap.toNoun (fun x => x) callm)) (hpure : (env e0).pure = fun b => (cod.pure b).getD false) (hcod : (env e0).cod = cod.pure) (hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void) (hring : (env e0).ring = fun b => Ana.Treap.get callm b) (hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v) (hsnd_eq : snd = sndOf cod.nomm) (hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 (Nomm.n2 p q (some (b, key)))) (hsup : ∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) (hmk : ∀ bm ∈ Formalization.Link.meanB (Nomm.n2 p q (some (b, key))), ∃ v, meanKonstC cod bm = some v) (hg : goal = CGoalL.next laz th) (hpc : (cod.pure b).getD false = true) (hne : Lazy.noneEquivalentL laz = true) (ih_p : ∀ (goal : CGoalL S) (region : List Nat) (sup : Option Nomm), ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun), fits store run_trap_mono_call_pure_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → Formalization.SkaModel.Total.runSM (env e0) snd sup p goal region ⟨gg, soft, sofp⟩ = some rs → x_mono = (flag true) → x_nomm = p.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) → (Formalization.SkaModel.Total.SndD cod.nomm 3 p) → (∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) → (∀ bm ∈ Formalization.Link.meanB p, ∃ v, meanKonstC cod bm = some v) → ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop), (∀ c' asks, R c asks c' → P c' → (Grow (fun e => Formalization.SkaModel.Total.runSM (env e) snd sup p goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) → Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86)) (ih_q : ∀ (goal : CGoalL S) (region : List Nat) (sup : Option Nomm), ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun), fits store run_trap_mono_call_pure_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → Formalization.SkaModel.Total.runSM (env e0) snd sup q goal region ⟨gg, soft, sofp⟩ = some rs → x_mono = (flag true) → x_nomm = q.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) → (Formalization.SkaModel.Total.SndD cod.nomm 3 q) → (∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) → (∀ bm ∈ Formalization.Link.meanB q, ∃ v, meanKonstC cod bm = some v) → ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop), (∀ c' asks, R c asks c' → P c' → (Grow (fun e => Formalization.SkaModel.Total.runSM (env e) snd sup q goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) → Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86)) :
    ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun),
      fits store run_trap_mono_call_pure_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → Formalization.SkaModel.Total.runSM (env e0) snd sup (Nomm.n2 p q (some (b, key))) goal region ⟨gg, soft, sofp⟩ = some rs →
      x_mono = (flag true) → x_nomm = (Nomm.n2 p q (some (b, key))).toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) →
      ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
        (∀ c' asks, R c asks c' → P c' → (Grow (fun e => Formalization.SkaModel.Total.runSM (env e) snd sup (Nomm.n2 p q (some (b, key))) goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) →
        Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86) := by
  link_no_info (
  intro gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk
  subst hg
  have hp0 : (env e0).pure b = true := by rw [hpure]; exact hpc
  rw [Formalization.Link.runSM_n2p (env e0) snd sup p q b key laz th region hp0 hne] at he
  exact «s6/comp/$/run/$/^0@both-call-pure».link_continuation lib true p q b key laz th (CGoalL.next laz th) region sup hl2 hl1 hjh R P E B L env e0 W snd (fun e => Formalization.SkaModel.Total.runSM (env e) snd) (W.monoSM snd) (fun _ _ _ _ _ => inferInstance) cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk rfl hpc hne ih_p ih_q gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q (fun c' asks hR hP' hG => hk c' asks hR hP' (Formalization.Link.Grow.stepSMp hne ((congrFun (W.pure_ans L hP hP' hR).1 b).trans hp0) (fun e2 h2 => (congrFun ((W.pure_ans L hP hP' hR).2 e2 h2) b).trans hp0) hG))
  )

end Gen.RunTrap
end Link
end Formalization

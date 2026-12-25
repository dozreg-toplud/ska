import proofs.generated.Link.RunTrap.SecondFact.Common1
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n5_pick
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n5_done
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n5_next

/-
Table `RunTrap`, arm `s6/comp/$/run/$/^0/$@both-n5`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/run/$/^0/$@both-n5` knows of the context of its gate. -/
noncomputable abbrev run_trap_both_n5_context : Knowledge := Knowledge.slotP store [true, true, true] «s6/comp/$/run/$/^0/$».row.k

theorem run_trap_both_n5_formula : store.env «s6/comp/$/run/$/^0/$».row.f = formula86 := bell86_formula

theorem run_trap_both_n5_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$/^0/$».row.k x) :
    minkR lib gul t x formula86 = nommG lib gul t x «s6/comp/$/run/$/^0/$».nomm := run_trap_both_n5_formula ▸ «s6/comp/$/run/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+run` in the final-cache form** (generated): the call form, in the
continuation text; the cache `c` and `P c` stand inside (the induction hypotheses of `Formalization.SkaModel.Total.stepS` serve at any cache). -/
theorem «s6/comp/$/run/$/^0@both-n5».link_continuation (lib : Lib) {bat pay sofs  : Noun} (mono : Bool) (p : Nomm) (q : Nomm) (goal : CGoalL S) (region : List Nat) (sup : Option Nomm) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) (hjh : slot? 54 pay = some (A 0)) {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop) (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B) (env : ε → CallEnv) (e0 : ε) (W : RunLawsM Le P E env e0) (snd : Nomm → NeedOrd → Bool) (RR : ε → Formalization.SkaModel.Total.RunFn) (hRR : ∀ (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (e e' : ε), Le e e' → Formalization.SkaModel.Total.SLe (RR e sup nm goal region) (RR e' sup nm goal region)) (hRRd : ∀ (e : ε) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat), KeepsDropS (RR e sup nm goal region)) (cod : CodeTab) (callm : FinMap Bell Noun) (h_code : slot? 52 pay = some (codeTabNoun cod)) (hcall : slot? 6846 pay = some (FinMap.toNoun (fun x => x) callm)) (hpure : (env e0).pure = fun b => (cod.pure b).getD false) (hcod : (env e0).cod = cod.pure) (hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void) (hring : (env e0).ring = fun b => Ana.Treap.get callm b) (hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v) (hsnd_eq : snd = sndOf cod.nomm) (hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 (Nomm.n5 p q)) (hsup : ∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) (hmk : ∀ bm ∈ Formalization.Link.meanB (Nomm.n5 p q), ∃ v, meanKonstC cod bm = some v) (ih_p : ∀ (goal : CGoalL S) (region : List Nat) (sup : Option Nomm), ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun), fits store run_trap_both_n5_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → RR e0 sup p goal region ⟨gg, soft, sofp⟩ = some rs → x_mono = (flag mono) → x_nomm = p.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) → (Formalization.SkaModel.Total.SndD cod.nomm 3 p) → (∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) → (∀ bm ∈ Formalization.Link.meanB p, ∃ v, meanKonstC cod bm = some v) → ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop), (∀ c' asks, R c asks c' → P c' → (Grow (fun e => RR e sup p goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) → Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86)) (ih_q : ∀ (goal : CGoalL S) (region : List Nat) (sup : Option Nomm), ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun), fits store run_trap_both_n5_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → RR e0 sup q goal region ⟨gg, soft, sofp⟩ = some rs → x_mono = (flag mono) → x_nomm = q.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) → (Formalization.SkaModel.Total.SndD cod.nomm 3 q) → (∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) → (∀ bm ∈ Formalization.Link.meanB q, ∃ v, meanKonstC cod bm = some v) → ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop), (∀ c' asks, R c asks c' → P c' → (Grow (fun e => RR e sup q goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) → Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86)) :
    ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun),
      fits store run_trap_both_n5_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → Formalization.SkaModel.Total.stepS (env e0) snd (RR e0) sup (Nomm.n5 p q) goal region ⟨gg, soft, sofp⟩ = some rs →
      x_mono = (flag mono) → x_nomm = (Nomm.n5 p q).toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) →
      ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
        (∀ c' asks, R c asks c' → P c' → (Grow (fun e => Formalization.SkaModel.Total.stepS (env e) snd (RR e) sup (Nomm.n5 p q) goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) →
        Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86) := by
  link_no_info (
  intro gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk
  rcases goal with ⟨z, o⟩ | _ | ⟨laz, th⟩
  · exact «s6/comp/$/run/$/^0@both-n5-pick».link_continuation lib mono p q z o (CGoalL.pick z o) rfl region sup hl2 hl1 hjh R P E B L env e0 W snd RR hRR hRRd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk ih_p ih_q gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk
  · exact «s6/comp/$/run/$/^0@both-n5-done».link_continuation lib mono p q CGoalL.done rfl region sup hl2 hl1 hjh R P E B L env e0 W snd RR hRR hRRd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk ih_p ih_q gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk
  · exact «s6/comp/$/run/$/^0@both-n5-next».link_continuation lib mono p q laz th (CGoalL.next laz th) rfl region sup hl2 hl1 hjh R P E B L env e0 W snd RR hRR hRRd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk ih_p ih_q gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk
  )

end Gen.RunTrap
end Link
end Formalization

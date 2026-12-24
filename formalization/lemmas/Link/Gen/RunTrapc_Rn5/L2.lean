import lemmas.Link.Gen.RunTrap.L2p12
import lemmas.Link.Drv.RunForm
import lemmas.Total.ShapeRun
import lemmas.Fin.FinEnvDef
import lemmas.Link.GrowSf
import lemmas.RunS.RunKeepsDrop
import lemmas.Total.RetRun
import lemmas.Link.GrowSfM
import lemmas.Run.Model.Ska.SccLoopSoft2
import lemmas.Link.GrowSfK
import lemmas.Link.GrowSfCasA
import lemmas.Link.GrowSfCasB
import lemmas.Link.GrowSfCasC
import lemmas.Link.GrowSfCasA2
import lemmas.Link.RunSMCall
import lemmas.Link.Mold.CoerceGate
import lemmas.Link.GrowSfPg
import lemmas.Link.Gen.RunTrapc_Rn5pick.L2
import lemmas.Link.Gen.RunTrapc_Rn5done.L2
import lemmas.Link.Gen.RunTrapc_Rn5next.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/run/$/^0/$@Rn5` knows of the context of its gate. -/
abbrev run_trap_Rn5_ctxK : K := K.slotP st [true, true, true] «s6/comp/$/run/$/^0/$».row.k

theorem run_trap_Rn5_fol : st.env «s6/comp/$/run/$/^0/$».row.f = fol86 := by kernel_rfl

theorem run_trap_Rn5_run (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : den st «s6/comp/$/run/$/^0/$».row.k x) :
    minkR lib gul t x fol86 = nommG lib gul t x «s6/comp/$/run/$/^0/$».nomm := run_trap_Rn5_fol ▸ «s6/comp/$/run/$/^0/$».run lib gul t hx

l2_timed "s6/comp/$/run/$/^0/$@Rn5" in
/-- **Layer two of the trap `trap` of `+run` in the final-cache form** (generated): the call form, in the
continuation text; the cache `c` and `P c` stand inside (the induction hypotheses of `Formalization.SkaModel.Total.stepS` serve at any cache). -/
theorem «s6/comp/$/run/$/^0@Rn5».l2k (lib : Lib) {bat pay sofs  : Noun} (mono : Bool) (p : Nomm) (q : Nomm) (goal : CGoalL S) (region : List Nat) (sup : Option Nomm) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) (hjh : slot? 54 pay = some (A 0)) {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop) (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B) (env : ε → CallEnv) (e0 : ε) (W : RunLawsM Le P E env e0) (snd : Nomm → NeedOrd → Bool) (RR : ε → Formalization.SkaModel.Total.RunFn) (hRR : ∀ (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (e e' : ε), Le e e' → Formalization.SkaModel.Total.SLe (RR e sup nm goal region) (RR e' sup nm goal region)) (hRRd : ∀ (e : ε) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat), KeepsDropS (RR e sup nm goal region)) (cod : CodeTab) (callm : FinMap Bell Noun) (h_code : slot? 52 pay = some (codeTabNoun cod)) (hcall : slot? 6846 pay = some (FinMap.toNoun (fun x => x) callm)) (hpure : (env e0).pure = fun b => (cod.pure b).getD false) (hcod : (env e0).cod = cod.pure) (hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void) (hring : (env e0).ring = fun b => Ana.Treap.get callm b) (hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v) (hsnd_eq : snd = sndOf cod.nomm) (hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 (Nomm.n5 p q)) (hsup : ∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) (hmk : ∀ bm ∈ Formalization.Link.meanB (Nomm.n5 p q), ∃ v, meanKonstC cod bm = some v) (ih_p : ∀ (goal : CGoalL S) (region : List Nat) (sup : Option Nomm), ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun), den st run_trap_Rn5_ctxK (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → RR e0 sup p goal region ⟨gg, soft, sofp⟩ = some rs → x_mono = (flag mono) → x_nomm = p.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) → (Formalization.SkaModel.Total.SndD cod.nomm 3 p) → (∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) → (∀ bm ∈ Formalization.Link.meanB p, ∃ v, meanKonstC cod bm = some v) → ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop), (∀ c' asks, R c asks c' → P c' → (Grow (fun e => RR e sup p goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) → Q (minkR lib gul tr (C (C fol57 fol86) (C fol87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) fol86)) (ih_q : ∀ (goal : CGoalL S) (region : List Nat) (sup : Option Nomm), ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun), den st run_trap_Rn5_ctxK (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → RR e0 sup q goal region ⟨gg, soft, sofp⟩ = some rs → x_mono = (flag mono) → x_nomm = q.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) → (Formalization.SkaModel.Total.SndD cod.nomm 3 q) → (∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) → (∀ bm ∈ Formalization.Link.meanB q, ∃ v, meanKonstC cod bm = some v) → ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop), (∀ c' asks, R c asks c' → P c' → (Grow (fun e => RR e sup q goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) → Q (minkR lib gul tr (C (C fol57 fol86) (C fol87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) fol86)) :
    ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun),
      den st run_trap_Rn5_ctxK (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → Formalization.SkaModel.Total.stepS (env e0) snd (RR e0) sup (Nomm.n5 p q) goal region ⟨gg, soft, sofp⟩ = some rs →
      x_mono = (flag mono) → x_nomm = (Nomm.n5 p q).toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) →
      ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
        (∀ c' asks, R c asks c' → P c' → (Grow (fun e => Formalization.SkaModel.Total.stepS (env e) snd (RR e) sup (Nomm.n5 p q) goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) →
        Q (minkR lib gul tr (C (C fol57 fol86) (C fol87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) fol86) := by
  intro gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk
  rcases goal with ⟨z, o⟩ | _ | ⟨laz, th⟩
  · exact «s6/comp/$/run/$/^0@Rn5pick».l2k lib mono p q z o (CGoalL.pick z o) rfl region sup hl2 hl1 hjh R P E B L env e0 W snd RR hRR hRRd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk ih_p ih_q gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk
  · exact «s6/comp/$/run/$/^0@Rn5done».l2k lib mono p q CGoalL.done rfl region sup hl2 hl1 hjh R P E B L env e0 W snd RR hRR hRRd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk ih_p ih_q gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk
  · exact «s6/comp/$/run/$/^0@Rn5next».l2k lib mono p q laz th (CGoalL.next laz th) rfl region sup hl2 hl1 hjh R P E B L env e0 W snd RR hRR hRRd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk ih_p ih_q gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk

#print axioms «s6/comp/$/run/$/^0@Rn5».l2k

end Gen.RunTrap
end Link
end Formalization

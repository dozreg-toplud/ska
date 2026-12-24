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
import lemmas.Link.Gen.RunTrapc_Mn0.L2
import lemmas.Link.Gen.RunTrapc_Mn7.L2
import lemmas.Link.Gen.RunTrapc_Mcons.L2
import lemmas.Link.Gen.RunTrapc_Mn10.L2
import lemmas.Link.Gen.RunTrapc_Mn11d.L2
import lemmas.Link.Gen.RunTrapc_Mn12.L2
import lemmas.Link.Gen.RunTrapc_Mn4.L2
import lemmas.Link.Gen.RunTrapc_Mn1.L2
import lemmas.Link.Gen.RunTrapc_Mn11s.L2
import lemmas.Link.Gen.RunTrapc_Mn6.L2
import lemmas.Link.Gen.RunTrapc_Mn3.L2
import lemmas.Link.Gen.RunTrapc_Mn5.L2
import lemmas.Link.Gen.RunTrapc_Mn2i.L2
import lemmas.Link.Gen.RunTrapc_Mmeank.L2
import lemmas.Link.Gen.RunTrapc_Mmeand.L2
import lemmas.Link.Gen.RunTrapc_Mn2d.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s6/comp/$/run/$/^0/$@MT` knows of the context of its gate. -/
abbrev run_trap_MT_ctxK : K := K.slotP st [true, true, true] «s6/comp/$/run/$/^0/$».row.k

theorem run_trap_MT_fol : st.env «s6/comp/$/run/$/^0/$».row.f = fol86 := by kernel_rfl

theorem run_trap_MT_run (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : den st «s6/comp/$/run/$/^0/$».row.k x) :
    minkR lib gul t x fol86 = nommG lib gul t x «s6/comp/$/run/$/^0/$».nomm := run_trap_MT_fol ▸ «s6/comp/$/run/$/^0/$».run lib gul t hx

l2_timed "s6/comp/$/run/$/^0/$@MT" in
/-- **Layer two of the trap `trap` of `+run` in the final-cache form** (generated): the call form, in the
continuation text; the cache `c` and `P c` stand inside (the induction hypotheses of `Formalization.SkaModel.Total.runSM` serve at any cache). -/
theorem «s6/comp/$/run/$/^0@MT».l2k (lib : Lib) {bat pay sofs  : Noun} (nomm : Nomm) (goal : CGoalL S) (region : List Nat) (sup : Option Nomm) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) (hjh : slot? 54 pay = some (A 0)) (hlib : slot? 255 pay = some Pill.lib) {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop) (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B) (env : ε → CallEnv) (e0 : ε) (W : RunLawsM Le P E env e0) (snd : Nomm → NeedOrd → Bool) (cod : CodeTab) (callm : FinMap Bell Noun) (h_code : slot? 52 pay = some (codeTabNoun cod)) (hcall : slot? 6846 pay = some (FinMap.toNoun (fun x => x) callm)) (hpure : (env e0).pure = fun b => (cod.pure b).getD false) (hcod : (env e0).cod = cod.pure) (hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void) (hring : (env e0).ring = fun b => Ana.Treap.get callm b) (hcr : ∀ (bc : Bell) (u : Noun), Ana.Treap.get callm bc = some u → (ringOfNoun u).toNoun = u) (hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v) (hsnd_eq : snd = sndOf cod.nomm) (hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 nomm) (hsup : ∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s) (hmk : ∀ bm ∈ Formalization.Link.meanB nomm, ∃ v, meanKonstC cod bm = some v) (BS : Bell → Prop) (hin : ∀ bi ∈ Formalization.SkaModel.Total.infoB nomm, BS bi) (hcn : ∀ (b : Bell) (g1 : Gen TMk) (soft1 : TMk SoftCall) (sofp1 : TMk SoftPart) (c1 : CacheX) (nd : NeedOrd), BS b → g1.drop = false → P c1 → (env e0).need b = some nd → ArmGrow R P E B (readM fun e => (env e).need b) (⟨g1, soft1, sofp1⟩ : GenSf (TreapMap Hoon.mugF)) c1 (nd, ⟨g1, soft1, sofp1⟩) (fun c' => ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C fol5 (C b.toNoun (C bat (C (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c1) sofs) pay)))) fol5 = some (Tone.zero (C nd.toNoun (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c') sofs))))) :
    ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region x_sup : Noun),
      den st run_trap_MT_ctxK (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → Formalization.SkaModel.Total.runSM (env e0) snd sup nomm goal region ⟨gg, soft, sofp⟩ = some rs →
      x_mono = (flag true) → x_nomm = nomm.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → x_sup = (unitNoun Nomm.toNoun sup) →
      ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
        (∀ c' asks, R c asks c' → P c' → (Grow (fun e => Formalization.SkaModel.Total.runSM (env e) snd sup nomm goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) →
        Q (minkR lib gul tr (C (C fol57 fol86) (C fol87 (C (C x_mono (C x_nomm (C x_goal (C x_region x_sup)))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) fol86) := by
  induction nomm generalizing goal region sup with
  | cons p q ihx_p ihx_q => exact «s6/comp/$/run/$/^0@Mcons».l2k lib p q goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n0 ax => exact «s6/comp/$/run/$/^0@Mn0».l2k lib ax goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk
  | n1 k => exact «s6/comp/$/run/$/^0@Mn1».l2k lib k goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk
  | n2 p q info ihx_p ihx_q =>
    cases info with
    | none => exact «s6/comp/$/run/$/^0@Mn2i».l2k lib p q goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
    | some bk =>
      obtain ⟨b, key⟩ := bk
      exact «s6/comp/$/run/$/^0@Mn2d».l2k lib p q b key goal region sup hl2 hl1 hjh hlib R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hcr hkonst hsnd_eq hsnd hsup hmk BS hcn (hin b (by simp [Formalization.SkaModel.Total.infoB])) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n3 p ihx_p => exact «s6/comp/$/run/$/^0@Mn3».l2k lib p goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n4 p ihx_p => exact «s6/comp/$/run/$/^0@Mn4».l2k lib p goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n5 p q ihx_p ihx_q => exact «s6/comp/$/run/$/^0@Mn5».l2k lib p q goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n6 p q r ihx_p ihx_q ihx_r => exact «s6/comp/$/run/$/^0@Mn6».l2k lib p q r goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_r goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n7 p q ihx_p ihx_q => exact «s6/comp/$/run/$/^0@Mn7».l2k lib p q goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n10 a v q ihx_v ihx_q => exact «s6/comp/$/run/$/^0@Mn10».l2k lib a v q goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_v goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n11s tag q body ihx_q => exact «s6/comp/$/run/$/^0@Mn11s».l2k lib tag q body goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n11d tag h q body ihx_h ihx_q => exact «s6/comp/$/run/$/^0@Mn11d».l2k lib tag h q body goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_h goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | n12 p q ihx_p ihx_q => exact «s6/comp/$/run/$/^0@Mn12».l2k lib p q goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
  | mean p b q body k ihx_p ihx_q =>
    obtain ⟨v, hv⟩ := hmk b (by simp [Formalization.Link.meanB])
    cases v with
    | some n => exact «s6/comp/$/run/$/^0@Mmeank».l2k lib p b q body k n goal region sup hl2 hl1 hjh hlib R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk hv (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4)
    | none =>
      intro gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk
      have hk0 : meanKonst (env e0) b = Option.none := hkonst b _ hv
      rw [Formalization.Link.runSM_meanD' (env e0) snd sup p q b body k hk0 goal region] at he
      exact «s6/comp/$/run/$/^0@Mmeand».l2k lib p b q body k (Nomm.n11d Tag.mean p q body) goal region sup hl2 hl1 hjh hlib R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hsup hmk hv rfl (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => «s6/comp/$/run/$/^0@Mn11d».l2k lib Tag.mean p q body goal region sup hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq p0 p1 p2 (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_p goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) (fun goal region sup g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4 p0 p1 p2 => ihx_q goal region sup p0 p1 p2 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 x4 h1 h2 h3 h4 y0 y1 y2 y3 y4) gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q (fun c' asks hR hP' hG => hk c' asks hR hP' (Formalization.Link.Grow.stepSMd (W.meanKonst_ans L hP hP' hR hk0).1 (W.meanKonst_ans L hP hP' hR hk0).2 hG))

#print axioms «s6/comp/$/run/$/^0@MT».l2k

end Gen.RunTrap
end Link
end Formalization

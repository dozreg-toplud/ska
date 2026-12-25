import proofs.generated.Link.RunTrap.SecondFact.Common1
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_n0
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_n7
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_cons
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_n10
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_hint_dynamic
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_n12
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_n4
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_n1
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_hint_static
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_n6
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_n3
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_n5
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_call_indirect
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_mean_const
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_mean_open
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_mono_call

/-
Table `RunTrap`, arm `s6/comp/$/run/$/^0/$@mono-trap`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/run/$/^0/$@mono-trap` knows of the context of its gate. -/
noncomputable abbrev run_trap_mono_trap_context : Knowledge := Knowledge.slotP store [true, true, true] «s6/comp/$/run/$/^0/$».row.k

theorem run_trap_mono_trap_formula : store.env «s6/comp/$/run/$/^0/$».row.f = formula86 := bell86_formula

theorem run_trap_mono_trap_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$/^0/$».row.k x) :
    minkR lib gul t x formula86 = nommG lib gul t x «s6/comp/$/run/$/^0/$».nomm := run_trap_mono_trap_formula ▸ «s6/comp/$/run/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+run` in the final-cache form** (generated): the call form, in the
continuation text; the cache `c` and `P c` stand inside (the induction hypotheses of `Formalization.SkaModel.Total.runSM` serve at any cache). -/
theorem «s6/comp/$/run/$/^0@mono-trap».link_continuation (lib : Lib) {bat pay sofs  : Noun} (nomm : Nomm) (goal : CGoalL S) (region : List Nat) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) (hjh : slot? 54 pay = some (A 0)) (hlib : slot? 255 pay = some Pill.lib) {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop) (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B) (env : ε → CallEnv) (e0 : ε) (W : RunLawsM Le P E env e0) (snd : Nomm → NeedOrd → Bool) (cod : CodeTab) (callm : FinMap Bell Noun) (h_code : slot? 52 pay = some (codeTabNoun cod)) (hcall : slot? 6846 pay = some (FinMap.toNoun (fun x => x) callm)) (hpure : (env e0).pure = fun b => (cod.pure b).getD false) (hcod : (env e0).cod = cod.pure) (hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void) (hring : (env e0).ring = fun b => Ana.Treap.get callm b) (hcr : ∀ (bc : Bell) (u : Noun), Ana.Treap.get callm bc = some u → (ringOfNoun u).toNoun = u) (hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v) (hsnd_eq : snd = sndOf cod.nomm) (hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 nomm) (hmk : ∀ bm ∈ Formalization.Link.meanB nomm, ∃ v, meanKonstC cod bm = some v) (BS : Bell → Prop) (hin : ∀ bi ∈ Formalization.SkaModel.Total.infoB nomm, BS bi) (hcn : ∀ (b : Bell) (g1 : Gen TMk) (soft1 : TMk SoftCall) (sofp1 : TMk SoftPart) (c1 : CacheX) (nd : NeedOrd), BS b → g1.drop = false → P c1 → (env e0).need b = some nd → ArmGrow R P E B (readM fun e => (env e).need b) (⟨g1, soft1, sofp1⟩ : GenSf (TreapMap Hoon.mugF)) c1 (nd, ⟨g1, soft1, sofp1⟩) (fun c' => ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C b.toNoun (C bat (C (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c1) sofs) pay)))) formula5 = some (Tone.zero (C nd.toNoun (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c') sofs))))) :
    ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region : Noun),
      fits store run_trap_mono_trap_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → Formalization.SkaModel.Total.runSM (env e0) snd nomm goal region ⟨gg, soft, sofp⟩ = some rs →
      x_mono = (flag true) → x_nomm = nomm.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) →
      ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
        (∀ c' asks, R c asks c' → P c' → (Grow (fun e => Formalization.SkaModel.Total.runSM (env e) snd nomm goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) →
        Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal x_region))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86) := by
  link_no_info (
  induction nomm generalizing goal region with
  | cons p q ihx_p ihx_q => exact «s6/comp/$/run/$/^0@mono-cons».link_continuation lib p q goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n0 ax => exact «s6/comp/$/run/$/^0@mono-n0».link_continuation lib ax goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk
  | n1 k => exact «s6/comp/$/run/$/^0@mono-n1».link_continuation lib k goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk
  | n2 p q info ihx_p ihx_q =>
    cases info with
    | none => exact «s6/comp/$/run/$/^0@mono-call-indirect».link_continuation lib p q goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
    | some bk =>
      obtain ⟨b, key, sk⟩ := bk
      exact «s6/comp/$/run/$/^0@mono-call».link_continuation lib p q b key sk goal region hl2 hl1 hjh hlib R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hcr hkonst hsnd_eq hsnd hmk BS hcn (hin b (by simp [Formalization.SkaModel.Total.infoB])) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n3 p ihx_p => exact «s6/comp/$/run/$/^0@mono-n3».link_continuation lib p goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n4 p ihx_p => exact «s6/comp/$/run/$/^0@mono-n4».link_continuation lib p goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n5 p q ihx_p ihx_q => exact «s6/comp/$/run/$/^0@mono-n5».link_continuation lib p q goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n6 p q r ihx_p ihx_q ihx_r => exact «s6/comp/$/run/$/^0@mono-n6».link_continuation lib p q r goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_r goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n7 p q ihx_p ihx_q => exact «s6/comp/$/run/$/^0@mono-n7».link_continuation lib p q goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n10 a v q ihx_v ihx_q => exact «s6/comp/$/run/$/^0@mono-n10».link_continuation lib a v q goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_v goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n11s tag q body ihx_q => exact «s6/comp/$/run/$/^0@mono-hint-static».link_continuation lib tag q body goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n11d tag h q body ihx_h ihx_q => exact «s6/comp/$/run/$/^0@mono-hint-dynamic».link_continuation lib tag h q body goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_h goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | n12 p q ihx_p ihx_q => exact «s6/comp/$/run/$/^0@mono-n12».link_continuation lib p q goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
  | mean p b q body k ihx_p ihx_q =>
    obtain ⟨v, hv⟩ := hmk b (by simp [Formalization.Link.meanB])
    cases v with
    | some n => exact «s6/comp/$/run/$/^0@mono-mean-const».link_continuation lib p b q body k n goal region hl2 hl1 hjh hlib R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk hv (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3)
    | none =>
      intro gg soft sofp c rs x_mono x_nomm x_goal x_region hctx hrun hP he hx_mono hx_nomm hx_goal hx_region gul tr Q hk
      have hk0 : meanKonst (env e0) b = Option.none := hkonst b _ hv
      rw [Formalization.Link.runSM_meanD' (env e0) snd p q b body k hk0 goal region] at he
      exact «s6/comp/$/run/$/^0@mono-mean-open».link_continuation lib p b q body k (Nomm.n11d Tag.mean p q body) goal region hl2 hl1 hjh hlib R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq hsnd hmk hv rfl (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => «s6/comp/$/run/$/^0@mono-hint-dynamic».link_continuation lib Tag.mean p q body goal region hl2 hl1 hjh R P E B L env e0 W snd cod callm h_code hcall hpure hcod hless hring hkonst hsnd_eq p0 p1 (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_p goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) (fun goal region g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3 p0 p1 => ihx_q goal region p0 p1 (fun b_ hb_ => hin b_ (by simp [Formalization.SkaModel.Total.infoB, hb_])) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) g_ so_ sp_ c_ rs_ x0 x1 x2 x3 h1 h2 h3 h4 y0 y1 y2 y3) gg soft sofp c rs x_mono x_nomm x_goal x_region hctx hrun hP he hx_mono hx_nomm hx_goal hx_region gul tr Q (fun c' asks hR hP' hG => hk c' asks hR hP' (Formalization.Link.Grow.stepSMd (W.meanKonst_ans L hP hP' hR hk0).1 (W.meanKonst_ans L hP hP' hR hk0).2 hG))
  )

end Gen.RunTrap
end Link
end Formalization

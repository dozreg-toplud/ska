import proofs.generated.Link.RunTrap.SecondFact.Common1
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_nary_mean_const
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_nary_mean_open

/-
Table `RunTrap`, arm `s6/comp/$/run/$/^0/$@nary-mean`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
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

/-- What the bell of `s6/comp/$/run/$/^0/$@nary-mean` knows of the context of its gate. -/
noncomputable abbrev run_trap_nary_mean_context : Knowledge := Knowledge.slotP store [true, true, true] «s6/comp/$/run/$/^0/$».row.k

theorem run_trap_nary_mean_formula : store.env «s6/comp/$/run/$/^0/$».row.f = formula86 := bell86_formula

theorem run_trap_nary_mean_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$/^0/$».row.k x) :
    minkR lib gul t x formula86 = nommG lib gul t x «s6/comp/$/run/$/^0/$».nomm := run_trap_nary_mean_formula ▸ «s6/comp/$/run/$/^0/$».runs_nomm lib gul t hx

/-- **The second fact of the trap `trap` of `+run` in the final-cache form** (generated): the call form, in the
continuation text; the cache `c` and `P c` stand inside (the induction hypotheses of `runLCS2` serve at any cache). -/
theorem «s6/comp/$/run/$/^0@nary-mean».link_continuation (lib : Lib) {bat pay sofs  : Noun} (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (goal : CGoalL S) (region : List Nat) (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) (hjh : slot? 54 pay = some (A 0)) (hlib : slot? 255 pay = some Pill.lib) {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop) (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B) (env : ε → CallEnv) (e0 : ε) (W : RunLaws Le P E env e0) (snd : Nomm → NeedOrd → Bool) (cod : CodeTab) (callm : FinMap Bell Noun) (h_code : slot? 52 pay = some (codeTabNoun cod)) (hcall : slot? 6846 pay = some (FinMap.toNoun (fun x => x) callm)) (hpure : (env e0).pure = fun b => (cod.pure b).getD false) (hcod : (env e0).cod = cod.pure) (hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void) (hring : (env e0).ring = fun b => Ana.Treap.get callm b) (hcr : ∀ (bc : Bell) (u : Noun), Ana.Treap.get callm bc = some u → (ringOfNoun u).toNoun = u) (hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v) (hsnd_eq : snd = sndOf cod.nomm) (hsur : ∀ (c1 : CacheX) (b : Bell) (nd : NeedOrd), P c1 → (env (E c1)).need b = some nd → (env e0).need b = some nd → calleeSureX c1 b = (env e0).sure b) (hsof : ∀ e m p q b nd, (env e).sof m p q b nd = SkaModel.RunSpec.Drv.sofTestS (env e).cod (env e).sure m p q b nd) (hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 (Nomm.mean p b q body k)) (hmk : ∀ bm ∈ Formalization.Link.meanB (Nomm.mean p b q body k), ∃ v, meanKonstC cod bm = some v) (hcn : ∀ (b : Bell) (g1 : Gen TMk) (soft1 : TMk SoftCall) (sofp1 : TMk SoftPart) (c1 : CacheX) (nd : NeedOrd), g1.drop = false → P c1 → (env e0).need b = some nd → ArmGrow R P E B (readM fun e => (env e).need b) (⟨g1, soft1, sofp1⟩ : GenSf (TreapMap Hoon.mugF)) c1 (nd, ⟨g1, soft1, sofp1⟩) (fun c' => ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula5 (C b.toNoun (C bat (C (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c1) sofs) pay)))) formula5 = some (Tone.zero (C nd.toNoun (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c') sofs))))) (ih_p : ∀ (goal : CGoalL S) (region : List Nat), ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region : Noun), fits store run_trap_nary_mean_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → runLCS2 (Map := TreapMap Hoon.mugF) (env e0) snd p goal region ⟨gg, soft, sofp⟩ = some rs → x_mono = (flag false) → x_nomm = p.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → (Formalization.SkaModel.Total.SndD cod.nomm 3 p) → (∀ bm ∈ Formalization.Link.meanB p, ∃ v, meanKonstC cod bm = some v) → ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop), (∀ c' asks, R c asks c' → P c' → (Grow (fun e => runLCS2 (Map := TreapMap Hoon.mugF) (env e) snd p goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) → Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal x_region))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86)) (ih_q : ∀ (goal : CGoalL S) (region : List Nat), ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region : Noun), fits store run_trap_nary_mean_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → runLCS2 (Map := TreapMap Hoon.mugF) (env e0) snd q goal region ⟨gg, soft, sofp⟩ = some rs → x_mono = (flag false) → x_nomm = q.toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) → (Formalization.SkaModel.Total.SndD cod.nomm 3 q) → (∀ bm ∈ Formalization.Link.meanB q, ∃ v, meanKonstC cod bm = some v) → ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop), (∀ c' asks, R c asks c' → P c' → (Grow (fun e => runLCS2 (Map := TreapMap Hoon.mugF) (env e) snd q goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) → Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal x_region))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86)) :
    ∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (c : CacheX) (rs : (NextL S) × GenSf (TreapMap Hoon.mugF)) (x_mono x_nomm x_goal x_region : Noun),
      fits store run_trap_nary_mean_context (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay)) → gg.drop = false → P c → runLCS2 (Map := TreapMap Hoon.mugF) (env e0) snd (Nomm.mean p b q body k) goal region ⟨gg, soft, sofp⟩ = some rs →
      x_mono = (flag false) → x_nomm = (Nomm.mean p b q body k).toNoun → x_goal = (goalNoun goal) → x_region = (listNoun A region) →
      ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
        (∀ c' asks, R c asks c' → P c' → (Grow (fun e => runLCS2 (Map := TreapMap Hoon.mugF) (env e) snd (Nomm.mean p b q body k) goal region) ⟨gg, soft, sofp⟩ (E c') (B asks c') rs) → Q (some (Tone.zero (C (nextNoun rs.1) (genNoun rs.2.g (C (Frame.cacheNoun c') (C (HoonMap.toNoun softCallNoun rs.2.soft) (C (HoonMap.toNoun softPartNoun rs.2.sofp) sofs)))))))) →
        Q (minkR lib gul tr (C (C formula57 formula86) (C formula87 (C (C x_mono (C x_nomm (C x_goal x_region))) (C bat (C (genNoun gg (C (Frame.cacheNoun c) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) sofs)))) pay))))) formula86) := by
  link_no_info (
  obtain ⟨v, hv⟩ := hmk b (by simp [Formalization.Link.meanB])
  rcases v with _ | n
  · exact «s6/comp/$/run/$/^0@nary-mean-open».link_continuation lib (p := p) (b := b) (q := q) (body := body) (k := k) (goal := goal) (region := region) (hl2 := hl2) (hl1 := hl1) (hjh := hjh) (hlib := hlib) (R := R) (P := P) (E := E) (B := B) (L := L) (env := env) (e0 := e0) (W := W) (snd := snd) (cod := cod) (callm := callm) (h_code := h_code) (hcall := hcall) (hpure := hpure) (hcod := hcod) (hless := hless) (hring := hring) (hcr := hcr) (hkonst := hkonst) (hsnd_eq := hsnd_eq) (hsur := hsur) (hsof := hsof) (hsnd := hsnd) (hmk := hmk) (hcn := hcn) (hkd := hv) ih_p ih_q
  · exact «s6/comp/$/run/$/^0@nary-mean-const».link_continuation lib (p := p) (b := b) (q := q) (body := body) (k := k) (n := n) (goal := goal) (region := region) (hl2 := hl2) (hl1 := hl1) (hjh := hjh) (hlib := hlib) (R := R) (P := P) (E := E) (B := B) (L := L) (env := env) (e0 := e0) (W := W) (snd := snd) (cod := cod) (callm := callm) (h_code := h_code) (hcall := hcall) (hpure := hpure) (hcod := hcod) (hless := hless) (hring := hring) (hcr := hcr) (hkonst := hkonst) (hsnd_eq := hsnd_eq) (hsur := hsur) (hsof := hsof) (hsnd := hsnd) (hmk := hmk) (hkc := hv) ih_p ih_q
  )

end Gen.RunTrap
end Link
end Formalization

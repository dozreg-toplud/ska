import lemmas.Compiler.CompSccOfDec
import lemmas.Compiler.CompSccLoopSoftOk

/-! # A one-bell callee at the soft model (README Gaps 21.22, LEDGER 10 row 7)

`+compile-scc-in` on an SCC `[b ~ ~]` whose bell does not call itself is the final pass alone
(`done` of line 3473: `csi_to_final`).  At the soft model (`runLCS2`, `finishLFCS2`: hints, direct
calls, soft calls) that pass is the `%done` gate `mem_gate_done_RS2` under the threaded run link.

* **`csi_gate_one_soft`**: the pill's gate on `[b ~ ~]` is `finishLFCS2` of the nomm `+inlined`
  returns, put at `b` in the `nary.cache` the run leaves, with `sure.cache` updated;
* `OneRunS`: what the pill link of such a compile still takes, at one miss rest: the gate
  `+inlined` (track A; proved for `pure` and `indPure` nomms only) and the threaded run link
  `CompRunAtXTS (runLCS2 ..)` (track K) with what it keeps (`QK`: the cache after the run agrees
  with `env` with `b` in progress, extends the miss rest, keeps `RKD`, and `b` is still missing);
* **`calleeCompiled_oneS`**: `CalleeCompiledP` of the callee from `OneRunS` and the model's facts
  (the shape of `calleeCompiled_oneKD` at the soft model; the end is `calleeOne_putD`, shared). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The members of `[k ~ ~]`. -/
theorem tapList_setOne (k : Noun) : tapList (setOne k) = [k] := by simp [setOne, tapList]

/-- **`+compile-scc-in` on a one-bell SCC with no self call, at the soft model**: the cache test
fails (`hnary`), `done` holds (`csi_to_final`), and `final` slams `member` on `%done` once
(`mem_gate_done_RS2` at an empty `map-local`: `+inlined` `hinl`, the run `hrunN` at the rest `x1`
whose cache is `[C1 C2 C3 C4 SURE]`, `+shape-collapse` `hsc`, the gate `finish` `hfin2`), then puts
the straight at `b` in `C1` (`+uni:by` of the one entry). -/
theorem csi_gate_one_soft (cape : Cape) (DATA FOL CODE JETS CALLS JH NARY CR : Noun)
    (hnary : getF mugF (C (C cape.toNoun DATA) FOL) NARY = some (A 0))
    (hcalls : NoSelfCall (C (C cape.toNoun DATA) FOL) CALLS)
    (nm : Nomm) (CA1 : Noun)
    (hinl : nock (C inlBody (C (C (C (C cape.toNoun DATA) FOL) (C (C CODE (C JETS CALLS)) (C JH (C NARY CR)))) compK))
      inlBody = some (C nm.toNoun CA1))
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nex : NextL CSet) (g1 : GenSf (TreapMap mugF))
    (hrunL : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1))
    (x1 : GenRest)
    (hrunN : nock (crSubj (A 1) nm.toNoun (C (A 0x656e6f64) (A 0)) (A 0) (A 0)
        (compCore genEntry (cuRest CA1) (memDCtx (setOne (C (C cape.toNoun DATA) FOL)) (C CODE (C JETS CALLS)) JH
          (A 0) (A 0) (C (C cape.toNoun DATA) FOL)))) crDol
      = some (C nex.goal.toNoun (genNoun g1.g x1)))
    (C1 C2 C3 C4 SURE : Noun) (hx1 : x1.cache = cacheN C1 C2 C3 C4 SURE) (hs1 : x1.soft = softMapNoun g1.soft)
    (ord : NeedOrd) (hsc : nock (C scBody (C (C nex.laz.toNoun cape.toNoun) compK)) scBody = some ord.toNoun)
    (hargs : nex.th.args = []) (nedF : Need) (g2 : Gen (TreapMap mugF))
    (hnoar : needOrdAllocRegs ord g1.g = some (nedF, g2))
    (hfin2 : FinGateS2 env snd (memDCtx (setOne (C (C cape.toNoun DATA) FOL)) (C CODE (C JETS CALLS)) JH (A 0) (A 0)
      (C (C cape.toNoun DATA) FOL)))
    (hfinP : ∀ np : NeedOrd, FinGateS2 env snd (memDCtx (setOne (C (C cape.toNoun DATA) FOL)) (C CODE (C JETS CALLS))
      JH (A 0) (A 0) (C (C cape.toNoun DATA) FOL)) (some ((⟨Sock.mk cape DATA, FOL⟩ : Bell), np)))
    (sur : NeedOrd) (hsur : sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur)
    (hwas : getF mugF (C (C cape.toNoun DATA) FOL) SURE = some (A 0)) (hmap : IsMap mugF C1)
    (SURE' : Noun) (hput : putF mugF (C (C cape.toNoun DATA) FOL) sur.toNoun SURE = some SURE') :
    nock (C csiBody (C (csiSam (setOne (C (C cape.toNoun DATA) FOL)) (C CODE (C JETS CALLS)) JH (C NARY CR)) compK))
        csiBody
      = (finishLFCS2 (S := CSet) (Map := TreapMap mugF) env snd TreapMap.tap nm ord cape
          (fun n => bakeNeed n (Sock.mk cape DATA))).bind fun st =>
          (putF mugF (C (C cape.toNoun DATA) FOL) st.toNoun C1).map fun NARYU =>
            C (C (C (C (C cape.toNoun DATA) FOL) st.toNoun) (C (A 0) (A 0))) (cacheN NARYU C2 C3 C4 SURE') := by
  rw [csi_to_final _ _ _ _ _ _ hnary (csi_kids_noself _ CODE JETS CALLS JH _ hcalls) (ju_has_kids _)]
  have hput' : putF mugF (C (C cape.toNoun DATA) FOL) (memSurKN false (A 0) sur.toNoun) SURE = some SURE' := by
    simpa [memSurKN] using hput
  have hm := (mem_gate_done_RS2 cape DATA FOL false (A 0) (C NARY CR) (A 0) (kidsOne (C (C cape.toNoun DATA) FOL))
    (A 0) csiBody (setOne (C (C cape.toNoun DATA) FOL)) CODE (C JETS CALLS) JH (C NARY CR) nm CA1 hinl env snd nex
    g1 hrunL x1 hrunN C1 C2 C3 C4 SURE hx1 hs1 ord hsc hargs nedF g2 hnoar hfin2 hfinP sur hsur (A 0) SURE'
    hwas (Or.inl rfl) hput' IsMap.nil).1 (by simp [getF])
  cases e : finishLFCS2 (S := CSet) (Map := TreapMap mugF) env snd TreapMap.tap nm ord cape
      (fun n => bakeNeed n (Sock.mk cape DATA)) with
  | none =>
    rw [e, Option.bind_none] at hm
    exact csi_final_one_none _ _ _ _ _ _ _ _ hm
  | some st =>
    rw [e, Option.bind_some] at hm
    have hp0 : putF mugF (C (C cape.toNoun DATA) FOL) st.toNoun (A 0)
        = some (C (C (C (C cape.toNoun DATA) FOL) st.toNoun) (C (A 0) (A 0))) := by simp [putF]
    rw [hp0, Option.map_some] at hm
    obtain ⟨NARYU, hp, -, -⟩ := putF_spec mugF C1 (C (C cape.toNoun DATA) FOL) st.toNoun hmap
    have hu := uni_by_one (mug := mugF) layer2 gorIn_morIn_layer2 C1 (C (C cape.toNoun DATA) FOL) st.toNoun hmap
    rw [hp] at hu
    have hf := csi_final_one (C (C cape.toNoun DATA) FOL) (A 0) (C NARY CR) (A 0)
      (kidsOne (C (C cape.toNoun DATA) FOL)) (C CODE (C JETS CALLS)) JH (C NARY CR) _ _ C1 (C C2 (C C3 (C C4 SURE')))
      NARYU hm hu
    rw [hf]
    simp [hp, cacheN]

/-- **What the pill link of a one-bell soft compile still takes** at the bells in progress `P`,
`Pf`: at every miss rest `x` (it agrees with `env`, has `RKD`, and `b` is missing in its
`nary.cache`), the gate `+inlined` returns the nomm `nm` and a cache `CA1` (track A: proved for
`pure` and `indPure` nomms), and the threaded run link of `runLCS2` (track K: `CompRunAtXTS`, no
hint case yet) holds from the entry state on `CA1`, at a pair `X`, `Y` such that every rest `Y`
relates to the start has a cache `[C1 C2 SC0 C4 SURE]` with `QK` (it agrees with `env` with `b` in
progress, extends `x`, keeps `RKD`, `b` still missing in `nary`) and `b` missing in `sure`.  This
is the conjunct of `MemDoneCallS2` for the loop, at `S = [b ~ ~]` and the empty state. -/
def OneRunS (env : CallEnv) {μ : Type} [NestKind μ] (SC0 : Noun) (MO0 : μ) (CODE JETS CALLS JH : Noun) (inl : Noun → Option Nomm) (b : Bell) (nm : Nomm)
    (envb : CallEnv) (snd : Nomm → NeedOrd → Bool) (P Pf : Noun → Prop) : Prop :=
  ∀ (x : GenRest) (NR CR : Noun), AgreeIP env P x → RKD SC0 MO0 inl Pf x → x.cache = C NR CR →
    getF mugF b.toNoun NR = some (A 0) →
    ∃ CA1, nock (C inlBody (C (C b.toNoun (C (C CODE (C JETS CALLS)) (C JH (C NR CR)))) compK)) inlBody
        = some (C nm.toNoun CA1) ∧
    ∃ (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop),
      CompRunAtXTS (runLCS2 envb snd Option.none)
        (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun) X Y nm CGoalL.done []
        (GenSf.ofGen genEntry) ∧
      X (cuRest CA1) (A 1) (A 0) ∧
      ∀ x1, Y (cuRest CA1) x1 → ∃ C1 C2 C4 SURE, x1.cache = cacheN C1 C2 SC0 C4 SURE ∧
        QK env (RKD SC0 MO0 inl Pf) P (setOne b.toNoun) x (cacheN C1 C2 SC0 C4 SURE) ∧
        getF mugF b.toNoun SURE = some (A 0)

/-- **`CalleeCompiledP` of a one-bell callee at the soft model** (the shape of
`calleeCompiled_oneKD`): the model's facts of the callee's compile (the run `runLCS2` on its own
`envb`, `+shape-collapse`, the registers, `+sure-of`, the straight `st` of `finishLFCS2`), `env`
reading `st`'s need and the sure need at `b`, the rings of `envb` those of `call.cole` (`hring`,
`hcs`, `hcole`: the gate `finish` is then `finGateS2_of`), and `OneRunS`.  Track K29: at any kind
(`NestKind`); `hW` is the kind's leaf for the one pair the compile puts (`KindLeafAt`). -/
theorem calleeCompiled_oneS {μ : Type} [NestKind μ] {ctx CODE JETS CALLS JH SC0 : Noun} {MO0 : μ} (h7 : slot? 7 ctx = some compK)
    (hl : slot? 26 ctx = some (C CODE (C JETS CALLS))) (hj : slot? 54 ctx = some JH)
    (h107 : slot? 107 ctx = some CALLS) (env envb : CallEnv) (snd : Nomm → NeedOrd → Bool) (cape : Cape)
    (DATA FOL : Noun) (nm : Nomm) (fuel : Nat) (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)) (ord : NeedOrd)
    (nedF : Need) (g2 : Gen (TreapMap mugF)) (sur : NeedOrd) (st : Straight (TreapMap mugF))
    (inl : Noun → Option Nomm)
    (hsc : getF mugF (C (C cape.toNoun DATA) FOL) SC0 = some (C (A 0) (setOne (C (C cape.toNoun DATA) FOL))))
    (hcalls : NoSelfCall (C (C cape.toNoun DATA) FOL) CALLS)
    (hrunL : runLCS2 envb snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1))
    (hcol : shapeCol fuel nex.laz cape = some ord) (hargs : nex.th.args = [])
    (hnoar : needOrdAllocRegs ord g1.g = some (nedF, g2))
    (hsur : sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur)
    (hfin : finishLFCS2 (S := CSet) (Map := TreapMap mugF) envb snd TreapMap.tap nm ord cape
      (fun n => bakeNeed n (Sock.mk cape DATA)) = some st)
    (hneed : env.need ⟨Sock.mk cape DATA, FOL⟩ = some st.need) (hsure : env.sure ⟨Sock.mk cape DATA, FOL⟩ = sur)
    (hring : ∀ c, RinOk (envb.ring c)) (COLE : Noun) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (P Pf : Noun → Prop) (hPfb : ¬ Pf (C (C cape.toNoun DATA) FOL))
    (hlink : OneRunS env SC0 MO0 CODE JETS CALLS JH inl ⟨Sock.mk cape DATA, FOL⟩ nm envb snd P Pf)
    (hW : ∀ x NR CR, LoopRest env (RKD SC0 MO0 inl Pf) P (setOne (C (C cape.toNoun DATA) FOL)) x NR CR → ∀ T,
      nock (C csiBody (C (csiSam (setOne (C (C cape.toNoun DATA) FOL)) (C CODE (C JETS CALLS)) JH (C NR CR)) compK))
        csiBody = some (C (C (C (C (C cape.toNoun DATA) FOL) st.toNoun) (C (A 0) (A 0))) T) →
      NestKind.wOk MO0 (C (C cape.toNoun DATA) FOL) st.toNoun) :
    CalleeCompiledP env (RKD SC0 MO0 inl Pf) P ctx ⟨Sock.mk cape DATA, FOL⟩ st.need := by
  intro x NR MO SC RS hA hR hcx h0
  obtain ⟨xc, xs, xf⟩ := x
  simp only at hcx h0 ⊢
  subst hcx
  have hW0 := hW _ NR _ ⟨hA, hR, rfl, fun k hk => by
    have e : k = C (C cape.toNoun DATA) FOL := by simpa [setOne, tapList] using hk
    rw [e]; exact h0⟩
  have eSC : SC = SC0 := by
    obtain ⟨⟨⟨⟨NR2, MO2, INL2, SU2, hc2, -, -⟩, -⟩, -⟩, -⟩ := hR
    simp only [cacheN, Noun.cell.injEq] at hc2
    exact hc2.2.2.1
  subst eSC
  obtain ⟨CA1, hinlG, X, Y, hXT, hX, hY⟩ := hlink ⟨C NR (C MO (C SC RS)), xs, xf⟩ NR (C MO (C SC RS)) hA hR rfl h0
  obtain ⟨x1, hY1, heq⟩ := hXT (cuRest CA1) (A 1) (A 0) (softMapNoun_empty).symm hX
  have hge : (genEntry : Gen (TreapMap mugF)) = gen0 := rfl
  rw [hge, hrunL] at heq
  obtain ⟨C1, C2, C4, SURE, hx1, hQ, hs0⟩ := hY x1 hY1
  obtain ⟨hA1, hE1, hR1, NR1, REST1, hc1, hmiss1⟩ := hQ
  have h01 : getF mugF (C (C cape.toNoun DATA) FOL) C1 = some (A 0) := by
    have e : C1 = NR1 := by simp only [cacheN, Noun.cell.injEq] at hc1; exact hc1.1
    rw [e]
    exact hmiss1 _ (by rw [tapList_setOne]; exact List.mem_singleton.2 rfl)
  have hmaps : IsMap mugF C1 ∧ IsMap mugF SURE := by
    obtain ⟨-, NRa, MOa, SCa, INLa, SUa, hca, hnr, hsu, -, -⟩ := hA1
    simp only [cacheN, Noun.cell.injEq] at hca
    obtain ⟨e1, -, -, -, e5⟩ := hca
    subst e1 e5
    exact ⟨hnr, hsu⟩
  obtain ⟨SUU, hps, -, -⟩ := putF_spec mugF SURE (C (C cape.toNoun DATA) FOL) sur.toNoun hmaps.2
  obtain ⟨NRU, hpn, -, -⟩ := putF_spec mugF C1 (C (C cape.toNoun DATA) FOL) st.toNoun hmaps.1
  have hfg : ∀ pes : Option NeedOrd, FinGateS2 envb snd
      (memDCtx (setOne (C (C cape.toNoun DATA) FOL)) (C CODE (C JETS CALLS)) JH (A 0) (A 0) (C (C cape.toNoun DATA) FOL))
      (pes.map fun np => ((⟨Sock.mk cape DATA, FOL⟩ : Bell), np)) := fun pes =>
    finGateS2_cole envb snd hring hcs hcole (setOne (C (C cape.toNoun DATA) FOL)) CODE JH (A 0)
      ⟨Sock.mk cape DATA, FOL⟩ pes
  have hcsi := csi_gate_one_soft cape DATA FOL CODE JETS CALLS JH NR (C MO (C SC RS)) h0 hcalls nm CA1 hinlG envb snd
    nex g1 hrunL { x1 with soft := softMapNoun g1.soft } heq C1 C2 SC C4 SURE hx1 rfl ord (sc_gate _ _ _ _ hcol) hargs
    nedF g2 hnoar (hfg Option.none) (fun np => hfg (some np)) sur hsur hs0 hmaps.1 SUU hps
  rw [hfin] at hcsi
  simp only [Option.bind_some, hpn, Option.map_some] at hcsi
  exact calleeOne_putD h7 hl hj h107 env inl P Pf ⟨Sock.mk cape DATA, FOL⟩ st sur hsc hneed hsure hPfb
    (agreeIP_mono (fun k h => h.imp id fun hk => by rw [tapList_setOne] at hk; exact List.mem_singleton.1 hk) hA1) hE1 hR1 h01 hs0 hpn hps
    hcsi (hW0 _ hcsi)

end Compiler
end Formalization

import lemmas.Compiler.CompSccOfSoftOneRun
import lemmas.Compiler.CompRunSoftChain2
import lemmas.Compiler.CompSofValue
import lemmas.Compiler.CompSccLoopSweepA

/-! # `OneRunS` at a callee with a soft tail call, from the soft class (track K26)

`OneRunS` (`CompSccOfSoftOne.lean`, LEDGER 10 row 7) at a one-bell callee whose nomm is in the
soft class `SoftChainOk2 .. true ..` (`CompRunSoftChain2.lean`: 20 of the 22 soft one-bell
compiles of the corpus have that shape, `tools/hoon/softclass.txt`).

* **`oneRunS_of_link`**: `OneRunS` from the gate (`InlGateSt`) and ANY threaded soft-shape link
  from the entry state, at a pair `X x`, `Y x` per miss rest `x` such that `EMD .. x` at the rest
  the gate leaves gives `X x` there, and `Y x` from there gives `EMDS .. x` (the finish reads the
  cache only).  `oneRunS_of_run` (`CompSccOfSoftOneRun.lean`, not this track's file) is its
  instance at `XN (EMD ..) ~`, `ExtE (EMD ..)` with `crxts_of_xtE`: the `example` below.
* **`oneRunS_of_softChain`**: the instance at `XN (EMDS ..) ~`, `ExtSE (EMDS ..)` with the class
  theorem `comp_run_softChain2`.  What is left is the class itself at every miss rest.
* `sofRetS_of_test`: the push of `sof` is `&` at every rest, from the MODEL fact
  `env.sof .. = true` and `sof_test` (K22).
* **`softCallOk_of_state`**: `SoftCallOk` of a soft call of a callee outside `scc` from what the
  direct-call path has (`callOkTN_of_IP`'s hypotheses on the soft-free twin `E0` of the rest
  predicate): a hit reads, a MISS compiles the callee (`CalleeCompiledP`, the height induction)
  and then reads.  The compile is asked at the rest with `soft` emptied, so ONE pill fact is
  left as a named hypothesis: `CccSoftBlind`, the gates of `+scc-of` and `+compile-scc-in` in
  `+callee-compiled` do not read `soft.gen`.
* **`softCallOk_mem`**: its instance at `EMDS` / `EMD` of a member run (the terms of
  `callOkTN_outD`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Comp SkaModel.SccLoop SkaModel.Glue

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **`OneRunS` from the gate and a threaded soft-shape link**, at any pair `X x`, `Y x` that
starts at `EMD` and ends in `EMDS`.  `st` is any loop state with no `sure` entry at `b`. -/
theorem oneRunS_of_link {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH SC0 MO0 : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (P Pf : Noun → Prop) (hPb : ¬ P b.toNoun)
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm)
    (st : St Noun NeedOrd) (hst : st.sure b.toNoun = none)
    (X : GenRest → GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → GenRest → Prop)
    (hX : ∀ x y, EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x y → X x y (A 1) (A 0))
    (hY : ∀ x y z, EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x y → Y x y z →
      EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st x z)
    (hlink : ∀ x : GenRest, AgreeIP env P x → RKD SC0 MO0 inl Pf x →
      CompRunAtXTS (runLCS2 envb snd Option.none)
        (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun) (X x) (Y x) nm CGoalL.done []
        (GenSf.ofGen genEntry)) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb snd P Pf := by
  intro x NR CR hA hR hcx h0
  have hI := hcoh_of_entries G x hR
  have hA' := hA
  have hR' := hR
  obtain ⟨hns, NRa, MOa, SCa, INLa, SUa, hc1, hnr, hsu, hag, hsa⟩ := hA'
  obtain ⟨⟨⟨⟨NR1, MO1, INL1, SU1, hc2, hil, hin⟩, -⟩, -⟩, -⟩ := hR'
  have e12 := hc2.symm.trans hc1
  simp only [cacheN, Noun.cell.injEq] at e12
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e12
  have eNR : NR = NR1 := by
    have e := hcx.symm.trans hc1; simp only [cacheN, Noun.cell.injEq] at e; exact e.1
  subst eNR
  have hsu0 : getF mugF b.toNoun SU1 = some (A 0) := by
    rcases getF_cases (k := b.toNoun) hsu with h | ⟨v, hv⟩
    · exact h
    · obtain ⟨-, u, hu⟩ := hsa b v hv hPb
      exact absurd (hu.symm.trans h0) (by simp)
  rw [hc1] at hI
  obtain ⟨CA1, hn, hik, -⟩ := inlKeep_closed G hI hsc hinl
  have hPS : ∀ k ∈ tapList (setOne b.toNoun), ¬ P k := by
    intro k hk; rw [tapList_setOne] at hk; rw [List.mem_singleton.1 hk]; exact hPb
  have hQ : QK env (RKD SC0 MO0 inl Pf) P (setOne b.toNoun) x x.cache :=
    ⟨agreeIP_mono (fun k h => Or.inl h) hA, ext_refl x, hR, NR, CR, hcx, fun k hk => by
      rw [tapList_setOne] at hk; rw [List.mem_singleton.1 hk]; exact h0⟩
  have hsh : SureHolds (tapList (setOne b.toNoun)) st.sure x.cache :=
    ⟨SU1, by rw [hc1]; exact cacheN_slot31 _ _ _ _ _, fun k hk => by
      rw [tapList_setOne] at hk; rw [List.mem_singleton.1 hk]; exact Or.inr ⟨hst, hsu0⟩⟩
  have hE0 : EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x (cuRest CA1) :=
    eMD_start hPS hQ hsh (hc1 ▸ hik)
  refine ⟨CA1, (hcx.symm.trans hc1) ▸ hn, X x, Y x, hlink x hA hR, hX x _ hE0, ?_⟩
  intro x1 hy
  obtain ⟨hA1, hR1, hQ1, hS1⟩ := hY x _ x1 hE0 hy
  obtain ⟨⟨⟨⟨C1, C2, C4, SURE, hc, -, -⟩, -⟩, -⟩, -⟩ := hR1
  refine ⟨C1, C2, C4, SURE, hc, hc ▸ hQ1, ?_⟩
  obtain ⟨S0, h31, hall⟩ := hS1
  rw [hc, cacheN_slot31] at h31
  obtain rfl := Option.some.inj h31
  rcases hall b.toNoun (by rw [tapList_setOne]; exact List.mem_singleton.2 rfl) with ⟨v, hv, -⟩ | ⟨-, hg⟩
  · rw [hst] at hv; cases hv
  · exact hg

/-- The statement of `oneRunS_of_run` (a callee whose run has no soft event, a plain model `R`) is
the instance of `oneRunS_of_link` at `XN (EMD ..) ~`, `ExtE (EMD ..)`. -/
example {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH SC0 MO0 : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (P Pf : Noun → Prop) (hPb : ¬ P b.toNoun)
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm)
    (st : St Noun NeedOrd) (hst : st.sure b.toNoun = none)
    (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (hsim : runLCS2 (S := CSet) (Map := TreapMap mugF) envb snd Option.none nm CGoalL.done [] (GenSf.ofGen genEntry)
      = (R nm CGoalL.done [] genEntry).map embS)
    (hrun : ∀ x : GenRest, AgreeIP env P x → RKD SC0 MO0 inl Pf x →
      CompRunAtXT R (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun)
        (XN (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x) Option.none)
        (ExtE (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x)) nm CGoalL.done [] genEntry) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb snd P Pf :=
  oneRunS_of_link G env envb snd b nm P Pf hPb hsc hinl st hst
    (fun x => XN (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x) Option.none)
    (fun x => ExtE (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x))
    (fun x y h => ⟨h, rfl, rfl⟩) (fun x y z h hy => eMDS_of (hy.2 h))
    (fun x hA hR => crxts_of_xtE hsim (fun x x' h0 hy => hy.1.1.trans h0) (hrun x hA hR))

/-- **`OneRunS` at a callee whose nomm is in the soft class** (`SoftChainOk2 .. true ..`: the soft
tail call `[%2 [%0 1] [%1 f]]` under `%7`, cons, `%0`, `%1`, `%10` and dropped hints): the class
theorem `comp_run_softChain2` at the rest predicate `EMDS` of the one-bell loop (blind to `soft`)
and `ExtSE EMDS`, from the entry state under `%done`.  What is left: the state fact `InlGateSt`
and the class at every miss rest (`hcls`: the shape of the nomm, `SoftCallOk` at the call, and
the two model-only clauses, the `GRes` of the soft tail call and `MedeKeepS`). -/
theorem oneRunS_of_softChain {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH SC0 MO0 : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (P Pf : Noun → Prop) (hPb : ¬ P b.toNoun)
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm)
    (st : St Noun NeedOrd) (hst : st.sure b.toNoun = none)
    (hcls : ∀ x : GenRest, AgreeIP env P x → RKD SC0 MO0 inl Pf x →
      SoftChainOk2 envb snd CODE (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun)
        (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st x) (ExtSE (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st x))
        [] true Option.none nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb snd P Pf :=
  oneRunS_of_link G env envb snd b nm P Pf hPb hsc hinl st hst
    (fun x => XN (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st x) Option.none)
    (fun x => ExtSE (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st x))
    (fun x y h => ⟨eMDS_of h, rfl, rfl⟩) (fun x y z h hy => hy.2 (eMDS_of h))
    (fun x hA hR => (comp_run_softChain2 rfl (by simp [memDCtx, nock_exec]) envb snd _ _
      (fun msup => yOkS_xnE (fun y s h => eMDS_soft y s h) msup) [] nm true Option.none (hcls x hA hR) CGoalL.done
      (fun _ => rfl)).1 (GenSf.ofGen genEntry) rfl)

/-! ## `SoftCallOk` from the state -/

/-- **The push of `sof` is `&` at every rest, from the model fact** `env.sof .. = true` (the twin
of `sofRetN_of_test`): `sof_test`, where the model's `+sound-far` returns on `(made p sup)`,
`less.b` is not `%void`, the callees of `p` and `q` have code entries, and `env.sof` is the test
at that call (`SofIsTest`). -/
theorem sofRetS_of_test {ctx : Noun} (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    (hcp : CallCode cod env p) (hcq : CallCode cod env q) (hsf : SfClosed (nommOf cod) 3 (made p msup))
    (hk : b.less ≠ Sock.void) (he : SofIsTest env cod msup p q b nb)
    (hm : env.sof (made p msup) p q b nb = true) (x : GenRest) : SofRetS env msup ctx p q b nb x := by
  intro g SV SN PV goalN regionN
  have h := sof_test h7 hcode env msup p q b nb env.sure x (A 1) (A 0) hcp hcq hsf hk g SV SN PV goalN regionN
  have he' : sofTest (sfSnd cod) env.cod env.sure (made p msup) p q b nb = true := he.symm.trans hm
  rw [he'] at h
  exact h

/-- **The gates of `+scc-of` and `+compile-scc-in` inside `+callee-compiled` do not read
`soft.gen`** (they take `b-callee`, `calls.long-ska`, `sccs.cache.gen`, and `new-scc`, `long-ska`,
`jets-hot`, `cache.gen`).  A fact of the pill's Nock, NOT proved here: `CccMiss` is stated with
the whole rest in its subjects, and every theorem that gives it (`cccMiss_one`, the loop's) holds
at any `soft`, but `CalleeCompiledP` asks it at rests with `NoSoft` only. -/
def CccSoftBlind (ctx : Noun) (b : Bell) (nb : NeedOrd) : Prop :=
  ∀ NR MO SC RS SO SO' SS CA', CccMiss ctx b nb NR MO SC RS SO SS CA' → CccMiss ctx b nb NR MO SC RS SO' SS CA'

/-- **`SoftCallOk` of a soft call of a callee outside `scc`, from the state** (the soft twin of
`callOkTN_of_IP`, at `ExtSE E`).  `E` is the soft-blind rest predicate of the class and `E0` its
twin at rests with `NoSoft` (`EMDS` and `EMD`: `hE0`, `hE1`); the hypotheses on `E0` are those of
`callOkTN_of_IP`.  A hit of `nary.cache` reads (`hit_of_agreeIP`); a miss compiles the callee at
the rest with `soft` emptied (`CalleeCompiledP`: the induction hypothesis of the height
induction), `CccSoftBlind` carries the compile to the rest itself, and the call then reads at the
rest `+callee-need` returns.  The push of `sof` (`hso`) is `sofRetS_of_test`. -/
theorem softCallOk_of_state {ctx : Noun} (h7 : slot? 7 ctx = some compK) {envR envA : CallEnv} {cod : Noun}
    {E E0 : GenRest → Prop} {Pe Pf : Noun → Prop} {R : GenRest → Prop} {msup : Option Nomm} {f : Noun}
    {c : Bell} {nb : NeedOrd}
    (hcd : CodePure cod envR c) (hri : envR.ring c = Option.none) (hnb : envR.need c = some nb)
    (hsf : envR.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) c nb = true)
    (hcole : ∃ cole, slot? 6846 ctx = some cole ∧ getF mugF c.toNoun cole = some (A 0))
    (hhot : ∃ jh, slot? 54 ctx = some jh)
    (hso : ∀ x, SofRetS envR msup ctx (Nomm.n0 1) (Nomm.n1 f) c nb x)
    {SCC : Noun} (hS : slot? 12 ctx = some SCC) (hin : hasInF mugF c.toNoun SCC = some false)
    (hag : ¬ Pf c.toNoun → envR.need c = envA.need c ∧ envR.sure c = envA.sure c)
    (hE0 : ∀ x, E x → E0 ⟨x.cache, A 0, x.sofs⟩)
    (hE1 : ∀ x CA', E x → E0 ⟨CA', A 0, x.sofs⟩ → E ⟨CA', x.soft, x.sofs⟩)
    (hEA : ∀ x, E0 x → AgreeIP envA Pe x) (hER : ∀ x, E0 x → R x)
    (hEf : ∀ x, E0 x → ∀ NR, slot? 2 x.cache = some NR → ∀ k, Pf k → getF mugF k NR = some (A 0))
    (hPe : ∀ k, Pe k → Pf k)
    (hstep : ∀ x x', E0 x → Ext x x' → AgreeIP envA Pe x' → R x' → E0 x')
    (hcc : CalleeCompiledP envA R Pe ctx c nb) (hblind : CccSoftBlind ctx c nb) :
    SoftCallOk envR cod ctx E msup f c (ExtSE E) := by
  refine ⟨hcd, hri, nb, hnb, hsf, fun x hE => ?_⟩
  have hx0 := hE0 x hE
  have hnpf : ∀ y NR u, E0 y → slot? 2 y.cache = some NR → getF mugF c.toNoun NR = some (C (A 0) u) →
      ¬ Pf c.toNoun := by
    intro y NR u hy hN hu hp
    rw [hEf y hy NR hN _ hp] at hu; cases hu
  obtain ⟨_, NR, MO, SC, INL, SU, hcx, hnm, -⟩ := hEA _ hx0
  have hcx' : x.cache = cacheN NR MO SC INL SU := hcx
  have hNR : slot? 2 x.cache = some NR := by rw [hcx']; simp [cacheN, nock_exec]
  rcases getF_cases (k := c.toNoun) hnm with h0 | ⟨u, hu⟩
  · obtain ⟨CA', hmiss, hext, hA', hR', N', u', hN', hu'⟩ := hcc _ NR MO SC (C INL SU) (hEA _ hx0) (hER _ hx0) hcx h0
    have hE' : E0 ⟨CA', A 0, x.sofs⟩ := hstep _ _ hx0 hext hA' hR'
    have hpf := hnpf _ N' u' hE' hN' hu'
    obtain ⟨hr', hs'⟩ := hit_of_agreeIP hS hin hnb (hag hpf) hA' (fun h => hpf (hPe _ h)) hN' hu'
    have hr : NeedRead ctx ⟨CA', x.soft, x.sofs⟩ c nb := needRead_cache (x := ⟨CA', A 0, x.sofs⟩) (x' := ⟨CA', x.soft, x.sofs⟩) rfl hr'
    have hs : SureNoun envR c ⟨CA', x.soft, x.sofs⟩ := hs'
    have hm : CccMiss ctx c nb NR MO SC (C INL SU) x.soft x.sofs CA' := hblind _ _ _ _ _ _ _ _ hmiss
    refine ⟨⟨CA', x.soft, x.sofs⟩, ⟨⟨rfl, hext.2.2.1, hext.2.2.2⟩, fun _ => hE1 x CA' hE hE'⟩, rfl, hcole, hhot, ?_, ?_, ?_⟩
    · exact fun g => cne_step h7 c nb x _ hcole hhot (NeedStep.miss hS hin hcx' h0 hm) g
    · exact csu_gate (comp_ctx_pill ctx h7).1 envR c _ hs
    · exact hso _
  · have hpf := hnpf _ NR u hx0 hNR hu
    obtain ⟨hr', hs'⟩ := hit_of_agreeIP hS hin hnb (hag hpf) (hEA _ hx0) (fun h => hpf (hPe _ h)) hNR hu
    have hr : NeedRead ctx x c nb := needRead_cache (x := ⟨x.cache, A 0, x.sofs⟩) (x' := x) rfl hr'
    have hs : SureNoun envR c x := hs'
    exact ⟨x, ⟨extS_refl x, id⟩, rfl, callNounMT_of_m (callNounS_of_read h7 hcole hhot hr hs (hso x))⟩

/-- **`softCallOk_of_state` at the rest predicate of a member run** (`EMDS` with its soft-free
twin `EMD`; for the one-bell loop `S` is `[b ~ ~]`): the instantiation `callOkTN_outD` makes of
`callOkTN_of_IP`.  Left per soft call: the static facts of the callee `c` (code entry, no ring,
the need and `sof` `&` in `envb`, outside `scc`, `envb` reading what `env` reads at `c`), the push
of `sof` (`sofRetS_of_test`), the callee's compile at a miss (`CalleeCompiledP`: `CCBelowD` of the
height induction) and `CccSoftBlind`. -/
theorem softCallOk_mem {SCC LONG JH ML B cod : Noun} (env envb : CallEnv) {SC0 MO0 : Noun}
    {inl : Noun → Option Nomm} {P Pf : Noun → Prop} {S : Noun} {st : St Noun NeedOrd} {xs : GenRest}
    {msup : Option Nomm} {f : Noun} {c : Bell} {nb : NeedOrd}
    (hPS : ∀ k ∈ tapList S, ¬ P k) (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k) (hPf : ∀ k, P k → Pf k)
    (hcd : CodePure cod envb c) (hri : envb.ring c = Option.none) (hnb : envb.need c = some nb)
    (hsf : envb.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) c nb = true)
    (hcole : ∃ cole, slot? 6846 (memDCtx SCC LONG JH ML (A 0) B) = some cole ∧ getF mugF c.toNoun cole = some (A 0))
    (hso : ∀ x, SofRetS envb msup (memDCtx SCC LONG JH ML (A 0) B) (Nomm.n0 1) (Nomm.n1 f) c nb x)
    (hin : hasInF mugF c.toNoun SCC = some false)
    (hag : ¬ PfS Pf S c.toNoun → envb.need c = env.need c ∧ envb.sure c = env.sure c)
    (hcc : CalleeCompiledP env (RKD SC0 MO0 inl (PfS Pf S)) (PeS P S st) (memDCtx SCC LONG JH ML (A 0) B) c nb)
    (hblind : CccSoftBlind (memDCtx SCC LONG JH ML (A 0) B) c nb) :
    SoftCallOk envb cod (memDCtx SCC LONG JH ML (A 0) B) (EMDS env SC0 MO0 inl P Pf S st xs) msup f c
      (ExtSE (EMDS env SC0 MO0 inl P Pf S st xs)) :=
  softCallOk_of_state (E0 := EMD env SC0 MO0 inl P Pf S st xs) (Pe := PeS P S st) (Pf := PfS Pf S) (envA := env) rfl
    hcd hri hnb hsf hcole ⟨JH, by simp [memDCtx, nock_exec]⟩ hso (by simp [memDCtx, nock_exec]) hin hag
    (fun x h => ⟨⟨noSoft_of_nil rfl, h.1⟩, h.2.1, h.2.2.1, h.2.2.2⟩)
    (fun x CA' _ h => eMDS_soft ⟨CA', A 0, x.sofs⟩ x.soft (eMDS_of h))
    (fun x h => h.1) (fun x h => h.2.1) (fun x h => h.2.1.1.2)
    (by
      rintro k (h | ⟨h, -⟩)
      · exact Or.inl (hPf k h)
      · exact Or.inr h)
    (fun x x' h he hA hR => eMD_step hPS hbell h he hA hR) hcc hblind

end Compiler
end Formalization

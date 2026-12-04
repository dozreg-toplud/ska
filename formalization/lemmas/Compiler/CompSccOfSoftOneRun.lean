import lemmas.Compiler.CompSccOfSoft
import lemmas.Compiler.CompInlinedL4
import lemmas.Compiler.CompRunHintMeanClass
import lemmas.Compiler.CompSoftOffHint
import lemmas.Compiler.CompUnaryHint

/-! # `OneRunS` from the gate `+inlined` at a closed `sccs.cache` and the run link (track K17)

`OneRunS` (`CompSccOfSoftOne.lean`, LEDGER 10 row 7) asks, at a miss rest `x` of a one-bell callee:
the gate `+inlined` returns the nomm, and the threaded run link `CompRunAtXTS (runLCS2 ..)` holds
from the entry state with `QK` after it.

* `InlGateSt`: what the gate asks of the state.  Two fields are STATE INVARIANTS (`closed`,
  `sccs.cache` is closed under `calls`: `SccsClosed`, kept by the four call sites of `+scc-of`,
  CHECKED by execution, `tools/hoon/sccsclosed.py`; and `info`, the bells of the direct calls of a
  code entry are among its `calls`: `InfoCalls` of `PokeLinkFlags.lean`, on functions; both are
  theorems at a `PGood5` state, `InlGateState.lean`).  The rest are the hypotheses of
  `inl_pill_gate`, and `inlM` with its converse `inlC` (N3): the chain's `inl` IS the model
  `inlinedM` (`inlOf` of `InlGateState.lean` is such an `inl`).
* `inlCoh_of_entries`, **`hcoh_of_entries`** (N3): `InlCoh` at every rest with `RKD`, from the
  clause `InlEnt` of `RInl` and `inlM`.  It was the hypothesis `hcoh` of the theorems below.
* **`inlKeep_closed`**: on a cache with `InlCoh` whose `sccs` is `SC0`, at a bell with an entry,
  the pill's gate returns `inl`'s nomm and a cache with `InlKeep` (the SAME `sccs` noun: every
  `+scc-of` of the walk takes its hit branch, `inl_pill_closed`; every entry is `inl`'s by `inlC`)
  and `InlCoh` again.
* **`oneRunS_of_run`**: `OneRunS` for a callee whose run has no soft event, from `InlGateSt`,
  the run link of a plain model `R`
  at `XN E`, `ExtE E` with `E` the rest predicate `EMD` of the one-bell loop (`hrun`: the class
  theorem at `mono` `|`), and the model equation `runLCS2 .. (ofGen g) = (R ..).map embS`
  (`hsim`).  The cache after the run is read from `EMD` as in `memDoneCall_ofS`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Comp SkaModel.SccLoop SkaModel.Glue

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **What the gate `+inlined` asks of the state**, at the `sccs` noun `SC0` the chain fixes
(`RInl`) and the chain's `inl`. -/
structure InlGateSt (code : Bell → Option Nomm) (calls : Bell → Bell → Bool) (single : Bell → Bool)
    (CODE JETS CALLS CALL JH SC0 : Noun) (inl : Noun → Option Nomm) : Prop where
  codeN : CodeN CODE code
  callsN : CallsN CALLS calls
  cole : slot? 126 JETS = some CALL
  coleMap : IsMap mugF CALL
  hotMap : IsMap mugF JH
  sing : SccsSingle single SC0
  /-- THE invariant: a callee of a bell with an `sccs` entry has an entry. -/
  closed : SccsClosed calls SC0
  /-- the bells of the direct calls of a code entry are among its `calls` (`InfoCalls`) -/
  info : ∀ b nb, code b = some nb → ∀ c ∈ callBells nb, calls b c = true
  /-- the chain's `inl` is the model of `+inlined` -/
  inlM : ∀ k nm, inl k = some nm →
    ∃ (b : Bell) (f : Nat), k = b.toNoun ∧ inlinedM code calls (hotOf CALL JH) single f b = some nm
  /-- the converse (N3): what the model computes at a bell is the chain's `inl` of its noun -/
  inlC : ∀ (b : Bell) (f : Nat) (nm : Nomm), inlinedM code calls (hotOf CALL JH) single f b = some nm →
    inl b.toNoun = some nm

/-- **`InlCoh` from "every entry of `inl.cache` is the chain's `inl` of its key"** (`InlEnt`, the
clause of `RInl`) and `InlGateSt.inlM`. -/
theorem inlCoh_of_entries {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH SC0 : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) {NR MO INL SU : Noun} (hmap : IsMap mugF INL)
    (hall : InlEnt inl INL) :
    InlCoh code calls (hotOf CALL JH) single (· = SC0) (cacheN NR MO SC0 INL SU) := by
  refine ⟨NR, MO, SC0, INL, SU, rfl, trivial, rfl, hmap, fun k v hv => ?_⟩
  obtain ⟨nm, hnm, rfl⟩ := hall _ v hv
  obtain ⟨b, f, hk, hm⟩ := G.inlM _ _ hnm
  exact ⟨b, f, nm, hk, hm, rfl⟩

/-- **`InlCoh` at every rest with `RKD`** (N3; it was the hypothesis `hcoh` of `oneRunS_of_run`):
`RInl` holds `InlEnt`. -/
theorem hcoh_of_entries {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm} {Pf : Noun → Prop}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) :
    ∀ x, RKD SC0 MO0 inl Pf x → InlCoh code calls (hotOf CALL JH) single (· = SC0) x.cache := by
  intro x hR
  obtain ⟨⟨⟨⟨NR, MO, INL, SU, hc, hil, hin⟩, -⟩, -⟩, -⟩ := hR
  rw [hc]
  exact inlCoh_of_entries G hil hin

/-- **`InlKeep` from the gate at a closed `sccs.cache`.** -/
theorem inlKeep_closed {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH SC0 : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) {NR MO INL SU : Noun}
    (hI : InlCoh code calls (hotOf CALL JH) single (· = SC0) (cacheN NR MO SC0 INL SU))
    {b : Bell} {nm : Nomm} (hb : SccsHas SC0 b) (hnm : inl b.toNoun = some nm) :
    ∃ CA1, nock (C inlBody (C (C b.toNoun (C (C CODE (C JETS CALLS)) (C JH (cacheN NR MO SC0 INL SU)))) compK)) inlBody
        = some (C nm.toNoun CA1) ∧ InlKeep inl (cacheN NR MO SC0 INL SU) CA1 ∧
      InlCoh code calls (hotOf CALL JH) single (· = SC0) CA1 := by
  obtain ⟨b', f, hk, hm⟩ := G.inlM _ _ hnm
  obtain rfl := inl_bell_inj hk
  obtain ⟨INL', hI', hn⟩ := inl_pill_closed G.codeN G.callsN G.cole G.coleMap G.hotMap G.sing G.closed G.info hI hb hm
  refine ⟨_, hn, ?_, hI'⟩
  intro NR' MO' SC' INL'' SU' he
  simp only [cacheN, Noun.cell.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨C1, C2, C3, C4, C5, he', -, -, hmap, hcoh⟩ := hI'
  simp only [cacheN, Noun.cell.injEq] at he'
  obtain ⟨-, -, -, rfl, -⟩ := he'
  refine ⟨INL', rfl, hmap, fun k v hk => ?_⟩
  obtain ⟨c, f', m, rfl, hm', rfl⟩ := hcoh k v hk
  exact ⟨m, G.inlC c f' m hm', rfl⟩

/-- **`OneRunS` from the gate and a threaded soft-shape link**, at any pair `X x`, `Y x` that
starts at `EMD` and ends in `EMDS`.  `st` is any loop state with no `sure` entry at `b`. -/
theorem oneRunS_of_link {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm}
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

/-- **`OneRunS` at a callee whose run has no soft event**, from the gate and the run link of a
plain model.  `st` is any loop state with no `sure` entry at `b` (the state of the one-bell loop
before its final pass). -/
theorem oneRunS_of_run {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm}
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

/-- **`hrun` of `oneRunS_of_run` from the class theorem at `mono` `|`** (K18): on a nomm of the
class `HintOkM` whose direct calls meet `CallOkTNG` at `E` / `ExtE E` (`HintCallsM false`: `sof`
false or a memo key at every direct call, a constant at every `%mean`) and whose kept hints meet
`SoundAt` (`HintSoundM`), the pill's `+run` at `mono` `|` from the entry state is the hinted run
`runLCHR envb snd false ~`, threading the rest. -/
theorem hrun_hint {ctx : Noun} (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (envb : CallEnv) (snd : Nomm → NeedOrd → Bool) (E : GenRest → Prop) (nm : Nomm) (hn : HintOkM nm = true)
    (hd : HintCallsM false envb cod ctx E (ExtE E) Option.none nm) (hs : HintSoundM envb ctx snd nm) :
    CompRunAtXT (runLCHR envb snd false Option.none) ctx (XN E Option.none) (ExtE E) nm CGoalL.done [] genEntry :=
  (comp_run_hintM h7 hcode envb snd E (ExtE E)
    (fun msup => yOk_xmo msup (fun x => ⟨ext_refl x, id⟩) (fun h1 h2 => ⟨ext_trans h1.1 h2.1, fun h => h2.2 (h1.2 h)⟩)
      (fun hx h => ext_noSoft hx h.1) (fun hE h => h.2 hE)) nm hn Option.none [] hd hs).link CGoalL.done genEntry rfl

/-- **`OneRunS` at a callee of the class `HintOkM` whose run has no soft event** (K18): `hrun` of
`oneRunS_of_run` is the class theorem at `mono` `|` (`hrun_hint`) at `E := EMD ..`.  What is left:
the state fact `InlGateSt`, the calls of the nomm at the rests of the loop (`hd`) and the
kept hints (`hs`).  The model equation `hsim` between `runLCS2` and `runLCHR .. false` is
`runLCS2_simH` (`CompSoftOffHint.lean`, K20), read from `hd` and `hs` at the miss rest.  `hs` at
`snd := sfSnd CODE` is `hintSoundM_of_ana` (K21, used in `oneRunS_of_step`). -/
theorem oneRunS_of_hint {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (P Pf : Noun → Prop) (hPb : ¬ P b.toNoun)
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm)
    (st : St Noun NeedOrd) (hst : st.sure b.toNoun = none) (hn : HintOkM nm = true)
    (hd : ∀ x : GenRest, AgreeIP env P x → RKD SC0 MO0 inl Pf x →
      HintCallsM false envb CODE (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun)
        (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x) (ExtE (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x))
        Option.none nm)
    (hs : HintSoundM envb (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun) snd nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb snd P Pf := by
  intro x NR CR hA hR hcx h0
  exact oneRunS_of_run G env envb snd b nm P Pf hPb hsc hinl st hst _
    (runLCS2_simH envb snd nm Option.none (hd x hA hR) hs CGoalL.done [] genEntry)
    (fun x hA hR => hrun_hint rfl (by simp [memDCtx, nock_exec]) envb snd _ nm hn (hd x hA hR) hs) x NR CR hA hR hcx h0

/-- **`OneRunS` at a callee with no soft event from the per-call step at `mono` `|`** (K21): the
state facts (`InlGateSt`, `CodeAna` of the code table), facts `F` / `K` of the callees of
the nomm's direct calls (`hintBells`, `hintKeyBells`), the code entries of the constant `%mean`
traps, a constant at every `%mean` and a per-call fact `Q` at every direct call (`HintAll`; K25:
`Q` is free, `HintNoSoft` is the instance "`sof` false at a call with no key"), and the step
`hstep`: at every miss rest, `CallOkTNG` of one direct call at `EMD` / `ExtE EMD` from its callee's
facts and `Q`.  `+sound` is `sfSnd CODE` (`hintSoundM_of_ana`), `hd` of `oneRunS_of_hint` is
`hintCallsM_of_E` at `mono` `|`.  For a callee WITH a direct call the step is `callOkTNG_one`
(`CompSccOfSoftCall.lean`, K25), under the induction hypothesis of the height induction
(`CCBelowD`), which `OneCalleeS` passes. -/
theorem oneRunS_of_step {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (b : Bell) (nm : Nomm) (P Pf : Noun → Prop) (hPb : ¬ P b.toNoun)
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm)
    (st : St Noun NeedOrd) (hst : st.sure b.toNoun = none) (hn : HintOkM nm = true) (hana : CodeAna CODE)
    {F K : Bell → Prop} {Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop}
    (hF : ∀ c, F c → ∃ v, codeOf CODE c = some v)
    (hstep : ∀ x : GenRest, AgreeIP env P x → RKD SC0 MO0 inl Pf x →
      ∀ (ms : Option Nomm) (p q : Nomm) (c : Bell) (k : Option Noun), F c → ((∀ u v, k ≠ some (C u v)) → K c) →
        CallCode CODE envb p → CallCode CODE envb q → (∀ nb, SoundFarRet (made p ms) nb CODE) →
        Q ms p q c k →
        CallOkTNG envb CODE (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun)
          (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x) (ExtE (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x)) ms p q c k)
    (hb : ∀ c ∈ hintBells nm, F c) (hk : ∀ c ∈ hintKeyBells nm, K c)
    (hmean : ∀ c ∈ meanBells nm, CodePure CODE envb c)
    (hns : HintAll Q (fun c k => (meanKonst envb c k).isSome = true) Option.none nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb (sfSnd CODE) P Pf := by
  have hd : ∀ x : GenRest, AgreeIP env P x → RKD SC0 MO0 inl Pf x →
      HintCallsM false envb CODE (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun)
        (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x) (ExtE (EMD env SC0 MO0 inl P Pf (setOne b.toNoun) st x)) Option.none nm := fun x hA hR =>
    hintCallsM_of_E (mo := false) hana hF
      (fun ms p q c k hf hkk hcp hcq hsf hso => hstep x hA hR ms p q c k hf hkk hcp hcq hsf (hso rfl))
      Option.none nm hn hb hmean hk (fun m e => by cases e) (fun _ => hns)
  intro x NR CR hA hR hcx h0
  exact oneRunS_of_hint G env envb (sfSnd CODE) b nm P Pf hPb hsc hinl st hst hn hd
    (hintSoundM_of_ana rfl (by simp [memDCtx, nock_exec]) hana nm hn Option.none (hd x hA hR)) x NR CR hA hR hcx h0

/-- **`OneRunS` at a callee whose nomm has no direct call** (K21): from the state facts alone
(`InlGateSt`, `CodeAna`), on a nomm of `HintOkM` with no direct call anywhere, under hints
too (`hintBells nm = []`): `oneRunS_of_step` with a vacuous step.  The two facts on `%mean` are what
`HintCallsM false` holds there: the code entry of the trap of a constant `%mean` (`hmean`) and no
soft event (`hns`: with no direct call `HintNoSoft` says "a constant at every `%mean`"); on a nomm
with no `%mean` (`HintOkC`) both, and `hn`, are `noMean_of_okC`. -/
theorem oneRunS_of_noCall {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (b : Bell) (nm : Nomm) (P Pf : Noun → Prop) (hPb : ¬ P b.toNoun)
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm)
    (st : St Noun NeedOrd) (hst : st.sure b.toNoun = none) (hn : HintOkM nm = true) (hana : CodeAna CODE)
    (hnc : hintBells nm = []) (hmean : ∀ c ∈ meanBells nm, CodePure CODE envb c)
    (hns : HintNoSoft envb Option.none nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb (sfSnd CODE) P Pf :=
  oneRunS_of_step G env envb b nm P Pf hPb hsc hinl st hst hn hana (F := fun _ => False) (K := fun _ => True)
    (Q := fun ms p q c k => k = Option.none → ∀ nb, envb.need c = some nb → envb.sof (made p ms) p q c nb = false)
    (fun _ h => h.elim) (fun _ _ _ _ _ _ _ _ h => h.elim) (by rw [hnc]; intro c h; cases h) (fun _ _ => trivial)
    hmean hns

end Compiler
end Formalization

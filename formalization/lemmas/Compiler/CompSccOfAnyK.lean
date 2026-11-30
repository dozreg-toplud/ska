import lemmas.Compiler.CompSccLoopMemStep
import lemmas.Compiler.CompRunTNClass
import lemmas.Compiler.CompSccLoopPrint

/-!
# The gate with callees of any SCC, the loop's `hloop` at `AgreeIP` (README Gaps 19 (g))

`SccLoopAt` (`CompSccOfAny.lean`) asks track I's loop at every rest `x` of a miss and carries
`PrintId`.  Here:

* `RKP SC0 inl Pf`: the rest predicate `RK` with the bells `Pf` of the SCCs whose loops are
  running missing in `nary.cache` (a nested miss inside a member run must keep them missing:
  `QK`'s last clause and `SureHolds` at a member with no `sure` entry need it); `rKP_sure`
  (blind to `sure.cache`, what `memGate_done_real` asks), `rKP_empty` (`Pf` empty is `RK`).
* `SccLoopAtA`: `SccLoopAt` without `PrintId` (`printId_pill`), asked only at rests with
  `AgreeIP env P x`, `RKP`, the cache `[NR CR]` and the members of `S` missing in `NR`
  (`calleeCompiled_sccA` has these facts where it uses the loop).
* **`calleeCompiled_sccA`**: `CalleeCompiledP env (RKP SC0 inl Pf) P` for a callee of any SCC.
* **`cu_gate_dir_sccA`**: the gate on `DirOk` with `SccCalleeA` (the new loop hypothesis).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## The rest predicate with bells in progress -/

/-- **`RK` with the bells `Pf` missing in `nary.cache`** (`Pf`: the members of the SCCs whose
loops are running; `nary.cache` gets them only at the end of their loop). -/
def RKP (SC0 : Noun) (inl : Noun → Option Nomm) (Pf : Noun → Prop) (x : GenRest) : Prop :=
  RK SC0 inl x ∧ ∀ NR, slot? 2 x.cache = some NR → ∀ k, Pf k → getF mugF k NR = some (A 0)

/-- `RKP` does not read `sure.cache`. -/
theorem rKP_sure {SC0 : Noun} {inl : Noun → Option Nomm} {Pf : Noun → Prop} :
    ∀ NR MO SC INL SU SU' s f : Noun, RKP SC0 inl Pf ⟨cacheN NR MO SC INL SU, s, f⟩ →
      RKP SC0 inl Pf ⟨cacheN NR MO SC INL SU', s, f⟩ := by
  intro NR MO SC INL SU SU' s f h
  refine ⟨rK_sure _ _ _ _ _ _ _ _ h.1, fun N hN k hk => h.2 N ?_ k hk⟩
  have e : slot? 2 (cacheN NR MO SC INL SU') = some N := hN
  rw [cacheN_slot2] at e
  rw [← e]; exact cacheN_slot2 _ _ _ _ _

theorem rKP_empty {SC0 : Noun} {inl : Noun → Option Nomm} {x : GenRest} :
    RKP SC0 inl (fun _ => False) x ↔ RK SC0 inl x :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ h => h.elim⟩⟩

theorem rKP_mono {SC0 : Noun} {inl : Noun → Option Nomm} {Pf Pf' : Noun → Prop} {x y : GenRest}
    (hP : ∀ k, Pf k → Pf' k) (hc : y.cache = x.cache) (h : RKP SC0 inl Pf' x) : RKP SC0 inl Pf y := by
  obtain ⟨⟨⟨NR, MO, INL, SU, hcx, hil, hin⟩, NRc, hNRc, hcl⟩, hf⟩ := h
  exact ⟨⟨⟨NR, MO, INL, SU, hc.trans hcx, hil, hin⟩, NRc, hc ▸ hNRc, hcl⟩,
    fun N hN k hk => hf N (hc ▸ hN) k (hP k hk)⟩

/-! ## The loop's hypotheses at `AgreeIP` -/

/-- **`SccLoopAt` without `PrintId`** (`printId_pill` proves it): a configuration that is the
pill's, `Ranked`, the three `MemGate`s for `LoopR` with `Q := QK env R P S x`, and `env` the
model's at the members. -/
def SccLoopAtA (env : CallEnv) (R : GenRest → Prop) (P : Noun → Prop) (S CODE JETS CALLS JH : Noun)
    (x : GenRest) (NR CR : Noun) : Prop :=
  ∃ (c : Cfg Noun NeedOrd) (r : Ranked c) (outC : Noun → List Noun) (nout : Noun → NeedOrd),
    CfgOf c S (kidsOf S (C CODE (C JETS CALLS)) JH (C NR CR)) ∧
    MemGate c (LoopR c.scc outC nout (QK env R P S x))
      (csiCtx (A 1) (kidsOf S (C CODE (C JETS CALLS)) JH (C NR CR)) S (C CODE (C JETS CALLS)) JH (C NR CR))
      (fun _ => c.none) (A 0) Mode.may (A 0x79616d) ∧
    MemGate c (LoopR c.scc outC nout (QK env R P S x))
      (csiCtx (A 1) (kidsOf S (C CODE (C JETS CALLS)) JH (C NR CR)) S (C CODE (C JETS CALLS)) JH (C NR CR))
      (fun _ => c.none) (A 0) Mode.done (A 0x656e6f64) ∧
    (∀ TOP, TopN (maySweep c (St.empty : St Noun NeedOrd)).ml TOP →
      MemGate c (LoopR c.scc outC nout (QK env R P S x))
        (csiCtx (A 1) (kidsOf S (C CODE (C JETS CALLS)) JH (C NR CR)) S (C CODE (C JETS CALLS)) JH (C NR CR))
        (topOf c (maySweep c (St.empty : St Noun NeedOrd))) TOP Mode.must (A 0x7473756d)) ∧
    ∀ (s : St Noun NeedOrd), compileSccIn c false (fuelR c r) St.empty = some s → ∀ b' : Bell, b'.toNoun ∈ c.scc →
      env.need b' = s.ml b'.toNoun ∧ ∀ v, s.sure b'.toNoun = some v → env.sure b' = v

/-- What `calleeCompiled_sccA` knows at the rest where it runs the loop on `S`. -/
def LoopRest (env : CallEnv) (R : GenRest → Prop) (P : Noun → Prop) (S : Noun) (x : GenRest) (NR CR : Noun) :
    Prop :=
  AgreeIP env P x ∧ R x ∧ x.cache = C NR CR ∧ ∀ k ∈ tapList S, getF mugF k NR = some (A 0)

/-! ## The rest predicate of a member run -/

theorem agreeIP_re {env : CallEnv} {P : Noun → Prop} {x y : GenRest} (h : AgreeIP env P x) (hs : y.NoSoft)
    (hc : y.cache = x.cache) : AgreeIP env P y := by
  obtain ⟨-, NR, MO, SC, INL, SU, hcx, h1, h2, h3, h4⟩ := h
  exact ⟨hs, NR, MO, SC, INL, SU, hc.trans hcx, h1, h2, h3, h4⟩

theorem ext_reC {a b c : GenRest} (h1 : Ext a ⟨b.cache, a.soft, a.sofs⟩) (h2 : Ext b c) :
    Ext a ⟨c.cache, a.soft, a.sofs⟩ :=
  ⟨rfl, rfl, cacheSub_trans (y := b) h1.2.2.1 h2.2.2.1, cacheSub_trans (y := b) h1.2.2.2 h2.2.2.2⟩

/-- The bells in progress with a `sure` entry during a member run on the state `st` of the loop
on `S`: the outer ones `P`, and the members of `S` the model has a `sure` for. -/
def PeS (P : Noun → Prop) (S : Noun) (st : St Noun NeedOrd) : Noun → Prop :=
  fun k => P k ∨ (k ∈ tapList S ∧ (st.sure k).isSome = true)

/-- The bells in progress during a member run of the loop on `S`: the outer ones and `S`. -/
def PfS (Pf : Noun → Prop) (S : Noun) : Noun → Prop := fun k => Pf k ∨ k ∈ tapList S

/-- **The rest predicate of a member run** (on the state `st` of the loop on `S` started at the
rest `xs`): `AgreeIP` at `PeS`, `RKP` at `PfS` (what a nested miss keeps), and what `MemDoneCall`
asks at the end: `QK` of the loop and the members' `sure` entries. -/
def EM (env : CallEnv) (SC0 : Noun) (inl : Noun → Option Nomm) (P Pf : Noun → Prop) (S : Noun)
    (st : St Noun NeedOrd) (xs x : GenRest) : Prop :=
  AgreeIP env (PeS P S st) x ∧ RKP SC0 inl (PfS Pf S) x ∧ QK env (RKP SC0 inl Pf) P S xs x.cache ∧
    SureHolds (tapList S) st.sure x.cache

/-- **What `+inlined` must keep** (track A): its cache `CA1` is `CACHE` with `inl.cache` replaced
by a map whose entries for the keys of `inl` are absent or `inl`'s nomm. -/
def InlKeep (inl : Noun → Option Nomm) (CACHE CA1 : Noun) : Prop :=
  ∀ NR MO SC INL SU, CACHE = cacheN NR MO SC INL SU → ∃ INL', CA1 = cacheN NR MO SC INL' SU ∧ IsMap mugF INL' ∧
    ∀ k nm, inl k = some nm → getF mugF k INL' = some (A 0) ∨ getF mugF k INL' = some (C (A 0) nm.toNoun)

/-- **`EM` at the start of a member run**, from the loop's relation at the cache `CACHE` of the call
and `+inlined` keeping it (`InlKeep`). -/
theorem eM_start {env : CallEnv} {SC0 : Noun} {inl : Noun → Option Nomm} {P Pf : Noun → Prop} {S : Noun}
    {st : St Noun NeedOrd} {xs : GenRest} (hPS : ∀ k ∈ tapList S, ¬ P k) {CACHE CA1 : Noun}
    (hQ : QK env (RKP SC0 inl Pf) P S xs CACHE) (hsh : SureHolds (tapList S) st.sure CACHE)
    (hinl : InlKeep inl CACHE CA1) : EM env SC0 inl P Pf S st xs (cuRest CA1) := by
  obtain ⟨hA, hE, hR, NRq, RESTq, hcq, hmiss⟩ := hQ
  obtain ⟨hns, NR, MO, SC, INL, SU, hc, hnr, hsu, hag, hsa⟩ := hA
  change CACHE = cacheN NR MO SC INL SU at hc
  obtain ⟨INL', hc1, hil', hin'⟩ := hinl NR MO SC INL SU hc
  have e2 : NRq = NR := by rw [hc] at hcq; exact (Noun.cell.inj hcq).1.symm
  subst e2
  obtain ⟨⟨⟨NR2, MO2, INL2, SU2, hc2, -, -⟩, NRc, hNRc, hcl⟩, hPf⟩ := hR
  have hc2' : CACHE = cacheN NR2 MO2 SC0 INL2 SU2 := hc2
  rw [hc] at hc2'
  simp only [cacheN, Noun.cell.injEq] at hc2'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc2'
  have hs2 : ∀ N, slot? 2 CA1 = some N ↔ slot? 2 CACHE = some N := by
    intro N; rw [hc, hc1, cacheN_slot2, cacheN_slot2]
  have hs31 : ∀ N, slot? 31 CA1 = some N ↔ slot? 31 CACHE = some N := by
    intro N; rw [hc, hc1, cacheN_slot31, cacheN_slot31]
  have hRK : ∀ s f, RKP SC inl Pf ⟨CA1, s, f⟩ :=
    fun s f => ⟨⟨⟨NRq, MO, INL', SU, hc1, hil', hin'⟩, NRc, (hs2 NRc).2 hNRc, hcl⟩,
      fun N hN k hk => hPf N ((hs2 N).1 hN) k hk⟩
  have hAc : ∀ s f, (⟨CA1, s, f⟩ : GenRest).NoSoft → AgreeIP env (fun k => P k ∨ k ∈ tapList S) ⟨CA1, s, f⟩ :=
    fun s f hn => ⟨hn, NRq, MO, SC, INL', SU, hc1, hnr, hsu, hag, hsa⟩
  obtain ⟨S0, h31, hall⟩ := hsh
  have eS : S0 = SU := by rw [hc, cacheN_slot31] at h31; exact (Option.some.inj h31).symm
  subst eS
  refine ⟨⟨cu_entry_nosoft CA1, NRq, MO, SC, INL', S0, hc1, hnr, hsu, hag, fun b' v hv hn => ?_⟩,
    ⟨(hRK _ _).1, fun N hN k hk => ?_⟩,
    ⟨hAc _ _ hns, ⟨rfl, rfl, fun N hN => hE.2.2.1 N hN |>.imp fun N' h => ⟨(hs2 N').2 h.1, h.2⟩,
      fun N hN => hE.2.2.2 N hN |>.imp fun N' h => ⟨(hs31 N').2 h.1, h.2⟩⟩, hRK _ _, NRq, _, hc1, hmiss⟩,
    ⟨S0, by show slot? 31 CA1 = some S0; rw [hc1, cacheN_slot31], hall⟩⟩
  · by_cases hb : b'.toNoun ∈ tapList S
    · rcases hall _ hb with ⟨w, hw, -⟩ | ⟨hw, hg⟩
      · exact absurd (Or.inr ⟨hb, by rw [hw]; rfl⟩) hn
      · rw [hg] at hv; cases hv
    · exact hsa b' v hv (fun h => h.elim (fun h => hn (Or.inl h)) hb)
  · rcases hk with hk | hk
    · exact hPf N ((hs2 N).1 hN) k hk
    · have : N = NRq := by
        change slot? 2 CA1 = some N at hN
        rw [hc1, cacheN_slot2] at hN; exact (Option.some.inj hN).symm
      subst this; exact hmiss k hk

/-! ## The per-call facts of a member run at `mono` `|` -/

/-- **A hit at `AgreeIP`**: an entry of `b` in `nary.cache`, `b` outside the bells in progress
with a `sure` entry, reads the need and the sure need of `envA`, which the run's `envR` agrees
with at `b`. -/
theorem hit_of_agreeIP {ctx : Noun} {envA envR : CallEnv} {Pe : Noun → Prop} {b : Bell} {nb : NeedOrd}
    {x : GenRest} {S : Noun} (hS : slot? 12 ctx = some S) (hin : hasInF mugF b.toNoun S = some false)
    (hnb : envR.need b = some nb) (hag : envR.need b = envA.need b ∧ envR.sure b = envA.sure b)
    (hA : AgreeIP envA Pe x) (hnp : ¬ Pe b.toNoun) {NR u : Noun} (hNR : slot? 2 x.cache = some NR)
    (hu : getF mugF b.toNoun NR = some (C (A 0) u)) : NeedRead ctx x b nb ∧ SureNoun envR b x := by
  obtain ⟨-, NR', MO, SC, INL, SU, hc, -, -, hag', hsa⟩ := hA
  have h2 : NR' = NR := by rw [hc] at hNR; simpa [cacheN, nock_exec] using hNR
  subst h2
  obtain ⟨⟨nb', hnb', hu'⟩, v, hv⟩ := hag' b u hu
  rw [← hag.1, hnb] at hnb'
  cases hnb'
  refine ⟨NeedRead.nary hS hin hNR hu hu', SU, by rw [hc]; simp [cacheN, nock_exec], Or.inl ?_⟩
  rw [hv, (hsa b v hv hnp).1, hag.2]

/-- **`CallOkTN` of a call outside the SCC at `AgreeIP`** (`callOkTN_of_E` inside a loop): a hit
reads the cache; a miss compiles the callee's SCC (`CalleeCompiledP` at the bells in progress
`Pe`) and then hits.  `E` holds `AgreeIP` at `Pe`, the rest predicate `R` and the bells `Pf ⊇ Pe`
missing in `nary.cache`, and a nested miss keeps it (`hstep`); the run's `envR` agrees with the
cache's `envA` at `b` outside `Pf`. -/
theorem callOkTN_of_IP {ctx : Noun} (h7 : slot? 7 ctx = some compK) {envR envA : CallEnv} {cod : Noun}
    {E : GenRest → Prop} {Pe Pf : Noun → Prop} {R : GenRest → Prop} {msup : Option Nomm} {p q : Nomm}
    {b : Bell} {nb : NeedOrd}
    (hcd : CodePure cod envR b) (hc : envR.cod b = some (envR.pure b)) (hri : envR.ring b = Option.none)
    (hnb : envR.need b = some nb) (hsf : envR.sof (made p msup) p q b nb = false)
    (hcole : ∃ cole, slot? 6846 ctx = some cole ∧ getF mugF b.toNoun cole = some (A 0))
    (hhot : ∃ jh, slot? 54 ctx = some jh) (hsof : ∀ x, SofRetN envR msup ctx p q b nb x)
    {SCC : Noun} (hS : slot? 12 ctx = some SCC) (hin : hasInF mugF b.toNoun SCC = some false)
    (hag : ¬ Pf b.toNoun → envR.need b = envA.need b ∧ envR.sure b = envA.sure b)
    (hEA : ∀ x, E x → AgreeIP envA Pe x) (hER : ∀ x, E x → R x)
    (hEf : ∀ x, E x → ∀ NR, slot? 2 x.cache = some NR → ∀ k, Pf k → getF mugF k NR = some (A 0))
    (hPe : ∀ k, Pe k → Pf k)
    (hstep : ∀ x x', E x → Ext x x' → AgreeIP envA Pe x' → R x' → E x')
    (hcc : CalleeCompiledP envA R Pe ctx b nb) :
    CallOkTN envR cod ctx E (ExtE E) msup p q b := by
  refine ⟨hcd, hc, hri, nb, hnb, hsf, fun x _ hE => ?_⟩
  have hnpf : ∀ y NR u, E y → slot? 2 y.cache = some NR → getF mugF b.toNoun NR = some (C (A 0) u) →
      ¬ Pf b.toNoun := by
    intro y NR u hy hN hu hp
    rw [hEf y hy NR hN _ hp] at hu; cases hu
  obtain ⟨_, NR, MO, SC, INL, SU, hcx, hnm, -⟩ := hEA x hE
  have hNR : slot? 2 x.cache = some NR := by rw [hcx]; simp [cacheN, nock_exec]
  rcases getF_cases (k := b.toNoun) hnm with h0 | ⟨u, hu⟩
  · obtain ⟨CA', hmiss, hext, hA', hR', N', u', hN', hu'⟩ := hcc x NR MO SC (C INL SU) (hEA x hE) (hER x hE) hcx h0
    have hE' := hstep x _ hE hext hA' hR'
    have hpf := hnpf _ N' u' hE' hN' hu'
    obtain ⟨hr', hs'⟩ := hit_of_agreeIP hS hin hnb (hag hpf) hA' (fun h => hpf (hPe _ h)) hN' hu'
    have hm := callNounN_of_read h7 hcole hhot hr' hs' (hsof ⟨CA', x.soft, x.sofs⟩)
    exact ⟨_, _, ⟨hext, fun _ => hE'⟩,
      callNounMT_of h7 hcole hhot (NeedStep.miss hS hin hcx h0 hmiss) hs' (hsof ⟨CA', x.soft, x.sofs⟩), hm⟩
  · have hpf := hnpf x NR u hE hNR hu
    obtain ⟨hr, hs⟩ := hit_of_agreeIP hS hin hnb (hag hpf) (hEA x hE) (fun h => hpf (hPe _ h)) hNR hu
    have hm := callNounN_of_read h7 hcole hhot hr hs (hsof x)
    exact ⟨x, _, ⟨ext_refl x, id⟩, callNounMT_of_m hm, hm⟩

/-- **`NeedRead` at a member from `MlExact`** (the context `memDCtx` of `member`, `top` `~`): an
entry of `map-local` is read (`loc`), and with none the `top` `~` gives `[%none ~]`. -/
theorem needRead_member {SCC LONG JH ML B : Noun} {ml : Noun → Option NeedOrd} (hml : MlExact ml ML) {b : Bell}
    (hin : hasInF mugF b.toNoun SCC = some true) (x : GenRest) :
    NeedRead (memDCtx SCC LONG JH ML (A 0) B) x b ((ml b.toNoun).getD NeedOrd.none) := by
  have h12 : slot? 12 (memDCtx SCC LONG JH ML (A 0) B) = some SCC := by simp [memDCtx, nock_exec]
  have h110 : slot? 110 (memDCtx SCC LONG JH ML (A 0) B) = some ML := by simp [memDCtx, nock_exec]
  have h222 : slot? 222 (memDCtx SCC LONG JH ML (A 0) B) = some (A 0) := by simp [memDCtx, nock_exec]
  cases hm : ml b.toNoun with
  | none =>
    have hg : getF mugF b.toNoun ML = some (A 0) :=
      getF_none hml.1 fun v hv => by obtain ⟨n, t, hn, -⟩ := hml.2.1 _ v hv; rw [hm] at hn; cases hn
    exact NeedRead.top h12 hin h110 hg h222 (Or.inr ⟨getF_none IsMap.nil fun v hv => get_nil.1 hv, rfl⟩)
  | some n =>
    obtain ⟨t, ht⟩ := hml.2.2 _ n hm
    exact NeedRead.loc h12 hin h110 (getF_some hml.1 ht) (by simp [nock_exec])

theorem need_done {r : RealCfg} {order : List Noun} {kids : Noun → List Noun} {st : St Noun NeedOrd} {b : Bell}
    (hb : b.toNoun ∈ r.scc) : (envDone r order kids st).need b = some ((st.ml b.toNoun).getD NeedOrd.none) := by
  simp [envDone, envView, hb, viewN]

theorem need_done_out {r : RealCfg} {order : List Noun} {kids : Noun → List Noun} {st : St Noun NeedOrd} {b : Bell}
    (hb : b.toNoun ∉ r.scc) :
    (envDone r order kids st).need b = r.env.need b ∧ (envDone r order kids st).sure b = r.env.sure b := by
  simp [envDone, envView, hb]

/-- **`SureNoun` at a member from `SureHolds`** (`envDone` reads `viewS`). -/
theorem sureNoun_done {r : RealCfg} {order : List Noun} {kids : Noun → List Noun} {st : St Noun NeedOrd} {b : Bell}
    (hb : b.toNoun ∈ r.scc) {x : GenRest} (h : SureHolds r.scc st.sure x.cache) :
    SureNoun (envDone r order kids st) b x := by
  obtain ⟨S0, h31, hall⟩ := h
  refine ⟨S0, h31, ?_⟩
  have hs : (envDone r order kids st).sure b = (st.sure b.toNoun).getD NeedOrd.none := by
    simp [envDone, envView, hb, viewS, cfgReal]
  rw [hs]
  rcases hall _ hb with ⟨v, hv, hg⟩ | ⟨hv, hg⟩
  · left; rw [hv]; exact hg
  · right; rw [hv]; exact ⟨hg, rfl⟩

/-- **`CallOkTN` of a call of a member** (`callOkTN_of_read` with `needRead_member` and
`sureNoun_done`). -/
theorem callOkTN_member {r : RealCfg} {order : List Noun} {kids : Noun → List Noun} {st : St Noun NeedOrd}
    {SCC LONG JH ML B cod : Noun} {E : GenRest → Prop} {msup : Option Nomm} {p q : Nomm} {b : Bell}
    (hcd : CodePure cod (envDone r order kids st) b)
    (hc : (envDone r order kids st).cod b = some ((envDone r order kids st).pure b))
    (hri : (envDone r order kids st).ring b = Option.none)
    (hsf : (envDone r order kids st).sof (made p msup) p q b ((st.ml b.toNoun).getD NeedOrd.none) = false)
    (hcole : ∃ cole, slot? 6846 (memDCtx SCC LONG JH ML (A 0) B) = some cole ∧ getF mugF b.toNoun cole = some (A 0))
    (hsof : ∀ x, SofRetN (envDone r order kids st) msup (memDCtx SCC LONG JH ML (A 0) B) p q b
      ((st.ml b.toNoun).getD NeedOrd.none) x)
    (hml : MlExact st.ml ML) (hin : hasInF mugF b.toNoun SCC = some true) (hb : b.toNoun ∈ r.scc)
    (hES : ∀ x, E x → SureHolds r.scc st.sure x.cache) :
    CallOkTN (envDone r order kids st) cod (memDCtx SCC LONG JH ML (A 0) B) E (ExtE E) msup p q b :=
  callOkTN_of_read rfl (fun x => ⟨ext_refl x, id⟩) hcd hc hri (need_done hb) hsf hcole
    ⟨JH, by simp [memDCtx, nock_exec]⟩ (fun x _ hEx => ⟨needRead_member hml hin x, sureNoun_done hb (hES x hEx), hsof x⟩)

/-! ## `MemDoneCall` -/

/-! ## The `%done` third of `SccLoopAtA` -/

/-! ## The gate -/

end Compiler
end Formalization

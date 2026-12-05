import lemmas.Compiler.CompSccOfSoftOneRun
import lemmas.Compiler.CompRunSoftChain2
import lemmas.Compiler.CompSofValue
import lemmas.Compiler.CompSccLoopSweepA

/-! # `OneRunS` at a callee with a soft tail call, from the soft class (track K26)

`OneRunS` (`CompSccOfSoftOne.lean`, LEDGER 10 row 7) at a one-bell callee whose nomm is in the
soft class `SoftChainOk2 .. true ..` (`CompRunSoftChain2.lean`: 20 of the 22 soft one-bell
compiles of the corpus have that shape, `tools/hoon/softclass.txt`).

* `oneRunS_of_link` (K26; since K28 in `CompSccOfSoftOneRun.lean`, where `oneRunS_of_run` is its
  instance): `OneRunS` from the gate (`InlGateSt`) and ANY threaded soft-shape link from the entry
  state, at a pair `X x`, `Y x` per miss rest `x` such that `EMD .. x` at the rest the gate leaves
  gives `X x` there, and `Y x` from there gives `EMDS .. x` (the finish reads the cache only).
* **`oneRunS_of_softChain`**: the instance at `XN (EMDS ..) ~`, `ExtSE (EMDS ..)` with the class
  theorem `comp_run_softChain2`.  What is left is the class itself at every miss rest.
* `sofRetS_of_test`: the push of `sof` is `&` at every rest, from the MODEL fact
  `env.sof .. = true` and `sof_test` (K22).
* **`softCallOk_of_state`**: `SoftCallOk` of a soft call of a callee outside `scc` from what the
  direct-call path has (`callOkTN_of_IP`'s hypotheses on the soft-free twin `E0` of the rest
  predicate): a hit reads, a MISS compiles the callee (`CalleeCompiledP`, the height induction)
  and then reads.  The compile is asked at the rest with `soft` emptied; the pill fact that
  carries it to the rest itself (K26's named hypothesis `CccSoftBlind`: the gates of `+scc-of` and
  `+compile-scc-in` in `+callee-compiled` do not read `soft.gen`) is the theorem `cccMiss_soft`
  (`CompSccOfOne.lean`, K28).
* **`softCallOk_mem`**: its instance at `EMDS` / `EMD` of a member run (the terms of
  `callOkTN_outD`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Comp SkaModel.SccLoop SkaModel.Glue

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **`OneRunS` at a callee whose nomm is in the soft class** (`SoftChainOk2 .. true ..`: the soft
tail call `[%2 [%0 1] [%1 f]]` under `%7`, cons, `%0`, `%1`, `%10` and dropped hints): the class
theorem `comp_run_softChain2` at the rest predicate `EMDS` of the one-bell loop (blind to `soft`)
and `ExtSE EMDS`, from the entry state under `%done`.  What is left: the state fact `InlGateSt`
and the class at every miss rest (`hcls`: the shape of the nomm, `SoftCallOk` at the call, and
the two model-only clauses, the `GRes` of the soft tail call and `MedeKeepS`). -/
theorem oneRunS_of_softChain {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {μ : Type} [NestKind μ] {CODE JETS CALLS CALL JH SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) (env envb : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (P Pf : Noun → Prop) (hPb : ¬ P b.toNoun)
    (hsc : SccsHas SC0 b) (hinl : inl b.toNoun = some nm)
    (st : St Noun NeedOrd) (hst : st.sure b.toNoun = none)
    (hcls : ∀ x : GenRest, AgreeIP env P x → RKD SC0 MO0 inl Pf x →
      SoftChainOk2 envb snd CODE (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun)
        (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st x) (ExtSE (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st x))
        true Option.none nm) :
    OneRunS env SC0 MO0 CODE JETS CALLS JH inl b nm envb snd P Pf :=
  oneRunS_of_link G env envb snd b nm P Pf hPb hsc hinl st hst
    (fun x => XN (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st x) Option.none)
    (fun x => ExtSE (EMDS env SC0 MO0 inl P Pf (setOne b.toNoun) st x))
    (fun x y h => ⟨eMDS_of h, rfl, rfl⟩) (fun x y z h hy => hy.2 (eMDS_of h))
    (fun x hA hR => (comp_run_softChain2 rfl (by simp [memDCtx, nock_exec]) envb snd _ _
      (fun msup => yOkS_xnE (fun y s h => eMDS_soft y s h) msup) nm true Option.none (hcls x hA hR) CGoalL.done
      (fun _ _ _ e => by cases e) []).1 (GenSf.ofGen genEntry) rfl)

/-! ## `SoftCallOk` from the state -/

/-- **The push of `sof` is `&` at every rest, from the model fact** `env.sof .. = true` (the twin
of `sofRetN_of_test`): `sof_test`, where the model's `+sound-far` returns on `(made p sup)`,
`less.b` is not `%void`, the callees of `p` and `q` have code entries, and `env.sof` is the test
at that call (`SofIsTest`).  Track K35: at any ring `rin` of the callee (`sof_test` takes any noun
at `rin`: the test does not read it); the default is no ring. -/
theorem sofRetS_of_test {ctx : Noun} (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    (hcp : CallCode cod env p) (hcq : CallCode cod env q) (hsf : SfClosed (nommOf cod) 3 (made p msup))
    (hk : b.less ≠ Sock.void) (he : SofIsTest env cod msup p q b nb)
    (hm : env.sof (made p msup) p q b nb = true) (x : GenRest) (rin : Option Noun := Option.none) :
    SofRetS env msup ctx p q b nb x rin := by
  intro g SV SN PV goalN regionN
  have h := sof_test h7 hcode env msup p q b nb env.sure x (A 1) (unitNoun id rin) hcp hcq hsf hk g SV SN PV goalN regionN
  have he' : sofTest (sfSnd cod) env.cod env.sure (made p msup) p q b nb = true := he.symm.trans hm
  rw [he'] at h
  exact h

/-- **The step of `+callee-need` at a callee outside `scc`, from the state** (track K46: the part
of `softCallOk_of_state` that does not read the call, split off so that the trap's bell of a `%mean`
with a computed trap takes it too, `softMeanOk_one`): at every rest with `E` a rest `x0` with
`ExtSE E`, the same soft field, `NeedStep` and the entry of `sure.cache`.  A hit of `nary.cache`
reads (`hit_of_agreeIP`); a miss compiles the callee at the rest with `soft` emptied
(`CalleeCompiledP`), and `cccMiss_soft` carries the compile to the rest itself. -/
theorem needStep_of_state {ctx : Noun} (h7 : slot? 7 ctx = some compK) {envR envA : CallEnv}
    {E E0 : GenRest → Prop} {Pe Pf : Noun → Prop} {R : GenRest → Prop}
    {c : Bell} {nb : NeedOrd}
    (hnb : envR.need c = some nb)
    (hhot : ∃ jh, slot? 54 ctx = some jh)
    {SCC : Noun} (hS : slot? 12 ctx = some SCC) (hin : hasInF mugF c.toNoun SCC = some false)
    (hag : ¬ Pf c.toNoun → envR.need c = envA.need c ∧ envR.sure c = envA.sure c)
    (hE0 : ∀ x, E x → E0 ⟨x.cache, A 0, x.sofs⟩)
    (hE1 : ∀ x CA', E x → E0 ⟨CA', A 0, x.sofs⟩ → E ⟨CA', x.soft, x.sofs⟩)
    (hEA : ∀ x, E0 x → AgreeIP envA Pe x) (hER : ∀ x, E0 x → R x)
    (hEf : ∀ x, E0 x → ∀ NR, slot? 2 x.cache = some NR → ∀ k, Pf k → getF mugF k NR = some (A 0))
    (hPe : ∀ k, Pe k → Pf k)
    (hstep : ∀ x x', E0 x → Ext x x' → AgreeIP envA Pe x' → R x' → E0 x')
    (hcc : CalleeCompiledP envA R Pe ctx c nb)
    {LONG CL : Noun} (hl : slot? 26 ctx = some LONG) (h107 : slot? 107 ctx = some CL) :
    ∀ x, E x → ∃ x0, ExtSE E x x0 ∧ x0.soft = x.soft ∧ NeedStep ctx x c nb x0 ∧ SureNoun envR c x0 := by
  intro x hE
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
    have hm : CccMiss ctx c nb NR MO SC (C INL SU) x.soft x.sofs CA' :=
      cccMiss_soft h7 hl hhot.choose_spec h107 _ _ hmiss
    exact ⟨⟨CA', x.soft, x.sofs⟩, ⟨⟨rfl, hext.2.2.1, hext.2.2.2⟩, fun _ => hE1 x CA' hE hE'⟩, rfl,
      NeedStep.miss hS hin hcx' h0 hm, hs⟩
  · have hpf := hnpf _ NR u hx0 hNR hu
    obtain ⟨hr', hs'⟩ := hit_of_agreeIP hS hin hnb (hag hpf) (hEA _ hx0) (fun h => hpf (hPe _ h)) hNR hu
    have hr : NeedRead ctx x c nb := needRead_cache (x := ⟨x.cache, A 0, x.sofs⟩) (x' := x) rfl hr'
    have hs : SureNoun envR c x := hs'
    exact ⟨x, ⟨extS_refl x, id⟩, rfl, NeedStep.read hr, hs⟩

/-- **`SoftCallOk` of a soft call of a callee outside `scc`, from the state** (the soft twin of
`callOkTN_of_IP`, at `ExtSE E`).  `E` is the soft-blind rest predicate of the class and `E0` its
twin at rests with `NoSoft` (`EMDS` and `EMD`: `hE0`, `hE1`); the hypotheses on `E0` are those of
`callOkTN_of_IP`.  A hit of `nary.cache` reads (`hit_of_agreeIP`); a miss compiles the callee at
the rest with `soft` emptied (`CalleeCompiledP`: the induction hypothesis of the height
induction), `cccMiss_soft` (K28: the compile of a miss does not read `soft.gen`) carries the compile
to the rest itself, and the call then reads at the rest `+callee-need` returns.  The push of `sof` (`hso`) is `sofRetS_test`.
Track K38: AT EITHER VALUE OF `sof` (the hypothesis `envR.sof .. = true` is gone and `hso` is asked at
the model's value, as `softCallOk_of_step` takes it since K34): the record of a direct call that is
not soft, at a soft map, is this lemma too.
Track K35 (the SCC side of F7): THROUGH THE CALLEE'S RING.  The old hypotheses `envR.ring c = none`
and "the `call.cole` entry of `c` is `~`" are now `RinOkN (envR.ring c)` and `RinAt ctx c (envR.ring c)`
(the entry is the unit of the ring, a ring has no hot driver), `hso` is asked at the ring, and the
record is `softCallOk_of_step` (K31) in place of `softCallOk_of_noRing`; a callee with no ring is the
instance (`RinOkN none` is `True`, `rinAt_none`). -/
theorem softCallOk_of_state {ctx : Noun} (h7 : slot? 7 ctx = some compK) {envR envA : CallEnv} {cod : Noun}
    {E E0 : GenRest → Prop} {Pe Pf : Noun → Prop} {R : GenRest → Prop} {msup : Option Nomm} {f : Noun}
    {c : Bell} {nb : NeedOrd}
    (hcd : CodePure cod envR c) (hro : RinOkN (envR.ring c)) (hra : RinAt ctx c (envR.ring c))
    (hnb : envR.need c = some nb)
    (hhot : ∃ jh, slot? 54 ctx = some jh)
    (hso : ∀ x, SofRetS envR msup ctx (Nomm.n0 1) (Nomm.n1 f) c nb x (envR.ring c)
      (envR.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) c nb))
    {SCC : Noun} (hS : slot? 12 ctx = some SCC) (hin : hasInF mugF c.toNoun SCC = some false)
    (hag : ¬ Pf c.toNoun → envR.need c = envA.need c ∧ envR.sure c = envA.sure c)
    (hE0 : ∀ x, E x → E0 ⟨x.cache, A 0, x.sofs⟩)
    (hE1 : ∀ x CA', E x → E0 ⟨CA', A 0, x.sofs⟩ → E ⟨CA', x.soft, x.sofs⟩)
    (hEA : ∀ x, E0 x → AgreeIP envA Pe x) (hER : ∀ x, E0 x → R x)
    (hEf : ∀ x, E0 x → ∀ NR, slot? 2 x.cache = some NR → ∀ k, Pf k → getF mugF k NR = some (A 0))
    (hPe : ∀ k, Pe k → Pf k)
    (hstep : ∀ x x', E0 x → Ext x x' → AgreeIP envA Pe x' → R x' → E0 x')
    (hcc : CalleeCompiledP envA R Pe ctx c nb)
    {LONG CL : Noun} (hl : slot? 26 ctx = some LONG) (h107 : slot? 107 ctx = some CL) :
    SoftCallOk envR cod ctx E msup (Nomm.n0 1) (Nomm.n1 f) c Option.none (ExtSE E) := by
  refine softCallOk_of_step h7 hcd hro hra hnb fun x hE => ?_
  obtain ⟨x0, hy, hsf, hn, hs⟩ := needStep_of_state h7 (envA := envA) (E0 := E0) (Pe := Pe) (Pf := Pf) (R := R) hnb hhot
    hS hin hag hE0 hE1 hEA hER hEf hPe hstep hcc hl h107 x hE
  exact ⟨x0, hy, hsf, hn, hs, hso x0⟩

/-- **The step of `+callee-need` at the rest predicate of a member run** (track K46: the part of
`softCallOk_mem` that does not read the call; the trap's bell of a `%mean` with a computed trap
takes it too): the two cases of `softCallOk_mem`, a callee OUTSIDE `scc` (`needStep_of_state`) or a
MEMBER (a read of `map-local`, the rest stays). -/
theorem needStep_mem {SCC LONG JH ML B : Noun} (env envb : CallEnv) {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ}
    {inl : Noun → Option Nomm} {P Pf : Noun → Prop} {S : Noun} {st : St Noun NeedOrd} {xs : GenRest}
    {c : Bell} {nb : NeedOrd}
    (hPS : ∀ k ∈ tapList S, ¬ P k) (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k) (hPf : ∀ k, P k → Pf k)
    (hnb : envb.need c = some nb)
    (hcase : (hasInF mugF c.toNoun SCC = some false ∧
        (¬ PfS Pf S c.toNoun → envb.need c = env.need c ∧ envb.sure c = env.sure c) ∧
        CalleeCompiledP env (RKD SC0 MO0 inl (PfS Pf S)) (PeS P S st) (memDCtx SCC LONG JH ML (A 0) B) c nb) ∨
      (hasInF mugF c.toNoun SCC = some true ∧ c.toNoun ∈ tapList S ∧ MlExact st.ml ML ∧
        nb = (st.ml c.toNoun).getD NeedOrd.none ∧ envb.sure c = (st.sure c.toNoun).getD NeedOrd.none))
    {CL : Noun} (h107 : slot? 107 (memDCtx SCC LONG JH ML (A 0) B) = some CL) :
    ∀ x, EMDS env SC0 MO0 inl P Pf S st xs x → ∃ x0, ExtSE (EMDS env SC0 MO0 inl P Pf S st xs) x x0 ∧
      x0.soft = x.soft ∧ NeedStep (memDCtx SCC LONG JH ML (A 0) B) x c nb x0 ∧ SureNoun envb c x0 := by
  rcases hcase with ⟨hin, hag, hcc⟩ | ⟨hin, hmem, hml, rfl, hsu⟩
  · exact needStep_of_state (E0 := EMD env SC0 MO0 inl P Pf S st xs) (Pe := PeS P S st) (Pf := PfS Pf S) (envA := env) rfl
      hnb ⟨JH, by simp [memDCtx, nock_exec]⟩ (by simp [memDCtx, nock_exec]) hin hag
      (fun x h => ⟨⟨noSoft_of_nil rfl, h.1⟩, h.2.1, h.2.2.1, h.2.2.2⟩)
      (fun x CA' _ h => eMDS_soft ⟨CA', A 0, x.sofs⟩ x.soft (eMDS_of h))
      (fun x h => h.1) (fun x h => h.2.1) (fun x h => h.2.1.1.2)
      (by
        rintro k (h | ⟨h, -⟩)
        · exact Or.inl (hPf k h)
        · exact Or.inr h)
      (fun x x' h he hA hR => eMD_step hPS hbell h he hA hR) hcc (LONG := LONG) (by simp [memDCtx, nock_exec]) h107
  · exact fun x hE =>
      ⟨x, ⟨extS_refl x, id⟩, rfl, NeedStep.read (needRead_member hml hin x), sureNoun_mem hsu hmem hE.2.2.2⟩


/-- **`SoftCallOk` of a soft call at the rest predicate of a member run** (`EMDS` with its
soft-free twin `EMD`; for the one-bell loop `S` is `[b ~ ~]`).  Left per soft call: the static facts
of the callee `c` (code entry, its ring with the `call.cole` entry and no hot driver (K35: `RinOkN`,
`RinAt`, as `callOkTNG_one` has them), the need in `envb`), the push of `sof` at the model's value
(`sofRetS_test`; track K38: `sof` was `&` by hypothesis), and ONE OF TWO CASES (`hcase`; track K36: the second is new, until then the
callee had to be outside `scc`):
* `c` OUTSIDE `scc`, `envb` reading what `env` reads at `c`, and the callee's compile at a miss
  (`CalleeCompiledP`: `CCBelowD` of the height induction): `softCallOk_of_state`, the instantiation
  `callOkTN_outD` makes of `callOkTN_of_IP`;
* `c` A MEMBER of `scc`: `+callee-need` reads `map-local` (`needRead_member`, from `MlExact` of the
  loop's `ml`: the entry's need, or `[%none ~]` with none), `+callee-sure` reads `sure.cache`
  (`sureNoun_mem`, from the clause `SureHolds` of `EMDS`), nothing is compiled and the rest stays
  (`softCallOk_of_step` at `NeedStep.read`); `envb` reads at `c` the two views of the loop state. -/
theorem softCallOk_mem {SCC LONG JH ML B cod : Noun} (env envb : CallEnv) {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ}
    {inl : Noun → Option Nomm} {P Pf : Noun → Prop} {S : Noun} {st : St Noun NeedOrd} {xs : GenRest}
    {msup : Option Nomm} {f : Noun} {c : Bell} {nb : NeedOrd}
    (hPS : ∀ k ∈ tapList S, ¬ P k) (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k) (hPf : ∀ k, P k → Pf k)
    (hcd : CodePure cod envb c) (hro : RinOkN (envb.ring c))
    (hra : RinAt (memDCtx SCC LONG JH ML (A 0) B) c (envb.ring c)) (hnb : envb.need c = some nb)
    (hso : ∀ x, SofRetS envb msup (memDCtx SCC LONG JH ML (A 0) B) (Nomm.n0 1) (Nomm.n1 f) c nb x (envb.ring c)
      (envb.sof (made (Nomm.n0 1) msup) (Nomm.n0 1) (Nomm.n1 f) c nb))
    (hcase : (hasInF mugF c.toNoun SCC = some false ∧
        (¬ PfS Pf S c.toNoun → envb.need c = env.need c ∧ envb.sure c = env.sure c) ∧
        CalleeCompiledP env (RKD SC0 MO0 inl (PfS Pf S)) (PeS P S st) (memDCtx SCC LONG JH ML (A 0) B) c nb) ∨
      (hasInF mugF c.toNoun SCC = some true ∧ c.toNoun ∈ tapList S ∧ MlExact st.ml ML ∧
        nb = (st.ml c.toNoun).getD NeedOrd.none ∧ envb.sure c = (st.sure c.toNoun).getD NeedOrd.none))
    {CL : Noun} (h107 : slot? 107 (memDCtx SCC LONG JH ML (A 0) B) = some CL) :
    SoftCallOk envb cod (memDCtx SCC LONG JH ML (A 0) B) (EMDS env SC0 MO0 inl P Pf S st xs) msup (Nomm.n0 1) (Nomm.n1 f) c Option.none
      (ExtSE (EMDS env SC0 MO0 inl P Pf S st xs)) := by
  refine softCallOk_of_step rfl hcd hro hra hnb fun x hE => ?_
  obtain ⟨x0, hy, hsf, hn, hs⟩ := needStep_mem env envb hPS hbell hPf hnb hcase h107 x hE
  exact ⟨x0, hy, hsf, hn, hs, hso x0⟩

end Compiler
end Formalization
#check @Formalization.Compiler.needStep_of_state
#check @Formalization.Compiler.needStep_mem

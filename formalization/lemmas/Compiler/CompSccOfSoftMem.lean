import lemmas.Compiler.CompSccOfSoftOneRunSoft
import lemmas.Compiler.CompSccLoopSoftMemDone2
import lemmas.Compiler.CompSccOfSweep
import lemmas.Compiler.CompRunAllNormSoft
import lemmas.Compiler.CompRunAllReqOA
import lemmas.Ska.SoftRunArgs
import lemmas.Ska.RunTotalRun
import lemmas.Ska.RunTotalFin
import lemmas.Ska.RunTotalDone
import lemmas.Ska.RunTotalEmit
import lemmas.Ska.CoerceOKOf
import lemmas.Ska.TotInvSoftReq

/-!
# The `%done` pass of a loop member on the fixed soft model: the restatement (track K29)

The loop gate's leaf `doneCall` is `MemDoneCallS2` (`CompSccLoopSoftMemDone2.lean`: the run
`runLCS2` on `envDoneS2`).  `memDoneCall_ofS` (`CompSccOfSoft.lean`) concludes the OLD
`MemDoneCallS` (`runLCS`, with `hreq` and `isRun`).  Here is its restatement on the fixed model,
the twin for a member of `oneRunS_of_link` / `oneRunS_of_softChain` (one bell):

* `MemFinS2`: the model's facts of the member's `%done` compile (the tail of `MemDoneCallS2`
  after its run link: no argument left, the registers, the two `finishLFCS2`; since track W4 not
  that `+shape-collapse` and `+sure-of` answer: `memFinS2_full` derives them from the run and the
  invariant `GInv` of its result); model-only, no pill in it.
* **`memDoneCallS2_of_link`**: `MemDoneCallS2` at the rest predicate `RKD SC0 MO0 inl Pf` of any
  kind, from the loop's `QK` and the members' `sure` entries at the cache of the call, `+inlined`
  keeping it (`InlKeep`), a threaded run link of `runLCS2` at ANY pair `X`, `Y` that starts at
  `EMD` and ends in `EMDS`, `GInv` of the run's result, and `MemFinS2`.  The cache clause is read from `EMDS`.
* **`memDoneCallS2_of_softChain`**: its instance at the soft class (`comp_run_softChain2` at
  `XN EMDS ~`, `ExtSE EMDS`; its `GRes` half gives `GInv` of the result): what is left is
  `SoftChainOk2 .. true ..` of the member's nomm.
* `memDoneCallS2_congr`: `MemDoneCallS2` reads its rest predicate only through its extension (so
  the leaf at `Glue.RNest` is this one at the kind `Glue.nestKindOf`, `Glue.rNest_iff_rKD`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The model's facts of a member's `%done` compile on the fixed soft model**: the tail of
`MemDoneCallS2` after the run link, for the answer `(nex, g1)` of `runLCS2`, WITHOUT its collapse
part (track W4): that `+shape-collapse` (`shapeColT`, the collapse to its fixed point) and
`+sure-of` answer is not asked; `memFinS2_full` derives both from the run (`l2i_allN_s2`: the
sure needs are normal) and the invariant of its result (`GInv`: no look at `0`).  What is asked:
no argument left and, at the collapse's `ord`, the registers of the need and the two
`finishLFCS2`.  Track W8: restated WEAKER in place: "no argument left" (`nex.th.args = []`) is
no longer asked, it is the theorem `runLCS2_done_args` (every run of `runLCS2` from `%done` returns
a jump with no argument, `runLCS2_args`).  Track W9: restated WEAKER in place: that
`+need-ord-alloc-regs` answers at the collapse's `ord` is no longer asked (`allocRegs_s2`: the `ord`
is in the author's normal form, `shapeColT_ordAlloc_s2`); the finishes are asked at its answer. -/
def MemFinS2 (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun) (kids : Noun → List Noun)
    (st : St Noun NeedOrd) (b : Noun) (cape : Cape) (DATA FOL : Noun) (nm : Nomm) (nex : NextL CSet)
    (g1 : GenSf (TreapMap mugF)) : Prop :=
  ∀ ord, shapeColT nex.laz cape = some ord →
    ∀ (nedF : Need) (g2 : Gen (TreapMap mugF)), needOrdAllocRegs ord g1.g = some (nedF, g2) →
      (∃ s, finishLFCS2 (S := CSet) (Map := TreapMap mugF) (envDoneS2 r snd order kids st) snd TreapMap.tap nm ord cape
        (fun n => bakeNeed n (Sock.mk cape DATA)) = some s) ∧
      ∀ (prev : NeedOrd), st.ml b = some prev →
        msgOrdKept (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1) prev cape ≠ needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1 →
        ∃ s, finishLFCS2 (S := CSet) (Map := TreapMap mugF) (envDoneS2 r snd order kids st) snd TreapMap.tap nm ord cape
          (fun n => bakeNeed n (Sock.mk cape DATA)) (some ((⟨Sock.mk cape DATA, FOL⟩ : Bell), (msgOrdKept (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1) prev cape))) = some s

/-- **`+need-ord-alloc-regs` answers at the collapse's `ord`** of the `%done` run of `runLCS2`
(track W9), from any state. -/
theorem allocRegs_s2 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {s0 : GenSf (TreapMap mugF)} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hr : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] s0 = some (nex, g1))
    {cape : Cape} {ord : NeedOrd} (hcol : shapeColT nex.laz cape = some ord) (g : Gen (TreapMap mugF)) :
    ∃ (nedF : Need) (g2 : Gen (TreapMap mugF)), needOrdAllocRegs ord g = some (nedF, g2) := by
  obtain ⟨x, g', e, -⟩ := needOrdAllocRegs_ret ord g (shapeColT_ordAlloc_s2 hr hcol)
  exact ⟨x, g', e⟩

/-- **The collapse part of `MemFinS2` is a theorem** where the run's result has `GInv`: the
facts of the member's compile as `MemDoneCallS2` reads them (with `+shape-collapse` and
`+sure-of` answering). -/
theorem memFinS2_full {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun} {kids : Noun → List Noun}
    {st : St Noun NeedOrd} {b : Noun} {cape : Cape} {DATA FOL : Noun} {nm : Nomm} {nex : NextL CSet}
    {g1 : GenSf (TreapMap mugF)}
    (hrunL : runLCS2 (envDoneS2 r snd order kids st) snd Option.none nm (CGoalL.done : CGoalL CSet) []
      (GenSf.ofGen gen0) = some (nex, g1))
    (hG : GInv g1.g nex.goal) (hfin : MemFinS2 r snd order kids st b cape DATA FOL nm nex g1) :
    ∃ ord, shapeColT nex.laz cape = some ord ∧ nex.th.args = [] ∧
      ∃ (nedF : Need) (g2 : Gen (TreapMap mugF)), needOrdAllocRegs ord g1.g = some (nedF, g2) ∧
      ∃ sur, sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur ∧
        (∃ s, finishLFCS2 (S := CSet) (Map := TreapMap mugF) (envDoneS2 r snd order kids st) snd TreapMap.tap nm ord cape
          (fun n => bakeNeed n (Sock.mk cape DATA)) = some s) ∧
        ∀ (prev : NeedOrd), st.ml b = some prev →
          msgOrdKept (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1) prev cape ≠ needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1 →
          ∃ s, finishLFCS2 (S := CSet) (Map := TreapMap mugF) (envDoneS2 r snd order kids st) snd TreapMap.tap nm ord cape
            (fun n => bakeNeed n (Sock.mk cape DATA)) (some ((⟨Sock.mk cape DATA, FOL⟩ : Bell), (msgOrdKept (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1) prev cape))) = some s := by
  obtain ⟨ord, hcol⟩ := Option.isSome_iff_exists.1 (shapeColT_some_s2 hrunL hG cape)
  obtain ⟨sur, hsur⟩ := sureOf_some_ginv hG cape
  obtain ⟨nedF, g2, ha⟩ := allocRegs_s2 hrunL hcol g1.g
  obtain ⟨hf1, hf2⟩ := hfin ord hcol nedF g2 ha
  exact ⟨ord, hcol, runLCS2_done_args hrunL, nedF, g2, ha, sur, hsur, hf1, hf2⟩

/-- **`MemDoneCallS2` from a threaded run link of `runLCS2`** (any kind; any pair `X`, `Y` that
starts at `EMD` and ends in `EMDS` of the member run). -/
theorem memDoneCallS2_of_link (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun) (kids : Noun → List Noun)
    (nout : Noun → NeedOrd) (env : CallEnv) {μ : Type} [NestKind μ] (SC0 : Noun) (MO0 : μ) (inl : Noun → Option Nomm)
    (P Pf : Noun → Prop) (S : Noun) (xs : GenRest) (hrs : r.scc = tapList S) (hPS : ∀ k ∈ tapList S, ¬ P k)
    (st : St Noun NeedOrd) (keep : Bool) (DN KIDS ML0 CB SCC CODE LSR JH CACHE0 b ML CACHE : Noun)
    (hQ : QK env (RKD SC0 MO0 inl Pf) P S xs CACHE) (hsh : SureHolds r.scc st.sure CACHE)
    (cape : Cape) (DATA FOL : Noun) (nm : Nomm) (fuel : Nat) (hb : b = C (C cape.toNoun DATA) FOL)
    (hinfo : r.info b = ⟨nm, cape, DATA, fuel⟩) (CA1 : Noun)
    (hinl : nock (C inlBody (C (C b (C (C CODE LSR) (C JH CACHE))) compK)) inlBody = some (C nm.toNoun CA1))
    (hik : InlKeep inl CACHE CA1)
    (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop)
    (hX : ∀ y, EMD env SC0 MO0 inl P Pf S st xs y → X y (A 1) (A 0))
    (hY : ∀ y z, EMD env SC0 MO0 inl P Pf S st xs y → Y y z → EMDS env SC0 MO0 inl P Pf S st xs z)
    (hlink : CompRunAtXTS (runLCS2 (envDoneS2 r snd order kids st) snd Option.none)
      (memDCtx SCC (C CODE LSR) JH ML (A 0) b) X Y nm CGoalL.done [] (GenSf.ofGen genEntry))
    (nex : NextL CSet) (g1 : GenSf (TreapMap mugF))
    (hrunL : runLCS2 (envDoneS2 r snd order kids st) snd Option.none nm (CGoalL.done : CGoalL CSet) []
      (GenSf.ofGen gen0) = some (nex, g1))
    (hG : GInv g1.g nex.goal) (hfin : MemFinS2 r snd order kids st b cape DATA FOL nm nex g1) :
    MemDoneCallS2 r snd order kids (fun _ => []) nout env (RKD SC0 MO0 inl Pf) P S xs st keep DN KIDS ML0 CB SCC CODE
      LSR JH CACHE0 b ML CACHE := by
  have hE0 : EMD env SC0 MO0 inl P Pf S st xs (cuRest CA1) := eMD_start hPS hQ (hrs ▸ hsh) hik
  refine ⟨cape, DATA, FOL, nm, fuel, hb, hinfo, CA1, hinl, nex, g1, hrunL, X, Y, hlink, hX _ hE0, ?_,
    memFinS2_full hrunL hG hfin⟩
  intro x1 hy
  obtain ⟨hA1, -, hQ1, hS1⟩ := hY _ x1 hE0 hy
  obtain ⟨C1, C2, C3, C4, SU, hc, -⟩ := hA1
  exact ⟨C1, C2, C3, C4, SU, hc, hc ▸ hQ1, hrs ▸ hc ▸ hS1, fun b' _ k hk => by simp at hk⟩

/-- **`MemDoneCallS2` at a member whose nomm is in the soft class** (`SoftChainOk2 .. true ..` at
the rest predicate `EMDS` of the member run): `comp_run_softChain2` from the entry state. -/
theorem memDoneCallS2_of_softChain (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun)
    (kids : Noun → List Noun) (nout : Noun → NeedOrd) (env : CallEnv) {μ : Type} [NestKind μ] (SC0 : Noun) (MO0 : μ)
    (inl : Noun → Option Nomm) (P Pf : Noun → Prop) (S : Noun) (xs : GenRest) (hrs : r.scc = tapList S)
    (hPS : ∀ k ∈ tapList S, ¬ P k) (st : St Noun NeedOrd) (keep : Bool)
    (DN KIDS ML0 CB SCC CODE LSR JH CACHE0 b ML CACHE : Noun)
    (hQ : QK env (RKD SC0 MO0 inl Pf) P S xs CACHE) (hsh : SureHolds r.scc st.sure CACHE)
    (cape : Cape) (DATA FOL : Noun) (nm : Nomm) (fuel : Nat) (hb : b = C (C cape.toNoun DATA) FOL)
    (hinfo : r.info b = ⟨nm, cape, DATA, fuel⟩) (CA1 : Noun)
    (hinl : nock (C inlBody (C (C b (C (C CODE LSR) (C JH CACHE))) compK)) inlBody = some (C nm.toNoun CA1))
    (hik : InlKeep inl CACHE CA1)
    (hcls : SoftChainOk2 (envDoneS2 r snd order kids st) snd CODE (memDCtx SCC (C CODE LSR) JH ML (A 0) b)
      (EMDS env SC0 MO0 inl P Pf S st xs) (ExtSE (EMDS env SC0 MO0 inl P Pf S st xs)) true Option.none nm)
    (nex : NextL CSet) (g1 : GenSf (TreapMap mugF))
    (hrunL : runLCS2 (envDoneS2 r snd order kids st) snd Option.none nm (CGoalL.done : CGoalL CSet) []
      (GenSf.ofGen gen0) = some (nex, g1))
    (hfin : MemFinS2 r snd order kids st b cape DATA FOL nm nex g1) :
    MemDoneCallS2 r snd order kids (fun _ => []) nout env (RKD SC0 MO0 inl Pf) P S xs st keep DN KIDS ML0 CB SCC CODE
      LSR JH CACHE0 b ML CACHE :=
  have H := comp_run_softChain2 rfl (by simp [memDCtx, nock_exec]) (envDoneS2 r snd order kids st) snd
    (EMDS env SC0 MO0 inl P Pf S st xs) (ExtSE (EMDS env SC0 MO0 inl P Pf S st xs))
    (fun msup => yOkS_xnE (fun y s h => eMDS_soft y s h) msup) nm true Option.none hcls CGoalL.done
    (fun _ _ _ e => by cases e) []
  memDoneCallS2_of_link r snd order kids nout env SC0 MO0 inl P Pf S xs hrs hPS st keep DN KIDS ML0 CB SCC CODE LSR JH
    CACHE0 b ML CACHE hQ hsh cape DATA FOL nm fuel hb hinfo CA1 hinl hik
    (XN (EMDS env SC0 MO0 inl P Pf S st xs) Option.none) (ExtSE (EMDS env SC0 MO0 inl P Pf S st xs))
    (fun y h => ⟨eMDS_of h, rfl, rfl⟩) (fun y z h hy => hy.2 (eMDS_of h))
    (H.1 (GenSf.ofGen genEntry) rfl) nex g1 hrunL (H.2 (GenSf.ofGen gen0) nex g1 rfl hrunL).2.2.1 hfin

/-- `MemDoneCallS2` reads its rest predicate only through its extension. -/
theorem memDoneCallS2_congr {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun} {kids : Noun → List Noun}
    {outC : Noun → List Noun} {nout : Noun → NeedOrd} {envK : CallEnv} {RR RR' : GenRest → Prop} {P : Noun → Prop}
    {S : Noun} {x : GenRest} {st : St Noun NeedOrd} {keep : Bool} {DN KIDS ML0 CB SCC CODE LSR JH CACHE0 b ML CACHE : Noun}
    (hRR : ∀ y, RR y ↔ RR' y)
    (H : MemDoneCallS2 r snd order kids outC nout envK RR P S x st keep DN KIDS ML0 CB SCC CODE LSR JH CACHE0 b ML CACHE) :
    MemDoneCallS2 r snd order kids outC nout envK RR' P S x st keep DN KIDS ML0 CB SCC CODE LSR JH CACHE0 b ML CACHE := by
  obtain ⟨cape, DATA, FOL, nm, fuel, hb, hinfo, CA1, hinl, nex, g1, hrunL, X, Y, hlink, hX, hY, rest⟩ := H
  exact ⟨cape, DATA, FOL, nm, fuel, hb, hinfo, CA1, hinl, nex, g1, hrunL, X, Y, hlink, hX, fun x1 hy => by
    obtain ⟨C1, C2, C3, C4, SURE, hc, hQ, hrest⟩ := hY x1 hy
    exact ⟨C1, C2, C3, C4, SURE, hc, qK_congr hRR hQ, hrest⟩, rest⟩

/-- **The needs of `req` are below `re` where `+soft-done` starts** (track W20): after the
`%done` run (`Raw.softReqEnd_of`), `+need-ord-alloc-regs` (grows `re`) and `+coerce-lazy` (keeps the
req fact on the run's tree, `Raw.coerceOK_holds`), as in `Raw.ab_finState`. -/
theorem reqNB_fin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {nex : NextL CSet} {g1 g3 : GenSf (TreapMap mugF)} {nedF : Need} {g2 : Comp.Gen (TreapMap mugF)} {u : Unit}
    (h1 : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : needOrdAllocRegs ord g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf (TreapMap mugF)) = some (u, g3)) :
    ∀ k s, HoonMap.get g3.soft k = some s → ∀ p ∈ s.req, NB g3.g.re p.2 := by
  have G1 := (Raw.gx_runLCS2 env snd nm Option.none CGoalL.done [] _ _ nex trivial trivial h1).1
  have r2 := ((Raw.nrk_needOrdAllocRegs ord).up.up g1.g _ g2 h2).re
  have G2 : Raw.GXL g2.re nex.laz := ⟨G1.1, fun y hy => Nat.lt_of_lt_of_le (G1.2 y hy) r2⟩
  have R1 : Raw.SoftReqLt g2 g1.soft := fun k e he p hp =>
    Raw.ndLt_mono (Raw.softReqEnd_of env snd nm nex g1 h1 k e he p hp) r2
  have R3 := Raw.coerceOK_holds.req _ _ _ _ _ _ _ h3 G2 R1
  exact fun k s hs p hp r hr => (R3 k s hs p hp).2 r ((Comp.mem_flatten _ _).mpr hr)

#check @reqNB_fin
#print axioms reqNB_fin

/-- **What the answer of `+soft-done` at the finish still asks** (track W20): `Comp.SoftRest` at
every entry of the soft map where it starts, the fields of `Comp.SoftEmitOK` that the run's invariant
`Comp.SoftEntG` does not give: `last`'s empty body, the sock, `CutOK` (`Comp.SoftDisj` between
entries is the run's, `Comp.softEnt_fin`; the needs of `req` below `re` are `reqNB_fin`; track W21:
the source registers of `req` below `re` are `Comp.softSrc_fin`; track W22: the sock is
`Comp.SoftEntP.less`, and `CutOK` follows from it and `Comp.ReqCut`, `Comp.cutOK_of`; track W23: the
needs of `req` `OrdAlloc`, `ReqCut`'s second half, are `reqOA_fin`: what is left is `last`'s empty body
and `Comp.ReqTop`, each source not the top register of its need; track W25: `ReqTop` is a theorem,
`Comp.softTop_fin`, and `Comp.SoftRest` is `last`'s empty body alone; track W27c: a theorem of the
run, `Comp.softRest_of_run`, so `DoneItems` is `doneItems_of_run`). -/
def SoftDoneItems (g3 : GenSf (TreapMap mugF)) : Prop :=
  ∀ k s, HoonMap.get g3.soft k = some s → Comp.SoftRest g3.g s

#check @SoftDoneItems

/-- **`MemFinS2` from its open items** (track W15): at every `ord` of the collapse and every answer
of `+need-ord-alloc-regs`, both finishes answer (`Comp.finishLFCS2_of`; the pessimized need's
facts from `kept_covers`, `kept_alloc`, `ordAlloc_bakeNeedOrd`, `bakeNeed_nb`) from
* `CovNode` at every node (a model fact of the collapse; holds with the fallback to a `%both`'s register, guard `W14`),
* `+soft-done`: its answer (track W16: the rest of `SoftDoneFin`, that it keeps the graphs, is
  `Comp.softDoneFin_fin`; its frame `SoftDoneSt` is `Raw.softDoneSt_treap`; track W20: of the
  answer only `SoftDoneItems`, `Comp.softDone_rest`),
* (track W21: that no block leads to the `%done` run's entry is a theorem of the run,
  `Comp.runLCS2_done_noInto`; it was a premise, executed at the 501 runs of the corpus,
  `checks/Ska/FinCoverCheck.lean`),
and the context's facts: `RunPre` and `SoftCases` of the run (as `Glue.doneRun_some` makes them),
every entry of the state `OrdAlloc` (`EntInv`, as `entInv_finalSt` gives it). -/
theorem memFinS2_of {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun} {kids : Noun → List Noun}
    {st : St Noun NeedOrd} {b : Noun} {cape : Cape} {DATA FOL : Noun} {nm : Nomm} {nex : NextL CSet}
    {g1 : GenSf (TreapMap mugF)}
    (hrunL : runLCS2 (envDoneS2 r snd order kids st) snd Option.none nm (CGoalL.done : CGoalL CSet) []
      (GenSf.ofGen gen0) = some (nex, g1))
    (hpre : RunPre (envDoneS2 r snd order kids st) snd true Option.none nm)
    (hT : SoftCases (envDoneS2 r snd order kids st) nm)
    (hml : SccLoop.EntInv (fun _ p => OrdAlloc p) st)
    (hcov : ∀ ord, shapeColT nex.laz cape = some ord → ∀ nedF g2, needOrdAllocRegs ord g1.g = some (nedF, g2) →
      Nodes (fun _ s => CovNode (TreapMap mugF) nedF cape s) 0 nex.laz)
    (hsd : ∀ ord, shapeColT nex.laz cape = some ord → ∀ nedF g2, needOrdAllocRegs ord g1.g = some (nedF, g2) →
      ∀ u g3, coerceLazyLS nedF cape nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf (TreapMap mugF)) = some (u, g3) →
        SoftDoneItems g3) :
    MemFinS2 r snd order kids st b cape DATA FOL nm nex g1 := by
  intro ord hcol nedF g2 h2
  have hent : NoInto g1.g nex.th.there := Comp.runLCS2_done_noInto hpre hT hrunL
  have hsd' : ∀ u g3, coerceLazyLS nedF cape nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf (TreapMap mugF)) =
      some (u, g3) → SoftDoneFin TreapMap.tap g3 nex.th.there := fun u g3 e3 =>
    softDoneFin_fin (fun m x hx => (TreapMap.mem_tap m x.1 x.2).1 hx) (fun m => Raw.tap_keys_nodup m) hrunL h2 e3
      (Comp.softDone_rest (fun m x hx => (TreapMap.mem_tap m x.1 x.2).1 hx) (fun m => Raw.tap_keys_nodup m) hpre hT
        hrunL h2 (hcov ord hcol nedF g2 h2) e3 (hsd ord hcol nedF g2 h2 u g3 e3) (reqNB_fin hrunL h2 e3)
        (reqOA_fin hrunL e3))
  have hge := (needOrdAllocRegs_ge ord g1.g nedF g2 h2).2
  have hnb : NB g2.re (bakeNeed nedF (Sock.mk cape DATA)).1 := bakeNeed_nb (fun r hr => (hge r hr).2) _
  have ha : OrdAlloc (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1) := by
    rw [bakeNeed_ord]; exact SccLoop.ordAlloc_bakeNeedOrd _ _
  refine ⟨finishLFCS2_of hpre hT Raw.softDoneSt_treap hrunL h2 (hcov ord hcol nedF g2 h2) hent hsd'
    (fun _ _ h => by cases h), fun prev hprev _ => ?_⟩
  refine finishLFCS2_of hpre hT Raw.softDoneSt_treap hrunL h2 (hcov ord hcol nedF g2 h2) hent hsd'
    fun b' np h => ?_
  cases h
  exact ⟨kept_covers _ prev cape (SccLoop.canon_of_ordAlloc ha), (SccLoop.kept_alloc _ _ cape ha (hml b prev hprev)).1,
    (fun e => by cases e), hnb⟩

#check @memFinS2_of
#print axioms memFinS2_of

/-- **What the finish of a member's `%done` run still asks of the model** (track W16), at the
run's answer `(nex, g1)` and the bell's cape: the open item of `memFinS2_of`, a model fact:
`+soft-done` answers (track W17: from `Comp.SoftEmitOK` at every entry and `Comp.SoftDisj` between
entries, `Comp.softDone_fin`, both EXECUTED at the 163 entries; track W20: asked as `SoftDoneItems`,
the fields of `Comp.SoftEmitOK` the run does not give).  Track W20: the item `CovNode` is gone, a
theorem (`covNode_of_run`, `memFinS2_of_items` in `Compiler/CompCovNode.lean`).  Track W21: the item
`NoInto` of the run's entry is gone, a theorem (`Comp.runLCS2_done_noInto`). -/
def DoneItems (cape : Cape) (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)) : Prop :=
  (∀ ord, shapeColT nex.laz cape = some ord → ∀ nedF g2, needOrdAllocRegs ord g1.g = some (nedF, g2) →
    ∀ u g3, coerceLazyLS nedF cape nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf (TreapMap mugF)) = some (u, g3) →
      SoftDoneItems g3)

#check @DoneItems

/-- **`DoneItems` is a THEOREM of the `%done` run** (track W27c): `+soft-done`'s `SoftDoneItems` is
`Comp.softRest_of_run` (every entry's `last` has an empty body, `Comp.SoftEntG.lastNil`, kept by the
body frame of every step, `Comp.OkUp`).  So the hypothesis `DoneItems` of `memFinS2_of_items` and of
its callers can be discharged from the run's `RunPre` and `SoftCases`. -/
theorem doneItems_of_run {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {cape : Cape}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hpre : RunPre env snd true Option.none nm) (hT : SoftCases env nm)
    (hrunL : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1)) :
    DoneItems cape nex g1 :=
  fun _ _ _ _ h2 _ _ h3 => Comp.softRest_of_run hpre hT hrunL h2 h3

#check @doneItems_of_run
#print axioms doneItems_of_run

end Compiler
end Formalization

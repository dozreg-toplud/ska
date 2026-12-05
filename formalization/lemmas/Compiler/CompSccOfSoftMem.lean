import lemmas.Compiler.CompSccOfSoftOneRunSoft
import lemmas.Compiler.CompSccLoopSoftMemDone2
import lemmas.Compiler.CompSccOfSweep

/-!
# The `%done` pass of a loop member on the fixed soft model: the restatement (track K29)

The loop gate's leaf `doneCall` is `MemDoneCallS2` (`CompSccLoopSoftMemDone2.lean`: the run
`runLCS2` on `envDoneS2`).  `memDoneCall_ofS` (`CompSccOfSoft.lean`) concludes the OLD
`MemDoneCallS` (`runLCS`, with `hreq` and `isRun`).  Here is its restatement on the fixed model,
the twin for a member of `oneRunS_of_link` / `oneRunS_of_softChain` (one bell):

* `MemFinS2`: the model's facts of the member's `%done` compile (the tail of `MemDoneCallS2`
  after its run link: `+shape-collapse`, no argument left, the registers, `+sure-of`, the two
  `finishLFCS2`); model-only, no pill in it.
* **`memDoneCallS2_of_link`**: `MemDoneCallS2` at the rest predicate `RKD SC0 MO0 inl Pf` of any
  kind, from the loop's `QK` and the members' `sure` entries at the cache of the call, `+inlined`
  keeping it (`InlKeep`), a threaded run link of `runLCS2` at ANY pair `X`, `Y` that starts at
  `EMD` and ends in `EMDS`, and `MemFinS2`.  The cache clause is read from `EMDS`.
* **`memDoneCallS2_of_softChain`**: its instance at the soft class (`comp_run_softChain2` at
  `XN EMDS ~`, `ExtSE EMDS`): what is left is `SoftChainOk2 .. true ..` of the member's nomm.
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
`MemDoneCallS2` after the run link, for the answer `(nex, g1)` of `runLCS2`. -/
def MemFinS2 (r : RealCfg) (snd : Nomm → NeedOrd → Bool) (order : List Noun) (kids : Noun → List Noun)
    (st : St Noun NeedOrd) (b : Noun) (cape : Cape) (DATA FOL : Noun) (nm : Nomm) (fuel : Nat) (nex : NextL CSet)
    (g1 : GenSf (TreapMap mugF)) : Prop :=
  ∃ ord, shapeCol fuel nex.laz cape = some ord ∧ nex.th.args = [] ∧
    ∃ (nedF : Need) (g2 : Gen (TreapMap mugF)), needOrdAllocRegs ord g1.g = some (nedF, g2) ∧
    ∃ sur, sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some sur ∧
      (∃ s, finishLFCS2 (S := CSet) (Map := TreapMap mugF) (envDoneS2 r snd order kids st) snd TreapMap.tap nm ord cape
        (fun n => bakeNeed n (Sock.mk cape DATA)) = some s) ∧
      ∀ (prev : NeedOrd), st.ml b = some prev →
        msgOrdKept (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1) prev cape ≠ needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1 →
        ∃ s, finishLFCS2 (S := CSet) (Map := TreapMap mugF) (envDoneS2 r snd order kids st) snd TreapMap.tap nm ord cape
          (fun n => bakeNeed n (Sock.mk cape DATA)) (some ((⟨Sock.mk cape DATA, FOL⟩ : Bell), (msgOrdKept (needToOrd (bakeNeed nedF (Sock.mk cape DATA)).1) prev cape))) = some s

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
    (hfin : MemFinS2 r snd order kids st b cape DATA FOL nm fuel nex g1) :
    MemDoneCallS2 r snd order kids (fun _ => []) nout env (RKD SC0 MO0 inl Pf) P S xs st keep DN KIDS ML0 CB SCC CODE
      LSR JH CACHE0 b ML CACHE := by
  have hE0 : EMD env SC0 MO0 inl P Pf S st xs (cuRest CA1) := eMD_start hPS hQ (hrs ▸ hsh) hik
  refine ⟨cape, DATA, FOL, nm, fuel, hb, hinfo, CA1, hinl, nex, g1, hrunL, X, Y, hlink, hX _ hE0, ?_, hfin⟩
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
      (EMDS env SC0 MO0 inl P Pf S st xs) (ExtSE (EMDS env SC0 MO0 inl P Pf S st xs)) [] true Option.none nm)
    (nex : NextL CSet) (g1 : GenSf (TreapMap mugF))
    (hrunL : runLCS2 (envDoneS2 r snd order kids st) snd Option.none nm (CGoalL.done : CGoalL CSet) []
      (GenSf.ofGen gen0) = some (nex, g1))
    (hfin : MemFinS2 r snd order kids st b cape DATA FOL nm fuel nex g1) :
    MemDoneCallS2 r snd order kids (fun _ => []) nout env (RKD SC0 MO0 inl Pf) P S xs st keep DN KIDS ML0 CB SCC CODE
      LSR JH CACHE0 b ML CACHE :=
  memDoneCallS2_of_link r snd order kids nout env SC0 MO0 inl P Pf S xs hrs hPS st keep DN KIDS ML0 CB SCC CODE LSR JH
    CACHE0 b ML CACHE hQ hsh cape DATA FOL nm fuel hb hinfo CA1 hinl hik
    (XN (EMDS env SC0 MO0 inl P Pf S st xs) Option.none) (ExtSE (EMDS env SC0 MO0 inl P Pf S st xs))
    (fun y h => ⟨eMDS_of h, rfl, rfl⟩) (fun y z h hy => hy.2 (eMDS_of h))
    ((comp_run_softChain2 rfl (by simp [memDCtx, nock_exec]) (envDoneS2 r snd order kids st) snd _ _
      (fun msup => yOkS_xnE (fun y s h => eMDS_soft y s h) msup) [] nm true Option.none hcls CGoalL.done
      (fun _ _ _ e => by cases e)).1 (GenSf.ofGen genEntry) rfl) nex g1 hrunL hfin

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

end Compiler
end Formalization

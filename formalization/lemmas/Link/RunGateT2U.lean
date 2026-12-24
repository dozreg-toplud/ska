import lemmas.Link.Drv.RunGateT2
import lemmas.Link.Drv.NeedRead
import lemmas.Link.Mono.RunGate
import lemmas.Link.RunSM
import lemmas.Link.State.ColeRing

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The text `HT2U` from the kit's gate of `+run` at `mono` `&` (track RUM, run one, 2026-12-24)

The twin of track DRV's `t2_of_gate` (`lemmas/Link/Drv/RunGateT2.lean`) for the walk by subject.  The trap of
`+run` at `mono` `&` will end as a generated theorem of the gate (entry `'s6/comp/$/run/$@M'` of
`tools/linkgen/spec-rum.txt`, NOT WRITTEN YET).  This file pays, before that theorem exists, every binder of it at
the instance that `MonoRunL` (`lemmas/Link/Mono/Cut.lean`) asks: the table `tabX ..` of the state and the door of
`member` with the state's `code.long-ska`, `jets.long-ska`, `jets-hot = ~`.

* **`RunGateStmtM D fRun fCn`**: the statement the gate at `&` is PLANNED to have: `RunGateStmt` of DRV's file
  (PIL's gate at `|`, word for word) with three differences:
    1. the laws are `RunLawsM` (the walk at `&` reads neither the sure need nor the test `sof`), and the binders
       `hsur`, `hsof` are gone;
    2. the model is the run `runSM` (`lemmas/Link/RunSM.lean`: the Hoon at `mono` `&` on every state), the flag of
       the sample is `&`;
    3. the leaf `hcn` is asked at the bells of a set `BS` only, and the binder `hin` says that the direct callees
       of the nomm are in `BS` (`HT2U` gives the leaf at the direct callees of the code nomm only: Hoon 4004).
  The rest (`hless`, `hmk`, `hsnd`, `hsup`, the ties to the tables, and the slot fact `hlib` of the library core
  that the link of `+mean-konst` reads, after `hjh`) is PIL's.
  IT IS A PLAN, NOT A COPY: when the gate's entry is generated, this text is replaced by the generated one and
  `ht2u_of_gate` follows (a binder for the ring of a jetted call may join, see the track's report).
* **`ht2u_of_gate`**: `RunGateStmtM D runFol Gen.Cnd.fol1 → HT2U ..` at that instance, under `InvB`, `FlagsOK`,
  `FlagsIn`, `TabOK` of the table, and `hD` (the `den` of the gate's context at the door).

How each binder is paid: as in `t2_of_gate`, but `hsnd` from `sndD_unary` (the nomm is the code nomm of `func`),
`hmk` from `scan_closed` at the code nomm, `BS := (· ∈ infoB nm)`, and the model of `HT2U` (`liftS (runLCHR ..
true ..)` at `GenSf.ofGen gen0`) is the run `runSM` there by `runSM_gen0`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- **The statement of the kit's gate of `+run` at `mono` `&`** (see the head of the file), at the goal `%done`, the
empty region and no `sup`: every caller of `+run` passes these (Hoon 3439, 3531, 3551) and the bell of the gate knows
them as a constant, so the kit's theorem exists at these values only. -/
def RunGateStmtM (D : Noun → Prop) (fRun fCn : Noun) : Prop :=
  ∀ (lib : Lib) {bat pay sofs : Noun} (g : GenSf (TreapMap Hoon.mugF)) (c : CacheX)
    (hctx : D (C bat (C (genSfNoun g (Frame.cacheNoun c) sofs) pay))) (nomm : Nomm) (hrun : g.g.drop = false)
    (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1)
    (hjh : slot? 54 pay = some (A 0)) (hlib : slot? 255 pay = some Pill.lib) {ε : Type} {Le : ε → ε → Prop} (R : CacheX → List Bell → CacheX → Prop)
    (P : CacheX → Prop) (E : CacheX → ε) (B : List Bell → CacheX → ε → Prop) (L : GrowLaws Le R E B)
    (env : ε → CallEnv) (e0 : ε) (W : RunLawsM Le P E env e0) (snd : Nomm → NeedOrd → Bool) (cod : CodeTab)
    (callm : FinMap Bell Noun) (h_code : slot? 52 pay = some (codeTabNoun cod))
    (hcall : slot? 6846 pay = some (FinMap.toNoun (fun x => x) callm))
    (hpure : (env e0).pure = fun b => (cod.pure b).getD false) (hcod : (env e0).cod = cod.pure)
    (hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void)
    (hring : (env e0).ring = fun b => Ana.Treap.get callm b)
    (hcr : ∀ (bc : Bell) (u : Noun), Ana.Treap.get callm bc = some u → (ringOfNoun u).toNoun = u)
    (hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v) (hsnd_eq : snd = sndOf cod.nomm)
    (hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 nomm)
    (hsup : ∀ s, (Option.none : Option Nomm) = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s)
    (hmk : ∀ bm ∈ Formalization.Link.meanB nomm, ∃ v, meanKonstC cod bm = some v)
    (BS : Bell → Prop) (hin : ∀ bi ∈ Formalization.SkaModel.Total.infoB nomm, BS bi)
    (hcn : ∀ (b : Bell) (g1 : Gen TMk) (soft1 : TMk SoftCall) (sofp1 : TMk SoftPart) (c1 : CacheX)
      (nd : NeedOrd), BS b → g1.drop = false → P c1 → (env e0).need b = some nd →
      ArmGrow R P E B (readM fun e => (env e).need b) (⟨g1, soft1, sofp1⟩ : GenSf (TreapMap Hoon.mugF)) c1
        (nd, ⟨g1, soft1, sofp1⟩)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C fCn (C b.toNoun (C bat (C (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c1) sofs)
            pay)))) fCn =
            some (Tone.zero (C nd.toNoun (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c') sofs))))),
    P c → ∀ r, runSM (env e0) snd (Option.none : Option Nomm) nomm (CGoalL.done : CGoalL LS) ([] : List Nat) g = some r →
      ArmGrow R P E B (fun e => runSM (env e) snd (Option.none : Option Nomm) nomm (CGoalL.done : CGoalL LS) ([] : List Nat)) g c r
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C fRun (C (C (flag true) (C nomm.toNoun (C (goalNoun (CGoalL.done : CGoalL LS)) (C (listNoun A ([] : List Nat))
            (unitNoun Nomm.toNoun (Option.none : Option Nomm)))))) (C bat (C (genSfNoun g (Frame.cacheNoun c) sofs) pay)))) fRun =
            some (Tone.zero (C (nextNoun r.1) (genSfNoun r.2 (Frame.cacheNoun c') sofs))))

/-- **The text `HT2U` at the instance of `MonoRunL`, from the kit's gate of `+run` at `mono` `&`**: every binder
of the gate is paid at the table of the state and the door of `member`.  `hD` is the `den` of the gate's context
at the door; `hco` is "every value of `call.cole` is the noun of a ring" (`ColeRing`, an antecedent of `MonoRunL`:
the gate's binder `hcr`, which the join of the direct call of `%2` reads); `hfi` is "a bell with flags has code" (`FlagsIn`, the antecedent of `MonoRunL` after `ColeRing`);
`ht` is `tabOK_tabX` at the caller. -/
theorem ht2u_of_gate {D : Noun → Prop} (H : RunGateStmtM D runFol Gen.Cnd.fol1)
    {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs}
    {sccs : FinMap Bell (FinMap Bell Unit)} {scc : FinMap Bell Unit} {inl : FinMap Bell Nomm}
    (hI : InvB lib L) (hfl : FlagsOK L.code j.flags) (hfi : FlagsIn j.flags L.code)
    (hco : Formalization.SkaModel.Total.ColeRing j.cole)
    (ht : Total.TabOK (tabX sccFuelX L j sccs scc inl))
    (S : Bell → List Bell × List Bell) (func : Bell) (scN pend callsN mlN bN : Noun)
    (hD : ∀ (c : CacheX), D (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN
      (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) callsN)) (A 0) mlN bN))
    (ml : Drv.Tbl NeedOrd) (V : Drv.Cache) :
    HT2U (tabX sccFuelX L j sccs scc inl) S func scN
      (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) callsN)) mlN bN ml V := by
  intro P W nm hnm hleaf c hPc rs hrs
  have hnomm : (codeTabOf j.flags L.code).nomm = (tabX sccFuelX L j sccs scc inl).code :=
    Shape.codeTab_nomm j.flags L.code
  have hpur : (codeTabOf j.flags L.code).pure = (tabX sccFuelX L j sccs scc inl).flag :=
    RunT2.codeTab_pure hfl hfi
  have hso : SndOK (sndOf (tabX sccFuelX L j sccs scc inl).code) := sndOK_sndOf _
  have hgen : ∀ (C : Drv.Cache),
      runSM (Drv.envOf (tabX sccFuelX L j sccs scc inl) (S func).1 ml [] C)
        (sndOf (tabX sccFuelX L j sccs scc inl).code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) =
      liftS (runLCHR (S := LS) (Map := TM) (Drv.envOf (tabX sccFuelX L j sccs scc inl) (S func).1 ml [] C)
        (sndOf (tabX sccFuelX L j sccs scc inl).code) true Option.none nm CGoalL.done []) (GenSf.ofGen gen0) :=
    fun C => runSM_gen0 hso Option.none nm CGoalL.done []
  obtain ⟨c', asks, hR, hP', hG, hN⟩ :=
    H rpLib (bat := memBat) (pay := memPay scN (C (Frame.codeNoun j.flags L.code)
        (C (Frame.jetsNoun j pend) callsN)) (A 0) mlN bN) (sofs := A 0) (GenSf.ofGen gen0) c (hD c) nm
      rfl (pay_l2 _ _ _ _ _) (pay_l1 _ _ _ _ _) (memPay_s54 _ _ _ _ _)
      ((slot_part (memPay_ctx _ _ _ _ _) (by rfl) (by rfl) (by rfl)).symm.trans Shape.drvK_lib)
      (RU (tabX sccFuelX L j sccs scc inl) S func) P (cacheOf : CacheX → Drv.Cache) BU
      (growLaws_U (tabX sccFuelX L j sccs scc inl) S func)
      (fun C => Drv.envOf (tabX sccFuelX L j sccs scc inl) (S func).1 ml [] C) V W
      (sndOf (tabX sccFuelX L j sccs scc inl).code) (codeTabOf j.flags L.code) j.cole
      ((RunT2.memPay_s52 _ _ _ _ _ _).trans (congrArg some (codeNoun_tab j.flags L.code)))
      (memPay_s6846 _ _ _ _ _ _ j pend)
      (by rw [hpur]; rfl) (by rw [hpur]; rfl)
      (fun b' m h => scan_less hI b' m (by rw [← Shape.codeTab_nomm j.flags L.code]; exact h)) rfl hco
      (fun b' v hv => by
        have h2 := meanKonstC_meanKonstF _ _ _ hv
        rw [hnomm, hpur] at h2
        show (Drv.konstOf (tabX sccFuelX L j sccs scc inl) b').getD Option.none = v
        unfold Drv.konstOf
        rw [h2]; rfl)
      (by rw [hnomm])
      (by rw [hnomm]; exact sndD_unary ht hnm) (fun s hs => by cases hs)
      (fun b' hb' => by
        obtain ⟨m', hm'⟩ := scan_closed hI func nm hnm b' (RunT2.meanB_sub_callB nm b' hb')
        exact RunT2.meanKonst_code hI j.flags hm')
      (fun b' => b' ∈ infoB nm) (fun b' hb' => hb')
      (fun b' g1 soft1 sofp1 c1 nd hb' hd hP1 hnd => hleaf b' ⟨g1, soft1, sofp1⟩ c1 nd hb' hd hP1 hnd)
      hPc rs ((hgen V).trans hrs)
  exact ⟨c', asks, hR, hP', ⟨(hgen _).symm.trans hG.1, fun e2 he2 => (hgen e2).symm.trans (hG.2 e2 he2)⟩, hN⟩

end Formalization.Link

#print axioms Formalization.Link.ht2u_of_gate

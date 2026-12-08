import lemmas.Glue.DireMap
import lemmas.Ska.DefFirstRunStraight
import lemmas.Ska.DownParFinOf
import lemmas.Compiler.PokeLinkOpt

/-!
# `NaryFacts` ASSEMBLED from the run facts (track L2 of 2026-12-09, glue)

`Glue.NaryFacts F W` (`Glue/DireMap.lean`) asks four facts of every straight of the n-ary soft finish
`finishLFCS2` at the data `F`, at the states of `W`: `SoftCntSt`, `DefFirst`, `DownPar`, `ReadsLoop`.
It is a premise of `direParts_of` (`hD`'s `leaves.naryCls`) and, through `refOptFacts_of`
(`Glue/LeftModel.lean`), of the field `callee`, the three soft contracts' `facts` and the narrowing of
`hO` (report `track-MAP1.md`, section 1.6).  No theorem gave it.  Each of the four has a route theorem
that asks NAMED RUN FACTS: here they are glued, every premise stated as the route theorem asks it.

* `RunGlobals`: the run facts with no finish in them: `RunCondAt` (U / C11),
  `DMOAsk (AndI DI SoftSt)` (EXECUTED, C9t), `MidKeeps (RobustKids N)` (O50); track CU7: no count
  at `+sect` (`DISectCount`, then `DISectDefs`: a theorem).
* `FinCtx env snd nm ord less`: the context of the run at one soft finish, `RunPre`, `SoftCases`,
  `CovNode` (the three premises of `softCntSt_of`, which `downPar_finishLFCS2_treap` shares); NOT a
  run fact: at `finT` a theorem (track L3, `naryCtx_finT`, `Glue/FinEnv.lean`).  `NaryCtx F W`: it at
  every finish `NaryFacts F W` reads.
* `FinRunFacts env snd nm ord less bake pes`: the run facts at one soft finish: `DFRunEnd`,
  `DFStages` (`defFirst_finishLFCS2_treap`), `FinQuietAsk` (W29), `ArgNoKey` at the finish's states
  (`downPar_finishLFCS2_treap`).
* `StrRunFacts s`: the facts of the straight the finish returns that `readsLoop_of_robust` asks: a
  robust kid at every reachable bad block, `RubLoop`.
* **`finFacts_of_run`**: the four facts at ONE finish (any environment, `bake`, `pes`); `StInv` is
  `stInv_finishLFCS2_treap`, `TotInv` is `totInv_finishLFCS2_treap` (theorems).
* `NaryRunFacts F W`: `RunGlobals`, `FinRunFacts` at every pair of `W` and `F` (the sock's bake, the
  bell's `pes`), `StrRunFacts` of every straight there.
* **`naryFacts_of`**: `NaryFacts F W` from `NaryCtx F W` and `NaryRunFacts F W` (`BakeRegs` is
  `bakeRegs_bakeNeed`).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The run facts with no finish in them** (named premises; global): the cond fact of the run at
every sub-run (`RunCondAt`, I; under `CondStepOpen`, lines U and C11), the state facts of the mean
run's product (`DMOAsk`, STATE; EXECUTED, C9t), and the one per-pass fact of the optimizer's loop
(`MidKeeps`, SIM; O50).  Track CU7: the field `cnt` (the definitions at `+sect`, `DISectDefs CondCk`,
which C13 put in place of the count `DISectCount`) is GONE: a theorem of the run's count above the
floor of the definitions (`Raw.sectCnt_at`) and of `MI`'s source clause in the product `DMO`. -/
structure RunGlobals : Prop where
  rc : Raw.RunCondAt (S := CSet) (Map := TreapMap mugF)
  ask : Raw.DMOAsk (S := CSet) (Map := TreapMap mugF) (Γ := Comp.Gen (TreapMap mugF) × Comp.CGoalL CSet)
    (Raw.AndI Raw.DI Raw.SoftSt)
  mid : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N)

/-- **The context of the run at one soft finish** (the three premises of `softCntSt_of`, which
`downPar_finishLFCS2_treap` shares): `RunPre`, `SoftCases`, and `CovNode` at every node of the
`%done` run's lazy need.  Not a run fact: at the reference's environment `envD` by `refRun_pre` and
`covNode_of_run`, at `finT`'s by `finCtx_tab` (track L3, `Glue/FinEnv.lean`). -/
structure FinCtx (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) :
    Prop where
  pre : Comp.RunPre env snd true Option.none nm
  cases : Comp.SoftCases env nm
  cov : ∀ nex g1 nedFinal g2,
    Comp.runLCS2 (S := CSet) (Map := TreapMap mugF) env snd Option.none nm Comp.CGoalL.done []
      (Comp.GenSf.ofGen Comp.gen0) = some (nex, g1) →
    (Comp.needOrdAllocRegs ord : Comp.CM (TreapMap mugF) Comp.Need) g1.g = some (nedFinal, g2) →
    Comp.Nodes (fun _ s => Comp.CovNode (TreapMap mugF) nedFinal less s) 0 nex.laz

/-- **The run facts at one soft finish** (named premises, each as its route theorem asks it): the
run's end `DFRunEnd` (I; line O51) and the stages `DFStages` (`softTry`; `pes` a theorem, track DF1), both of
`defFirst_finishLFCS2_treap`, the quiet clause `FinQuietAsk` (EXECUTED; `FinNodeAsk` follows by W29's `finNodeAsk_of`) and `ArgNoKey` at the finish's
states (S; EXECUTED), both of `downPar_finishLFCS2_treap`.  (Track L3: the run's context `RunPre`,
`SoftCases`, `CovNode` left this record for `FinCtx`, a theorem at `finT`.) -/
structure FinRunFacts (env : Comp.CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd)
    (less : Cape) (bake : Comp.Need → Comp.Need × List (Nat × Noun)) (pes : Option (Bell × NeedOrd)) : Prop where
  dfEnd : Raw.DFRunEnd (S := CSet) (Map := TreapMap mugF) env snd nm
  dfStages : Raw.DFStages (S := CSet) (Map := TreapMap mugF) env snd TreapMap.tap nm ord less bake pes
  finQuiet : Raw.FinQuietAsk (S := CSet) (Map := TreapMap mugF) env snd nm
  argNoKey : ∀ g4 : Comp.Gen (TreapMap mugF),
    Raw.FinState (S := CSet) env snd TreapMap.tap nm ord less bake g4 → Raw.ArgNoKey g4.cond g4.blocks

/-- **The facts of a returned straight that `readsLoop_of_robust` asks** (named premises; S;
EXECUTED, tracks O48b, O50, O50b): a robust kid of level `3` at every reachable bad block, and
`RubLoop`. -/
structure StrRunFacts (s : Straight (TreapMap mugF)) : Prop where
  kids : ∀ B, Opt.Reach s.blocks B → Opt.BadAt s.nargs s.blocks B →
    Opt.KidAtR s.blocks (Opt.ExN s.blocks true true true 2) true true B
  rub : RubLoop s.blocks

/-- **The four facts of `NaryFacts` at ONE soft finish, from the run facts** (track L2 of
2026-12-09): `SoftCntSt` by `softCntSt_of`, `DefFirst` by `defFirst_finishLFCS2_treap`, `DownPar` by
`downPar_finishLFCS2_treap`, `ReadsLoop` by `readsLoop_of_robust` at `StInv`
(`stInv_finishLFCS2_treap`) and `TotInv` (`totInv_finishLFCS2_treap`), both theorems. -/
theorem finFacts_of_run (G : RunGlobals) {env : Comp.CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {ord : NeedOrd} {less : Cape} {bake : Comp.Need → Comp.Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {s : Straight (TreapMap mugF)} (hX : FinCtx env snd nm ord less) (hF : FinRunFacts env snd nm ord less bake pes)
    (hB : Comp.BakeRegs bake)
    (hS : StrRunFacts s)
    (h : Comp.finishLFCS2 (S := CSet) env snd TreapMap.tap nm ord less bake pes = some s) :
    Raw.SoftCntSt (S := CSet) (Map := TreapMap mugF) env snd nm ord less ∧ Opt.DefFirst s.blocks ∧
      Opt.DownPar s.blocks ∧ ReadsLoop (Ana.pickR FinMap) s.nargs s.blocks := by
  have hC := Raw.softCntSt_of hX.pre hX.cases hX.cov
  have hD := Raw.defFirst_finishLFCS2_treap hF.dfEnd hF.dfStages hC (Raw.softEntEnd_of hX.pre hX.cases hX.cov) hB h
  have hW := Raw.downPar_finishLFCS2_treap h hX.pre hX.cases hX.cov G.rc G.ask
    (Raw.finNodeAsk_of (Raw.meanRunEnd_of G.rc (Raw.bodyKeepAt_runLCS2 (S := CSet) (Map := TreapMap mugF)) G.ask)
      hF.finQuiet) hB hF.argNoKey
  obtain ⟨ρ, hI⟩ := Raw.stInv_finishLFCS2_treap h
  exact ⟨hC, hD, hW, readsLoop_of_robust G.mid hI (totInv_finishLFCS2_treap h hC hB hD hW) hS.kids hS.rub⟩

/-- **The run's context at every finish `NaryFacts F W` reads** (a state of `W`, the data `F`, the
bell's sock): `FinCtx` at the finish's environment, `+sound` of the state's table, `F`'s nomm and
shape, the sock's cape.  At `F := finT`, `W := Rd17 ArP` a theorem (`naryCtx_finT`). -/
def NaryCtx (F : FinData) (W : PSt → Bell → Prop) : Prop :=
  ∀ (st : PSt) b0 b env nm ord (pes : Option NeedOrd) cape data, W st b0 → F st b env nm ord pes →
    b.less = Sock.mk cape data → FinCtx env (snP st.long) nm ord cape

/-- **The run facts of `NaryFacts F W`** (named premises; one bundle): the global ones, the run facts
at every finish `NaryFacts` reads (a state of `W`, the data `F`, the bell's sock baked, the bell's
`pes`), and the facts of every straight such a finish returns. -/
structure NaryRunFacts (F : FinData) (W : PSt → Bell → Prop) : Prop where
  glob : RunGlobals
  run : ∀ (st : PSt) b0 b env nm ord (pes : Option NeedOrd) cape data, W st b0 →
    F st b env nm ord pes → b.less = Sock.mk cape data →
    FinRunFacts env (snP st.long) nm ord cape (fun n => Comp.bakeNeed n (Sock.mk cape data))
      (pes.map fun np => (b, np))
  str : ∀ (st : PSt) b0 b env nm ord (pes : Option NeedOrd) cape data (s : Straight (TreapMap mugF)), W st b0 →
    F st b env nm ord pes → b.less = Sock.mk cape data →
    Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
      (fun n => Comp.bakeNeed n (Sock.mk cape data)) (pes.map fun np => (b, np)) = some s →
    StrRunFacts s

/-- **`NaryFacts F W` FROM THE RUN FACTS** (track L2 of 2026-12-09; MAP1 section 3 item 3):
`finFacts_of_run` at every finish, `BakeRegs` by `bakeRegs_bakeNeed`; the run's context `NaryCtx F W`
(track L3: at `finT` a theorem, `naryCtx_finT`). -/
theorem naryFacts_of {F : FinData} {W : PSt → Bell → Prop} (hX : NaryCtx F W) (H : NaryRunFacts F W) :
    NaryFacts F W :=
  fun st b0 b env nm ord pes cape data s hw hF hl hs =>
    finFacts_of_run H.glob (hX st b0 b env nm ord pes cape data hw hF hl)
      (H.run st b0 b env nm ord pes cape data hw hF hl) (Comp.bakeRegs_bakeNeed _)
      (H.str st b0 b env nm ord pes cape data s hw hF hl hs) hs

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @RunGlobals
open Formalization SkaModel Glue in
#check @FinCtx
open Formalization SkaModel Glue in
#check @NaryCtx
open Formalization SkaModel Glue in
#check @FinRunFacts
open Formalization SkaModel Glue in
#check @StrRunFacts
open Formalization SkaModel Glue in
#check @NaryRunFacts
open Formalization SkaModel Glue in
#check @finFacts_of_run
open Formalization SkaModel Glue in
#check @naryFacts_of
open Formalization SkaModel Glue in
#print axioms finFacts_of_run
open Formalization SkaModel Glue in
#print axioms naryFacts_of

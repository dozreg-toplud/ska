import lemmas.Ska.MeanSafeOf
import lemmas.Ska.MeanRunEndOf
import lemmas.Ska.SoftCntStOf
import lemmas.Ska.TotInvFinish
import lemmas.Ska.TotInvPesKey
import lemmas.Ska.DownParVSoftProd
import lemmas.Ska.BodyKeepRun

/-!
# `DownPar` of the n-ary soft straight on treaps, from the run (track W28c)

C7's `downPar_finishLFCS2` (`Ska/DownParVEmit.lean`) at the glue's instance (the treaps, `+tap:by`),
with the premises that are theorems given: the two facts of `tapS` (`TreapMap.mem_tap`,
`tap_keys_nodup`), `SoftEntEnd` (`softEntEnd_of`), `SoftDonePre` (`softDonePre_of`, which asks
`SoftEmitAsk`), and O41's `KeyDefFree` where `+to-straight` is handed (K1's `keyDefFree_finState_treap`,
its `SoftCntSt` by `softCntSt_of`, W28b).  Left: `RunEndDPV`'s open step at `DI` (`runEndDPV_cond`, tracks C9h, C9i, C9j:
`DISectF`, now from `DISoftAt`, the soft clause where a `%6` arm forks, and `DISectCond`, the cond fact of `+sect`;
track C9k: `DISectCond` from `DISoftAt`, `RunCondAt` and `BodyKeepAt` (run facts, EXECUTED) and `DISectCount`, the count), `SoftEmitAsk` (track W28g: `MeanRub`'s `OkAt` half,
`MeanRubOk`, alone), `ArgNoKey` (EXECUTED), and
at a pessimized need (`pes ≠ ~`) that `+coerce-soft` keeps `KeyDefFree` (`PesSt`; at `pes = ~` it is
`fun _ _ _ _ h => h`).  Track C9p: `RunEndDPV` from the product `DI × SoftSt` (`runEndDPV_prod`): the false
`DISoftAt` is gone; in its place the open `SoftSt` half of `+sect` (`SoftStOpen`; track C9q: the 13 other halves
proved, and `PLFresh` is gone: `RunPost.grow` of `runOK_runLCS2`; track C9r: `+sect`'s half proved, `softSt_sect`,
and `SoftStOpen` is gone).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S]

/-- **`DownPar` of the n-ary soft straight on treaps** (track W28c): `downPar_finishLFCS2` with
`SoftEntEnd`, `SoftDonePre` and `KeyDefFree` from the run (`RunPre`, `SoftCases`, `CovNode`, the
`bake`'s `BakeRegs`).  It asks `RunEndDPV` only through its open step at `DI` (tracks C9h, C9i, C9j,
`runEndDPV_cond`: `DISectF` by `diSectF_of` from `DISoftAt` and `DISectCond` at the cond ghost `CondCk`; track
C9k: `DISectCond` by `diSectCond_of` from `DISoftAt`, the run facts `RunCondAt`, `BodyKeepAt` (EXECUTED; track U9: the
theorem `bodyKeepAt_runLCS2`, no premise) and the count `DISectCount`; track C9p: through the product `DI × SoftSt`, `runEndDPV_prod`, so `DISoftAt` (FALSE,
`not_diSoftAt`) is replaced by `PLFresh` (EXECUTED) and the open `SoftStOpen`; track C9q: `+sect`'s half alone, no
`PLFresh`; track C9r: no `SoftStOpen`, `softSt_sect`), `SoftEmitAsk` (`MeanRubOk` per entry; track C9s, W28v's
patch: from the run's end, `softEmitAsk_of_run` of `MeanRunEnd`; track C9t: `MeanRunEnd` is `meanRunEnd_of`, the run's end of
`kuStepsGS_DMO` over `kuStepsGS_prod`, asking the state facts `DMOAsk` (EXECUTED); and the node clause `FinNodeAsk`
(EXECUTED)), `ArgNoKey` at the finish's state, and that
`+coerce-soft` at a bell keeps `KeyDefFree` at the need `finPes` reads: a theorem since K2
(`keyDefFree_pesSt_treap`; the premise `hKp` is gone).  Track C13: the count `DISectCount` is GONE: the product runs at the req
potential and the switch `Sm = true` (`kuStepsGS_prod`).  Track CU7: the definitions at `+sect` (`DISectDefs`, the
premise `hdf` C13 put in its place) are GONE too: the count above the floor (`sectCnt_at`), and `MI.out` of the product `DMO`. -/
theorem downPar_finishLFCS2_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd}
    {less : Cape} {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    {c : Straight (Compiler.TreapMap Hoon.mugF)}
    (h : finishLFCS2 (S := S) env snd Compiler.TreapMap.tap nm ord less bake pes = some c)
    (hpre : Comp.RunPre env snd true Option.none nm) (hC : Comp.SoftCases env nm)
    (hcov : ∀ nex g1 nedFinal g2,
      runLCS2 (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd Option.none nm CGoalL.done []
        (GenSf.ofGen gen0) = some (nex, g1) →
      (needOrdAllocRegs ord : CM (Compiler.TreapMap Hoon.mugF) Need) g1.g = some (nedFinal, g2) →
      Nodes (fun _ s => CovNode (Compiler.TreapMap Hoon.mugF) nedFinal less s) 0 nex.laz)
    (hrc : RunCondAt (S := S) (Map := Compiler.TreapMap Hoon.mugF))
    (hask : DMOAsk (S := S) (Map := Compiler.TreapMap Hoon.mugF) (Γ := Comp.Gen (Compiler.TreapMap Hoon.mugF) × CGoalL S) (AndI DI SoftSt))
    (hF : FinNodeAsk (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm)
    (hB : BakeRegs bake)
    (hA : ∀ g4 : Comp.Gen (Compiler.TreapMap Hoon.mugF), FinState (S := S) env snd Compiler.TreapMap.tap nm ord less bake g4 → ArgNoKey g4.cond g4.blocks) :
    DownPar c.blocks :=
  have hT : ∀ m x, x ∈ Compiler.TreapMap.tap m → HoonMap.get m x.1 = some x.2 :=
    fun m x hx => (Compiler.TreapMap.mem_tap m x.1 x.2).1 hx
  have hbk := bodyKeepAt_runLCS2 (S := S) (Map := Compiler.TreapMap Hoon.mugF)
  downPar_finishLFCS2 h hT (fun m => tap_keys_nodup m) (runEndDPV_prod gen0 hrc hbk hask) (softEntEnd_of hpre hC hcov)
    (softDonePre_of hpre hC hcov hT (fun m => tap_keys_nodup m) (softEmitAsk_of_run hpre hC (meanRunEnd_of hrc hbk hask) hF))
    (keyDefFree_pesSt_treap (softCntSt_of hpre hC hcov) hB) hA

#check @downPar_finishLFCS2_treap
#print axioms downPar_finishLFCS2_treap

end Raw
end SkaModel
end Formalization

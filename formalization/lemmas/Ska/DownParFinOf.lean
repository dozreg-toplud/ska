import lemmas.Ska.SoftDonePreOf
import lemmas.Ska.SoftCntStOf
import lemmas.Ska.TotInvFinish

/-!
# `DownPar` of the n-ary soft straight on treaps, from the run (track W28c)

C7's `downPar_finishLFCS2` (`Ska/DownParVEmit.lean`) at the glue's instance (the treaps, `+tap:by`),
with the premises that are theorems given: the two facts of `tapS` (`TreapMap.mem_tap`,
`tap_keys_nodup`), `SoftEntEnd` (`softEntEnd_of`), `SoftDonePre` (`softDonePre_of`, which asks
`SoftEmitAsk`), and O41's `KeyDefFree` where `+to-straight` is handed (K1's `keyDefFree_finState_treap`,
its `SoftCntSt` by `softCntSt_of`, W28b).  Left: `RunEndDPV`, `SoftEmitAsk` (track W28g: `MeanRub`'s `OkAt` half,
`MeanRubOk`, alone), `ArgNoKey` (EXECUTED), and
at a pessimized need (`pes ≠ ~`) that `+coerce-soft` keeps `KeyDefFree` (`PesSt`; at `pes = ~` it is
`fun _ _ _ _ h => h`).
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
`bake`'s `BakeRegs`).  It asks `RunEndDPV`, `SoftEmitAsk` (`MeanRubOk` per entry), `ArgNoKey` at the finish's state, and that
`+coerce-soft` at a bell keeps `KeyDefFree` (`hKp`, the identity at `pes = ~`). -/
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
    (hD : RunEndDPV (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm ord less)
    (hE : SoftEmitAsk (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd Compiler.TreapMap.tap nm ord less)
    (hB : BakeRegs bake)
    (hKp : ∀ (g4 : Comp.Gen (Compiler.TreapMap Hoon.mugF)) ned o, FinState (S := S) env snd Compiler.TreapMap.tap nm ord less bake g4 →
      KeyDefFree g4.cond g4.blocks →
      PesSt env.ring pes ned o g4 fun g' => ∀ y, Defd g'.blocks y → HoonMap.get g'.cond y = Option.none)
    (hA : ∀ g4 : Comp.Gen (Compiler.TreapMap Hoon.mugF), FinState (S := S) env snd Compiler.TreapMap.tap nm ord less bake g4 → ArgNoKey g4.cond g4.blocks) :
    DownPar c.blocks :=
  have hT : ∀ m x, x ∈ Compiler.TreapMap.tap m → HoonMap.get m x.1 = some x.2 :=
    fun m x hx => (Compiler.TreapMap.mem_tap m x.1 x.2).1 hx
  downPar_finishLFCS2 h hT (fun m => tap_keys_nodup m) hD (softEntEnd_of hpre hC hcov)
    (softDonePre_of hpre hC hcov hT (fun m => tap_keys_nodup m) hE)
    (fun g4 ned o hF => hKp g4 ned o hF (keyDefFree_finState_treap (softCntSt_of hpre hC hcov) hB g4 hF)) hA

#check @downPar_finishLFCS2_treap
#print axioms downPar_finishLFCS2_treap

end Raw
end SkaModel
end Formalization

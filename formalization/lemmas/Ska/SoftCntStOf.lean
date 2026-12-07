import lemmas.Ska.RawInvSoftEmit
import lemmas.Ska.RunTotalSrc
import lemmas.Ska.RunTotalEmit

/-!
# `SoftCntSt` as a theorem (track W28b)

O47's `SoftCntSt` (`Ska/RawInvSoftEmit.lean`, EXECUTED by `checks/Ska/SoftCntCheck.lean`) asks, where
`+soft-done` starts, `SoftCntEnt` at every entry of the soft map:
* `src`: each requirement's source is no register of its need: `Comp.softTop_fin` (track W25: the run's
  `SoftHeads.top`, `+need-ord-alloc-regs`, `+coerce-lazy`);
* `plain`: at kin `0` the block `plain` is not the head and defines `pro`: the soft run's per-entry
  invariant `Comp.SoftEntG` carries `pne` (`+soft-bond` makes the head a fresh hop) and `SoftEntP.call`
  (`+soft-new` puts the entry after the call block `(emit ~ ~[(call-op ~ pro)] %hop ~ out)`, a frame
  only puts ops in front of a body), at the state `+soft-done` starts by `Comp.softEnt_fin`; every
  `call-op` defines its `pro` (`aliasDst_callOpR`, `RawInvCLKURunCases.lean`).

* **`softCntSt_of`**: `SoftCntSt` under `RunPre`, `SoftCases` and `CovNode` (the premises of
  `softEntEnd_of`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map] {S : Type} [HoonSet S]

/-- **`SoftCntSt` is a theorem** (track W28b) under `RunPre`, `SoftCases` and `CovNode` (as
`softEntEnd_of`): `src` is `softTop_fin`; `plain` is `SoftEntG.pne` and `SoftEntP.call` at the state
`+soft-done` starts (`softEnt_fin`). -/
theorem softCntSt_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : Comp.RunPre env snd true Option.none nm) (hC : Comp.SoftCases env nm)
    (hcov : ∀ nex g1 nedFinal g2,
      runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
      (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
      Nodes (fun _ s => CovNode Map nedFinal less s) 0 nex.laz) :
    SoftCntSt (S := S) (Map := Map) env snd nm ord less := by
  intro nex g1 nedFinal g2 g3 h1 h2 h3 k c hc
  have G := (Comp.softEnt_fin hpre hC h1 h2 (hcov nex g1 nedFinal g2 h1 h2) h3).2.1 k c hc
  refine ⟨Comp.softTop_fin hpre hC h1 h2 h3 k c hc, fun hk => ⟨G.pne, ?_⟩⟩
  obtain ⟨b, sub, eb, hm⟩ := G.call hk
  exact ⟨b, eb, List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hm, aliasDst_callOpR _ _ _ _ _ _⟩)⟩

#check @softCntSt_of
#print axioms softCntSt_of

end Raw
end SkaModel
end Formalization

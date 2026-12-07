import lemmas.Ska.DownParVRun

/-!
# `RunEndDPV` from the goal-stack run and the finish's stages (track C9)

`RunEndDPV` (`DownParVFin.lean`) is `DownParV` with the soft map's virtual parameters (`softV`) where
`+soft-done` starts: after `runLCS2` from `gen0` at the goal `%done`, `+need-ord-alloc-regs` and
`+coerce-lazy` of the result's tree.

* `di_gen0`: `DI` where the run starts (no block, the empty soft map, the goal `%done`).
* **`di_runEnd`**: `DI` at the end of the run, with the result's goal on the stack, from a bundle of the
  steps at `DI` (`kurs_run` at `gFam_DI`).
* `CoerceSoftV` (**open**, the finish's one run fact): `+coerce-lazy` puts the registers of the
  result's tree into the soft map only at labels above a label where they were virtual (an old soft
  call's head, or an entry or the root of the result's tree).
* **`runEndDPV_ofEnd`**: `RunEndDPV` from `DI` at the run's end and `CoerceSoftV` (`+need-ord-alloc-regs`
  and `+coerce-lazy` are quiet on the blocks, then `DownParV.up`); **`runEndDPV_of`**: the same from the
  bundle of the steps.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

theorem softV_empty (z : Nat) : softV (HoonMap.empty : Map SoftCall) z = [] := by
  simp [softV, HoonMap.get_empty]

/-- **`DI` where the run starts**: no block, the empty soft map, the goal `%done` with no rider. -/
theorem di_gen0 {Γ : Type} (γ : Γ) :
    DI (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) where
  dpv := fun y b j hb => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  rg := rg_gen0
  ab := fun k b hb => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  arg := fun y b j r hb => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  vlt := fun z q hq => by
    rcases hq with hq | hq
    · simp [GenSf.ofGen, softV_empty] at hq
    · obtain ⟨e, he, x, hx, -⟩ := mem_elsV.mp hq
      simp only [List.mem_singleton] at he; subst he
      simp [elEs, gTree] at hx
  vbo := fun z q _ => ⟨by simp [GenSf.ofGen, softV_empty], fun hq => by
    obtain ⟨e, he, x, hx, -⟩ := mem_elsV.mp hq
    simp only [List.mem_singleton] at he; subst he
    simp [elEs, gTree] at hx⟩
  fit := fun e he laz th hg => by
    simp only [List.mem_singleton] at he; subst he; cases hg

/-- **`DI` at the end of the run** from `gen0` with the goal `%done`: `kurs_run` at `DI` (`gFam_DI`)
from a bundle of the steps (`kuStepsGS_of` lists its fields) at any ghost type and any `cond` link `Ck`
(`+sect`'s reads); the stack is the result's goal (`DI` does not read the ghost). -/
theorem di_runEnd {Γ : Type} {Ck : Γ → Map (Nat × List Nat) → Prop}
    (Kd : KUStepsGS S Map (DI (Γ := Γ) (Map := Map)) (fun _ => []) Ck) (γ : Γ) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) {nex : NextL S} {g1 : GenSf Map}
    (h : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1)) :
    DI [(nex.goal, ([] : List (Lazy S)), ())] g1 :=
  have D := (kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps) (fun _ => kuStepsS dAx_noD)
    gFam_DI Kd env snd (fun _ => false) nm Option.none [] γ [] CGoalL.done [] goalJ_done _ nex g1 trivial h).2.2.2.2
    (di_gen0 γ) (gxd_of_gxl (gxl_nil _))
  D.sub (fun _ _ hr => hr) fun e he laz th hg => by
    simp only [List.mem_singleton] at he; subst he
    exact D.fit _ (List.mem_singleton_self _) laz th hg

/-- **`+coerce-lazy` moves the result tree's virtual parameters to the soft map's** (open; the finish's
run fact, C8 section 7.5): every register the soft map holds at a label `z` some jump reaches, after
`+need-ord-alloc-regs` and `+coerce-lazy` of the result's tree, is at a label below `z` a register of the
soft map before them or of the result's tree (`+coerce-lazy` turns the tree's needs into ops, or into
req needs of a soft call whose head is above the bond entry the need was at). -/
def CoerceSoftV (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3,
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    ∀ z r, Reached g3.g.blocks z → r ∈ softV g3.soft z →
      ∃ z', RFrom g3.g.blocks z z' ∧ (r ∈ softV g1.soft z' ∨ TW (treeEs nex.laz nex.th.there) z' r)

/-- **`RunEndDPV` from `DI` at the run's end** and `CoerceSoftV`: the result's tree is the stack's only
tree; `+need-ord-alloc-regs` and `+coerce-lazy` keep `DPV` at those virtual parameters (quiet on the
blocks), and `CoerceSoftV` moves them to the soft map's (`DownParV.up`). -/
theorem runEndDPV_ofEnd {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hend : ∀ nex g1, runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
      DI [(nex.goal, ([] : List (Lazy S)), ())] g1)
    (hco : CoerceSoftV (S := S) (Map := Map) env snd nm ord less) : RunEndDPV (S := S) (Map := Map) env snd nm ord less := by
  intro nex g1 nedFinal g2 u g3 h1 h2 h3
  have D := hend nex g1 h1
  have q2 := (kdl_qm_needOrd (Map := Map) ord).q _ _ _ h2
  have d2 := downParV_needOrdAllocRegs ord h2 D.dpv D.rg.lab
  have d3 := downParV_coerceLazyLS (s := ⟨g2, g1.soft⟩) nedFinal less nex.th.there nex.laz h3 d2
    (rg_quiet (T := fun _ => True) D.rg q2).1.lab
  refine d3.up fun z r hz hr => ?_
  obtain ⟨z', hz', hm⟩ := hco nex g1 nedFinal g2 u g3 h1 h2 h3 z r hz hr
  refine ⟨z', hz', ?_⟩
  rcases hm with hm | hm
  · exact List.mem_append_left _ hm
  · exact List.mem_append_right _ (mem_elsV.mpr ⟨_, List.mem_singleton_self _, by simpa [elEs, NextL.goal, gTree] using hm⟩)

/-- **`RunEndDPV` from the steps at `DI`** (a bundle `KUStepsGS` at `DI`, whose fields `kuStepsGS_of`
lists) and `CoerceSoftV`. -/
theorem runEndDPV_of {Γ : Type} {Ck : Γ → Map (Nat × List Nat) → Prop}
    (Kd : KUStepsGS S Map (DI (Γ := Γ) (Map := Map)) (fun _ => []) Ck) (γ : Γ) {env : CallEnv}
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hco : CoerceSoftV (S := S) (Map := Map) env snd nm ord less) : RunEndDPV (S := S) (Map := Map) env snd nm ord less :=
  runEndDPV_ofEnd (fun _ _ h => di_runEnd Kd γ env snd nm h) hco

#check @softV_empty
#check @di_gen0
#check @di_runEnd
#check @CoerceSoftV
#check @runEndDPV_ofEnd
#check @runEndDPV_of
#print axioms runEndDPV_of

end Raw
end SkaModel
end Formalization

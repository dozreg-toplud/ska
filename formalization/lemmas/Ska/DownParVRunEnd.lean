import lemmas.Ska.DownParVRun
import lemmas.Ska.RawInvCLKUKey

/-!
# `RunEndDPV` from the goal-stack run and the finish's stages (track C9)

`RunEndDPV` (`DownParVFin.lean`) is `DownParV` with the soft map's virtual parameters (`softV`) where
`+soft-done` starts: after `runLCS2` from `gen0` at the goal `%done`, `+need-ord-alloc-regs` and
`+coerce-lazy` of the result's tree.

* `di_gen0`: `DI` where the run starts (no block, the empty soft map, the goal `%done`).
* **`di_runEnd`**: `DI` at the end of the run, with the result's goal on the stack, from a bundle of the
  steps at a family that projects to `DI` (`DIFam`, track C9m; `diFam_DI` is `DI` itself; `kurs_run`).
* `CoerceSoftV`: `+coerce-lazy` puts the registers of the result's tree into the soft map only at
  labels above a label where they were virtual (an old soft call's head, or an entry or the root of
  the result's tree), or fresh ones (a theorem: `coerceSoftV_of`, `Ska/DownParVRunCoerce.lean`).
* **`runEndDPV_ofEnd`**: `RunEndDPV` from `DI` at the run's end and `CoerceSoftV` (`+need-ord-alloc-regs`
  and `+coerce-lazy` are quiet on the blocks, then `DownParV.up`; a fresh register is no jump's argument,
  `DownParV.of_lt` at `DI`'s `ArgLt`).  `runEndDPV_of` (from the bundle of the steps and the run fact
  `RunSoftKeyR`) is in `Ska/DownParVRunCoerce.lean`.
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
  key := fun k c hc => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc
  el := fun e he => by
    simp only [List.mem_singleton] at he; subst he
    exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩

/-- **A family that projects to `DI`** (track C9m): its laws (`GFam`), `DI` from it, and its start at the
run's start (`gen0`, the goal `%done`, the ghost `γ`).  `diFam_DI` is `DI` itself; a product `AndI DI I2`
(`RunFamProd.lean`) is one by `gFam_and`. -/
structure DIFam {Γ : Type} (I : List (GEl S Γ) → GenSf Map → Prop) (γ : Γ) : Prop where
  fam : GFam I
  di : ∀ Gs s, I Gs s → DI Gs s
  start : I [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map))

/-- `DI` projects to itself. -/
theorem diFam_DI {Γ : Type} (γ : Γ) : DIFam (S := S) (Map := Map) DI γ :=
  ⟨gFam_DI, fun _ _ h => h, di_gen0 γ⟩

/-- **The stack tie of the empty stack** (track C13): `stackRegs [] []` is empty, so every measure ties it, at both
switches (the run's top, `kurs_runCn` at `R = Gs = []`). -/
theorem tieD_nil {Γ : Type} {Sm : Bool} {D : Comp.Gen Map → Nat → Nat} :
    TieD (S := S) Sm ([] : List (Lazy S)) ([] : List (GEl S Γ)) D := by
  cases Sm
  · trivial
  · intro g y; simp [stackRegs]

/-- **The family at the end of the run** from `gen0` with the goal `%done` (track C9t; `di_runEnd` is its `DI`,
`meanRunEnd_of` its `MI`): `kurs_run` at a family `I` with its start (`DIFam`) from a bundle of the steps at `I`;
the stack is the result's goal at the start's ghost.  Track C13: at every potential `Rq` of the soft map that the
empty map does not hold (`h0`; the product runs at `reqPot`) and both switches `Sm` (`kurs_runCn` at `F = []`,
`R = Gs = []`, `tieD_nil`).  Track CU7: the run counts at `keyDK` (`dFam_keyDK`: the definitions and the keys of
`cond`; was the blind measure), at every floor `Dl` below it (`DLo Dl keyDK`: `none`, `some defD`, `some (keyDK fun _
=> false)`), so a bundle at the floor `keyDK` gets the potential at both branch starts of `+sect` (`SectBD`). -/
theorem fam_runEnd [MapKeys Map] {Γ : Type} {I : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Hr : Prop} {Nw : Bool} {Rq : Map SoftCall → List Nat} {Sm : Bool} {Dl : Option (Comp.Gen Map → Nat → Nat)}
    [DLo Dl keyDK] {γ : Γ} (F : DIFam I γ)
    (Kd : KUStepsGS S Map I Rq Ck Hr runLCS2 Nw (Sm := Sm) (Dl := Dl)) (h0 : Rq HoonMap.empty = []) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) {nex : NextL S} {g1 : GenSf Map}
    (h : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1)) :
    I [(nex.goal, ([] : List (Lazy S)), γ)] g1 :=
  (kurs_runCn dFam_keyDK (fun K => dAx_keyDK K) (fun K => kuSteps_keyDK K) (fun K => kuStepsS (dAx_keyDK K))
    F.fam cnOK_true Kd env snd (fun _ => false) nm Option.none trivial [] [] γ [] tieD_nil CGoalL.done [] goalJ_done _
    nex g1 trivial h).2.2.2.2 F.start (by
      show GXD _ gen0 (Rq HoonMap.empty ++ [])
      rw [h0]; exact fun y => by have := gxd_keyDK_gen0 (Map := Map) y; simpa [addD] using this)

/-- **`DI` at the end of the run** from `gen0` with the goal `%done`: `kurs_run` at a family `I` that
projects to `DI` (`DIFam`; track C9m: was `DI` itself, now its instance `diFam_DI`) from a bundle of the
steps at `I` (`kuStepsGS_of` lists its fields) at any ghost type and any `cond` link `Ck` (`+sect`'s reads);
the stack is the result's goal (`DI` does not read the ghost).  Track C9t: `DI` of `fam_runEnd`.  Track C13: at
`fam_runEnd`'s `Rq` and `Sm`. -/
theorem di_runEnd [MapKeys Map] {Γ : Type} {I : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Hr : Prop} {Nw : Bool} {Rq : Map SoftCall → List Nat} {Sm : Bool} {Dl : Option (Comp.Gen Map → Nat → Nat)}
    [DLo Dl keyDK] {γ : Γ} (F : DIFam I γ)
    (Kd : KUStepsGS S Map I Rq Ck Hr runLCS2 Nw (Sm := Sm) (Dl := Dl)) (h0 : Rq HoonMap.empty = []) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) {nex : NextL S} {g1 : GenSf Map}
    (h : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1)) :
    DI [(nex.goal, ([] : List (Lazy S)), ())] g1 :=
  have D := F.di _ _ (fam_runEnd F Kd h0 env snd nm h)
  D.sub (fun _ _ hr => hr) (fun e he laz th hg => by
    simp only [List.mem_singleton] at he; subst he
    exact D.fit _ (List.mem_singleton_self _) laz th hg) fun e he => by
    simp only [List.mem_singleton] at he; subst he
    exact elOK_next _ _ _ _ _

/-- **`+coerce-lazy` moves the result tree's virtual parameters to the soft map's** (C8 section 7.5;
a THEOREM from the run fact `RunSoftKeyR`: `coerceSoftV_of`, `Ska/DownParVRunCoerce.lean`; EXECUTED by
`checks/Ska/CoerceSoftVCheck.lean`): every register the soft map holds at a label `z` some jump
reaches, after `+need-ord-alloc-regs` and `+coerce-lazy` of the result's tree, is fresh (at least the
run's `re`: `+sure-require-look` makes a register for a looked-at axis inside a `%this` of the input
need, which no jump passes), or at a label below `z` a register of the soft map before them or of the
result's tree (`+coerce-lazy`'s `+soft-ask` puts a part of the node's target in front of `req` of the
entry keyed at the node's label, which its head reaches). -/
def CoerceSoftV (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ nex g1 nedFinal g2 u g3,
    runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, g3) →
    ∀ z r, Reached g3.g.blocks z → r ∈ softV g3.soft z →
      g1.g.re ≤ r ∨ ∃ z', RFrom g3.g.blocks z z' ∧ (r ∈ softV g1.soft z' ∨ TW (treeEs nex.laz nex.th.there) z' r)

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
  have q3 := (qs_coerceLazyLS nedFinal less nex.th.there nex.laz).q _ _ _ h3
  have hA : ArgLt g3.g.blocks g1.g.re := fun k b' j r hb' hj hr' =>
    allB_quiet (PB := fun _ f => ∀ j ∈ getJmps f, ∀ r, some r ∈ j.args → r < g1.g.re)
      (fun k b hb j hj r hr => D.arg k b j r hb hj hr) (q2.trans q3) k b' hb' j hj r hr'
  refine DownParV.of_lt hA (d3.up fun z r hz hr => ?_)
  obtain ⟨hr, hlt⟩ := List.mem_filter.mp hr
  rcases hco nex g1 nedFinal g2 u g3 h1 h2 h3 z r hz hr with hf | ⟨z', hz', hm⟩
  · exact absurd (of_decide_eq_true hlt) (Nat.not_lt.mpr hf)
  refine ⟨z', hz', ?_⟩
  rcases hm with hm | hm
  · exact List.mem_append_left _ hm
  · exact List.mem_append_right _ (mem_elsV.mpr ⟨_, List.mem_singleton_self _, by simpa [elEs, NextL.goal, gTree] using hm⟩)

#check @softV_empty
#check @di_gen0
#check @DIFam
#check @diFam_DI
#check @tieD_nil
#check @fam_runEnd
#check @di_runEnd
#check @CoerceSoftV
#check @runEndDPV_ofEnd
#check @DownParV.of_lt

end Raw
end SkaModel
end Formalization

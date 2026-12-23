import lemmas.Total.SoftFold
import lemmas.Total.Reg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The census of a step that makes a register `rum`, block by block (track TOT, run twenty-five)

Two helpers for the census (`Census`, `SoftFold.lean`) of the one `softEmit` whose set `Rm` is not empty, the
deferred `%mean` with tries (`softStep_mean`, `SoftStepMean.lean`):

* `Reg.allRegs`: every register of a block emitted under `Reg` has a property that the outer sources (`Src`) and
  the registers defined (`Dfs`) have (`Reg.newRegs` of `Reg.lean` is the instance "below `N0` or at or above
  `lo'`"; here the property also says "not `rum`").
* `Census.of_blocksR`: the census at a set `Rm` from the facts of each block: an op is an op in front, or all
  its registers are `CenReg`, or it has no real read and is no `%mov` (the keyed `%hde` of the epilogue, an
  `%imm`); an end is an end in front, or its registers are `CenReg` and a jump of it that passes `~` goes to a
  block whose one parameter is a `rum`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-- **The registers of an emitted block have every property of the sources and of the registers defined.** -/
theorem Reg.allRegs {B lo0 : Nat} {g g' : Comp.Gen TM} {lo : Nat → Nat} {T : Nat → Prop}
    {Src : Nat → Nat → Prop} {ASrc Dfs : Nat → Prop} (R : Reg B lo0 g g' lo T Src ASrc Dfs) {P : Nat → Prop}
    (hS : ∀ x r, Src x r → P r) (hD : ∀ r, Dfs r → P r)
    {x : Nat} {b : Blob} (hx : g.bo ≤ x) (hb : HoonMap.get g'.blocks x = some b) :
    (∀ p ∈ b.body, ∀ r ∈ poleRegs p, P r) ∧ ∀ r ∈ finRegs b.fin, P r := by
  have hdef : ∀ r ∈ blockDefs b, P r := fun r hr => hD r (R.defs x b r hx hb hr)
  have hrd : ∀ i r, ReadAt b i r → P r := by
    intro i r hr
    rcases R.read x b i r hx hb hr with c | c | c | ⟨y, b', hxy, _, hb', c⟩
    · exact hdef r (List.mem_append_left _ c)
    · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 c
      exact hdef r (List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_of_mem_take hop, hd⟩))
    · exact hS x r c
    · exact hD r (R.defs y b' r (by omega) hb' c)
  refine ⟨fun p hp r hr => ?_, fun r hr => hrd b.body.length r (Or.inr ⟨rfl, hr⟩)⟩
  by_cases c : aliasDst p = some r
  · exact hdef r (List.mem_append_right _ (List.mem_filterMap.2 ⟨p, hp, c⟩))
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    refine hrd i r (Or.inl ?_)
    rw [List.head?_drop, hi]
    show r ∈ aliasReads p
    unfold aliasReads
    cases hd : aliasDst p with
    | none => exact hr
    | some d =>
      refine (List.mem_erase_of_ne ?_).2 hr
      intro e
      exact c (by rw [hd, e])

/-- **The census at a set `Rm`, block by block.** -/
theorem Census.of_blocksR {g g' : Comp.Gen TM} {N0 : Nat} {Rm : Nat → Prop} (hre : g.re ≤ g'.re)
    (hcd : g'.cond = g.cond) (hrng : ∀ r, Rm r → g.re ≤ r ∧ r < g'.re)
    (hkeep : ∀ k b0, HoonMap.get g.blocks k = some b0 → ∃ b, HoonMap.get g'.blocks k = some b ∧ b.par = b0.par)
    (hblk : ∀ k b, HoonMap.get g'.blocks k = some b →
      (∀ p ∈ b.body, (∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ p ∈ b0.body) ∨
        (∀ r ∈ poleRegs p, CenReg N0 g.re Rm r) ∨
        (Path.poleReads (A 1) p = [] ∧ ∀ sr d, p ≠ Pole.mov sr d)) ∧
      ((∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ b0.fin = b.fin) ∨
        ((∀ r ∈ finRegs b.fin, CenReg N0 g.re Rm r) ∧ ∀ j ∈ getJmps b.fin, Option.none ∈ j.args →
          ∃ bt rum, HoonMap.get g'.blocks j.there = some bt ∧ bt.par = [rum] ∧ Rm rum))) :
    Census g g' N0 Rm := by
  refine ⟨hre, hcd, hrng, hkeep, ?_, ?_, ?_, ?_⟩
  · intro k b p hb hp
    rcases (hblk k b hb).1 p hp with c | c | c
    · exact Or.inl c
    · refine Or.inr ⟨fun r hr => c r (poleReads_regs hr), fun sr d ep => c sr ?_⟩
      rw [ep]
      simp [poleRegs]
    · refine Or.inr ⟨fun r hr => ?_, fun sr d ep => absurd ep (c.2 sr d)⟩
      rw [c.1] at hr
      exact absurd hr List.not_mem_nil
  · intro k b r hb hr
    rcases (hblk k b hb).2 with ⟨k0, b0, hb0, hf⟩ | ⟨c, _⟩
    · exact Or.inl ⟨k0, b0, hb0, by rw [hf]; exact hr⟩
    · exact Or.inr (c r (finReads_fr hr))
  · intro k b j r hb hj hr
    rcases (hblk k b hb).2 with ⟨k0, b0, hb0, hf⟩ | ⟨c, _⟩
    · exact Or.inl ⟨k0, b0, j, hb0, by rw [hf]; exact hj, hr⟩
    · exact Or.inr (c r (jmpArg_regs hj hr))
  · intro k b j hb hj hn
    rcases (hblk k b hb).2 with ⟨k0, b0, hb0, hf⟩ | ⟨_, c⟩
    · exact Or.inl ⟨k0, b0, hb0, by rw [hf]; exact hj⟩
    · exact Or.inr (c j hj hn)

#print axioms Reg.allRegs
#print axioms Census.of_blocksR

end Formalization.SkaModel.Total

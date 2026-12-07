import lemmas.Ska.CollapseCover
import lemmas.Compiler.CompSccOfSoftMem

/-! # `CovNode` at the `%done` run (track C1)

`Comp.covNode_of_collapse` (`Ska/CollapseCover.lean`) gives `CovNode` at every node of a lazy need
from the normality of the nodes' sure needs and of the shapes of `+lazy-to-inter1`.  At the `%done`
run of `runLCS2` both are theorems (`normRun_s2`, `l2i_allN_s2`), so:

* **`covNode_of_run`**: `CovNode` at every node of the `%done` run's lazy need, at every `ord` of
  the collapse and every answer of `+need-ord-alloc-regs`, with no hypothesis;
* **`doneItems_of_run`**: `DoneItems` (the open items of `memFinS2_of`) from its two other items
  (no block leads to the run's entry, `+soft-done` answers).
-/

set_option linter.unusedVariables false

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

mutual
/-- What `WalkP` asks at every node, at the root and at every entry. -/
theorem walkP_entries {Q : Sure CSet → Prop} : ∀ (o : Nat) (laz : Lazy CSet), WalkP (fun _ s => Q s) o laz →
    Q laz.sure ∧ ∀ e ∈ entries laz, Q e.2.sure
  | o, Lazy.mk s f b, h => by
    rw [WalkP] at h
    refine ⟨h.1, fun e he => ?_⟩
    rw [entries, List.mem_append] at he
    rcases he with he | he
    · exact walkPB_entries b h.2.2 e he
    · exact walkPF_entries f h.2.1 e he
theorem walkPF_entries {Q : Sure CSet → Prop} : ∀ f : List (Lazy.ForkE CSet), WalkPF (fun _ s => Q s) f →
    ∀ e ∈ forkEntries f, Q e.2.sure
  | [], _, e, he => by simp [forkEntries] at he
  | ((oy, y), (on, n)) :: r, h, e, he => by
    rw [WalkPF] at h
    rw [forkEntries] at he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with ((rfl | he) | (rfl | he)) | he
    · exact (walkP_entries oy y h.1).1
    · exact (walkP_entries oy y h.1).2 e he
    · exact (walkP_entries on n h.2.1).1
    · exact (walkP_entries on n h.2.1).2 e he
    · exact walkPF_entries r h.2.2 e he
theorem walkPB_entries {Q : Sure CSet → Prop} : ∀ b : List (Nat × Lazy CSet), WalkPB (fun _ s => Q s) b →
    ∀ e ∈ bondEntries b, Q e.2.sure
  | [], _, e, he => by simp [bondEntries] at he
  | (ob, l) :: r, h, e, he => by
    rw [WalkPB] at h
    rw [bondEntries] at he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with (rfl | he) | he
    · exact (walkP_entries ob l h.1).1
    · exact (walkP_entries ob l h.1).2 e he
    · exact walkPB_entries r h.2 e he
end

/-- **`CovNode` at every node of the `%done` run** (track C1): at every `ord` of `+shape-collapse`
and every answer `nedF` of `+need-ord-alloc-regs`, `+coerce-lazy`'s `sure-loop` is covered at
every node (`Comp.covNode_of_collapse`; the nodes' needs are normal by `normRun_s2`, the shapes of
`+lazy-to-inter1` by `l2i_allN_s2`). -/
theorem covNode_of_run {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {s0 : GenSf (TreapMap mugF)} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hr : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] s0 = some (nex, g1))
    {cape : Cape} {ord : NeedOrd} (hcol : shapeColT nex.laz cape = some ord)
    {nedF : Need} {g g2 : Comp.Gen (TreapMap mugF)} (hA : needOrdAllocRegs ord g = some (nedF, g2)) :
    Nodes (fun _ s => CovNode (TreapMap mugF) nedF cape s) 0 nex.laz := by
  have hw := walkP_entries 0 nex.laz (normRun_s2 env snd s0 nm nex g1 hr)
  exact covNode_of_collapse hcol (l2i_allN_s2 hr) ⟨hw.1, fun e he => hw.2 e he⟩ hA

/-- **`DoneItems` from its two other items** (track C1): `CovNode` is `covNode_of_run`. -/
theorem doneItems_of_run {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {s0 : GenSf (TreapMap mugF)} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hr : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] s0 = some (nex, g1)) {cape : Cape}
    (hent : NoInto g1.g nex.th.there)
    (hsd : ∀ ord, shapeColT nex.laz cape = some ord → ∀ nedF g2, needOrdAllocRegs ord g1.g = some (nedF, g2) →
      ∀ u g3, coerceLazyLS nedF cape nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf (TreapMap mugF)) = some (u, g3) →
        ∃ g3', softDone softEmit TreapMap.tap g3 = some g3') :
    DoneItems cape nex g1 :=
  ⟨hent, fun _ hcol _ _ h2 => covNode_of_run hr hcol h2, hsd⟩

#check @covNode_of_run
#check @doneItems_of_run
#check @walkP_entries
#print axioms covNode_of_run
#print axioms doneItems_of_run

end Compiler
end Formalization

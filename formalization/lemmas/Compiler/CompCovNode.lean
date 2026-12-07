import lemmas.Ska.CollapseCover
import lemmas.Compiler.CompSccOfSoftMem

/-! # `CovNode` at the `%done` run (track C1)

`Comp.covNode_of_collapse` (`Ska/CollapseCover.lean`) gives `CovNode` at every node of a lazy need
from the normality of the nodes' sure needs and of the shapes of `+lazy-to-inter1`.  At the `%done`
run of `runLCS2` both are theorems (`normRun_s2`, `l2i_allN_s2`), so:

* **`covNode_of_run`**: `CovNode` at every node of the `%done` run's lazy need, at every `ord` of
  the collapse and every answer of `+need-ord-alloc-regs`, with no hypothesis;
* **`memFinS2_of_items`** (track W20): `MemFinS2` of the `%done` run from `RunPre`, `SoftCases`
  and `EntInv` (track W28: its `DoneItems` is `doneItems_of_run`, no premise; track W21: no block
  leads to the run's entry is `Comp.runLCS2_done_noInto`).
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

/-- **`MemFinS2` of the `%done` run** (tracks C1, W20, W28): `memFinS2_of`, its `CovNode` premise
`covNode_of_run`, its `DoneItems` premise `doneItems_of_run` (track W28: no `DoneItems` premise). -/
theorem memFinS2_of_items {r : SccLoop.RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} {st : SccLoop.St Noun NeedOrd} {b : Noun} {cape : Cape} {DATA FOL : Noun} {nm : Nomm}
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hrunL : runLCS2 (envDoneS2 r snd order kids st) snd Option.none nm (CGoalL.done : CGoalL CSet) []
      (GenSf.ofGen gen0) = some (nex, g1))
    (hpre : RunPre (envDoneS2 r snd order kids st) snd true Option.none nm)
    (hT : SoftCases (envDoneS2 r snd order kids st) nm)
    (hml : SccLoop.EntInv (fun _ p => OrdAlloc p) st) :
    MemFinS2 r snd order kids st b cape DATA FOL nm nex g1 :=
  memFinS2_of hrunL hpre hT hml (fun _ hcol _ _ h2 => covNode_of_run hrunL hcol h2)
    (doneItems_of_run hpre hT hrunL)

#check @covNode_of_run
#check @walkP_entries
#print axioms covNode_of_run
#check @memFinS2_of_items
#print axioms memFinS2_of_items

end Compiler
end Formalization

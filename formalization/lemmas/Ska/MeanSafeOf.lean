import lemmas.Ska.SoftDonePreOf

/-!
# `MeanRubOk` from a per-entry field (track W28h)

W28g's `MeanRubOk` (`SoftDonePreOf.lean`, the `OkAt` half of C6's `MeanRub`) asks, where the
`+soft-emit` of a `%mean` call with tries starts, that the register `+soft-cons` answers (`rub`), when
old, is no parameter and no virtual parameter of a label `out` reaches.  `rub` is then a source of
`req` or a register of the entry's need (`softCutsM_reg`, `softConsM_reg`): so it is enough that no
such register is (`MeanSafe`, a fact of the entry and the blocks alone, which reads no `+soft-cut`).

* `MeanBad`, **`MeanSafe`**; **`meanRubOk_of`**: `MeanRubOk` from `MeanSafe` at the same state.
* `MeanParFree` (no block of the state has a register of `MeanBad` as a parameter: no reach read),
  `MeanReqFree` (no other entry, at another head, has a register of `MeanBad` in a need of its `req`);
  **`meanSafe_of`**: `MeanSafe` from the two and `out` not reaching the head (C6's `PlainR.nOh`): the
  virtual parameters at a label are the `req` registers of the entries headed there (`softV_mem`).

EXECUTED on hand witnesses by `checks/Ska/MeanRubCheck.lean` (the corpus has no `%mean` call with tries).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- The registers `+soft-cons` can answer old at a `%mean` call with tries: a register of the need,
or a source of `req`. -/
def MeanBad (s : SoftCall) (r : Nat) : Prop := NMem s.ned r ∨ ∃ p ∈ s.req, p.1 = r

/-- **`MeanSafe`**: at a `%mean` entry, no register of `MeanBad` is a parameter or a virtual parameter
(`V`) of a label `out` reaches. -/
def MeanSafe (bl : Map Blob) (V : Nat → List Nat) (s : SoftCall) : Prop :=
  s.kin = 2 → ∀ r, MeanBad s r → ∀ z, RFrom bl s.out z → OkAt bl V r z

/-- **`MeanRubOk` from `MeanSafe`** (track W28h): an old `rub` is a source of `req` (the top at the
axis `1`) or a register of the need; a register `+soft-cut` or `+soft-cons` took is not old. -/
theorem meanRubOk_of [HoonMapKeys Map] {V : Nat → List Nat} {g : Comp.Gen Map} {s : SoftCall} (h : MeanSafe g.blocks V s) :
    MeanRubOk V g s := by
  intro hk x g1 e1 _ kon rub g5 e5 hlt z hz
  refine h hk rub ?_ z hz
  obtain ⟨m1, t1⟩ := softCutsM_reg _ _ _ _ _ _ _ _ e1
  obtain ⟨m5, t5⟩ := softConsM_reg _ _ _ _ _ _ _ e5
  simp only at t5
  rcases t5 with hl | hr | hr
  · obtain ⟨⟨q, r, n⟩, ht', et⟩ := List.mem_map.mp (List.mem_reverse.mp (mem_of_lookup hl))
    simp only [Prod.mk.injEq] at et
    obtain ⟨-, rfl⟩ := et
    rcases t1 _ ht' with h0 | ⟨p, hp, hp'⟩ | h0
    · exact absurd h0 List.not_mem_nil
    · exact Or.inr ⟨p, hp, hp'.symm⟩
    · simp only at h0; omega
  · exact Or.inl hr
  · omega

/-- No block has a register of `MeanBad` as a parameter (a fact of the blocks alone). -/
def MeanParFree (bl : Map Blob) (s : SoftCall) : Prop :=
  ∀ k b, HoonMap.get bl k = some b → ∀ r ∈ b.par, ¬ MeanBad s r

/-- No entry headed elsewhere has a register of `MeanBad` in a need of its `req`. -/
def MeanReqFree (sf : Map SoftCall) (s : SoftCall) : Prop :=
  ∀ k c, HoonMap.get sf k = some c → c.head ≠ s.head → ∀ q ∈ c.req, ∀ y ∈ flattenNeed q.2, ¬ MeanBad s y

/-- **`MeanSafe` from the two global facts** (track W28h): a label `out` reaches is not the head
(`PlainR.nOh`), so an entry headed there is another entry. -/
theorem meanSafe_of [HoonMapKeys Map] {bl : Map Blob} {sf : Map SoftCall} {s : SoftCall} (hP : MeanParFree bl s)
    (hR : MeanReqFree sf s) (hO : ¬ RFrom bl s.out s.head) : MeanSafe bl (softV sf) s := by
  intro _ r hr z hz
  refine ⟨fun hv => ?_, fun bz hbz hm => hP z bz hbz r hm hr⟩
  obtain ⟨k, c, hc, rfl, q, hq, hy⟩ := softV_mem.mp hv
  exact hR k c hc (fun e => hO (e ▸ hz)) q hq r hy hr

#check @MeanBad
#check @MeanSafe
#check @meanRubOk_of
#check @MeanParFree
#check @MeanReqFree
#check @meanSafe_of

end Raw
end SkaModel
end Formalization

import lemmas.Ska.DownParV

/-!
# `DPV` through `+insert-hop` (track C4)

`+insert-hop a o1 o2` (`insertHop`, Hoon line 6065) splices a region into the hop of the lazy entry
`a`: `a -> t` becomes `a -> o1 ... o2 -> t`, the body and end of `a` moved to `o2` (empty before:
reserved by `oo`), `a` left with no body and a hop to `o1` that passes nothing.  `+fork` calls it at
each fork and bond entry of the goal's tree, after the entry's two kids and their join `barg` (whose
parameters are the registers of the entry's sure need, a virtual parameter at `a`) are made.

`downParV_insertHop` kept `DPV` through it from four region facts `F1`..`F4` (C2's; EXECUTED at every
call of the registered corpus, `checks/Ska/DownParCondCheck.lean`), for the old walk of `+fork`'s `DPV`;
track M34 derives that from `+fork`'s exact spec (`fs_forkL`, `Ska/DownParVFork.lean`) and deleted it with
the splice lemmas only it used.  What stays is the general form:

* **`rfrom_agree`**: a path of blocks that agree with the old ones off a set `E` is an old path, or an
  old path to a label of `E` and a new path on.
* **`downParV_agree`**: blocks that agree with old ones off a set `E` keep `DPV` when the jumps at `E`
  are safe and every old jump into `E` is safe at what the new blocks reach from there (`+soft-emit`,
  `Ska/DownParVSoft.lean`); `OkAt`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- No parameter or virtual parameter of the label `z` is `r`. -/
def OkAt (bl : Map Blob) (V : Nat → List Nat) (r z : Nat) : Prop :=
  r ∉ V z ∧ ∀ bz, HoonMap.get bl z = some bz → r ∉ bz.par

/-- **Paths of blocks that agree off a set `E` of labels**: an old path, or an old path to a label of
`E` and a new path on (the first label of `E` the path leaves by its new block). -/
theorem rfrom_agree {bl bl' : Map Blob} {E : Nat → Prop} (hag : ∀ x, ¬ E x → HoonMap.get bl' x = HoonMap.get bl x) :
    ∀ x z, RFrom bl' x z → RFrom bl x z ∨ ∃ w, E w ∧ RFrom bl x w ∧ RFrom bl' w z := by
  intro x z h
  induction h with
  | refl x => exact Or.inl (RFrom.refl _)
  | @step x z bx j hbx hj hr ih =>
    by_cases hx : E x
    · exact Or.inr ⟨x, hx, RFrom.refl _, RFrom.step hbx hj hr⟩
    rw [hag x hx] at hbx
    rcases ih with h1 | ⟨w, hw, h1, h2⟩
    · exact Or.inl (RFrom.step hbx hj h1)
    · exact Or.inr ⟨w, hw, RFrom.step hbx hj h1, h2⟩

/-- **`DPV` of blocks that agree with old ones off a set `E`**: the jumps of the blocks at `E` are safe,
and every old jump into `E` (by an old path) is safe at what the new blocks reach from there. -/
theorem downParV_agree {bl bl' : Map Blob} {V : Nat → List Nat} {E : Nat → Prop}
    (hd : DownParV bl V) (hag : ∀ x, ¬ E x → HoonMap.get bl' x = HoonMap.get bl x)
    (hA : ∀ y b' j, E y → HoonMap.get bl' y = some b' → j ∈ getJmps b'.fin → SafeV bl' V j)
    (hB : ∀ y b j r w z, ¬ E y → HoonMap.get bl y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      E w → RFrom bl j.there w → RFrom bl' w z → OkAt bl' V r z) :
    DownParV bl' V := by
  intro y b' j hb' hj r hr z hz
  by_cases hy : E y
  · exact hA y b' j hy hb' hj r hr z hz
  rw [hag y hy] at hb'
  rcases rfrom_agree hag _ _ hz with h1 | ⟨w, hw, h1, h2⟩
  · by_cases hzE : E z
    · exact hB y b' j r z z hy hb' hj hr hzE h1 (RFrom.refl _)
    · obtain ⟨n1, n2⟩ := hd y b' j hb' hj r hr z h1
      exact ⟨n1, fun bz hbz => n2 bz (by rw [← hag z hzE]; exact hbz)⟩
  · exact hB y b' j r w z hy hb' hj hr hw h1 h2

#check @rfrom_agree
#check @downParV_agree

end Raw
end SkaModel
end Formalization

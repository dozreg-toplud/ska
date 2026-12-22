import lemmas.Opt.OptArm
import lemmas.Total.OptWire

/-!
# From the input invariant of the totality track to `OptIn` (track OPT, run one, task 3)

Track TOT's invariant of the straight that enters `+optimize` is `Total.OptOK s`
(`lemmas/Total/OptWire.lean`): a rank and a list of labels with `StInv`, the CARRIED block invariant
`TotOpt.Opt.DInvR s.blocks (fun _ => True)` (the old `DInvR` with the bracket clause of the trace hints replaced by
`True`), and `ReadsLoop`.  The preservation theorem needs `Opt.OptIn s.blocks`, which is the old `Opt.DInvR` WITH
the bracket `∃ K, TrimBr s.blocks K`.

* `bpath_same`, `defFirst_same`: the carried copy of `BPath` (an inductive of its own) and of `DefFirst` are the
  old ones; the other clauses of the carried `DInvR` unfold to the old ones.
* **`optIn_of_ok`**: `OptOK s` and the bracket give `OptIn s.blocks`.
* **`optOK_keeps`**: on a straight with `OptOK` and the bracket, what `optArm passesH` returns `Keeps` it.

So the ONE clause that the invariant of the totality track does not carry is the bracket
`∃ K, Opt.TrimBr s.blocks K` (`Bracketed` below).
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Raw.RawStGenCheck

section Gen
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

theorem bpath_same {bl : Map Blob} {l : List Nat} : TotOpt.Opt.BPath bl l ↔ BPath bl l := by
  constructor
  · intro h
    induction h with
    | start => exact BPath.start
    | step _ hb hj ih => exact BPath.step ih hb hj
  · intro h
    induction h with
    | start => exact TotOpt.Opt.BPath.start
    | step _ hb hj ih => exact TotOpt.Opt.BPath.step ih hb hj

theorem defFirst_same {bl : Map Blob} (h : TotOpt.Opt.DefFirst bl) : DefFirst bl :=
  fun o p b hp hb i r hr hd => h o p b (bpath_same.mpr hp) hb i r hr hd

/-- **The trace hints of the blocks are bracketed**: the one clause of `OptIn` that `Total.OptOK` does not carry. -/
def Bracketed (bl : Map Blob) : Prop := ∃ K, TrimBr bl K

/-- The carried block invariant without the bracket, and the bracket, give the old block invariant. -/
theorem dInvR_of_tot {bl : Map Blob} (h : TotOpt.Opt.DInvR bl (fun _ => True)) (hk : Bracketed bl) : DInvR bl :=
  ⟨⟨h.1.1, hk⟩, defFirst_same h.2.1, h.2.2.1, h.2.2.2⟩

end Gen

/-- **`OptIn` of a straight with the input invariant of the totality track and the bracket.** -/
theorem optIn_of_ok {s : Straight TM} (h : Total.OptOK s) (hk : Bracketed s.blocks) : OptIn s.blocks := by
  obtain ⟨ρ, L, hI, hJ, hR⟩ := h
  exact optIn_iff.mpr (dInvR_of_tot hJ hk)

/-- **The arm of the poke model keeps the code** on a straight with `OptOK` and bracketed trace hints. -/
theorem optOK_keeps {s s' : Straight TM} (h : Total.OptOK s) (hk : Bracketed s.blocks)
    (ho : Total.optArm Total.passesH s = some s') : Keeps s s' :=
  optArmH_keeps (optIn_of_ok h hk) ho

end Opt
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Opt.optIn_of_ok
#print axioms Formalization.SkaModel.Opt.optOK_keeps

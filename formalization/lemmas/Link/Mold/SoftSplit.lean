import lemmas.Link.L2Base
import lemmas.Link.MoldsGen
import lemmas.Link.SfForm
import lemmas.Run.Model.Ska.CollapseSpecSoft

/-!
# `+soft-sane`, `+soft-split` (helper k14)

`+soft-sane` (Hoon `desk/lib/nock-compilation.hoon`, `++  soft-sane`) reads `sofp.gen` and returns a flag: its model
here is a value of the state, `softSaneV` (the model's `softSane` returns the state unchanged: `softSane_eqV`).
`+soft-split` asserts `+soft-sane`, then reads the part by `+got:by`: the model's `softSaneGot` does both in one step;
`softSplitH` has the two steps of the Hoon (`softSplit_eqH`).  The mode of `gen` through the callees (`KeepsDropS`;
those of `softName`, `softMake`, `<$>`, `crashS` are PIL's, lemmas/Link/SfForm.lean).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `+soft-sane` as a value of the state. -/
def softSaneV (s : GenSf Map) (l : Nat) (sur : Sure S) : Option Bool :=
  (HoonMap.get s.sofp l).bind fun p => softLook p sur.lok

theorem softSane_eqV (l : Nat) (sur : Sure S) (s : GenSf Map) :
    softSane l sur s = (softSaneV s l sur).map fun b => (b, s) := by
  unfold softSane softSaneV
  rcases HoonMap.get s.sofp l with _ | p <;> simp only [Option.bind_none, Option.bind_some, Option.map_none]

/-- `(~(got by sofp.gen) l)`: a missing label crashes. -/
def sofpGot (l : Nat) : CMS Map SoftPart := fun s => (HoonMap.get s.sofp l).map fun p => (p, s)

/-- `+soft-split` with the two steps of the Hoon: the assertion `?>  (soft-sane o.e sure.e)`, then `+got:by`. -/
def softSplitH (e : LazyEnt S) : CMS Map (List (LazyEnt S) × List (LazyEnt S)) := do
  let b ← softSane e.o e.sure
  if b then do
    let p ← sofpGot e.o
    softEnd e.o
    let (h, t) ← liftS (splitSure e.sure p.o)
    let bh ← softMake p 2 1 e.way h
    let bt ← softMake p 3 1 e.way t
    pure (bh, bt)
  else crashS

theorem softSplit_eqH (e : LazyEnt S) : (softSplit e : CMS Map _) = softSplitH e := by
  funext s
  unfold softSplit softSplitH softSaneGot softSane sofpGot
  simp only [bind, StateT.bind]
  rcases hg : HoonMap.get s.sofp e.o with _ | p
  · simp only [Option.bind_none, Option.map_none]
  · simp only [Option.bind_some, Option.map_some]
    rcases hl : softLook p e.sure.lok with _ | _ | _ <;> simp [crashS, StateT.bind, bind, hg, hl, pure, StateT.pure]

/-- `+soft-sane` leaves the state as it is. -/
theorem softSane_state {l : Nat} {sur : Sure S} {s s1 : GenSf Map} {b : Bool} (h : softSane l sur s = some (b, s1)) :
    s1 = s := by
  rw [softSane_eqV] at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, _, _, rfl⟩ := h
  rfl

instance keepsDropS_softSane (l : Nat) (sur : Sure S) : KeepsDropS (softSane l sur : CMS Map Bool) :=
  ⟨fun s r h => by
    rw [softSane_eqV] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl⟩

instance keepsDropS_sofpGot (l : Nat) : KeepsDropS (sofpGot l : CMS Map SoftPart) :=
  ⟨fun s r h => by
    unfold sofpGot at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl⟩

instance keepsDrop_mustK (ned : Need) : KeepsDrop (must ned : CM Map (Nat × Need)) := by
  unfold must; keeps_drop

instance keepsDrop_mustAtK (o : Nat) (ned : Need) : KeepsDrop (mustAt o ned : CM Map (Nat × Need)) := by
  unfold mustAt; keeps_drop

instance keepsDrop_splitNeedK (ned : Need) (o : Nat) : KeepsDrop (splitNeed ned o : CM Map (Need × Need)) := by
  unfold splitNeed; keeps_drop

instance keepsDrop_splitSureK (sur : Sure S) (o : Nat) : KeepsDrop (splitSure sur o : CM Map (Sure S × Sure S)) :=
  ⟨fun g r h => by
    unfold splitSure at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, ⟨w, h1, rfl⟩⟩ := h
    exact drop_of (m := splitNeed sur.ned o) h1⟩

instance keepsDropS_softSplitH (e : LazyEnt S) : KeepsDropS (softSplitH e : CMS Map _) := by
  unfold softSplitH; keeps_dropS

end Link
end Formalization

#print axioms Formalization.Link.softSplit_eqH
#print axioms Formalization.Link.softSane_eqV
#print axioms Formalization.Link.keepsDropS_softSplitH

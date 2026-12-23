import lemmas.Link.MoldsGen
import lemmas.Link.Mold.Jmp
import lemmas.Link.Mold.LookSet
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.RunShape

/-!
# The molds `lazy-way`, `lazy-ent`, `need-lazy`, `next`, and their shapes `sure-ordered`, `laze-ent`, `laze` (helper k2)

    +$  sure  [ned=need lok=(set @)]
    +$  lazy-way   (list [f=@uwoo y=?])
    +$  lazy-ent   [o=@uwoo way=lazy-way =sure]
    +$  need-lazy  [=sure ents=(list lazy-ent)]
    +$  next  $>(%next goal)                        [%next laz=need-lazy then=jmp]
    +$  sure-ordered  [ned=need-ordered lok=(set @)]
    +$  laze-ent  [o=@uxid way=laze-way sure=sure-ordered]
    +$  laze      [sure=sure-ordered ents=(list laze-ent)]

The model's types are structures (`Lazy`, `LazyEnt`, `NextL`; `SureO`, `Laze`, `LazeEnt`), the look set is `LS`.  The
encoders here are not recursive: a script names the equation at the constructor (`.._mk`).  `sureNoun` alone opens at
any value (`sureNoun_eq`), into the text of the entry `sure` of `molds.txt`.  `NextL` has no field for the tag `%next`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- `%next`. -/
def Tag.next : Nat := 0x7478656e

variable {S : Type} [HoonSet S]

def sureNoun (s : Sure S) : Noun := C (needNoun s.ned) (HoonSet.toNoun s.lok)
theorem sureNoun_eq (s : Sure S) : sureNoun s = C (needNoun s.ned) (HoonSet.toNoun s.lok) := rfl

/-- One step of a way: `[f=@ y=?]`. -/
def wayStepNoun (p : Nat × Bool) : Noun := C (A p.1) (flag p.2)
theorem wayStepNoun_mk (f : Nat) (y : Bool) : wayStepNoun (f, y) = C (A f) (flag y) := rfl

def lazyEntNoun (e : LazyEnt S) : Noun := C (A e.o) (C (listNoun wayStepNoun e.way) (sureNoun e.sure))
theorem lazyEntNoun_mk (o : Nat) (w : LazyWay) (s : Sure S) :
    lazyEntNoun ⟨o, w, s⟩ = C (A o) (C (listNoun wayStepNoun w) (sureNoun s)) := rfl

def lazyNoun (l : Lazy S) : Noun := C (sureNoun l.sure) (listNoun lazyEntNoun l.ents)
theorem lazyNoun_mk (s : Sure S) (es : List (LazyEnt S)) :
    lazyNoun ⟨s, es⟩ = C (sureNoun s) (listNoun lazyEntNoun es) := rfl

def nextNoun (n : NextL S) : Noun := C (A Tag.next) (C (lazyNoun n.laz) n.th.toNoun)
theorem nextNoun_mk (l : Lazy S) (t : Jmp) : nextNoun ⟨l, t⟩ = C (A Tag.next) (C (lazyNoun l) t.toNoun) := rfl

def sureONoun (s : SureO S) : Noun := C s.ned.toNoun (HoonSet.toNoun s.lok)
theorem sureONoun_mk (n : NeedOrd) (l : S) : sureONoun ⟨n, l⟩ = C n.toNoun (HoonSet.toNoun l) := rfl

def lazeEntNoun (e : LazeEnt S) : Noun := C (A e.o) (C (listNoun wayStepNoun e.way) (sureONoun e.sure))
theorem lazeEntNoun_mk (o : Nat) (w : LazeWay) (s : SureO S) :
    lazeEntNoun ⟨o, w, s⟩ = C (A o) (C (listNoun wayStepNoun w) (sureONoun s)) := rfl

def lazeNoun (l : Laze S) : Noun := C (sureONoun l.sure) (listNoun lazeEntNoun l.ents)
theorem lazeNoun_mk (s : SureO S) (es : List (LazeEnt S)) :
    lazeNoun ⟨s, es⟩ = C (sureONoun s) (listNoun lazeEntNoun es) := rfl

/-- `lazeNoun` is the model's own encoder. -/
theorem lazeNoun_model (l : Laze S) : lazeNoun l = l.toNoun := by
  have hw : ∀ w : LazeWay, listNoun wayStepNoun w = Laze.wayNoun w := by
    intro w
    induction w with
    | nil => rfl
    | cons p r ih => obtain ⟨f, y⟩ := p; cases y <;> simp [listNoun, Laze.wayNoun, wayStepNoun, flag, ih]
  have he : ∀ es : List (LazeEnt S), listNoun lazeEntNoun es = Laze.entsNoun es := by
    intro es
    induction es with
    | nil => rfl
    | cons e r ih => simp [listNoun, Laze.entsNoun, lazeEntNoun, sureONoun, SureO.toNoun, hw, ih]
  simp [lazeNoun, Laze.toNoun, sureONoun, SureO.toNoun, he]

end Link
end Formalization

#print axioms Formalization.Link.lazeNoun_model

import lemmas.Link.MoldsGen
import lemmas.Link.Mold.Jmp
import lemmas.Link.Mold.LookSet
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.RunShape
import lemmas.Run.Model.Ska.CompLazyArms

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

/-! ## `+sure-empty` as Nock, and the gates `|=(e=lazy-ent (sure-empty sure.e))`, `|=(e=laze-ent (sure-empty sure.e))`

The gate that `+none-equivalent` and `+laze-none-equivalent` hand to `+levy`: `[8 [9 ax 0 a] 9 2 10 [6 0 29] 0 2]`, where
the core with `+sure-empty` stands at `a` of the subject and its arm at `ax` of the core. -/

/-- The arm `+sure-empty`: the formula that makes its gate. -/
def sureEmptyFol : Noun :=
  C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 27))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 55)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))) (C (A 0) (A 1))))

set_option linter.unusedSimpArgs false in
theorem sureEmpty_gate (e : LazyEnt LS) {ax a : Nat} {b r core : Noun}
    (h1 : slot? a (C b (C (lazyEntNoun e) r)) = some core) (h2 : slot? ax core = some sureEmptyFol) :
    nock (C b (C (lazyEntNoun e) r)) (C (A 8) (C (C (A 9) (C (A ax) (C (A 0) (A a)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))
      = some (flag (Lazy.sureEmpty e.sure)) := by
  obtain ⟨o, way, ⟨ned, lok⟩⟩ := e
  rcases ls_tests lok with ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, x, l, r, hn, hx⟩ | ⟨hs, l, r, hn, hx⟩ | ⟨hs, r, hn, hx⟩ <;> cases ned <;>
    simp only [lazyEntNoun_mk, sureNoun_eq, needNoun, needNoun_wut, hn, Tag.none, Tag.this, Tag.both, Tag.lax] at h1 ⊢ <;>
    simp [flag, Lazy.sureEmpty, h1, h2, hs, sureEmptyFol, needNoun_ne_atom, atom_ne_needNoun, nock_exec, *]

set_option linter.unusedSimpArgs false in
theorem sureEmptyO_gate (e : LazeEnt LS) {ax a : Nat} {b r core : Noun}
    (h1 : slot? a (C b (C (lazeEntNoun e) r)) = some core) (h2 : slot? ax core = some sureEmptyFol) :
    nock (C b (C (lazeEntNoun e) r)) (C (A 8) (C (C (A 9) (C (A ax) (C (A 0) (A a)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))
      = some (flag (sureEmptyO e.sure)) := by
  obtain ⟨o, way, ⟨ned, lok⟩⟩ := e
  rcases ls_tests lok with ⟨hs, hn⟩ | ⟨hs, hn⟩ | ⟨hs, x, l, r, hn, hx⟩ | ⟨hs, l, r, hn, hx⟩ | ⟨hs, r, hn, hx⟩ <;> cases ned <;>
    simp only [lazeEntNoun_mk, sureONoun_mk, NeedOrd.toNoun, hn, Tag.none, Tag.this, Tag.both, Tag.lax] at h1 ⊢ <;>
    simp [flag, sureEmptyO, h1, h2, hs, sureEmptyFol, nock_exec, *]

/-! ## `+from`: its `+turn` and the gate `|=(e=lazy-ent (ent-ne e(sure (from-sure axe sure.e))))` -/

/-- An entry moved to `axe`, as a noun. -/
def fromN (axe : Nat) (e : LazyEnt S) : Noun :=
  (((fromSure axe e.sure).bind fun s' => Lazy.entNe { e with sure := s' }).map lazyEntNoun).getD (A 0)

theorem fromEnts_eq {axe : Nat} : ∀ {es r : List (LazyEnt S)}, Lazy.fromEnts axe es = some r →
    listNoun lazyEntNoun r = listNoun (fromN axe) es ∧
      ∀ e ∈ es, ∃ s' e', fromSure axe e.sure = some s' ∧ Lazy.entNe { e with sure := s' } = some e'
  | [], r, h => by simp only [Lazy.fromEnts, Option.some.injEq] at h; subst h; simp [listNoun]
  | e :: es, r, h => by
    simp only [Lazy.fromEnts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s', h1, e', h2, r', h3, rfl⟩ := h
    obtain ⟨h4, h5⟩ := fromEnts_eq h3
    refine ⟨by simp [listNoun, h4, fromN, h1, h2], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s', e', h1, h2⟩
    · exact h5 x hx

/-- The gate of `+from` as Nock: the core with `+ent-ne` (arm at `ax`) and `+from-sure` (at `ax2`) stands at `a`. -/
theorem from_gate {axe ax ax2 a : Nat} {e e' : LazyEnt S} {s' : Sure S} {b f0 lz c core F1 F2 f1 f2 t1 t2 : Noun}
    (hs : fromSure axe e.sure = some s') (he : Lazy.entNe { e with sure := s' } = some e')
    (h1 : slot? a (C b (C (lazyEntNoun e) (C f0 (C (C (A axe) lz) c)))) = some core)
    (h2 : slot? ax core = some F1) (h3 : nock core F1 = some (C f1 (C t1 core)))
    (h4 : nock (C f1 (C (lazyEntNoun { e with sure := s' }) core)) f1 = some (lazyEntNoun e'))
    (h5 : slot? ax2 core = some F2) (h6 : nock core F2 = some (C f2 (C t2 core)))
    (h7 : nock (C f2 (C (C (A axe) (sureNoun e.sure)) core)) f2 = some (sureNoun s')) :
    nock (C b (C (lazyEntNoun e) (C f0 (C (C (A axe) lz) c)))) (C (A 8) (C (C (A 9) (C (A ax) (C (A 0) (A a)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 10) (C (C (A 7) (C (A 8) (C (C (A 9) (C (A ax2) (C (A 0) (A a)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 59)))) (C (A 0) (A 2))))))))) (C (A 0) (A 6))))))) (C (A 0) (A 2)))))))) = some (fromN axe e) := by
  obtain ⟨o, way, sr⟩ := e
  simp only [lazyEntNoun_mk] at h1 h4 h7 ⊢
  simp only at hs he
  simp [nock_exec, h1, h2, h3, h4, h5, h6, h7, fromN, hs, he]

end Link
end Formalization

#print axioms Formalization.Link.lazeNoun_model
#print axioms Formalization.Link.sureEmpty_gate
#print axioms Formalization.Link.sureEmptyO_gate

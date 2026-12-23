import lemmas.Link.Mold.Lazy
import lemmas.Run.Model.Ska.ShapeCollapse

/-!
# The mold `need-inter1` (helper k2)

    +$  need-inter1  $;  |-  $:  sure=sure-ordered  fork=(list [y=$ n=$])  ==

The model's type is `I1 S` (`ned`, `lok`, `fork`).  Recursive through the list of forks: the encoder is mutual, its
equations open at a constructor only.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S]

mutual
/-- The noun of a `need-inter1`. -/
def inter1Noun : I1 S → Noun
  | I1.mk ned lok fork => C (C ned.toNoun (HoonSet.toNoun lok)) (inter1Forks fork)
/-- The noun of its forks. -/
def inter1Forks : List (I1 S × I1 S) → Noun
  | [] => A 0
  | (y, n) :: r => C (C (inter1Noun y) (inter1Noun n)) (inter1Forks r)
end

/-- The forks as a list of pairs, for the library arms on lists. -/
theorem inter1Forks_list : ∀ l : List (I1 S × I1 S),
    inter1Forks l = listNoun (fun p => C (inter1Noun p.1) (inter1Noun p.2)) l
  | [] => by simp [inter1Forks, listNoun]
  | (y, n) :: r => by simp [inter1Forks, listNoun, inter1Forks_list r]

/-! ## The entries that `+laze-to-inter1`, `+lazy-to-inter1` hand to `+ways-to-inter1` -/

/-- `[way=lazy-way sur=sure-ordered]`, an entry of the sample of `+ways-to-inter1`. -/
def wayEntNoun (e : WayEnt S) : Noun := C (listNoun wayStepNoun e.1) (C e.2.1.toNoun (HoonSet.toNoun e.2.2))

/-- The gate of `+laze-to-inter1`: `[way.e sure.e]`. -/
def lazeWayEnt (e : LazeEnt S) : WayEnt S := (e.way, e.sure.ned, e.sure.lok)

/-- The gate of `+lazy-to-inter1`: `[way.e (need-to-ordered ned.sure.e) lok.sure.e]`. -/
def lazyWayEnt (e : LazyEnt S) : WayEnt S := (e.way, needToOrd e.sure.ned, e.sure.lok)

theorem listNoun_map_comp {α β : Type} (f : β → Noun) (g : α → β) : ∀ l : List α,
    listNoun (fun x => f (g x)) l = listNoun f (l.map g)
  | [] => rfl
  | a :: l => by simp [listNoun, listNoun_map_comp f g l]

theorem listNoun_lazeWay (l : List (LazeEnt S)) :
    listNoun (fun e => wayEntNoun (lazeWayEnt e)) l = listNoun wayEntNoun (l.map lazeWayEnt) := listNoun_map_comp _ _ _

theorem listNoun_lazyWay (l : List (LazyEnt S)) :
    listNoun (fun e => wayEntNoun (lazyWayEnt e)) l = listNoun wayEntNoun (l.map lazyWayEnt) := listNoun_map_comp _ _ _

/-- The gate of `+laze-to-inter1` as Nock, on any context. -/
theorem lazeWay_gate (e : LazeEnt S) (b c : Noun) :
    nock (C b (C (lazeEntNoun e) c)) (C (C (A 0) (A 26)) (C (A 0) (A 27))) = some (wayEntNoun (lazeWayEnt e)) := by
  simp [lazeEntNoun, sureONoun, wayEntNoun, lazeWayEnt, nock_exec]

/-- The gate of `+lazy-to-inter1` as Nock: `[[0 26] [8 [9 ax 0 a] 9 2 10 [6 0 118] 0 2] 0 55]`, where the core with
`+need-to-ordered` stands at `a`; `F` makes its gate `[f bunt core]`, `h4` is its link. -/
theorem lazyWay_gate (e : LazyEnt S) {ax a : Nat} {b r core F f t : Noun}
    (h1 : slot? a (C b (C (lazyEntNoun e) r)) = some core) (h2 : slot? ax core = some F)
    (h3 : nock core F = some (C f (C t core)))
    (h4 : nock (C f (C (needNoun e.sure.ned) core)) f = some (needToOrd e.sure.ned).toNoun) :
    nock (C b (C (lazyEntNoun e) r)) (C (C (A 0) (A 26)) (C (C (A 8) (C (C (A 9) (C (A ax) (C (A 0) (A a)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2)))))))) (C (A 0) (A 55))))
      = some (wayEntNoun (lazyWayEnt e)) := by
  obtain ⟨o, way, ⟨ned, lok⟩⟩ := e
  simp only [lazyEntNoun_mk, sureNoun_eq] at h1 h4 ⊢
  simp [nock_exec, h1, h2, h3, h4, wayEntNoun, lazyWayEnt]

end Link
end Formalization

#print axioms Formalization.Link.inter1Forks_list

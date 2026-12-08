import lemmas.Ska.CompLeapTwice
import lemmas.Ska.CompSixLSWrap

/-!
# `+leap` at the parked goal stays parked (track B30)

The first brick of B27's notes 7.3 (`+leap` at the parked `%6` head, the runs `Glue.ParkSix` still
asks).  At the parked goal `[bunt ~ [o ofSure u]]` (one bond at the label `o`, the sure part `bunt`:
the goal `+past` gives the head of a cons over a hinted tail, `SixForkPark`'s goals) `+leap` stays in
the parked family `ParkAt o` (that goal, or the entry-free `[bunt ~ ~]`):

* `lazyLeap_parkAt`: one `+lazy-leap` of a member gives two members (the sure part `bunt` cuts to
  `bunt` twice, the bond's `ofSure u` to two `ofSure`s, `+lazy-prune` drops the bond when its part is
  empty);
* `leapLoop_parkAt`: the loop over the parts of `+pass-both` keeps the members, and every `by` it
  collects is `[bunt ~ [o ofSure d]]` (an empty `by` is skipped);
* `leap_parkAt`: `+leap` at a member that leaps gives a member as the rest (the sure part put back,
  `bunt`) and those `by`s.

So the run after a leap at the parked goal is again at a parked or an entry-free goal, and the
`+copy`s of `copyAll` copy needs of that one shape: what a proof of the leap runs walks over.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S]

/-- **The parked family at the label `o`**: the entry-free `[bunt ~ ~]`, or `[bunt ~ [o ofSure u]]`. -/
def ParkAt (o : Nat) (l : Lazy S) : Prop :=
  l = mk Sure.bunt [] [] ∨ ∃ u : Sure S, l = mk Sure.bunt [] [(o, ofSure u)]

/-- `+lazy-leap` cuts `bunt` into `bunt` and `bunt`. -/
theorem lzS_cut_bunt (p s : Nat) : lzS p s (Sure.bunt : Sure S) (some (Need.none, Need.none)) =
    some ((Sure.bunt : Sure S), (Sure.bunt : Sure S)) := by
  simp only [lzS, Sure.bunt, leapLok, toList_empty, List.foldl_nil, Option.bind_some, needFrom_none,
    Option.map_some]

/-- **`+lazy-leap` of a fork-free lazy gives two fork-free lazies.** -/
theorem lazyLeap_ofSure {p s : Nat} {u : Sure S} {b r : Lazy S} (h : lazyLeap p s (ofSure u) = some (b, r)) :
    ∃ ub ur : Sure S, b = ofSure ub ∧ r = ofSure ur := by
  obtain ⟨cut, sb, sr, fs, bs, -, -, hf, hb, rfl, rfl⟩ := lazyLeap_some (p := p) (s := s) (sur := u) (fk := [])
    (bd := []) h
  rw [leapForks_nil hf, leapBonds_nil hb]
  exact ⟨sb, sr, rfl, rfl⟩

/-- **`+lazy-prune` of `[bunt ~ [o ofSure w]]`** is that lazy or, when `ofSure w` is empty, `[bunt ~ ~]`:
a member of the parked family. -/
theorem parkAt_prune (o : Nat) (w : Sure S) :
    ParkAt o (lazyPrune (mk (Sure.bunt : Sure S) [] [(o, ofSure w)])) := by
  by_cases he : lazyEmpty (ofSure w) = true
  · left; simp [lazyPrune, he]
  · right; exact ⟨w, by simp [lazyPrune, he]⟩

/-- **One `+lazy-leap` keeps the parked family** (both parts). -/
theorem lazyLeap_parkAt {o p s : Nat} {l b r : Lazy S} (hl : ParkAt o l) (h : lazyLeap p s l = some (b, r)) :
    ParkAt o b ∧ ParkAt o r := by
  rcases hl with rfl | ⟨u, rfl⟩
  · obtain ⟨cut, sb, sr, fs, bs, hc, hs, hf, hb, rfl, rfl⟩ := lazyLeap_some h
    rw [show (Sure.bunt : Sure S).ned = Need.none from rfl, needCut_none] at hc
    obtain rfl := Option.some.inj hc.symm
    rw [lzS_cut_bunt] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
    rw [leapForks_nil hf, leapBonds_nil hb]
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  · obtain ⟨cut, sb, sr, fs, bs, hc, hs, hf, hb, rfl, rfl⟩ := lazyLeap_some h
    rw [show (Sure.bunt : Sure S).ned = Need.none from rfl, needCut_none] at hc
    obtain rfl := Option.some.inj hc.symm
    rw [lzS_cut_bunt] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
    rw [leapForks_nil hf]
    obtain ⟨lb, lr, rs, hl1, hr1, rfl⟩ := leapBonds_cons hb
    rw [leapBonds_nil hr1]
    obtain ⟨ub, ur, rfl, rfl⟩ := lazyLeap_ofSure hl1
    exact ⟨parkAt_prune o ub, parkAt_prune o ur⟩

/-- **A member of the parked family that is not empty is `[bunt ~ [o ofSure d]]`.** -/
theorem ParkAt.nonEmpty {o : Nat} {l : Lazy S} (hl : ParkAt o l) (he : lazyEmpty l = false) :
    ∃ d : Sure S, l = mk Sure.bunt [] [(o, ofSure d)] := by
  rcases hl with rfl | h
  · simp [lazyEmpty, Sure.bunt, small_empty] at he
  · exact h

/-- **The loop of `+leap` keeps the parked family**: from a member and `by`s of the shape
`[bunt ~ [o ofSure d]]`, the rest is `[sur ~ ~]` or `[sur ~ [o ofSure u]]` (the loop's last member,
the sure part put back) and every `by` is of that shape. -/
theorem leapLoop_parkAt {o : Nat} (sur : Sure S) : ∀ (pas : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S))
    {rest : Lazy S} {bys' : List (Lazy S)}, ParkAt o lab → (∀ y ∈ bys, ∃ d : Sure S, y = mk Sure.bunt [] [(o, ofSure d)]) →
    leapLoop sur pas lab bys = some (some (rest, bys')) →
    (∃ lab' : Lazy S, ParkAt o lab' ∧ rest = mk sur lab'.fork lab'.bond) ∧
      ∀ y ∈ bys', ∃ d : Sure S, y = mk Sure.bunt [] [(o, ofSure d)]
  | [], lab, bys, rest, bys', hl, hy, h => by
    simp only [leapLoop] at h
    split at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj h)).symm
      exact ⟨⟨lab, hl, rfl⟩, hy⟩
  | (p, s) :: pas, lab, bys, rest, bys', hl, hy, h => by
    simp only [leapLoop] at h
    obtain ⟨⟨b, r⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Pb, Pr⟩ := lazyLeap_parkAt hl hb
    split at h
    · exact leapLoop_parkAt sur pas lab bys hl hy h
    · rename_i he
      refine leapLoop_parkAt sur pas r (b :: bys) Pr (fun y hy' => ?_) h
      rcases List.mem_cons.mp hy' with rfl | hy'
      · exact Pb.nonEmpty (by simpa using he)
      · exact hy y hy'

/-- **`+leap` at the parked goal stays parked**: at `[bunt ~ [o ofSure u]]` a `+leap` that finds
parts gives a rest in the parked family at `o` and `by`s of the shape `[bunt ~ [o ofSure d]]`. -/
theorem leap_parkAt {o : Nat} {u : Sure S} {q r : Nomm} {rest : Lazy S} {bys : List (Lazy S)}
    (h : leap (mk Sure.bunt [] [(o, ofSure u)]) q r = some (some (rest, bys))) :
    ParkAt o rest ∧ ∀ y ∈ bys, ∃ d : Sure S, y = mk Sure.bunt [] [(o, ofSure d)] := by
  simp only [leap] at h
  obtain ⟨pas, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨lab', Pl, rfl⟩, hy⟩ := leapLoop_parkAt (o := o) Sure.bunt pas _ [] (Or.inr ⟨u, rfl⟩)
    (fun y hy => by cases hy) h
  refine ⟨?_, hy⟩
  rcases Pl with rfl | ⟨w, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, rfl⟩

#check @ParkAt
#check @lzS_cut_bunt
#check @lazyLeap_ofSure
#check @parkAt_prune
#check @lazyLeap_parkAt
#check @ParkAt.nonEmpty
#check @leapLoop_parkAt
#check @leap_parkAt
#print axioms leap_parkAt

end Comp
end SkaModel
end Formalization

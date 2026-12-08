import lemmas.Ska.CompGenPlaceInd

/-!
# The node facts of the places, proved (track B19)

`PlaceSteps` (`CompGenPlaceInd.lean`) named the two node-level facts the induction `runPL_runLC` takes at
`%6`'s `%next` goal; both are proved here, so **`placeSteps : PlaceSteps S Map`** holds outright:

* `+fork`: `forkL_fresh` (`CompGenJump.lean`, mutual `forkLoop_fresh`): the two trees' labels together
  apart, made by the fork (in `[g.bo, g'.bo)`), and a goal without a root fork forks into trees
  without one.
* `+leap`: every tree it gives (`rest` and each `by`) has its places a SUBLIST of the goal's
  (`placesL_leap`, by the mutual `placesL_lazyLeap` over `+lazy-leap` and `placesL_prune` for
  `+lazy-prune`): so a ghost placing the goal places them, and the goal's labels apart give theirs
  apart (`placesL_fst`).  `rest` keeps the goal's forks (none when the goal has none).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+lazy-prune` and `+lazy-leap` keep a sublist of the places -/

theorem placesB_filter (π : List Nat) (q : Nat × Lazy S → Bool) :
    ∀ (b : List (Nat × Lazy S)), (placesB π (b.filter q)).Sublist (placesB π b)
  | [] => List.Sublist.refl _
  | (o, l) :: r => by
    rw [List.filter_cons]
    split
    · simp only [placesB]; exact (placesB_filter π q r).append_left _
    · simp only [placesB]; exact (placesB_filter π q r).trans (List.sublist_append_right _ _)

theorem placesF_filter (π : List Nat) (q : ForkE S → Bool) :
    ∀ (f : List (ForkE S)), (placesF π (f.filter q)).Sublist (placesF π f)
  | [] => List.Sublist.refl _
  | ((oy, y), (on, n)) :: r => by
    rw [List.filter_cons]
    split
    · simp only [placesF]; exact (placesF_filter π q r).append_left _
    · simp only [placesF]; exact (placesF_filter π q r).trans (List.sublist_append_right _ _)

/-- **`+lazy-prune` keeps a sublist of the places** (it drops whole forks and bonds). -/
theorem placesL_prune (π : List Nat) (l : Lazy S) : (placesL π (lazyPrune l)).Sublist (placesL π l) := by
  rcases l with ⟨s, f, b⟩
  simp only [lazyPrune, placesL]
  exact (placesB_filter π _ b).append (placesF_filter π _ f)

mutual
/-- **`+lazy-leap` keeps a sublist of the places**, in both trees it gives. -/
theorem placesL_lazyLeap (p s : Nat) : ∀ (l : Lazy S) (x : Lazy S × Lazy S) (π : List Nat),
    lazyLeap p s l = some x → (placesL π x.1).Sublist (placesL π l) ∧ (placesL π x.2).Sublist (placesL π l)
  | mk sur fk bd, x, π, h => by
    rw [lazyLeap] at h
    obtain ⟨cut, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨sb, sr⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hb, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have F := placesF_leapForks p s fk fs π hf
    have B := placesB_leapBonds p s bd bs π hb
    refine ⟨(placesL_prune π _).trans ?_, (placesL_prune π _).trans ?_⟩
    · simp only [placesL]; exact B.1.append F.1
    · simp only [placesL]; exact B.2.append F.2

theorem placesF_leapForks (p s : Nat) : ∀ (fk : List (ForkE S)) (fs : List (ForkE S × ForkE S)) (π : List Nat),
    leapForks p s fk = some fs →
    (placesF π (fs.map Prod.fst)).Sublist (placesF π fk) ∧ (placesF π (fs.map Prod.snd)).Sublist (placesF π fk)
  | [], fs, π, h => by
    rw [leapForks] at h
    cases h
    exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | ((oy, y), (on, n)) :: rest, fs, π, h => by
    rw [leapForks] at h
    obtain ⟨⟨yb, yr⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nb, nr⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have Y := placesL_lazyLeap p s y _ (π ++ [oy]) hy
    have N := placesL_lazyLeap p s n _ (π ++ [on]) hn
    have R := placesF_leapForks p s rest r π hr
    simp only [List.map_cons, placesF]
    exact ⟨((Y.1.cons_cons _).append (N.1.cons_cons _)).append R.1, ((Y.2.cons_cons _).append (N.2.cons_cons _)).append R.2⟩

theorem placesB_leapBonds (p s : Nat) : ∀ (bd : List (Nat × Lazy S)) (bs : List ((Nat × Lazy S) × (Nat × Lazy S)))
    (π : List Nat), leapBonds p s bd = some bs →
    (placesB π (bs.map Prod.fst)).Sublist (placesB π bd) ∧ (placesB π (bs.map Prod.snd)).Sublist (placesB π bd)
  | [], bs, π, h => by
    rw [leapBonds] at h
    cases h
    exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | (o, l) :: rest, bs, π, h => by
    rw [leapBonds] at h
    obtain ⟨⟨b, r⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hr, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have L := placesL_lazyLeap p s l _ (π ++ [o]) hl
    have R := placesB_leapBonds p s rest rs π hr
    simp only [List.map_cons, placesB]
    exact ⟨(L.1.cons_cons _).append R.1, (L.2.cons_cons _).append R.2⟩
end

/-- `+lazy-leap` of a tree without forks gives trees without forks. -/
theorem lazyLeap_fork_nil {p s : Nat} {l : Lazy S} {x : Lazy S × Lazy S} (h : lazyLeap p s l = some x)
    (hf : l.fork = []) : x.1.fork = [] ∧ x.2.fork = [] := by
  rcases l with ⟨sur, fk, bd⟩
  simp only [Lazy.fork] at hf
  subst hf
  rw [lazyLeap] at h
  obtain ⟨cut, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨sb, sr⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, hb, h⟩ := Option.map_eq_some_iff.mp h
  rw [leapForks] at hf
  cases hf
  cases h
  exact ⟨rfl, rfl⟩

/-- The loop of `+leap`: the rest and every `by` keep a sublist of the places of `L0`, the rest the
forks of the loop's tree. -/
theorem placesL_leapLoop (sur : Sure S) (L0 : Lazy S) (π : List Nat) : ∀ (ps : List (Nat × Nat)) (lab : Lazy S)
    (bys : List (Lazy S)) (rest : Lazy S) (out : List (Lazy S)), leapLoop sur ps lab bys = some (some (rest, out)) →
    (placesL π lab).Sublist (placesL π L0) → (∀ b ∈ bys, (placesL π b).Sublist (placesL π L0)) →
    (placesL π rest).Sublist (placesL π L0) ∧ (∀ b ∈ out, (placesL π b).Sublist (placesL π L0)) ∧
      (lab.fork = [] → rest.fork = [])
  | [], lab, bys, rest, out, h, hl, hb => by
    rw [leapLoop] at h
    split at h
    · cases h
    · cases h
      rcases lab with ⟨s', f, b⟩
      refine ⟨?_, hb, fun hf => hf⟩
      simp only [placesL] at hl ⊢
      exact hl
  | (p, s) :: ps, lab, bys, rest, out, h, hl, hb => by
    rw [leapLoop] at h
    obtain ⟨⟨b, r⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    have L := placesL_lazyLeap p s lab _ π h1
    dsimp only at h
    split at h
    · exact placesL_leapLoop sur L0 π ps lab bys rest out h hl hb
    · have R := placesL_leapLoop sur L0 π ps r (b :: bys) rest out h (L.2.trans hl) fun b' hb' => by
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact L.1.trans hl
        · exact hb b' hb'
      exact ⟨R.1, R.2.1, fun hf => R.2.2 (lazyLeap_fork_nil h1 hf).2⟩

/-- **`+leap` keeps a sublist of the places** in the rest and in every `by`; the rest keeps the
goal's forks. -/
theorem placesL_leap {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)} (π : List Nat)
    (h : leap laz q r = some (some (rest, bys))) :
    (placesL π rest).Sublist (placesL π laz) ∧ (∀ b ∈ bys, (placesL π b).Sublist (placesL π laz)) ∧
      (laz.fork = [] → rest.fork = []) := by
  unfold leap at h
  split at h
  · cases h
  · obtain ⟨pas, -, h⟩ := Option.bind_eq_some_iff.mp h
    rcases laz with ⟨s, f, b⟩
    have := placesL_leapLoop s (mk s f b) π pas _ [] rest bys h (by simp only [placesL]; exact List.Sublist.refl _)
      (fun b hb => absurd hb List.not_mem_nil)
    exact ⟨this.1, this.2.1, fun hf => this.2.2 hf⟩

/-- A tree whose places are a sublist of a placed tree's is placed, and its labels are apart when
the other's are. -/
theorem placed_nodup_of_sublist {l l' : Lazy S} (h : (placesL [] l').Sublist (placesL [] l)) :
    (∀ P : Nat → Place, PlacedL P [] l → PlacedL P [] l') ∧ ((labsOf l).Nodup → (labsOf l').Nodup) := by
  refine ⟨fun P hP z hz => hP z (h.subset hz), fun hn => ?_⟩
  have hm := h.map Prod.fst
  rw [placesL_fst, placesL_fst] at hm
  exact hn.sublist hm

/-- **The node facts of the places hold** (`+fork` by `forkL_fresh`, `+leap` by `placesL_leap`). -/
theorem placeSteps : PlaceSteps S Map where
  fork := fun e => forkL_fresh e
  leap := fun h => by
    obtain ⟨R, B, F⟩ := placesL_leap [] h
    have R' := placed_nodup_of_sublist R
    exact ⟨fun P hP => ⟨R'.1 P hP, fun b hb => (placed_nodup_of_sublist (B b hb)).1 P hP⟩,
      fun hn => ⟨R'.2 hn, fun b hb => (placed_nodup_of_sublist (B b hb)).2 hn⟩, F⟩

#check @placesL_prune
#check @placesL_lazyLeap
#check @lazyLeap_fork_nil
#check @placesL_leapLoop
#check @placesL_leap
#check @placed_nodup_of_sublist
#check @placeSteps

end Comp
end SkaModel
end Formalization

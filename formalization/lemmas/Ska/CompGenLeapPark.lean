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

/-- **One `+lazy-leap` at `[bunt ~ [o ofSure w]]`, read off** (track B31): the cut of `w`'s need and
`lzS` give `by` and the rest at the label `o` (pruned). -/
theorem lazyLeap_park1 {o p s : Nat} {w : Sure S} {b r : Lazy S}
    (h : lazyLeap p s (mk Sure.bunt [] [(o, ofSure w)]) = some (b, r)) :
    ∃ cut wb wr, needCut p w.ned = some cut ∧ lzS p s w cut = some (wb, wr) ∧
      b = lazyPrune (mk Sure.bunt [] [(o, ofSure wb)]) ∧ r = lazyPrune (mk Sure.bunt [] [(o, ofSure wr)]) := by
  obtain ⟨cut, sb, sr, fs, bs, hc, hs, hf, hb, rfl, rfl⟩ := lazyLeap_some h
  rw [show (Sure.bunt : Sure S).ned = Need.none from rfl, needCut_none] at hc
  obtain rfl := Option.some.inj hc.symm
  rw [lzS_cut_bunt] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
  rw [leapForks_nil hf]
  obtain ⟨lb, lr, rs, hl1, hr1, rfl⟩ := leapBonds_cons hb
  rw [leapBonds_nil hr1]
  obtain ⟨cut, wb, wr, fs', bs', hc', hs', hf', hb', rfl, rfl⟩ := lazyLeap_some (fk := []) (bd := []) hl1
  rw [leapForks_nil hf', leapBonds_nil hb']
  exact ⟨cut, wb, wr, hc', hs', rfl, rfl⟩

/-- **The need at the label of a member of the parked family** (track B31): `w` of `[bunt ~ [o ofSure w]]`,
`bunt` for the entry-free `[bunt ~ ~]`. -/
def parkSure (l : Lazy S) : Sure S :=
  match l.bond with
  | [(_, b)] => b.sure
  | _ => Sure.bunt

/-- **The rest of a cut of a clean need is clean.** -/
theorem clean_needCut_rec : ∀ (ned : Need) (axe : Nat) {don rec : Need}, Clean ned →
    needCut axe ned = some (some (don, rec)) → Clean rec
  | Need.none, axe, don, rec, _, h => by
    simp only [needCut, ite_self, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; trivial
  | Need.this r, axe, don, rec, _, h => by
    simp only [needCut] at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; trivial
    · cases h
  | Need.both r a b, axe, don, rec, _, h => by
    simp only [needCut] at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; trivial
    · cases h
  | Need.pair p q, axe, don, rec, hc, h => by
    obtain ⟨-, cp, cq⟩ := hc
    simp only [needCut] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; trivial
    split at h
    · cases h
    split at h
    · obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | none => cases hk'
      | some e =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
        obtain ⟨-, rfl⟩ := hk'
        exact clean_consNeed (clean_needCut_rec p _ cp hk) cq
    · obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | none => cases hk'
      | some e =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
        obtain ⟨-, rfl⟩ := hk'
        exact clean_consNeed cp (clean_needCut_rec q _ cq hk)

/-- **`w`'s need inside `u`'s** (track B32): its registers are `u`'s, distinct and clean when `u`'s are.  What a
`PremG` at `[bunt ~ [o ofSure u]]` gives at `[bunt ~ [o ofSure w]]` (`premG_parkRest`). -/
def SubSure (u w : Sure S) : Prop :=
  (∀ r, NMem w.ned r → NMem u.ned r) ∧ (Distinct u.ned → Distinct w.ned) ∧ (Clean u.ned → Clean w.ned)

theorem SubSure.refl (u : Sure S) : SubSure u u := ⟨fun _ h => h, id, id⟩

theorem SubSure.trans {u v w : Sure S} (a : SubSure u v) (b : SubSure v w) : SubSure u w :=
  ⟨fun r h => a.1 r (b.1 r h), fun h => b.2.1 (a.2.1 h), fun h => b.2.2 (a.2.2 h)⟩

theorem subSure_bunt (u : Sure S) : SubSure u Sure.bunt :=
  ⟨fun _ h => by simp [Sure.bunt, NMem] at h, fun _ => trivial, fun _ => trivial⟩

/-- **The rest of a cut is inside the need** (track B32): its registers are the need's, distinct when the
need's are. -/
theorem needCut_rec_sub : ∀ (ned : Need) (axe : Nat) {don rec : Need},
    needCut axe ned = some (some (don, rec)) → (∀ r, NMem rec r → NMem ned r) ∧ (Distinct ned → Distinct rec)
  | Need.none, axe, don, rec, h => by
    simp only [needCut, ite_self, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    exact ⟨fun _ h => by simp [NMem] at h, fun _ => trivial⟩
  | Need.this r, axe, don, rec, h => by
    simp only [needCut] at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact ⟨fun _ h => by simp [NMem] at h, fun _ => trivial⟩
    · cases h
  | Need.both r a b, axe, don, rec, h => by
    simp only [needCut] at h; split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact ⟨fun _ h => by simp [NMem] at h, fun _ => trivial⟩
    · cases h
  | Need.pair p q, axe, don, rec, h => by
    simp only [needCut] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact ⟨fun _ h => by simp [NMem] at h, fun _ => trivial⟩
    split at h
    · cases h
    split at h
    · obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | none => cases hk'
      | some e =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
        obtain ⟨-, rfl⟩ := hk'
        obtain ⟨s1, d1⟩ := needCut_rec_sub p _ hk
        refine ⟨fun x hx => ?_, fun hd => ?_⟩
        · unfold consNeed at hx; split at hx
          · simp [NMem] at hx
          · simp only [NMem] at hx ⊢
            exact hx.imp (s1 x) id
        · simp only [Distinct] at hd
          obtain ⟨dp, dq, ap⟩ := hd
          unfold consNeed; split
          · trivial
          · exact ⟨d1 dp, dq, fun x hx => ap x (s1 x hx)⟩
    · obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | none => cases hk'
      | some e =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
        obtain ⟨-, rfl⟩ := hk'
        obtain ⟨s1, d1⟩ := needCut_rec_sub q _ hk
        refine ⟨fun x hx => ?_, fun hd => ?_⟩
        · unfold consNeed at hx; split at hx
          · simp [NMem] at hx
          · simp only [NMem] at hx ⊢
            exact hx.imp id (s1 x)
        · simp only [Distinct] at hd
          obtain ⟨dp, dq, ap⟩ := hd
          unfold consNeed; split
          · trivial
          · exact ⟨dp, d1 dq, fun x hx hx' => ap x hx (s1 x hx')⟩

/-- **What a semantics `F` of sure needs asks to follow `+leap`** (track B31) at the parts `pas`
between the product `y` and the subject `x`: a cut of a clean sure need at a part splits `F` on `y`
into the rest on `y` and `by` on `x`; an empty sure need is `F` everywhere.  `F` holds or fits
(`Comp.lzS_sem`, `Ska/CompGenLeapFill.lean`). -/
structure LeapSem (F : Sure S → Noun → Prop) (pas : List (Nat × Nat)) (x y : Noun) : Prop where
  cut : ∀ e ∈ pas, ∀ (w wb wr : Sure S) (cut : Option (Need × Need)), Clean w.ned →
    needCut e.1 w.ned = some cut → lzS e.1 e.2 w cut = some (wb, wr) → (F w y ↔ F wr y ∧ F wb x)
  empty : ∀ (w : Sure S) (n : Noun), lazyEmpty (ofSure w) = true → F w n

theorem LeapSem.tail {F : Sure S → Noun → Prop} {e : Nat × Nat} {pas : List (Nat × Nat)} {x y : Noun}
    (h : LeapSem F (e :: pas) x y) : LeapSem F pas x y :=
  ⟨fun e' he => h.cut e' (List.mem_cons_of_mem _ he), h.empty⟩

/-- `+lazy-prune` of `[bunt ~ [o ofSure w]]`: the bond dropped when its need is empty. -/
theorem lazyPrune_park (o : Nat) (w : Sure S) :
    lazyPrune (mk Sure.bunt [] [(o, ofSure w)]) =
      if lazyEmpty (ofSure w) = true then mk Sure.bunt [] [] else mk Sure.bunt [] [(o, ofSure w)] := by
  show mk Sure.bunt (List.filter _ []) (List.filter (fun e => !lazyEmpty e.2) [(o, ofSure w)]) = _
  by_cases he : lazyEmpty (ofSure w) = true
  · rw [if_pos he]; simp [he]
  · rw [if_neg he]; simp [he]

theorem parkSure_prune {o : Nat} {F : Sure S → Noun → Prop}
    (hE : ∀ (w : Sure S) (n : Noun), lazyEmpty (ofSure w) = true → F w n) (w : Sure S) (n : Noun) :
    F (parkSure (lazyPrune (mk Sure.bunt [] [(o, ofSure w)]))) n ↔ F w n := by
  rw [lazyPrune_park]
  split
  · rename_i he
    have hb : F (Sure.bunt : Sure S) n := hE Sure.bunt n (by simp [lazyEmpty, ofSure, Sure.bunt, small_empty])
    exact ⟨fun _ => hE w n he, fun _ => hb⟩
  · exact Iff.rfl

theorem clean_parkSure_prune {o : Nat} (w : Sure S) (hw : Clean w.ned) :
    Clean (parkSure (lazyPrune (mk Sure.bunt [] [(o, ofSure w)]))).ned := by
  rw [lazyPrune_park]
  split
  · exact (trivial : Clean Need.none)
  · exact hw

/-- **One `+lazy-leap` keeps the rest's need inside** (track B32): the need at the label of the rest is
inside the need at the label before. -/
theorem lazyLeap_parkSub {o p s : Nat} {l b r : Lazy S} (hl : ParkAt o l) (h : lazyLeap p s l = some (b, r)) :
    SubSure (parkSure l) (parkSure r) := by
  rcases hl with rfl | ⟨w, rfl⟩
  · obtain ⟨cut, sb, sr, fs, bs, hc', hs, hf, hb, rfl, rfl⟩ := lazyLeap_some h
    rw [show (Sure.bunt : Sure S).ned = Need.none from rfl, needCut_none] at hc'
    obtain rfl := Option.some.inj hc'.symm
    rw [lzS_cut_bunt] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
    rw [leapForks_nil hf, leapBonds_nil hb]
    exact SubSure.refl _
  · obtain ⟨cut, wb, wr, hcut, hz, rfl, rfl⟩ := lazyLeap_park1 h
    have hw : SubSure w wr := by
      cases cut with
      | none =>
        simp only [lzS, Option.some.injEq, Prod.mk.injEq] at hz
        obtain ⟨-, rfl⟩ := hz; exact SubSure.refl _
      | some dr =>
        obtain ⟨don, rec⟩ := dr
        simp only [lzS] at hz
        obtain ⟨⟨lb, lr⟩, -, hz⟩ := Option.bind_eq_some_iff.mp hz
        obtain ⟨nf, -, hz⟩ := Option.map_eq_some_iff.mp hz
        obtain ⟨-, rfl⟩ := Prod.mk.inj hz
        obtain ⟨s1, d1⟩ := needCut_rec_sub w.ned p hcut
        exact ⟨s1, d1, fun hc => clean_needCut_rec w.ned p hc hcut⟩
    show SubSure w (parkSure (lazyPrune (mk Sure.bunt [] [(o, ofSure wr)])))
    rw [lazyPrune_park]
    split
    · exact subSure_bunt w
    · exact hw

/-- **One `+lazy-leap` of a member of the parked family, under `F`** (track B31): `F` of the need at
the label on `y` is `F` of the rest's on `y` and of `by`'s on `x`, and the rest's need stays clean. -/
theorem lazyLeap_parkSem {o p s : Nat} {l b r : Lazy S} {F : Sure S → Noun → Prop} {x y : Noun} (hl : ParkAt o l)
    (h : lazyLeap p s l = some (b, r))
    (hF : ∀ (w wb wr : Sure S) (cut : Option (Need × Need)), Clean w.ned → needCut p w.ned = some cut →
      lzS p s w cut = some (wb, wr) → (F w y ↔ F wr y ∧ F wb x))
    (hE : ∀ (w : Sure S) (n : Noun), lazyEmpty (ofSure w) = true → F w n) (hc : Clean (parkSure l).ned) :
    (F (parkSure l) y ↔ F (parkSure r) y ∧ F (parkSure b) x) ∧ Clean (parkSure r).ned := by
  have hB : ∀ n, F (Sure.bunt : Sure S) n := fun n => hE _ n (by simp [lazyEmpty, ofSure, Sure.bunt, small_empty])
  rcases hl with rfl | ⟨w, rfl⟩
  · obtain ⟨cut, sb, sr, fs, bs, hc', hs, hf, hb, rfl, rfl⟩ := lazyLeap_some h
    rw [show (Sure.bunt : Sure S).ned = Need.none from rfl, needCut_none] at hc'
    obtain rfl := Option.some.inj hc'.symm
    rw [lzS_cut_bunt] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs).symm
    rw [leapForks_nil hf, leapBonds_nil hb]
    exact ⟨⟨fun _ => ⟨hB y, hB x⟩, fun _ => hB y⟩, trivial⟩
  · obtain ⟨cut, wb, wr, hcut, hz, rfl, rfl⟩ := lazyLeap_park1 h
    rw [parkSure_prune hE, parkSure_prune hE]
    refine ⟨hF w wb wr cut hc hcut hz, clean_parkSure_prune wr ?_⟩
    cases cut with
    | none =>
      simp only [lzS, Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨-, rfl⟩ := hz; exact hc
    | some dr =>
      obtain ⟨don, rec⟩ := dr
      simp only [lzS] at hz
      obtain ⟨⟨lb, lr⟩, -, hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨nf, -, hz⟩ := Option.map_eq_some_iff.mp hz
      obtain ⟨-, rfl⟩ := Prod.mk.inj hz
      exact clean_needCut_rec w.ned p hc hcut

/-- **A member of the parked family that is not empty is `[bunt ~ [o ofSure d]]`.** -/
theorem ParkAt.nonEmpty {o : Nat} {l : Lazy S} (hl : ParkAt o l) (he : lazyEmpty l = false) :
    ∃ d : Sure S, l = mk Sure.bunt [] [(o, ofSure d)] := by
  rcases hl with rfl | h
  · simp [lazyEmpty, Sure.bunt, small_empty] at he
  · exact h

/-- **The loop of `+leap` keeps the parked family**: from a member and `by`s of the shape
`[bunt ~ [o ofSure d]]`, the rest is `[sur ~ ~]` or `[sur ~ [o ofSure u]]` (the loop's last member,
the sure part put back) and every `by` is of that shape.  Track B31: and under a semantics `F` that
follows the cuts (`LeapSem` at the parts `pas`, the product `y`, the subject `x`), `F` of the need at
the label on `y` with `F` of the `by`s on `x` is kept from the loop's start to its end (a clean need).  Track B32: and the
need at the label of the end is inside the start's (`SubSure`). -/
theorem leapLoop_parkAt {o : Nat} (sur : Sure S) (F : Sure S → Noun → Prop) (x y : Noun) :
    ∀ (pas : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S))
    {rest : Lazy S} {bys' : List (Lazy S)}, ParkAt o lab → (∀ z ∈ bys, ∃ d : Sure S, z = mk Sure.bunt [] [(o, ofSure d)]) →
    leapLoop sur pas lab bys = some (some (rest, bys')) →
    (∃ lab' : Lazy S, ParkAt o lab' ∧ rest = mk sur lab'.fork lab'.bond ∧ SubSure (parkSure lab) (parkSure lab') ∧
      (LeapSem F pas x y → Clean (parkSure lab).ned →
        ((F (parkSure lab) y ∧ ∀ b ∈ bys, F (parkSure b) x) ↔ (F (parkSure lab') y ∧ ∀ b ∈ bys', F (parkSure b) x)))) ∧
      ∀ z ∈ bys', ∃ d : Sure S, z = mk Sure.bunt [] [(o, ofSure d)]
  | [], lab, bys, rest, bys', hl, hy, h => by
    simp only [leapLoop] at h
    split at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj h)).symm
      exact ⟨⟨lab, hl, rfl, SubSure.refl _, fun _ _ => Iff.rfl⟩, hy⟩
  | (p, s) :: pas, lab, bys, rest, bys', hl, hy, h => by
    simp only [leapLoop] at h
    obtain ⟨⟨b, r⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Pb, Pr⟩ := lazyLeap_parkAt hl hb
    split at h
    · obtain ⟨⟨lab', Pl, er, Sb, S⟩, hy'⟩ := leapLoop_parkAt sur F x y pas lab bys hl hy h
      exact ⟨⟨lab', Pl, er, Sb, fun L hc => S L.tail hc⟩, hy'⟩
    · rename_i he
      obtain ⟨⟨lab', Pl, er, Sb, S⟩, hy'⟩ := leapLoop_parkAt sur F x y pas r (b :: bys) Pr (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Pb.nonEmpty (by simpa using he)
        · exact hy z hz) h
      refine ⟨⟨lab', Pl, er, (lazyLeap_parkSub hl hb).trans Sb, fun L hc => ?_⟩, hy'⟩
      obtain ⟨St, Cr⟩ := lazyLeap_parkSem hl hb (L.cut (p, s) (List.mem_cons_self ..)) L.empty hc
      rw [← S L.tail Cr, St]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- **`+leap` at the parked goal stays parked**: at `[bunt ~ [o ofSure u]]` a `+leap` that finds
parts gives a rest in the parked family at `o` and `by`s of the shape `[bunt ~ [o ofSure d]]`.  Track
B31: under a semantics `F` that follows the cuts at the parts of `+pass-both` (`LeapSem`), `F` of a clean
`u` on the product `y` is `F` of the rest's need on `y` and of every `by`'s on the subject `x` (the fill
of the `by`s from the subject).  Track B32: the rest's need at `o` is inside `u` (`SubSure`). -/
theorem leap_parkAt {o : Nat} {u : Sure S} {q r : Nomm} {rest : Lazy S} {bys : List (Lazy S)}
    (h : leap (mk Sure.bunt [] [(o, ofSure u)]) q r = some (some (rest, bys))) (F : Sure S → Noun → Prop) (x y : Noun) :
    ParkAt o rest ∧ (∀ z ∈ bys, ∃ d : Sure S, z = mk Sure.bunt [] [(o, ofSure d)]) ∧ SubSure u (parkSure rest) ∧
      ∀ pas, passBoth q r = some pas → LeapSem F pas x y → Clean u.ned →
        (F u y ↔ F (parkSure rest) y ∧ ∀ b ∈ bys, F (parkSure b) x) := by
  simp only [leap] at h
  obtain ⟨pas, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨lab', Pl, rfl, Sb, S⟩, hy⟩ := leapLoop_parkAt (o := o) Sure.bunt F x y pas _ [] (Or.inr ⟨u, rfl⟩)
    (fun z hz => by cases hz) h
  refine ⟨?_, hy, Sb, fun pas' hp' L hc => ?_⟩
  · rcases Pl with rfl | ⟨w, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨w, rfl⟩
  · obtain rfl := Option.some.inj (hp.symm.trans hp')
    have := S L hc
    simp only [List.not_mem_nil, false_implies, implies_true, and_true] at this
    exact this

#check @ParkAt
#check @lzS_cut_bunt
#check @lazyLeap_ofSure
#check @parkAt_prune
#check @lazyLeap_parkAt
#check @ParkAt.nonEmpty
#check @leapLoop_parkAt
#check @leap_parkAt
#check @lazyLeap_park1
#check @parkSure

#check @clean_needCut_rec
#check @LeapSem
#check @lazyPrune_park
#check @parkSure_prune
#check @clean_parkSure_prune
#check @lazyLeap_parkSem
#print axioms leap_parkAt

end Comp
end SkaModel
end Formalization

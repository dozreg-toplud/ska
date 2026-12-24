import lemmas.Link.Drv.Leaf
import lemmas.Total.BridgeB2

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The closing induction of the compile on demand, over the links of the arms (track DRV, run two)

`+callee-compiled` (Hoon 4589) at a miss runs `+compile-scc-in` of the class of the callee; `+compile-scc-in`
(3460) at a miss runs `member`, whose walks reach `+callee-compiled` again.  The model compiles from a plan.  This
file is the induction that ties the two, on the SCC order (`rk`, strong induction), with the Nock's side ABSTRACT:

* `κ` is the type of the Nock's caches, `co : κ → Drv.Cache` what the model reads of one;
* `NScc c x c'`: `+compile-scc-in` of the class of `x`, entered at the cache `c`, returns with the cache `c'`;
* `NLeaf c k nd c'`: `+callee-compiled` of `k`, entered at `c`, returns the need `nd` with the cache `c'`;
* the four hypotheses of `closing` are the links of the arms in the growing form:
  `HHit` (the class is in the cache: 3468), `HLeafHit` (4592), `HLeafMiss` (4593 to 4597: `+scc-of` is a hit,
  then `+compile-scc-in`, then the read of the straight; `HHit` and `HLeafMiss` are asked only at a bell that
  the root reaches: `+scc-of` is a hit there and nowhere else), and `HBody`: the passes of the class above the door,
  an `ArmGrowK` of the class twin `sccE` (`Class.lean`), which takes the link of `+callee-compiled` as ITS
  hypothesis at every cache with `PX` (that is how the link scripts state a door arm: PIL eight's `hcc`).

**`closing`**: for every class `x` that the root reaches and every cache `c` with `PB .. x (co c)`, the Nock of
`+compile-scc-in` returns with a cache `c'`, and there is `D` with `Dem T S (co c) (S x) D` (TOT's derivation,
`lemmas/Total/DemBridge.lean`) that `co c'` reads as.  What the proof does at a miss of the class:

1. `class_drive`: the plan's cache `U` has the class, so (`PlanInv.canon`) the model's compile of the class
   returns under a cache `C0` below `U` without the class; cut to the asks of the class (`V`: TOT's
   `compileScc_leA` with `askCov_asksOf`) it returns the same, so the twin returns under `V`.  `V` is the DRIVING
   cache: a need it has is the plan's, and its bell is an ask of the class (the clause NAMED, and the measure).
2. The link of `+callee-compiled` for the class (`hcc`): at a hit the straight read is the plan's (`PB.le`); at a
   miss the induction hypothesis at the ask (`rk k < rk x`), `pb_ask`, `leaf_keeps`, `leaf_arm`.
3. `HBody` with it, then `dem_of_class`: the two halves of `GrowK` are the last two premises of `Dem.miss`.

`stripS C X` is `C` without the sure needs at `X`; at the entry of a class the cache has none (`stripS_eq`).
No model of the compiler is opened.

## The members' entries of `sure.cache` across a compile on demand (run four; "SureQ")

Inside the compile of the class of `x` the Nock holds the running sure needs of the members in the REAL
`sure.cache` (`member` writes at Hoon 3571, reads at 3562, the walk reads by `+callee-sure`), and the view `viewX`
strips them.  So the Nock's side of `BodyLink` needs: a compile on demand inside the class (the leaf, from `c1` to
`c'`) leaves the members' entries of the real cache as they were.  Run three proposed a clause of `Q`,
`SureQ c c' := ∀ a, get c'.nary a = none → get c'.sure a = get c.sure a`, to be proved on the Nock's side of every
class.  It is NOT added: the fact is a theorem of the MODEL's step already (TOT's `dem_b1`, second clause: a
derivation `Dem` changes a sure need only where it leaves a straight), and the closing induction has `Dem` and
`Reads` for every nested step.  So `leaf_level` hands it on in the leaf's end predicate, for the members:

    fun c' => NLeaf c1 k nd c' ∧ ∀ a ∈ (S x).1, Drv.get (co c').sure a = Drv.get (co c1).sure a

and `BodyLink` / `HBody` take the leaf with that predicate (a stronger hypothesis: `BodyLink` is weaker to prove,
`Q` and `closingX_arm` do not move).

THE WRITTEN ATTEMPT AGAINST IT, by hand-built pairs of caches (2026-12-23 22:55, by reading; no value run):
1. The case named by the coordinator: a compile on demand inside the class that DOES reach a member of the outer
   class.  Bells `x`, `k`; classes `S x = ([x], [x])`, `S k = ([k], [k])`; the member `x` asks `k`
   (`asksOf T (S x) = [k]`) and `k` asks `x` back (`asksOf T (S k) = [x]`).  Inside the class of `x`, behind one
   sweep: `c1 = ⟨nary := [], sure := [(x, n1)]⟩`.  The compile on demand of `k` compiles `x` on demand inside
   itself (a miss at `c1`), which writes a straight and a sure need at `x`:
   `c' = ⟨nary := [(k, sk), (x, sx)], sure := [(k, nk), (x, n2)]⟩` with `n2 ≠ n1`.  At this pair the clause for
   the members is FALSE (`get c'.sure x = n2 ≠ n1`), while run three's `SureQ c1 c'` is true (it is vacuous at `x`,
   which has a straight in `c'`): `SureQ` alone would not have given what the Nock's side needs here.  The pair
   is excluded by a hypothesis of `leaf_level` that is a theorem at the instance: `AskRank` (`hC.rank`; at the
   instance `askRankX`, from `SccsOK` and the class of the root): `rk k < rk x` and `rk x < rk k`.  In the proof
   it is `ask_apart` inside `leaf_keeps` (no member of the outer class gets a straight: `hout'`).  On the Hoon's
   side the same pair needs `sccs.cache` wrong (`x` and `k` call each other and are two classes); with the true
   classes `k` is a member and `+callee-need` reads `map-local`, no compile on demand.
2. A crash of the nested class between its write at 3571 and its end (3650) would leave a sure need at a bell
   with no straight: `c' = ⟨nary := [], sure := [(k, nk), (x, n1)]⟩`.  The clause holds at this pair (it speaks
   of the members of the OUTER class only), and no run makes it: there is no product, the hypothesis `NScc c1 k c'`
   of the leaf says the Nock returned.
3. Junk in the entry cache: `c1 = ⟨nary := [], sure := [(k, j), (x, n1)]⟩` (a sure need at the ask `k` with no
   straight).  `PB.sure` at `x` excludes it (`k` is under `x`); if it were there, the nested compile would end in
   `sure := [(k, nk), (k, j), (x, n1)]`: the entry of `x` is as it was, the clause holds.
4. The nested class is in the cache already (a hit): `c' = c1`, the clause is `rfl`.
No counterexample under the hypotheses of `leaf_level`; the pair of try 1 is the reason why the clause is stated
for the members and derived from `dem_b1` + `ask_apart`, not from `SureQ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

/-! ## A cache without the sure needs of a class -/

/-- **The cache without the sure needs at the bells `X`.** -/
def stripS (C : Drv.Cache) (X : List Bell) : Drv.Cache :=
  { C with sure := C.sure.filter fun p => !decide (p.1 ∈ X) }

theorem stripS_nary (C : Drv.Cache) (X : List Bell) (b : Bell) :
    Drv.get (stripS C X).nary b = Drv.get C.nary b := rfl

theorem stripS_sure_in {C : Drv.Cache} {X : List Bell} {b : Bell} (hb : b ∈ X) :
    Drv.get (stripS C X).sure b = Option.none := by
  show Drv.get (C.sure.filter fun p => !decide (p.1 ∈ X)) b = Option.none
  rw [get_filter_key (fun x => !decide (x ∈ X)) C.sure b]
  simp only [hb, decide_true, Bool.not_true, Bool.false_eq_true, if_false]

theorem stripS_sure_out {C : Drv.Cache} {X : List Bell} {b : Bell} (hb : b ∉ X) :
    Drv.get (stripS C X).sure b = Drv.get C.sure b := by
  show Drv.get (C.sure.filter fun p => !decide (p.1 ∈ X)) b = _
  rw [get_filter_key (fun x => !decide (x ∈ X)) C.sure b]
  simp only [hb, decide_false, Bool.not_false, if_true]

theorem get_isSome_of_mem {α : Type} : ∀ (l : Drv.Tbl α) (p : Bell × α), p ∈ l → (Drv.get l p.1).isSome = true
  | [], _, h => nomatch h
  | (k, v) :: l, p, h => by
    show (if k = p.1 then some v else Drv.get l p.1).isSome = true
    by_cases e : k = p.1
    · rw [if_pos e]
      rfl
    · rw [if_neg e]
      cases h with
      | head => exact absurd rfl e
      | tail _ h' => exact get_isSome_of_mem l p h'

/-- A cache with no sure need at `X` is its own strip. -/
theorem stripS_eq {C : Drv.Cache} {X : List Bell} (h : ∀ a ∈ X, Drv.get C.sure a = Option.none) :
    stripS C X = C := by
  have e : (C.sure.filter fun p => !decide (p.1 ∈ X)) = C.sure := by
    refine List.filter_eq_self.mpr fun p hp => ?_
    by_cases hx : p.1 ∈ X
    · have := get_isSome_of_mem C.sure p hp
      rw [h p.1 hx] at this
      cases this
    · simp only [hx, decide_false, Bool.not_false]
  show ({ C with sure := C.sure.filter fun p => !decide (p.1 ∈ X) } : Drv.Cache) = C
  rw [e]

/-- The two caches read the same at every bell. -/
def Reads (a d : Drv.Cache) : Prop :=
  ∀ k, Drv.get a.nary k = Drv.get d.nary k ∧ Drv.get a.sure k = Drv.get d.sure k

/-! ## The driving cache of a class -/

/-- **The driving cache of a class that the plan compiled.**  `U` is the plan's cache, `x` a bell with a straight
in `U` and none in the start cache.  There are a fuel and a cache `V` below `U`, holding straights at asks of the
class only and no sure need of a member, under which the class twin returns; the plan's straights of the members
are the twin's, and their sure needs in `U` are those of the twin's end. -/
theorem class_drive {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 U : Drv.Cache} (hS : ClsS S)
    (hI : PlanInv T S c0 U) {x : Bell} (hU : (Drv.get U.nary x).isSome = true)
    (hc0 : Drv.get c0.nary x = Option.none) :
    ∃ (fuel : Nat) (V : Drv.Cache) (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd),
      sccE T fuel (S x).1 (S x).2 V = some r ∧ CacheLe [] V U ∧
      (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) ∧
      (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) ∧
      (∀ a ∈ (S x).1, Drv.get U.nary a = Drv.get r.1 a) ∧
      ∀ a ∈ (S x).1, Drv.get U.sure a = Drv.get (classEnd V r).sure a := by
  rcases hI.canon x hU with h | ⟨fuel, C0, log0, r0, hle, hn, hs, hc, hag⟩
  · rw [hc0] at h
    cases h
  · let A := asksOf T (S x)
    let V : Drv.Cache := ⟨C0.nary.filter fun p => decide (p.1 ∈ A), C0.sure⟩
    have hVget : ∀ b, Drv.get V.nary b = if decide (b ∈ A) then Drv.get C0.nary b else Option.none :=
      fun b => get_filter_key (fun x => decide (x ∈ A)) C0.nary b
    have hVsub : ∀ b s, Drv.get V.nary b = some s → Drv.get C0.nary b = some s ∧ b ∈ A := fun b s h => by
      rw [hVget b] at h
      by_cases hb : b ∈ A
      · rw [if_pos (by simpa using hb)] at h
        exact ⟨h, hb⟩
      · rw [if_neg (by simpa using hb)] at h
        cases h
    have hA : CacheLeA A (S x).1 C0 V := ⟨fun b hb s hs0 => by
      rw [hVget b, if_pos (by simpa using hb)]
      exact hs0, fun _ _ => rfl⟩
    have hne : (S x).1 ≠ [] := fun e => by
      have := hS.self x
      rw [e] at this
      cases this
    have hnV : ∀ a ∈ (S x).1, Drv.get V.nary a = Option.none := fun a ha => by
      cases hg : Drv.get V.nary a with
      | none => rfl
      | some s =>
        have := (hVsub a s hg).1
        rw [hn a ha] at this
        cases this
    have hnot := all_false_of_none hne hn
    have hnot' := all_false_of_none hne hnV
    obtain ⟨cO, lO, hcO, hleO⟩ := compileScc_leA (X := (S x).1) (fun b hb => hb) (askCov_asksOf hS x)
      (hS.ord x) (log' := []) hA hnot hnot' hc
    have e := compileScc_twin T fuel (S x).1 (S x).2 V hnot' []
    rw [hcO] at e
    obtain ⟨r, hr, er⟩ := Option.map_eq_some_iff.mp e.symm
    have er1 : r.1 = r0.1 := congrArg (·.1) er
    have er2 : classEnd V r = cO := congrArg (·.2) er
    refine ⟨fuel, V, r, hr, ⟨fun b s h => hle.1 b s (hVsub b s h).1, fun b hb => ?_⟩,
      fun k s h => (hVsub k s h).2, hs, fun a ha => ?_, fun a ha => ?_⟩
    · rcases hb with hb | hb
      · obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp hb
        exact hle.2 b (Or.inl (by rw [(hVsub b s hs0).1]; rfl))
      · cases hb
    · rw [er1]
      exact (hag a ha).1
    · rw [er2, hleO.2 a (Or.inr ha)]
      exact (hag a ha).2

/-! ## The induction -/

section Closing

variable {κ : Type} (co : κ → Drv.Cache) (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c0 U : Drv.Cache)

/-- What the model reads of the Nock's cache inside the compile of the class of `x`: no sure need of a member. -/
def viewX (x : Bell) (c : κ) : Drv.Cache := stripS (co c) (S x).1

/-- **What holds of the Nock's cache inside the compile of the class of `x`**: `PB` of its view, and no member has
a straight. -/
def PX (x : Bell) (c : κ) : Prop :=
  PB T S c0 U x (viewX co S x c) ∧ ∀ a ∈ (S x).1, Drv.get (co c).nary a = Option.none

/-- The chain of the compiles on demand inside the class of `x`, with the clause NAMED. -/
def RX (x : Bell) (c : κ) (a : List Bell) (c' : κ) : Prop :=
  RDem T S (S x).1 (viewX co S x c) a (viewX co S x c') ∧ ∀ k ∈ a, k ∈ asksOf T (S x)

/-- The caches excluded behind `c'` inside the class of `x`. -/
def BX (x : Bell) (a : List Bell) (c' : κ) (e2 : Drv.Cache) : Prop :=
  BGen (S x).1 (CacheLe (S x).1) id needN a (viewX co S x c') e2

/-- The laws of `Grow.lean` for the class of `x`. -/
theorem growLaws_X (x : Bell) : GrowLaws (CacheLe (S x).1) (RX co T S x) (viewX co S x) (BX co S x) :=
  growLaws_cache (viewX co S x) T S (S x).1 (asksOf T (S x))

variable {co T S c0 U}

/-- At the entry of a class (no straight of a member, `PB` of the whole cache) the cache has no sure need of a
member, so it is its own view, and `PX` holds. -/
theorem px_entry {x : Bell} {c : κ} (hpb : PB T S c0 U x (co c))
    (hout : ∀ a ∈ (S x).1, Drv.get (co c).nary a = Option.none) :
    viewX co S x c = co c ∧ PX co T S c0 U x c := by
  have hsx : ∀ a ∈ (S x).1, Drv.get (co c).sure a = Option.none := fun a ha => by
    cases hg : Drv.get (co c).sure a with
    | none => rfl
    | some v =>
      rcases hpb.sure a (by rw [hg]; rfl) with h | h
      · rw [hout a ha] at h
        cases h
      · exact absurd ⟨x, AskReach.refl x, ha⟩ h
  have e : viewX co S x c = co c := stripS_eq hsx
  exact ⟨e, by rw [e]; exact hpb, hout⟩

/-- **The link of `+callee-compiled` inside the class of `x`**, in the growing form, from the driving cache `V`
(below the plan's cache, straights at asks of the class only) and the class statement at the asks. -/
theorem leaf_level {rk : Bell → Nat} {b x : Bell} (hC : B1Ctx T S rk c0 U b) (hx : AskReach T S b x)
    {NScc : κ → Bell → κ → Prop} {NLeaf : κ → Bell → NeedOrd → κ → Prop}
    (HLeafHit : ∀ c k s, Drv.get (co c).nary k = some s → NLeaf c k s.need c)
    (HLeafMiss : ∀ k, AskReach T S b k → ∀ c c' s, Drv.get (co c).nary k = Option.none → NScc c k c' →
      Drv.get (co c').nary k = some s → NLeaf c k s.need c')
    {J : κ → Prop}
    (IH : ∀ k, k ∈ asksOf T (S x) → ∀ c, J c → PB T S c0 U k (co c) →
      ∃ c', NScc c k c' ∧ ∃ D, Dem T S (co c) (S k) D ∧ Reads (co c') D)
    {V : Drv.Cache} (hVU : CacheLe [] V U) (hVA : ∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x))
    (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : κ) (hP1 : PX co T S c0 U x c1)
    (hJ1 : J c1) (hnd : needN V k = some nd) :
    ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
      (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
      (fun c' => NLeaf c1 k nd c' ∧ ∀ a ∈ (S x).1, Drv.get (co c').sure a = Drv.get (co c1).sure a) := by
  have hS := hC.cls
  have hr := hC.rank
  obtain ⟨sV, hsV, hndV⟩ := Option.map_eq_some_iff.mp hnd
  have hkA := hVA k sV hsV
  have hUk : Drv.get U.nary k = some sV := hVU.1 k sV hsV
  cases hg : Drv.get (co c1).nary k with
  | some s =>
    have hs_eq : s = sV := by
      have := hP1.1.le.1 k s hg
      rw [hUk] at this
      exact (Option.some.inj this).symm
    subst hs_eq
    refine armGrowK_leaf (fun C => needN C k) g ((growLaws_X co T S x).nil c1) hP1 ?_
      (fun e2 h2 => absurd h2 ((growLaws_X co T S x).none c1 e2)) ⟨hndV ▸ HLeafHit c1 k s hg, fun _ _ => rfl⟩
    show (Drv.get (co c1).nary k).map _ = some nd
    rw [hg]
    exact congrArg some hndV
  | none =>
    have hsb : SameBut (S x).1 (viewX co S x c1) (co c1) :=
      ⟨fun _ => rfl, fun a ha => (stripS_sure_out ha).symm⟩
    have hpk := pb_ask hS hr hP1.1 hP1.2 hsb hkA
    obtain ⟨c1', hN, D, hD, hRd⟩ := IH k hkA c1 hJ1 hpk
    have hs' : SameBut (S x).1 D (viewX co S x c1') :=
      ⟨fun a => (hRd a).1, fun a ha => by
        show Drv.get (stripS (co c1') (S x).1).sure a = _
        rw [stripS_sure_out ha]
        exact (hRd a).2⟩
    have hsure : ∀ a ∈ (S x).1, Drv.get (viewX co S x c1').sure a = Drv.get (viewX co S x c1).sure a :=
      fun a ha => by
        show Drv.get (stripS (co c1') (S x).1).sure a = Drv.get (stripS (co c1) (S x).1).sure a
        rw [stripS_sure_in ha, stripS_sure_in ha]
    obtain ⟨hpb', hout', -, hRD⟩ := leaf_keeps hC hx hP1.1 hP1.2 hsb hkA hg hD hs' hsure
    obtain ⟨-, -, hin⟩ := dem_keep hS.partS hD k rfl hpk.whole
    obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp (hin k (hS.self k))
    have hc1' : Drv.get (co c1').nary k = some s := by rw [(hRd k).1]; exact hs0
    have hs_eq : s = sV := by
      have := hpb'.le.1 k s hc1'
      rw [hUk] at this
      exact (Option.some.inj this).symm
    subst hs_eq
    -- the model's step changes a sure need only where it leaves a straight (`dem_b1`), and no member got one
    have hkeep : ∀ a ∈ (S x).1, Drv.get (co c1').sure a = Drv.get (co c1).sure a := fun a ha => by
      obtain ⟨-, h2, -, -, -⟩ := dem_b1 hC hD k rfl (hx.trans (AskReach.step hkA (AskReach.refl k))) hpk.le
        hpk.whole hpk.keys hpk.sure
      rcases h2 a with h | h
      · exact ((hRd a).2).trans h
      · have hn : Drv.get (co c1').nary a = Option.none := hout' a ha
        rw [(hRd a).1] at hn
        rw [hn] at h
        cases h
    refine leaf_arm g hRD hkA ⟨hpb', hout'⟩ ?_
      ⟨hndV ▸ HLeafMiss k (hx.trans (AskReach.step hkA (AskReach.refl k))) c1 c1' s hg hN hc1', hkeep⟩
    show (Drv.get (co c1').nary k).map _ = some nd
    rw [hc1']
    exact congrArg some hndV

/-- **THE CLOSING INDUCTION.**  For every class that the root reaches, from every cache with `PB` and `J` (a
binder: what the Nock's side needs of a cache at the entry of a class and that the model does not read; it is
handed to `HBody` for the entry cache, and asked of the leaf's caller for the cache of an ask): the Nock of
`+compile-scc-in` returns, and what the model reads of its cache is the end of a derivation `Dem` from the cache
at the entry. -/
theorem closing {rk : Bell → Nat} {b : Bell} (hC : B1Ctx T S rk c0 U b) {J : κ → Prop}
    {NScc : κ → Bell → κ → Prop} {NLeaf : κ → Bell → NeedOrd → κ → Prop}
    (HHit : ∀ x, AskReach T S b x → ∀ c, ((S x).1.all fun a => (Drv.get (co c).nary a).isSome) = true →
      NScc c x c)
    (HLeafHit : ∀ c k s, Drv.get (co c).nary k = some s → NLeaf c k s.need c)
    (HLeafMiss : ∀ k, AskReach T S b k → ∀ c c' s, Drv.get (co c).nary k = Option.none → NScc c k c' →
      Drv.get (co c').nary k = some s → NLeaf c k s.need c')
    (HBody : ∀ x, AskReach T S b x → ∀ c, PX co T S c0 U x c → J c →
      (∀ a ∈ (S x).1, Drv.get (co c).sure a = Option.none) →
      ∀ (V : Drv.Cache) (fuel : Nat) (r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd),
        sccE T fuel (S x).1 (S x).2 V = some r → CacheLe [] V U →
        (∀ k s, Drv.get V.nary k = some s → k ∈ asksOf T (S x)) →
        (∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) →
        (∀ (σ : Type) (g : σ) (k : Bell) (nd : NeedOrd) (c1 : κ), PX co T S c0 U x c1 → J c1 →
          needN V k = some nd →
          ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
            (fun C (s : σ) => (needN C k).map fun v => (v, s)) g c1 (nd, g)
            (fun c' => NLeaf c1 k nd c' ∧ ∀ a ∈ (S x).1, Drv.get (co c').sure a = Drv.get (co c1).sure a)) →
        ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
          (fun C (_ : Unit) => sccE T fuel (S x).1 (S x).2 C) () c r
          (fun c' => ∃ c'', NScc c x c'' ∧ Reads (co c'') (classEnd (viewX co S x c') r))) :
    ∀ (n : Nat) (x : Bell), rk x < n → AskReach T S b x → ∀ c, J c → PB T S c0 U x (co c) →
      ∃ c', NScc c x c' ∧ ∃ D, Dem T S (co c) (S x) D ∧ Reads (co c') D
  | 0, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, hn, hx, c, hJc, hpb => by
    have hS := hC.cls
    have hr := hC.rank
    by_cases hall : ((S x).1.all fun a => (Drv.get (co c).nary a).isSome) = true
    · exact ⟨c, HHit x hx c hall, co c, Dem.hit hall, fun _ => ⟨rfl, rfl⟩⟩
    · have hmiss : ((S x).1.all fun a => (Drv.get (co c).nary a).isSome) = false := by
        cases hv : (S x).1.all fun a => (Drv.get (co c).nary a).isSome with
        | false => rfl
        | true => exact absurd hv hall
      have hout := (members_none (hpb.whole x) hmiss).1
      obtain ⟨hfe, hPx⟩ := px_entry hpb hout
      have hUx := hC.cov x hx x (hS.self x)
      have hc0x : Drv.get c0.nary x = Option.none := by
        cases hg : Drv.get c0.nary x with
        | none => rfl
        | some s =>
          have := hpb.keys x (by rw [hg]; rfl)
          rw [hout x (hS.self x)] at this
          cases this
      obtain ⟨fuel, V, r, hsc, hVU, hVA, hVS, -, -⟩ := class_drive hS hC.inv hUx hc0x
      have IH : ∀ k, k ∈ asksOf T (S x) → ∀ c, J c → PB T S c0 U k (co c) →
          ∃ c', NScc c k c' ∧ ∃ D, Dem T S (co c) (S k) D ∧ Reads (co c') D := fun k hk c1 hJ1 hp1 =>
        closing hC HHit HLeafHit HLeafMiss HBody n k (by have := hr.down x k hk; omega)
          (hx.trans (AskReach.step hk (AskReach.refl k))) c1 hJ1 hp1
      have hcs : ∀ a ∈ (S x).1, Drv.get (co c).sure a = Option.none := fun a ha => by
        have h := stripS_sure_in (C := co c) (X := (S x).1) ha
        have e : stripS (co c) (S x).1 = co c := hfe
        rw [e] at h
        exact h
      have hbody := HBody x hx c hPx hJc hcs V fuel r hsc hVU hVA hVS
        (fun σ g k nd c1 hP1 hJ1 hnd =>
          leaf_level hC hx HLeafHit HLeafMiss IH hVU hVA σ g k nd c1 hP1 hJ1 hnd)
      obtain ⟨c', -, ⟨c'', hN, hRd⟩, hDem⟩ := dem_of_class (f := viewX co S x) (so := S x)
        (by rw [hfe]; exact hmiss) (fun c' hP' => hP'.2) hbody
      rw [hfe] at hDem
      exact ⟨c'', hN, _, hDem, hRd⟩

end Closing

end Formalization.Link

#print axioms Formalization.Link.stripS_eq
#print axioms Formalization.Link.class_drive
#print axioms Formalization.Link.leaf_level
#print axioms Formalization.Link.closing

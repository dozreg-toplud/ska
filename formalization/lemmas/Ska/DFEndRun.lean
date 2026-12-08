import lemmas.Ska.DFEndForkInd
import lemmas.Ska.DFEndLeaf
import lemmas.Ska.DFEndSame
import lemmas.Ska.DFEndJoin
import lemmas.Ska.DFEndReachStep

/-! # `DFRunEnd` from the `DFG` fields (tracks O51x, DF2)

The family `DFGS := DFG ∧ DFSide` run through the calculus: `kuStepsGS_of` at `DI := DFGS`, `Nw = true`, `Sm = false`,
`Rq := fun _ => []`, `Rk := runLCS2`, a ghost type `Γ` with a mark (`GMark`; `on` sets it), the pending mark
`Pm := some on`, the top predicate `Tp := "no mark"`, any `cond` link `Ck` (with `hck`), every field filled by its
field lemma (`dfGS_*`, `dfGS_htail`, `dfGS_htailBond`, `dfGS_hleaf`, `dfGS_fork`, `dfGS_hopJoin`, `dfGS_sameS`, ...),
then `kurs_runCn` from `gen0` (`dfG_gen0`, `dfSide_gen0`) and `dfCoEnd_of_DFG` at the answer.

* `DFGS`, `gFam_DFGS` (the laws under the top predicate "no mark" and the frame law "the caller's ghost has no
  mark": `gFam_DFG`, and `DFSide` through `StackEq`), `dfSide_gen0`.
* `dfG_park`, `noSide_marked`: the calculus' `park` (CALC-DF) at `DFG`.
* **`DFStepOpen`**: the OPEN parts, ONE bundle.  The fields `forl` and `sect` in the calculus' composite forms
  (CALC-O51: `forlTestO` with the test block, `SixHist` with `SectB`).  Run facts per step (each at the pre-state of its step, as the
  field lemma asks it):
  `kerf`, `lazyShut`, `collapse` (`CandC` at `KernPx`), `fork` (`hok`; `hrc` is `dfSide_reFresh`, the calculus at `Fk := true`), `join`
  (`JoinKid`), `tail`, `tailBond` (`TailRun`), `leaf` (`LeafRun`).  (Track DF1: `narrow` LEFT the bundle.  Track DF2:
  `ent` LEFT the bundle, below.  Track DF3: `simple` LEFT the bundle: `SimpleRun` is the family's clause `DFBare`
  (`Ska/DFEndBare.lean`: a `%done` element has no rider, a stack with no target has no soft entry), the third part of
  `DFGS`; with it `LeafRun.axis`, `TailRun.soft0` and `JoinKid.done` are gone from the premises that are left.
  Track DF4: `hop` LEFT the bundle, below; ten fields are left.  Track DF5: the part `pick` of `leaf` (`PickDrop`,
  FALSE as stated at 1400 of 2652 `%1 0/1` on `%pick` steps of 1500 random nomms) is GONE: `dfGS_pickKeep` from the new
  clause `DFSelf` of `DFApart`; `leaf` is still a field, for `LeafRun.bomb`.)
* **`kuStepsGS_DFG`**: the calculus' bundle `KUStepsGS` at `DFGR` (track DF6) from `DFStepOpen`.
* **`dfRunEnd_of`**: `DFRunEnd` from `DFStepOpen` alone.

**Track DF6: the family is `DFGR := DFGS ∧ DFReach`** (the reach clause, `Ska/DFEndReach.lean`: "from the target of
one live goal, a lazy block of another goal is reached only through the join block of a `%6` whose branches are still
being compiled"; laws `gFam_DFGR`), and **the fields `kerf` and `collapse` are GONE, `lazyShut` keeps only its second
part**: `CandC` at `KernPx` is `candC_kerf`, `candC_collapse`, `candC_lazyShut` (`Ska/DFEndReachStep.lean`) from the
clause at the pre-state.  The clause is a theorem through every step of the bundle (`dfR_*`, `dfGR_sameS`,
`dfR_hopJoin` with the open field `join`'s frame, `dfR_forkSure`) BUT at the steps whose fields were open already,
where it is ASKED: `forl` and `sect` are stated at `DFGR` (they give the clause after the step); `fork` has a second
conjunct, the clause after `+fork` (CF1's `FkI.edge` is plain reach: ask `track-df6/FKI-EDGE-ask.md`); `tail` and
`tailBond` have a second conjunct: from the clause before the block, the clause's two claims (`RLike`) at every label
the block jumps to that is no target of the old top (`TailJ`'s `LabNil` labels, about which the calculus says only
"no parameter").  EIGHT fields are left: `forl`, `sect`, `lazyShut`, `fork`, `join`, `tail`, `tailBond`, `leaf`.

**Track DF2: the field `ent` ("the top's target is an entry of the stack") is GONE.**  It was FALSE at a reachable state
(track DF1): under a goal `%pick y n` a constant (`%1 0`) answers `%next` at `y` itself with no register, and `y` may
already be reached from the sibling branch's result, which is on the stack (witness, env `MeanForkCheck.envF`, top goal
`%done`: `[6 [6 [0 2] [7 [[0 2] [0 3]] [1 0]] [6 [0 6] [1 0] [1 1]]] [1 0] [1 1]]`, scratch `track-df1/t1.lean`).  The
family is restated (`Ska/DFEnd.lean`): `DFOrph` asks its claim at every target of an UNMARKED element (was: at the
entries), its second alternative names a PENDING element (a marked `%next`; was: a target that is no entry), `DFG.apart`
says that two unmarked elements are apart (no target of one is or reaches a target of the other if the other has a
register), and `DFG.top` that the first element is unmarked.  The calculus marks the element a `%6` leaves under its
branches (`Pm`: `+fork`, `+fork-sure` until `+sect`; CALC-DF: the parked goal of a `%6` at a goal with no register,
`park` until `hopJoin`).  What the field lemmas read off `hent` they now read off `DFG.top` (the claim at the top's
target) and `DFG.apart` (no other element the run will be at sees the top's kills move).  EXECUTED before the proof at
every sub-run and before and after every step (scratch `track-df2/mk3.py`): 0 failures at the 501 registered compiles,
the 396 witnesses, DF1's witness and 1500 random nomms, but in the state between `+forl` and its test block.

`hop`: `dfG_hop` asked a quiet body (no alias read), FALSE at the run's hops, the hint epilogues `%hde tag toke`
(`%11` dynamic) and `%hme b subV` (`%mean`), whose op reads the token / the sub-need's fresh registers (O51e: 1348
hops, all of these two kinds).  Track O51x: `dfG_emitTop`, `dfG_hop` (and `dfSide_*`) now take a body that defines
nothing and reads first only registers below `re` that are orphans after the step (`dfG_emitBlk`'s `hrd` admits
them); the run fact `hop` said so (`+re`'s token, `+need-ord-alloc-regs`'s sub-need: fresh, no op defines them).

**Track DF4: the field `hop` is GONE.**  The family has the clause `DFG.hold` (`Ska/DFEnd.lean`): a register a ghost of
the stack HOLDS (`GMark.held`) is below `re`, its own original, defined by no block modulo `unproxy`, of no stack tree
and of no req need.  The calculus runs at the switch `Oh := some f` (CALC-HOP, CU5; `f γ l` holds `l` besides what `γ`
holds: `hfh`): the step that makes the registers puts them into the top's ghost (`ohRe`: the token of a dynamic hint;
`ohNeed`: the sub-need of `%mean`; `dfGS_hold`, `holdAt_fresh`), every step in between keeps the clause (it is carried
through every construction of `DFG`: `dfG_neutral`, `dfG_emitBlk`, `dfGS_forkSure`, `dfGS_iso`, `dfGS_island`,
`dfGS_hopJoin`, `dfG_park`, the laws), and the epilogue's hop reads only held registers (`epilO`: `dfG_hop`, whose
`hro` now admits a register a ghost of the new stack holds, then `DFG.topEq` back to `γ`).  The other hops of the run
have a body with no register (CALC-DF, `RegFree`: `hhopO`).  CALC-TAIL (CU6): at a law of made registers the calculus
asks `tail` as `tailO` / `incO`, from the ghost with the registers the `re`s before the block made; here the marks are
taken off first (`dfGS_unhold`, `ohGs_keep`; `ohOff` too) and the block is `dfGS_htail` at the premise `tail`, which is
still OPEN (the site facts `TailSite`, `TailJE` come only at `Pd`, `Hg` some: not used yet).  `dfRunEnd_of` takes the ghost laws as hypotheses (`honh`,
`hfm`, `hfh`, an initial ghost that holds nothing, `hck` with a ghost that holds nothing); `GHeld` meets them. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The family of the assembly**: `DFG`, the state facts its steps read, `DFSide`, and (track DF3) the stack facts
of `%done` goals, `DFBare`. -/
abbrev DFGS {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop := DFG Gs s ∧ DFSide Gs s ∧ DFBare Gs s

/-- **`DFGS` meets the laws** under `DFG`'s top predicate and frame law (track DF2): `DFG` by `gFam_DFG`; `DFSide`
reads the stack only through `StackEq` and no ghost (`gFam_and`); `DFBare` by `gFam_DFBare` (track DF3). -/
theorem gFam_DFGS {Γ : Type} [GMark Γ] : GFam (S := S) (Γ := Γ) (DFGS (Map := Map)) none
    (some fun γ0 _ => GMark.mark γ0 = false) (some fun γ => GMark.mark γ = false) :=
  gFam_and gFam_DFG (gFam_and (gFam_of_stackEq fun _ he h => h.congr he) gFam_DFBare gBlind_DFBare)
    fun s h => ⟨h.1.congr (StackEq.top (fun _ _ => Iff.rfl) rfl), gBlind_DFBare s h.2⟩

/-- **`DFGS` from the pair a field lemma gives and `DFBare`.** -/
theorem dfgs_mk {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s : GenSf Map} (h : DFG Gs s ∧ DFSide Gs s)
    (b : DFBare Gs s) : DFGS Gs s := ⟨h.1, h.2, b⟩

/-- **The family the bundle runs** (track DF6): `DFGS` and the reach clause `DFReach` (`Ska/DFEndReach.lean`): "from
the target of one live goal, a lazy block of another goal is reached only through the join block of a `%6` whose
branches are still being compiled". -/
abbrev DFGR {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop := DFGS Gs s ∧ DFReach Gs s

/-- The clause reads the top's ghost only through its mark. -/
theorem DFReach.ghost {Γ : Type} [GMark Γ] {G : CGoalL S} {R : List (Lazy S)} {γ γ' : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (Rr : DFReach ((G, R, γ) :: Gs) s) (Sd : RSide ((G, R, γ) :: Gs) s)
    (h0 : GMark.mark γ = false) (h1 : GMark.mark γ' = false) : DFReach ((G, R, γ') :: Gs) s :=
  Rr.topSame (e1 := (G, R, γ')) Sd h0 h1 (fun _ h => h) fun _ h => h

/-- **`DFGR` meets the laws** (track DF6) under `DFGS`'s top predicate and frame law: `DFGS` by `gFam_DFGS`; the clause
reads the stack as a multiset (`DFReach.perm`), the top through its targets, lazy blocks and mark
(`DFReach.topSame`), and not at all an element with no lazy block and no target (`DFReach.inert`: the frame element
of `enter` / `leave`).  `dup0` is not asked under a top predicate (the clause is false at two copies of a goal with
a rider: the copy shares the target). -/
theorem gFam_DFGR {Γ : Type} [GMark Γ] : GFam (S := S) (Γ := Γ) (DFGR (Map := Map)) none
    (some fun γ0 _ => GMark.mark γ0 = false) (some fun γ => GMark.mark γ = false) where
  perm {Gs Gs'} s hp := ⟨fun h => (gFam_DFGS.perm s hp).1 h.1,
    fun t h => ⟨(gFam_DFGS.perm s hp).2 t h.1, h.2.perm hp⟩⟩
  swap s h := ⟨gFam_DFGS.swap s h.1, h.2.topSame h.1.2.1.rside h.1.1.mk0 h.1.1.mk0 (fun _ h => h)
    fun k ⟨p, hp, hk⟩ => ⟨p, by
      simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append] at hp ⊢
      rcases hp with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h), hk⟩⟩
  shelve s h := ⟨gFam_DFGS.shelve s h.1, h.2.topSame h.1.2.1.rside h.1.1.mk0 h.1.1.mk0 (fun _ h => h)
    fun k ⟨p, hp, hk⟩ => ⟨p, by
      simp only [elEnt, gEnt, entries_ofSure, List.flatMap_cons, List.mem_append, List.nil_append] at hp ⊢
      exact hp, hk⟩⟩
  dup0 s hG h := trivial
  enter s h := by
    obtain ⟨γ, h1⟩ := gFam_DFGS.enter s h.1
    exact ⟨γ, h1.imp fun h1 => h1.imp fun h1 => ⟨h1, ((DFReach.inert rfl rfl).mpr
      (h.2.ghost h.1.2.1.rside h.1.1.mk0 h1.1.mk0)).perm (List.Perm.swap _ _ _)⟩⟩
  leave s h := by
    have i := h.elim.elim
    have D1 := gFam_DFGS.leave s (h.imp (FlAnd.imp And.left))
    exact ⟨D1, ((DFReach.inert rfl rfl).mp (i.2.perm (List.Perm.swap _ _ _))).ghost
      (D1.2.1.rside.top fun _ h => h) i.1.1.mk0 D1.1.mk0⟩
  reset s h := by
    obtain ⟨γ', h1⟩ := gFam_DFGS.reset s h.1
    exact ⟨γ', h1, h.2.ghost h.1.2.1.rside h.1.1.mk0 h1.1.mk0⟩

/-- **The clause at the start of the top run**: one `%done` goal with no rider. -/
theorem dfReach_gen0 {Γ : Type} [GMark Γ] (γ : Γ) :
    DFReach (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) := by
  have hK : ∀ e ∈ [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)], ∀ k, ¬ KlE e k := fun e he k ⟨p, hp, _⟩ => by
    rw [List.mem_singleton.mp he] at hp; simp [elEnt, gEnt] at hp
  exact ⟨fun e he k hk => absurd hk (hK e he k), fun e he k hk => absurd hk.ex.choose_spec (hK e he _),
    List.pairwise_singleton _ _⟩

/-- **The class `NeuDF` keeps `DFGR`** (track DF6; `dfGS_sameS` with the clause, `dfR_neuK`). -/
theorem dfGR_sameS [MapKeys Map] {Γ : Type} [GMark Γ] {Rq : Map SoftCall → List Nat} (hR : SoftPot Rq)
    (Gs : List (GEl S Γ)) :
    KUStepsIS S Map (fun s => DFGR Gs s) Rq (fun _ m => NeuDF m) False true where
  neutral := fun hm _ s x s' _ e i _ => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    have K := hm s.g x g' i.1.2.1.drop i.1.2.1.lab e'
    have h := dfGS_neuK i.1.1 i.1.2.1 K
    exact ⟨⟨h.1, h.2, i.1.2.2.same i.1.2.2.bare (fun h => h) fun p c hc => ⟨c, hc⟩⟩, dfR_neuK i.2 i.1.2.1.rside K⟩
  forl := fun h => h.elim
  ask := fun h => h.elim
  new := fun _ _ _ h => h.elim
  move := fun h => h.elim
  pot := hR

/-- **`pastFork`**: the state is kept and the rider's lazy blocks are at labels of the old rider's (`pastFork_lab`). -/
theorem dfR_pastFork {Γ : Type} [GMark Γ] (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S) (s' : GenSf Map)
    (e : liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s'))
    (Rr : DFReach ((G, laz :: R, γ) :: Gs) s) (Sd : RSide ((G, laz :: R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((G, x :: R, γ) :: Gs) s' := by
  obtain ⟨e1, e2⟩ := liftS_run e
  obtain ⟨hx, hg⟩ := liftO_eq e1
  have hs : s' = s := by cases s; cases s'; simp only at hg e2; rw [hg, e2]
  subst hs
  have L := pastFork_lab (Q := fun y => KlE ((G, laz :: R, γ) : GEl S Γ) y) hx fun p hp =>
    ⟨p, List.mem_append_right _ (List.mem_flatMap.mpr ⟨laz, List.mem_cons_self .., hp⟩), rfl⟩
  refine Rr.topSame (e1 := (G, x :: R, γ)) Sd hγ hγ (fun _ h => h) fun k hk => ?_
  obtain ⟨p, hp, rfl⟩ := hk
  simp only [elEnt, List.flatMap_cons, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · exact ⟨p, List.mem_append_left _ hp, rfl⟩
  · exact L p hp
  · exact ⟨p, List.mem_append_right _ (by rw [List.flatMap_cons]; exact List.mem_append_right _ hp), rfl⟩

/-- **`leap`**: the rest's and the riders' lazy blocks are at labels of the tree's (`leap_lab`). -/
theorem dfR_leap {Γ : Type} [GMark Γ] {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)} {th : Jmp}
    {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (hl : leap laz q r = some (some (rest, bys)))
    (Rr : DFReach ((CGoalL.next laz th, R, γ) :: Gs) s) (Sd : RSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hγ : GMark.mark γ = false) : DFReach ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s := by
  have L := leap_lab (Q := fun y => KlE ((CGoalL.next laz th, R, γ) : GEl S Γ) y) hl fun p hp =>
    ⟨p, List.mem_append_left _ hp, rfl⟩
  refine Rr.topSame (e1 := (CGoalL.next rest th, bys ++ R, γ)) Sd hγ hγ (fun _ h => h) fun k hk => ?_
  obtain ⟨p, hp, rfl⟩ := hk
  simp only [elEnt, gEnt, List.flatMap_append, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · exact L.1 p hp
  · obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp hp
    exact L.2 b hb p hp
  · exact ⟨p, List.mem_append_right _ hp, rfl⟩

/-- **`drop`**: the goal's tree is dropped; the riders stay. -/
theorem dfR_drop {Γ : Type} [GMark Γ] {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (Rr : DFReach ((CGoalL.next laz th, R, γ) :: Gs) s)
    (Sd : RSide ((CGoalL.next laz th, R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s := by
  refine Rr.topSame (e1 := (CGoalL.next (ofSure Sure.bunt) th, R, γ)) Sd hγ hγ (fun _ h => h) fun k hk => ?_
  obtain ⟨p, hp, hk⟩ := hk
  simp only [elEnt, gEnt, entries_ofSure, List.nil_append] at hp
  exact ⟨p, List.mem_append_right _ hp, hk⟩

/-- A jump of a tail block is to a target of the old top, or to a label below `bo` with the clause's two claims. -/
theorem tailRun_rlike {Γ : Type} [GMark Γ] {E E' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} {b : Blob}
    (T : TailRun E E' Gs s b)
    (hr : ∀ j ∈ getJmps b.fin, j.there ∉ gTgts E.1 → RLike Gs s (PendT Gs) j.there) :
    ∀ j ∈ getJmps b.fin, j.there ∈ gTgts E.1 ∨ (j.there < s.g.bo ∧ RLike Gs s (PendT Gs) j.there) := fun j hj => by
  by_cases h : j.there ∈ gTgts E.1
  · exact Or.inl h
  · exact Or.inr ⟨((T.jmp j hj).1.resolve_left h).1, hr j hj h⟩

/-- An element with a mark is apart from every element (`NoSide` is asked of unmarked elements). -/
theorem noSide_marked {Γ : Type} [GMark Γ] {bl : Map Blob} {e e' : GEl S Γ} (h : GMark.mark e.2.2 = true) :
    NoSide bl e e' :=
  fun hu _ => by rw [UnM, h] at hu; cases hu

/-- **`KUStepsG.park` at `DFG`** (track DF2, CALC-DF): the goal of a `%6` at a goal with no register is parked with the
mark, under two copies with no rider.  The copies have the parked element's targets and no register (the goal is no
`%next`), so the trees per label and the unmarked targets are the old ones; the parked element is marked and is no
`%next`, so it is no pending element and is apart from everything. -/
theorem dfG_park {Γ : Type} [GMark Γ] {G : CGoalL S} {R : List (Lazy S)} {γ γp : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (hG : ∀ laz th, G ≠ CGoalL.next laz th) (hγp : GMark.mark γp = true)
    (hhp : ∀ z ∈ GMark.held γp, z ∈ GMark.held γ)
    (h : DFG ((G, R, γ) :: Gs) s) : DFG ((G, [], γ) :: (G, [], γ) :: (G, R, γp) :: Gs) s := by
  have hnil : elEs ((G, [], γ) : GEl S Γ) = [] := by
    cases G with
    | next laz th => exact absurd rfl (hG laz th)
    | pick y n => rfl
    | done => rfl
  have he : StackEq ((G, R, γ) :: Gs) ((G, [], γ) :: (G, [], γ) :: (G, R, γp) :: Gs) :=
    ((StackEq.top (e := (G, R, γ)) (e' := (G, R, γp)) (fun _ _ => Iff.rfl) rfl).trans
      (StackEq.cons (e := (G, [], γ)) hnil fun t ht => ⟨(G, R, γp), List.mem_cons_self .., ht⟩)).trans
      (StackEq.cons (e := (G, [], γ)) hnil fun t ht => ⟨(G, [], γ), List.mem_cons_self .., ht⟩)
  have hmk : UnM ((G, R, γ) : GEl S Γ) := h.top _ rfl
  have hcp : ∀ a : GEl S Γ, NoSide s.g.blocks ((G, [], γ) : GEl S Γ) a ↔
      (UnM a → SideOf s.g.blocks a ((G, [], γ) : GEl S Γ)) := fun a =>
    ⟨fun h' hu => (h' hmk hu).2, fun h' _ hu => by
      refine ⟨fun hr => ?_, h' hu⟩
      obtain ⟨_, _, _, hx, _⟩ := hr
      rw [hnil] at hx; cases hx⟩
  obtain ⟨hA1, hA2⟩ := List.pairwise_cons.mp h.apart.1
  have hc : ∀ a ∈ ((G, R, γp) : GEl S Γ) :: Gs, NoSide s.g.blocks ((G, [], γ) : GEl S Γ) a := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (noSide_marked hγp).symm
    · exact (hcp a).mpr fun hu => (hA1 a ha hmk hu).2
  have hH : DFHold ((G, [], γ) :: (G, [], γ) :: (G, R, γp) :: Gs) s :=
    h.hold.congr (fun z r hr => (he.tw z r).mp hr) fun e' he' z hz => by
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., hz⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., hz⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., hhp z hz⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', hz⟩
  refine ⟨h.toDFSt.sub (fun z r hr => (he.tw z r).mp hr) fun e' he' t ht => (he.tg t).mp ⟨e', he', ht⟩,
    h.orph.congr he.tw (fun a ha hu t hta => ?_) (fun a ha hpa t hta => ?_), ?_, fun _ e => by cases e; exact hmk,
    hH⟩
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hmk, hta⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, List.mem_cons_self .., hmk, hta⟩
      · rcases List.mem_cons.mp ha with rfl | ha
        · rw [UnM, hγp] at hu; cases hu
        · exact ⟨a, List.mem_cons_of_mem _ ha, hu, hta⟩
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact (hpa.not_unM hmk).elim
    · exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), hpa, hta⟩
  · have hS := dfSelf_cons.mp h.apart.2
    refine ⟨?_, dfSelf_cons.mpr ⟨fun _ => hS.1 hmk, dfSelf_cons.mpr ⟨fun _ => hS.1 hmk,
      dfSelf_cons.mpr ⟨fun hu => (by rw [UnM, hγp] at hu; cases hu), hS.2⟩⟩⟩⟩
    refine List.pairwise_cons.mpr ⟨fun a ha => ?_, List.pairwise_cons.mpr ⟨hc, List.pairwise_cons.mpr
      ⟨fun a _ => noSide_marked hγp, hA2⟩⟩⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (hcp _).mpr fun _ hr => by
        obtain ⟨_, _, _, hx, _⟩ := hr
        rw [hnil] at hx; cases hx
    · exact hc a ha

/-- **A fresh register meets the clause of the held registers** (track DF4): at a state with the old blocks, `cond`
and soft map, a register from the old `re` on is its own original (`DFSt.unp`), no block defines it (`DFSt.defLt`)
and it is of no stack tree and of no req need (`DFSide.vlt`). -/
theorem holdAt_fresh {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map} {z : Nat}
    (D : DFG Gs s) (St : DFSide Gs s) (hb : g'.blocks = s.g.blocks) (hc : g'.cond = s.g.cond)
    (hz : s.g.re ≤ z) (hz' : z < g'.re) : HoldAt Gs ⟨g', s.soft⟩ z := by
  refine ⟨hz', ?_, fun hd => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · show unproxy g'.cond z = z
    rw [hc]; exact D.unp z (Or.inl hz)
  · have hu : unpM g' = unpM s.g := by simp only [unpM, hb, hc]
    have hd' : Defd (unpM s.g) z := by rw [← hu]; exact hd
    exact absurd (D.defLt z hd') (Nat.not_lt.mpr hz)
  · exact absurd (St.vlt x z (Or.inr h)) (Nat.not_lt.mpr hz)
  · exact absurd (St.vlt x z (Or.inl h)) (Nat.not_lt.mpr hz)

/-- **The top's ghost comes to hold fresh registers** (track DF4; the calculus' `ohRe`, `ohNeed` at `DFGS`): a step of
the class `NeuK` that keeps the blocks and `cond` (`re`, `+need-ord-alloc-regs`), then the top's ghost replaced by one
with the same mark that holds, besides the old ghost's registers, only registers the step made (`holdAt_fresh`,
`DFG.topEq`). -/
theorem dfGS_hold [MapKeys Map] {Γ : Type} [GMark Γ] {G : CGoalL S} {R : List (Lazy S)} {γ γ' : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map} (D : DFGS ((G, R, γ) :: Gs) s) (K : NeuK s.g g')
    (hb : g'.blocks = s.g.blocks) (hc : g'.cond = s.g.cond) (hm : GMark.mark γ' = GMark.mark γ)
    (hh : ∀ z ∈ GMark.held γ', z ∈ GMark.held γ ∨ (s.g.re ≤ z ∧ z < g'.re)) :
    DFGS ((G, R, γ') :: Gs) ⟨g', s.soft⟩ := by
  have D1 := dfGS_neuK D.1 D.2.1 K
  refine ⟨D1.1.topEq (e' := (G, R, γ')) (fun _ _ => Iff.rfl) rfl
      (show GMark.mark γ' = false by rw [hm]; exact D.1.mk0) (fun z hz => ?_),
    D1.2.congr (StackEq.top (fun _ _ => Iff.rfl) rfl),
    D.2.2.riders (fun hd => D.2.2.bare _ (List.mem_cons_self ..) hd) fun p c hc => ⟨c, hc⟩⟩
  rcases hh z hz with h | h
  · exact Or.inl ⟨_, List.mem_cons_self .., h⟩
  · exact Or.inr (holdAt_fresh D.1 D.2.1 hb hc h.1 h.2)

/-- **The top's ghost forgets held registers** (track DF4; the calculus' `ohOff`, and the first half of `tailO` and
`incO`): a ghost with the same mark that holds no more (`DFG.topEq`). -/
theorem dfGS_unhold {Γ : Type} [GMark Γ] {G : CGoalL S} {R : List (Lazy S)} {γ γ' : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (D : DFGS ((G, R, γ) :: Gs) s) (hm : GMark.mark γ' = GMark.mark γ)
    (hh : ∀ z ∈ GMark.held γ', z ∈ GMark.held γ) : DFGS ((G, R, γ') :: Gs) s :=
  ⟨D.1.topEq (e' := (G, R, γ')) (fun _ _ => Iff.rfl) rfl (show GMark.mark γ' = false by rw [hm]; exact D.1.mk0)
      (fun z hz => Or.inl ⟨_, List.mem_cons_self .., hh z hz⟩),
    D.2.1.congr (StackEq.top (fun _ _ => Iff.rfl) rfl), gBlind_DFBare s D.2.2⟩

/-- **The fold of the law of made registers keeps the mark and what the ghost holds** (track DF4; CALC-TAIL's
`ohGs`). -/
theorem ohGs_keep {Γ : Type} [GMark Γ] {f : Γ → List Nat → Γ} (hfm : ∀ γ l, GMark.mark (f γ l) = GMark.mark γ)
    (hfh : ∀ γ l, GMark.held (f γ l) = l ++ GMark.held γ) (ls : List (List Nat)) (γ : Γ) :
    GMark.mark (ohGs (some f) γ ls) = GMark.mark γ ∧
      ∀ z ∈ GMark.held γ, z ∈ GMark.held (ohGs (some f) γ ls) := by
  induction ls generalizing γ with
  | nil => exact ⟨rfl, fun _ h => h⟩
  | cons a ls ih =>
    obtain ⟨h1, h2⟩ := ih (f γ a)
    exact ⟨h1.trans (hfm γ a), fun z hz => h2 z (by rw [hfh]; exact List.mem_append_right _ hz)⟩

/-- **`DFSide` at the start of the top run**: no block, no soft entry, an empty `cond`, the goal `%done`. -/
theorem dfSide_gen0 {Γ : Type} (γ : Γ) :
    DFSide (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) where
  drop := rfl
  lab k b hb := by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  jmp k b j hb := by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  tgt e he t ht := by
    simp only [List.mem_singleton] at he; subst he; simp [gTgts] at ht
  vlt z q hq := by
    rcases hq with hq | hq
    · simp [GenSf.ofGen, softV_empty] at hq
    · obtain ⟨e, he, x, hx, -⟩ := mem_elsV.mp hq
      simp only [List.mem_singleton] at he; subst he
      simp [elEs, gTree] at hx
  vbo z q _ := ⟨by simp [GenSf.ofGen, softV_empty], fun hq => by
    obtain ⟨e, he, x, hx, -⟩ := mem_elsV.mp hq
    simp only [List.mem_singleton] at he; subst he
    simp [elEs, gTree] at hx⟩
  soft o c hc := by simp [GenSf.ofGen, HoonMap.get_empty] at hc
  ment x b z hb := by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  cond r w l hc := by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc
  head o c hc := by simp [GenSf.ofGen, HoonMap.get_empty] at hc

/-- **The register `re` hands out is fresh** (track DF1; `+fork`'s `hrc`, the calculus' `hfork` at `Fk = true`): it is
below the new `re`, no block defines it modulo `unproxy` (every definition is below the old `re`, `DFSide.ment`, and
so is every original of `cond`, `DFSide.cond`), and it is of no stack tree and of no req need (`DFSide.vlt`). -/
theorem dfSide_reFresh [MapKeys Map] {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s0 s : GenSf Map} {rc : Nat}
    (St : DFSide Gs s0) (e : liftS (re : CM Map Nat) s0 = some (rc, s)) :
    rc < s.g.re ∧ ¬ Defd (unpM s.g) rc ∧ ∀ z, rc ∉ elsV Gs z ∧ rc ∉ softV s.soft z := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  simp only [re, Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  refine ⟨Nat.lt_succ_self _, fun hd => ?_, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨y, hy, hdy⟩ := defd_unpM_back hd
    obtain ⟨o, b, hb, hm⟩ := defd_iff.mp hdy
    have hyl : y < s0.g.re := St.ment o b y hb (Or.inr (mem_blockDefs_post.mpr (Or.inl hm)))
    dsimp only [unproxy] at hy
    cases hc : HoonMap.get s0.g.cond y with
    | none => rw [hc] at hy; dsimp only at hy; omega
    | some p =>
      obtain ⟨w, l⟩ := p
      rw [hc] at hy
      have := St.cond y w l hc
      dsimp only at hy; omega
  · exact Nat.lt_irrefl _ (St.vlt z _ (Or.inr h))
  · exact Nat.lt_irrefl _ (St.vlt z _ (Or.inl h))

/-- **The OPEN parts of `DFRunEnd`** (track O51x), at `DI := DFGS`, `Nw = true`, `Sm = false`, `Rq := fun _ => []`,
`Rk := runLCS2`, the pending mark `on`.  KIND calculus ask (the calculus changes, `track-O51x.md` section 7; `narrow`
left, track DF1): `forl` (FALSE as a step of its own at 60 of 118, O51w; `DFG` holds again after the `%clq` / `%eqq`
tail, 118 of 118), `sect` (`cond` recorded at the branch starts).  KIND run fact, each at the pre-state of its step:
`hop` (the hop's body defines nothing and reads first only orphans below `re`: NOT executed; argued, the module doc),
`kerf`, `lazyShut`, `collapse` (`CandC`, as
restated by track DF2 with unmarked and pending elements: NOT executed in this form; `lazyShut` also asks that no
target of an unmarked element of the rest reaches the top's target when the top has no register), `fork` (`hok` only,
158/158, O51n), `join` (track DF4, after CALC-JOIN: `JoinKid`'s `bd0`, `bd1`, `gnx` are the calculus' hypotheses and `low` is
`joinLow_of_pre` at the park state `sp` the calculus hands; what is LEFT is the frame of the blocks below `sp`'s `bo`
over the two branch runs, which the calculus does not carry: `(π sp).bo ≤ (π s).bo` only; the ask is
`track-df4/CALC-JOIN2-ask.md`), `tail`, `tailBond` (`TailRun`, as restated by track DF2: `jmp`'s third part and `drop`'s
middle alternative EXECUTED at the end of track DF2, scratch `track-df2/mk6.py`: `jmp` 0 failures, **`drop` FALSE as
stated at 10 `%4` tail blocks of 1500 random nomms** before track DF5, which added the fourth alternative `DefAt`: 0
failures now, see `TailRun`'s doc), `leaf` (`LeafRun`: axis 9686, bomb 180,
imm 38; track DF5: `pick` is gone, `dfGS_pickKeep`).  Also EXECUTED there in the new forms, 0 failures: `CandC` at `kerf` and `collapse` (at `lazyShut`
`+kern` never runs in the three corpora: vacuous, as is `lazyShut`'s second part), `JoinKid.low`.
Track DF2: `ent` LEFT the bundle (the module doc).  Track DF3: `simple` LEFT the bundle (`simpleRun_of`, from
`DFBare`).  **Track DF6: `kerf` and `collapse` LEFT the bundle and `lazyShut` is its second part only** (`CandC` from
the reach clause `DFReach`, the fourth conjunct of the family `DFGR`); the clause is ASKED after the step in `forl` and
`sect` (stated at `DFGR`), in `fork` (second conjunct) and, at the jumps of a tail block off the old top's targets, in
`tail` and `tailBond` (second conjunct, `RLike`); none of these four asks was executed by itself (the clause at every
state of the three corpora was: scratch `track-df6/mk8.py`, 0 failures of the codes `q`, `H`, `X`). -/
structure DFStepOpen {Γ : Type} [GMark Γ] (on : Γ → Γ) (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop) : Prop where
  forl : ∀ (r o : Nat) (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) (rs : List (Sure S)) (laz : Lazy S) (th : Jmp)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th → (∀ q y n, getJmps (tst q y n) = [y, n]) →
    ∀ (s : GenSf Map) x s', ForlAt o th s.g →
      (∀ q ∈ reg.toList ++ rs.flatMap (fun t => flattenNeed t.ned), q < s.g.re) →
      forlTestO (fun m => liftS m) r o reg tst s = some (x, s') →
      DFGR ((CGoalL.next laz th, R, γ) :: Gs) s → GXl s.g.re [r] →
      DFGR ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs) s'
  sect : ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) x s', Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw →
    DFGR ((CGoalL.next laz th, R, γ) :: Gs) s0 →
    SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s runLCS2 (some (SectB DFGR l0 l1 th0 th1 nex1 γ0 γ1 th R (on γ) Gs)) →
    liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
    DFGR ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, on γ) :: Gs) s →
    DFGR ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s'
  lazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    lazyShutS o laz s = some (x, s') → DFGR ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s →
    (¬ ∃ x q, TW (elEs ((CGoalL.next l0 (jmp0 o), laz :: R, γ) : GEl S Γ)) x q) →
      ∀ a ∈ Gs, UnM a → ∀ t ∈ gTgts a.1, ¬ RFrom s.g.blocks t o
  fork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    LL nex.laz s.g → liftS (forkL nex rc) s = some (x, s') → DFGR ((nex.goal, R, γ) :: Gs) s →
    (∀ e ∈ entries nex.laz, ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ e.1 ∧ c.last ≠ e.1) ∧
    DFReach ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, on γ) :: Gs) s'
  join : ∀ (G : CGoalL S) (γ0 γ1 : Γ) (l0 l1 : Lazy S) (th0 th1 : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (sp s : GenSf Map), (∀ laz th, G ≠ CGoalL.next laz th) → DFGS ((G, R, γ) :: Gs) sp →
    DFGS ((G, [], γ1) :: (G, [], γ) :: (G, R, on γ) :: Gs) sp → sp.g.bo ≤ s.g.bo → sp.g.re ≤ s.g.re →
    DFGS ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, on γ) :: Gs) s →
    ∀ k b', k < sp.g.bo → HoonMap.get s.g.blocks k = some b' → HoonMap.get sp.g.blocks k = some b'
  tail : ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) → TailJ G b s.g →
    (∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q < s.g.re) → DFG ((G, R, γ) :: Gs) s → DFSide ((G, R, γ) :: Gs) s →
    TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure (sur s.g.bo)) (jmp0 s.g.bo), (rs s.g.bo).map ofSure ++ R, γ)
      Gs s b ∧
    (DFReach ((G, R, γ) :: Gs) s → ∀ j ∈ getJmps b.fin, j.there ∉ gTgts G → RLike Gs s (PendT Gs) j.there)
  tailBond : ∀ (b : Blob) (c : Option SoftCall) (sur : Sure S) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) → NewFit b c →
    TailJ G b s.g → NewLab c s.g → DFG ((G, R, γ) :: Gs) s → DFSide ((G, R, γ) :: Gs) s →
    TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure sur) (jmp0 s.g.bo), R, γ) Gs s b ∧
    (DFReach ((G, R, γ) :: Gs) s → ∀ j ∈ getJmps b.fin, j.there ∉ gTgts G → RLike Gs s (PendT Gs) j.there)
  leaf : ∀ (nm : Nomm) (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
    GoalJ NoA goal → DFG ((goal, R, γ) :: Gs) s → DFSide ((goal, R, γ) :: Gs) s → LeafRun nm goal R γ Gs s

/-- **The calculus' bundle at `DFGS`** (track O51x; track DF2: at `Pm := some on`, `Tp := "no mark"`, with `hpark`
from `dfG_park`): `kuStepsGS_of` with every field filled by its field lemma and the
open parts from `DFStepOpen`; `softBond`, `meanBond` are `True` at `Nw = true` (the pair runs inside `tailBondS`);
`sameS` is `dfGS_sameS` at the class `NeuDF`, which holds the calculus' `SameStep` (`sameStep_neuDF`, `Ns := true`). -/
theorem kuStepsGS_DFG [MapKeys Map] {Γ : Type} [GMark Γ] {on : Γ → Γ} (hon : ∀ γ, GMark.mark (on γ) = true)
    (honh : ∀ γ, GMark.held (on γ) = GMark.held γ) {f : Γ → List Nat → Γ}
    (hfm : ∀ γ l, GMark.mark (f γ l) = GMark.mark γ) (hfh : ∀ γ l, GMark.held (f γ l) = l ++ GMark.held γ)
    {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    (hck : ∀ g c, ∃ γ', GMark.mark γ' = false ∧ GMark.held γ' = [] ∧ Ck γ' g c)
    (H : DFStepOpen (S := S) (Map := Map) on Ck) :
    KUStepsGS S Map (DFGR (Map := Map)) (fun _ => []) Ck True runLCS2 true true none false (Ns := true)
      (Pm := some on) (Tp := some fun γ => GMark.mark γ = false) (Fk := true) (Oh := some f) :=
  have HT := fun (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)) (s : GenSf Map) (hp : b.par = []) (hj : ∀ j ∈ getJmps b.fin, NoA j) (htj : TailJ G b s.g)
      (hre : ∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q < s.g.re) (D : DFG ((G, R, γ) :: Gs) s)
      (St : DFSide ((G, R, γ) :: Gs) s) => (H.tail b sur rs G R γ Gs s hp hj htj hre D St).1
  kuStepsGS_of (DI := DFGR) (Rq := fun _ => []) (Rk := runLCS2) (Nw := true) (Sm := false) (Ns := true) (Fk := true)
    (Pm := some on) (Tp := some fun γ => GMark.mark γ = false) (Oh := some f)
    (hsame := dfGR_sameS softPot_nil) (hC := fun _ _ h => sameStep_neuDF h.2)
    (hforl := H.forl)
    (hcollapse := fun nex R γ Gs s x s' hL e D _ =>
      have C := candC_collapse nex R γ Gs s x s' e D.2 D.1.2.1.rside D.1.2.1.drop D.1.1.mk0
      ⟨dfgs_mk (dfGS_collapse nex R γ Gs s x s' hL e D.1.1 D.1.2.1 C.1)
        (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'), C.2⟩)
    (hpast := fun cod nex nom region R γ Gs hn s x s' _ e D _ =>
      ⟨dfgs_mk (dfGS_past cod nex nom region R γ Gs hn s x s' e D.1.1 D.1.2.1) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_past cod nex nom region R γ Gs s x s' e D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (hcopy := fun first second R γ Gs hn s x s' hL e D _ =>
      ⟨dfgs_mk (dfGS_copy first second R γ Gs hn s x s' hL e D.1.1 D.1.2.1) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_copy first second R γ Gs s x s' hL e D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (htail := trivial)
    (htailO := OhOn.intro fun b sur rs G R γ Gs ls hp hj _ s o s' htj _ hre e D =>
      have K := ohGs_keep hfm hfh ls γ
      have D0 : DFGS ((G, R, γ) :: Gs) s := dfGS_unhold D.1 K.1.symm K.2
      have R0 : DFReach ((G, R, γ) :: Gs) s := D.2.ghost D.1.2.1.rside D.1.1.mk0 D0.1.mk0
      have T := H.tail b sur rs G R γ Gs s hp hj htj hre D0.1 D0.2.1
      ⟨dfgs_mk (dfGS_htail HT b sur rs G R γ Gs hp hj s o s' htj hre e D0)
        (D0.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_tail (tailRun_rlike T.1 (T.2 R0)) e R0 D0.2.1.rside D0.1.mk0 D0.1.mk0⟩)
    (hincO := OhOn.intro fun arg pro o G R γ Gs hp s o' s' htj ha e D =>
      have D0 : DFGS ((G, R, γ) :: Gs) s := dfGS_unhold D.1 (hfm γ [arg]).symm fun z hz => by
        show z ∈ GMark.held (f γ [arg])
        rw [hfh]; exact List.mem_append_right _ hz
      have R0 : DFReach ((G, R, γ) :: Gs) s := D.2.ghost D.1.2.1.rside D.1.1.mk0 D0.1.mk0
      have T := H.tail ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ (fun _ => lazyReg arg) (fun _ => [])
          G R γ Gs s hp (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; subst hj; rfl) htj
          (fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; subst hq; exact ha) D0.1 D0.2.1
      ⟨dfgs_mk (dfGS_htail HT ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 o)⟩ (fun _ => lazyReg arg) (fun _ => [])
          G R γ Gs hp (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; subst hj; rfl) s o' s' htj
          (fun _ q hq => by simp [tailRegs, lazyReg, flattenNeed] at hq; subst hq; exact ha) e D0)
        (D0.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_tail (sur := lazyReg arg) (rs := []) (tailRun_rlike T.1 (T.2 R0)) e R0 D0.2.1.rside D0.1.mk0 D0.1.mk0⟩)
    (hohOff := OhOn.intro fun G R γ Gs l s D =>
      have D0 : DFGS ((G, R, γ) :: Gs) s := dfGS_unhold D.1 (hfm γ l).symm fun z hz => by
        show z ∈ GMark.held (f γ l)
        rw [hfh]; exact List.mem_append_right _ hz
      ⟨D0, D.2.ghost D.1.2.1.rside D.1.1.mk0 D0.1.mk0⟩)
    (hsplit := fun nex R γ Gs hn s x s' hL e D _ =>
      ⟨dfgs_mk (dfGS_split nex R γ Gs hn s x s' hL e D.1.1 D.1.2.1) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_split nex R γ Gs s x s' hL e D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (hinto := fun nex axe R γ Gs hn s x s' hL e D _ =>
      ⟨dfgs_mk (dfGS_into nex axe R γ Gs hn s x s' hL e D.1.1 D.1.2.1) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_into nex axe R γ Gs s x s' hL e D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (hsimpleNext := fun goal R γ Gs hg s x s' _ e D _ =>
      have P := simpleRun_of D.1.1 D.1.2.2
      ⟨dfgs_mk (dfGS_simpleNext goal R γ Gs hg s x s' e D.1.1 D.1.2.1 P.1 P.2) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_simpleNext goal R γ Gs s x s' e D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (hpastIf := fun snd nex nom region R γ Gs hn s x s' _ e D _ =>
      ⟨dfgs_mk (dfGS_pastIf snd nex nom region R γ Gs hn s x s' e D.1.1 D.1.2.1) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_pastIf snd nex nom region R γ Gs s x s' e D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (hlazyBound := fun nex region R γ Gs hn s x s' _ e D _ =>
      ⟨dfgs_mk (dfGS_lazyBound nex region R γ Gs hn s x s' e D.1.1 D.1.2.1) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_lazyBound nex region R γ Gs s x s' e D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (hcopyAll := fun nex bys R γ Gs hn s x s' hL e D _ =>
      ⟨dfgs_mk (dfGS_copyAll R γ Gs bys nex s x s' hn hL.1 hL.2 e D.1.1 D.1.2.1) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_copyAll R γ Gs bys nex s x s' hn hL.1 hL.2 e D.1.1 D.1.2.1 D.2⟩)
    (hleaf := fun env sup nm goal region R γ Gs hn hg s x s' hL e D gx =>
      have D' := dfGS_hleaf H.leaf env sup nm goal region R γ Gs hn hg s x s' hL e D.1 gx
      ⟨dfgs_mk D' (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_hleaf env sup nm goal region R γ Gs hn s x s' e D.2 D.1.2.1.rside D'.2.rside D.1.1.mk0⟩)
    (hhop := trivial)
    (hhopO := OhOn.intro fun b laz th R γ Gs hp hj hf hrf s o s' e D =>
      have hth : NoA th := hj th (by rw [hf]; simp [getJmps])
      have hno := not_opsRF_of_reads b.body (fun op h => (hrf op h).2)
      ⟨⟨dfG_hop hp (fun op h => (hrf op h).1) (fun z hz => absurd hz (hno z)) hth hf e D.1.1 D.1.2.1 (fun _ _ => Iff.rfl),
        dfSide_hop hp (fun op h => (hrf op h).1) (fun z hz => absurd hz (hno z)) hth hf e D.1.1 D.1.2.1
          (fun _ _ => Iff.rfl),
        D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'⟩,
        dfR_hop hp hf e D.2 D.1.2.1.rside D.1.1.mk0 D.1.1.mk0⟩)
    (hohRe := OhOn.intro fun G R γ Gs s toke s' e D => by
      obtain ⟨g', e', rfl⟩ := liftS_some e
      have K := neuDF_re s.g toke g' D.1.2.1.drop D.1.2.1.lab e'
      have Rk := dfR_neuK D.2 D.1.2.1.rside K
      simp only [re, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      have D1 := dfGS_hold D.1 K rfl rfl (hfm γ _) fun z (hz : z ∈ GMark.held (f γ [s.g.re])) => by
        rw [hfh] at hz
        rcases List.mem_append.mp hz with hz | hz
        · rw [List.mem_singleton.mp hz]; exact Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
        · exact Or.inl hz
      exact ⟨D1, Rk.ghost (D1.2.1.rside.top fun _ h => h) D.1.1.mk0 D1.1.mk0⟩)
    (hohNeed := OhOn.intro fun bNed G R γ Gs s subNed s' e D => by
      obtain ⟨g', e', rfl⟩ := liftS_some e
      have K := neuDF_needOrdAllocRegs bNed s.g subNed g' D.1.2.1.drop D.1.2.1.lab e'
      have Rk := dfR_neuK D.2 D.1.2.1.rside K
      obtain ⟨⟨k, rfl⟩, -, -, hn⟩ := needOrdAllocRegs_spec bNed s.g _ subNed e'
      have D1 := dfGS_hold D.1 K rfl rfl (hfm γ _) fun z (hz : z ∈ GMark.held (f γ (flattenNeed subNed))) => by
        rw [hfh] at hz
        rcases List.mem_append.mp hz with hz | hz
        · exact Or.inr (hn z ((mem_flatten _ _).mp hz))
        · exact Or.inl hz
      exact ⟨D1, Rk.ghost (D1.2.1.rside.top fun _ h => h) D.1.1.mk0 D1.1.mk0⟩)
    (hepilO := OhOn.intro fun op l laz th R γ Gs he hth ha hrd s o s' e D => by
      have hbd : ∀ op' ∈ ([op] : List Pole), aliasDst op' = Option.none := fun op' h => by
        rw [List.mem_singleton.mp h]; exact ha
      have hin : ∀ z, OpsRF [op] z → z ∈ GMark.held (f γ l) := fun z hz => by
        rw [hfh]; exact List.mem_append_left _ (hrd z hz)
      have D1 := dfG_hop (b := ⟨[], [op], Termin.hop th⟩) (laz' := laz) (R' := R) rfl hbd
        (fun z hz => Or.inr ⟨_, List.mem_cons_self .., hin z hz⟩) hth rfl e D.1.1 D.1.2.1 (fun _ _ => Iff.rfl)
      have St1 := dfSide_hop (b := ⟨[], [op], Termin.hop th⟩) (laz' := laz) (R' := R) rfl hbd
        (fun z hz => (D.1.1.hold _ (List.mem_cons_self ..) z (hin z hz)).1) hth rfl e D.1.1 D.1.2.1 (fun _ _ => Iff.rfl)
      have hγ : GMark.mark γ = false := by rw [← hfm γ l]; exact D.1.1.mk0
      exact ⟨⟨D1.topEq (e' := (CGoalL.next laz (jmp0 o), R, γ)) (fun _ _ => Iff.rfl) rfl hγ
          (fun z hz => Or.inl ⟨_, List.mem_cons_self ..,
            show z ∈ GMark.held (f γ l) by rw [hfh]; exact List.mem_append_right _ hz⟩),
        St1.congr (StackEq.top (fun _ _ => Iff.rfl) rfl), D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'⟩,
        dfR_hop (b := ⟨[], [op], Termin.hop th⟩) rfl rfl e D.2 D.1.2.1.rside D.1.1.mk0 hγ⟩)
    (hfork := fun nex rc R γ Gs s0 s x s' D0 er hL e _ =>
      have D : DFGR ((nex.goal, R, γ) :: Gs) s := by
        obtain ⟨g', e', rfl⟩ := liftS_some er
        have K := neuDF_re s0.g rc g' D0.1.2.1.drop D0.1.2.1.lab e'
        exact ⟨dfgs_mk (dfGS_neuK D0.1.1 D0.1.2.1 K) (D0.1.2.2.same D0.1.2.2.bare (fun h => h) fun p c hc => ⟨c, hc⟩),
          dfR_neuK D0.2 D0.1.2.1.rside K⟩
      have P := H.fork nex rc R γ Gs s x s' hL e D
      ⟨dfgs_mk (dfGS_fork nex rc R γ (on γ) (hon γ) (fun z hz => by rw [honh] at hz; exact hz) Gs s x s' hL e D.1.1 D.1.2.1
        (dfSide_reFresh D0.1.2.1 er) P.1)
        (D.1.2.2.tops _ [_, _] (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact List.cons_ne_nil _ _) s'), P.2⟩)
    (hforkSure := fun laz th R γ Gs _ hn s x s' e D _ =>
      ⟨dfgs_mk (dfGS_forkSure laz th R γ (on γ) (hon γ) (fun z hz => by rw [honh] at hz; exact hz) Gs [] [] (tw_entries_none hn)
        s x s' e D.1.1 D.1.2.1)
        (D.1.2.2.tops _ [_, _] (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact List.cons_ne_nil _ _) s'),
        dfR_forkSure laz th R γ (on γ) (hon γ) Gs s x s' e D.2 D.1.2.1.rside D.1.2.1.drop D.1.1.mk0⟩)
    (hsect := H.sect)
    (hhopJoin := fun b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hp0 hj0 hf0 hp1 hj1 hf1 hgn hbd0 hbd1 s y s1 n s' e0 e1 hsp D hm1 hm =>
      ⟨dfgs_mk (dfGS_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ (on γ) Gs hp0 hj0 hf0 hp1 hj1 hf1 s y s1 n s' e0 e1 D.1.1
        D.1.2.1 hm1 hm (fun z hz => by rw [honh]; exact hz) D.1.2.2
          ⟨fun op hop => (by rw [hbd0] at hop; cases hop), fun op hop => (by rw [hbd1] at hop; cases hop), hgn,
            (let ⟨sp, Dp, Dp1, hbo, hre⟩ := hsp
             joinLow_of_pre Dp.1.1 Dp.1.2.1 (H.join G γ0 γ1 l0 l1 th0 th1 R γ Gs sp s hgn Dp.1 Dp1.1 hbo hre.1 D.1))⟩)
        ((DFBare.tops (E := (CGoalL.next l0 th0, [], γ0)) (Gs := Gs) (s := s)
          ⟨fun a ha hd => D.1.2.2.bare a (by
              rcases List.mem_cons.mp ha with rfl | ha
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))) hd,
            fun ht => absurd (ht _ (List.mem_cons_self ..)) (List.cons_ne_nil _ _)⟩
          _ [] (fun a ha => by rw [List.mem_singleton.mp ha]; exact List.cons_ne_nil _ _) s')),
        dfR_hopJoin hf0 hf1 hgn e0 e1 D.2 D.1.2.1.rside D.1.1.mk0 hm1 hm (fun hex a ha hu x hx t ht hp =>
          let ⟨sp, Dp, Dp1, hbo, hre⟩ := hsp
          ((List.pairwise_cons.mp Dp.2.t).1 a ha).1 Dp.1.1.mk0 hu hex x hx t ht
            ((hp.under (H.join G γ0 γ1 l0 l1 th0 th1 R γ Gs sp s hgn Dp.1 Dp1.1 hbo hre.1 D.1) Dp.1.2.1.jmp
              (Dp.1.2.1.tgt a (List.mem_cons_of_mem _ ha) t ht)).mono fun z =>
                (pendT_cons_unM (not_pendE_of_unM (show UnM ((G, R, γ) : GEl S Γ) from Dp.1.1.mk0)) z).mp))⟩)
    (hpastFork := fun cod laz nom G R γ Gs s x s' e D =>
      ⟨dfgs_mk (dfGS_pastFork cod laz nom G R γ Gs s x s' e ⟨D.1.1, D.1.2.1⟩)
        (D.1.2.2.riders (fun hd => absurd (D.1.2.2.bare (G, laz :: R, γ) (List.mem_cons_self ..) hd) (List.cons_ne_nil _ _))
          (by
            obtain ⟨g', e', rfl⟩ := liftS_some e
            exact fun p c hc => ⟨c, hc⟩)),
        dfR_pastFork cod laz nom G R γ Gs s x s' e D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (hlazyShut := fun o laz l0 R γ Gs s x s' _ e D _ =>
      have C := candC_lazyShut o laz l0 R γ Gs s x s' e D.2 D.1.2.1.rside D.1.1.mk0
      ⟨dfgs_mk (dfGS_lazyShut o laz l0 R γ Gs s x s' e D.1.1 D.1.2.1 C.1 (H.lazyShut o laz l0 R γ Gs s x s' e D))
        (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'), C.2⟩)
    (hkerf := fun nex R γ Gs hn s x s' _ e D _ =>
      have C := candC_kerf nex R γ Gs s x s' e D.2 D.1.2.1.rside D.1.1.mk0
      ⟨dfgs_mk (dfGS_kerf nex R γ Gs hn s x s' e D.1.1 D.1.2.1 C.1)
        (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'), C.2⟩)
    (hsoftBond := trivial)
    (hmeanBond := trivial)
    (hmede := fun th som laz R γ Gs hn s o s' e D _ =>
      ⟨dfgs_mk (dfGS_mede th som laz R γ Gs hn s o s' e D.1.1 D.1.2.1) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_mede th som laz R γ Gs s o s' e D.2 D.1.2.1.rside D.1.2.1.drop D.1.1.mk0⟩)
    (hleap := fun laz rest q r bys th R γ Gs s h D =>
      ⟨dfgs_mk (dfGS_leap laz rest q r bys th R γ Gs s h ⟨D.1.1, D.1.2.1⟩) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s),
        dfR_leap h D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (hdrop := fun laz th R γ Gs s hn D =>
      ⟨dfgs_mk (dfGS_drop laz th R γ Gs s hn ⟨D.1.1, D.1.2.1⟩) (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s),
        dfR_drop D.2 D.1.2.1.rside D.1.1.mk0⟩)
    (hrst := fun g R γ Gs s D =>
      (dfGS_rst (Ck := Ck) (fun g c _ _ =>
          let ⟨γ', h1, h2, h3⟩ := hck g c
          ⟨γ', h1, fun z hz => (by rw [h2] at hz; cases hz), h3⟩)
        g R γ Gs s D.1.1 D.1.2.1).imp fun γ' h => ⟨⟨dfgs_mk h.1 (gBlind_DFBare s D.1.2.2),
          D.2.ghost D.1.2.1.rside D.1.1.mk0 h.1.1.mk0⟩, h.2⟩)
    (hck := fun g c _ => (hck g c).imp fun _ h => h.2.2)
    (htailBond := fun b c sur region ri G R γ Gs hp hj hc s x s' htj hl hh e D gx =>
      have T := H.tailBond b c sur G R γ Gs s hp hj hc htj hl D.1.1 D.1.2.1
      ⟨dfgs_mk (dfGS_tailBond b c sur region G R γ Gs hp hj s x s' e D.1.1 D.1.2.1 D.1.2.2 T.1)
        (D.1.2.2.top1 _ (by exact List.cons_ne_nil _ _) s'),
        dfR_tailBond b c sur region G R γ Gs s x s' e (tailRun_rlike T.1 (T.2 D.2)) D.2 D.1.2.1.rside
          (fun o s1 e1 => (dfGS_tail b (fun _ => sur) (fun _ => []) G R γ Gs hp hj s o s1 e1 D.1.1 D.1.2.1 D.1.2.2
            T.1).2.rside) D.1.1.mk0⟩)
    (hpark := fun {G R γ Gs} s hG D => ⟨⟨dfG_park hG (hon γ) (fun z hz => by rw [honh] at hz; exact hz) D.1.1, D.1.2.1.congr
      (((StackEq.top (e := (G, R, γ)) (e' := (G, R, on γ)) (fun _ _ => Iff.rfl) rfl).trans
        (StackEq.cons (e := (G, [], γ)) (by
          cases G with
          | next laz th => exact absurd rfl (hG laz th)
          | pick y n => rfl
          | done => rfl) fun t ht => ⟨(G, R, on γ), List.mem_cons_self .., ht⟩)).trans
        (StackEq.cons (e := (G, [], γ)) (by
          cases G with
          | next laz th => exact absurd rfl (hG laz th)
          | pick y n => rfl
          | done => rfl) fun t ht => ⟨(G, [], γ), List.mem_cons_self .., ht⟩)),
      D.1.2.2.same (fun a ha hd => by
          rcases List.mem_cons.mp ha with rfl | ha
          · rfl
          · rcases List.mem_cons.mp ha with rfl | ha
            · rfl
            · rcases List.mem_cons.mp ha with rfl | ha
              · exact D.1.2.2.bare (G, R, γ) (List.mem_cons_self ..) hd
              · exact D.1.2.2.bare a (List.mem_cons_of_mem _ ha) hd)
        (fun ht a ha => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ht (G, [], γ) (List.mem_cons_self ..)
          · exact ht a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))))
        fun p c hc => ⟨c, hc⟩⟩, DFReach.park hG D.1.1.mk0 (hon γ) D.2⟩)

/-- **`DFRunEnd` from the open parts** (track O51x): `kurs_runCn` at `kuStepsGS_DFG` from `gen0` (`dfG_gen0`,
`dfSide_gen0`), from an unmarked ghost `γ`, then `dfCoEnd_of_DFG` at the answer (track DF2: the answer's one element is
unmarked, so its target meets the orphan claim; no rank of the blocks is needed any more). -/
theorem dfRunEnd_of [MapKeys Map] {Γ : Type} [GMark Γ] {on : Γ → Γ} (hon : ∀ γ, GMark.mark (on γ) = true)
    (honh : ∀ γ, GMark.held (on γ) = GMark.held γ) {f : Γ → List Nat → Γ}
    (hfm : ∀ γ l, GMark.mark (f γ l) = GMark.mark γ) (hfh : ∀ γ l, GMark.held (f γ l) = l ++ GMark.held γ)
    {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} (γ : Γ) (hγ : GMark.mark γ = false)
    (hγh : GMark.held γ = [])
    (hck : ∀ g c, ∃ γ', GMark.mark γ' = false ∧ GMark.held γ' = [] ∧ Ck γ' g c)
    (H : DFStepOpen (S := S) (Map := Map) on Ck) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    DFRunEnd (S := S) (Map := Map) env snd nm := by
  intro nex g1 h
  have E := (kurs_runCn (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps) (fun _ => kuStepsS dAx_noD)
    gFam_DFGR cnOK_true (kuStepsGS_DFG hon honh hfm hfh hck H) env snd (fun _ => false) nm Option.none trivial [] [] γ [] tieD_nil
    CGoalL.done [] goalJ_done _ nex g1 trivial h).2.2.2.2 ⟨⟨dfG_gen0 γ hγ hγh, dfSide_gen0 γ, dfBare_gen0 γ⟩, dfReach_gen0 γ⟩ (by
      show GXD _ gen0 (((fun _ => []) : Map SoftCall → List Nat) HoonMap.empty ++ [])
      exact gxd_of_gxl (gxl_nil _))
  exact dfCoEnd_of_DFG E.1.1

/-- **A ghost type that meets the ghost laws of `dfRunEnd_of`** (track DF4): a mark, the held registers and any
payload; `on` sets the mark, the law of made registers puts them in front. -/
structure GHeld (Γ : Type) where
  mark : Bool
  held : List Nat
  rest : Γ

instance {Γ : Type} : GMark (GHeld Γ) := ⟨GHeld.mark, GHeld.held⟩

example {Γ : Type} : (∀ γ : GHeld Γ, GMark.mark ({ γ with mark := true } : GHeld Γ) = true) ∧
    (∀ γ : GHeld Γ, GMark.held ({ γ with mark := true } : GHeld Γ) = GMark.held γ) ∧
    (∀ (γ : GHeld Γ) l, GMark.mark ({ γ with held := l ++ γ.held } : GHeld Γ) = GMark.mark γ) ∧
    ∀ (γ : GHeld Γ) l, GMark.held ({ γ with held := l ++ γ.held } : GHeld Γ) = l ++ GMark.held γ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

#check @DFGS
#check @GHeld
#check @gFam_DFGS
#check @DFGR
#check @DFReach.ghost
#check @gFam_DFGR
#check @dfReach_gen0
#check @dfGR_sameS
#check @dfR_pastFork
#check @dfR_leap
#check @dfR_drop
#check @tailRun_rlike
#print axioms gFam_DFGR
#check @dfgs_mk
#check @dfSide_gen0
#check @dfSide_reFresh
#check @noSide_marked
#check @dfG_park
#check @holdAt_fresh
#check @dfGS_hold
#check @dfGS_unhold
#check @ohGs_keep
#check @DFStepOpen
#check @kuStepsGS_DFG
#check @dfRunEnd_of
#print axioms gFam_DFGS
#print axioms dfSide_gen0
#print axioms kuStepsGS_DFG
#print axioms dfRunEnd_of

end Raw
end SkaModel
end Formalization

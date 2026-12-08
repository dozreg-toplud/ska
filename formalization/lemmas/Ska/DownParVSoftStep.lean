import lemmas.Ska.DownParVSoftSt

/-!
# `SoftSt` halves of `SoftStOpen` (track C9q)

The `SoftSt` halves of the steps of `kuStepsGS_of` at the product `AndI DI SoftSt` that were open
(`SoftStOpen`, `DownParVSoftProd.lean`), each now a lemma here and plugged into `kuStepsGS_prod`:

* the steps that keep the old blocks (`FreshNJ`) through `softSt_keepLift` and a label fact of the new top tree:
  `+past` (`pastL_lab`, `RawStEnt.lean`: the `Q` form of `lab_pastL` exists), `+past-if` (`pastIfL_lab`), `+lazy-bound`
  (`lazyBound_lab`), `+simple-next` and the leaves (`simpleNextL_ent`, `runLC_leafEnt`);
* the soft steps that change the soft map in `req` only and keep every old block's parameters and end
  (`SoftSt.as`, `softSt_ask`): `+collapse-lazy-atom`, `+kerf`, `+mede`, `+lazy-shut`;
* `+fork-sure` with its two fresh labels (`forkSureO_keep`): old blocks and the soft map kept.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The general forms -/

/-- **`SoftSt` after a step that keeps every old block's parameters and end, does not lower `bo`, and changes
the soft map in `req` only**, at a stack whose entries are the old stack's: the soft clause by `SoftI.keep` and
`SoftI.as` (which adds no `plain` / `last`). -/
theorem SoftSt.as {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s s' : GenSf Map} (h : SoftSt Gs s)
    (hr : RG s.g) (K : Keep (fun _ => False) s.g s'.g) (hbo : s.g.bo ≤ s'.g.bo)
    (hA : ∀ k, (HoonMap.get s'.soft k).map softBare = (HoonMap.get s.soft k).map softBare)
    (hs : ∀ e' ∈ Gs', ∀ p ∈ elEnt e', ∃ e ∈ Gs, p ∈ elEnt e) : SoftSt Gs' s' := by
  obtain ⟨H, hpl⟩ := (h.1.keep (A := fun _ => False) hr K hbo fun _ _ h => h).as hA
  have h' := h.sub hs
  -- track C9v: every key after is a key before, with its `plain` and `last`
  have hkey : ∀ k c', HoonMap.get s'.soft k = some c' →
      ∃ c, HoonMap.get s.soft k = some c ∧ c.plain = c'.plain ∧ c.last = c'.last := fun k c' hc' => by
    have e := hA k
    rw [hc'] at e
    cases hc : HoonMap.get s.soft k with
    | none => rw [hc] at e; cases e
    | some c =>
      rw [hc] at e
      have e' := Option.some.inj e
      exact ⟨c, rfl, (congrArg SoftCall.plain e'.symm :), (congrArg SoftCall.last e'.symm :)⟩
  refine ⟨H, ⟨headHop_ofKeep (A := fun _ => False) h.2.1.1 hr K (fun _ _ h => h) fun k c' hc' =>
      (hkey k c' hc').imp fun c hc => hc.1, fun k c' hc' => ?_⟩, fun e' he' p hp => ?_⟩
  · obtain ⟨c, hc, hp, hl⟩ := hkey k c' hc'
    rw [← hp, ← hl]; exact h.2.1.2 k c hc
  · have q := h'.2.2 e' he' p hp
    refine ⟨q.1, Nat.lt_of_lt_of_le q.2.1 hbo, fun hp' => q.2.2.1 (hpl _ hp'), fun ⟨k, c', hc', ek⟩ => ?_⟩
    obtain ⟨c, hc, -⟩ := hkey k c' hc'
    exact q.2.2.2 ⟨k, c, hc, ek⟩

/-- **`SoftSt` after a soft step that changes `req` only** (one that keeps every `SoftAs`) and has the frame
triple at `A = False` (`hr_kerfS`, `hr_medeLS`, `hr_lazyShutS`, `hr_collapseLazyAtomLS`). -/
theorem softSt_ask {Γ Γ' α : Type} {m : CMS Map α} (hm : ∀ M0, KCS (SoftAs M0) m) {T : Nat → Prop}
    {P : GenSf Map → Prop} {Q : α → GenSf Map → Prop}
    (hg : GTrip (fun s : GenSf Map => s.g) T (fun _ => False) P m Q) {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')}
    {s s' : GenSf Map} {x : α} (hr : RG s.g) (p : P s) (e : m s = some (x, s')) (h : SoftSt Gs s)
    (hs : ∀ e' ∈ Gs', ∀ q ∈ elEnt e', ∃ e ∈ Gs, q ∈ elEnt e) : SoftSt Gs' s' :=
  let ⟨_, ⟨F, K⟩, _⟩ := hg.run s x s' hr p e
  h.as hr K F.bo (softAs_step hm e) hs

/-- A new top element whose entries are the old top's: the new stack's entries are the old stack's. -/
theorem elEnt_top {Γ : Type} {e e' : GEl S Γ} {Gs : List (GEl S Γ)} (ht : ∀ p ∈ elEnt e', p ∈ elEnt e) :
    ∀ e2 ∈ e' :: Gs, ∀ p ∈ elEnt e2, ∃ e3 ∈ e :: Gs, p ∈ elEnt e3 := fun e2 he2 p hp => by
  rcases List.mem_cons.mp he2 with rfl | he2
  · exact ⟨e, List.mem_cons_self .., ht p hp⟩
  · exact ⟨e2, List.mem_cons_of_mem _ he2, hp⟩

/-- A top whose goal tree has no entry (`ofSure`) and whose riders are the old top's. -/
theorem elEnt_ofSure {Γ : Type} {su : Sure S} {th : Jmp} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} :
    ∀ p ∈ elEnt ((CGoalL.next (ofSure su) th, R, γ) : GEl S Γ), p ∈ elEnt ((G, R, γ) : GEl S Γ) := fun p hp => by
  simp only [elEnt, gEnt, entries_ofSure, List.nil_append] at hp
  exact List.mem_append_right _ hp

/-- The label fact of a step's new `%next` top from its tree's: the riders are the old top's. -/
theorem nexEnt_of {Γ : Type} {x : NextL S} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} {lo hi : Nat} (h : SoftSt ((G, R, γ) :: Gs) s)
    (hx : ∀ q ∈ entries x.laz, EntOK s q.1 ∨ (lo ≤ q.1 ∧ q.1 < hi)) :
    ∀ p ∈ elEnt ((x.goal, R, γ) : GEl S Γ), EntOK s p.1 ∨ (lo ≤ p.1 ∧ p.1 < hi) := fun p hp => by
  simp only [elEnt, gEnt, NextL.goal, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hx p hp
  · exact Or.inl (h.ent p (List.mem_append_right _ hp))

/-! ## The steps that keep the old blocks -/

/-- **`+past`**: the tree's entries and the fresh bond label (`pastL_lab` at `EntOK`). -/
theorem softSt_past {Γ : Type} (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hj : NoA nex.th) :
    KeepI GenSf.g (AndI DI SoftSt ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (Map := Map) (pastL cod nex nom region)) noD (fun _ => [])
      (fun x => ThenI DI SoftSt ((x.goal, R, γ) :: Gs)) :=
  softSt_keepLift (nc_pastL (Map := Map) cod nex nom region hj).fnj fun s x s' p e h =>
    softSt_topEnt h (nexEnt_of h (pastL_lab (Q := fun y => EntOK s y ∨ (s.g.bo ≤ y ∧ y < s'.g.bo)) (liftS_run e).1
      (fun q hq => Or.inl (h.ent q (List.mem_append_left _ hq))) fun hl => Or.inr ⟨Nat.le_refl _, hl⟩))

/-- **`+past-if`**: the tree's entries and the fresh hop (`pastIfL_lab` at `EntOK`). -/
theorem softSt_pastIf {Γ : Type} (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hj : NoA nex.th) :
    KeepI GenSf.g (AndI DI SoftSt ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (Map := Map) (pastIfL snd nex nom region)) noD (fun _ => [])
      (fun x => ThenI DI SoftSt ((x.goal, R, γ) :: Gs)) :=
  softSt_keepLift (nc_pastIfL (Map := Map) snd nex nom region hj).fnj fun s x s' p e h =>
    softSt_topEnt h (nexEnt_of h (pastIfL_lab (Q := fun y => EntOK s y ∨ (s.g.bo ≤ y ∧ y < s'.g.bo))
      (liftS_run e).1 (fun q hq => Or.inl (h.ent q (List.mem_append_left _ hq))) fun hl => Or.inr ⟨Nat.le_refl _, hl⟩))

/-- **`+lazy-bound`**: the tree's entries and the fresh hop (`lazyBound_lab` at `EntOK`). -/
theorem softSt_lazyBound {Γ : Type} (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (hj : NoA nex.th) :
    KeepI GenSf.g (AndI DI SoftSt ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (Map := Map) (Comp.lazyBound nex region)) noD (fun _ => [])
      (fun x => ThenI DI SoftSt ((x.goal, R, γ) :: Gs)) :=
  softSt_keepLift (nc_lazyBound (Map := Map) nex region hj).fnj fun s x s' p e h =>
    softSt_topEnt h (nexEnt_of h (lazyBound_lab (Q := fun y => EntOK s y ∨ (s.g.bo ≤ y ∧ y < s'.g.bo))
      (liftS_run e).1 (fun q hq => Or.inl (h.ent q (List.mem_append_left _ hq))) fun hl => Or.inr ⟨Nat.le_refl _, hl⟩))

/-- **`+simple-next`'s tree**: the goal's, or a sure one (no entry). -/
theorem simpleNextL_ent {goal : CGoalL S} {g g' : Comp.Gen Map} {x : NextL S}
    (e : (simpleNextL goal : CM Map (NextL S)) g = some (x, g')) : ∀ p ∈ entries x.laz, p ∈ gEnt goal := by
  cases goal with
  | next laz th =>
    simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact fun p hp => hp
  | done =>
    simp only [simpleNextL] at e
    obtain ⟨r, g1, -, e⟩ := bind_some e
    obtain ⟨o, g2, -, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    intro p hp; simp [entries_ofSure] at hp
  | pick z o =>
    simp only [simpleNextL] at e
    obtain ⟨r, g1, -, e⟩ := bind_some e
    obtain ⟨o, g2, -, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    intro p hp; simp [entries_ofSure] at hp

/-- **`+simple-next`**: the goal's tree or no entry. -/
theorem softSt_simpleNext {Γ : Type} (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hg : GoalJ NoA goal) :
    KeepI GenSf.g (AndI DI SoftSt ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal)
      (liftS (Map := Map) (simpleNextL goal)) noD (fun _ => [])
      (fun x => ThenI DI SoftSt ((x.goal, R, γ) :: Gs)) :=
  softSt_keepLift (nc_simpleNextL (Map := Map) goal hg).fnj fun s x s' p e h =>
    softSt_topEnt h (nexEnt_of h fun q hq =>
      Or.inl (h.ent q (List.mem_append_left _ (simpleNextL_ent (liftS_run e).1 q hq))))

/-- **A leaf's tree** (`%0`, or `%1` off `%next`): a part of the goal's (`fromL`), or a sure one. -/
theorem runLC_leafEnt (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat)
    (hn : (∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th)
    {g g' : Comp.Gen Map} {x : NextL S} (e : (runLC env sup nm goal region : CM Map (NextL S)) g = some (x, g')) :
    ∀ p ∈ entries x.laz, ∃ q ∈ gEnt goal, q.1 = p.1 := by
  have bomb : ∀ {miss : Option Nat} {g1 : Comp.Gen Map}, (bombL miss : CM Map (NextL S)) g1 = some (x, g') →
      ∀ p ∈ entries x.laz, ∃ q ∈ gEnt goal, q.1 = p.1 := fun {miss g1} e => by
    unfold bombL at e
    obtain ⟨o, g2, -, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    intro p hp; simp [entries_ofSure] at hp
  rcases hn with ⟨ax, rfl⟩ | ⟨k, rfl, hk⟩
  · by_cases h0 : ax = 0
    · subst h0
      simp only [runLC, ↓reduceIte] at e
      exact bomb e
    simp only [runLC, if_neg h0] at e
    obtain ⟨nex, g1, e1, e2⟩ := bind_some e
    have h1 := simpleNextL_ent e1
    by_cases hx1 : ax = 1
    · rw [if_pos hx1, pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, -⟩ := e2
      exact fun p hp => ⟨p, h1 p hp, rfl⟩
    · rw [if_neg hx1] at e2
      cases hf : fromL ax nex.laz with
      | none => simp only [hf] at e2; cases e2
      | some laz =>
        simp only [hf, pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
        obtain ⟨rfl, -⟩ := e2
        intro p hp
        obtain ⟨l, _, hm⟩ := (fromL_ent ax nex.laz laz hf).mem_right hp
        exact ⟨(p.1, l), h1 _ hm, rfl⟩
  · cases goal with
    | next laz th => exact absurd rfl (hk laz th)
    | done =>
      simp only [runLC] at e
      obtain ⟨r, g1, -, e⟩ := bind_some e
      obtain ⟨o, g2, -, e⟩ := bind_some e
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      intro p hp; simp [entries_ofSure] at hp
    | pick y n =>
      simp only [runLC] at e
      by_cases hk0 : k = A 0
      · rw [if_pos hk0, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        intro p hp; simp [entries_ofSure] at hp
      · rw [if_neg hk0] at e
        by_cases hk1 : k = A 1
        · rw [if_pos hk1, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, -⟩ := e
          intro p hp; simp [entries_ofSure] at hp
        · rw [if_neg hk1] at e
          exact bomb e

/-- **A leaf** (`%0`, or `%1` off `%next`): a part of the goal's tree or no entry. -/
theorem softSt_leaf {Γ : Type} (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : (∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th)
    (hg : GoalJ NoA goal) :
    KeepI GenSf.g (AndI DI SoftSt ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal)
      (liftS (Map := Map) (runLC env sup nm goal region)) noD (fun _ => [])
      (fun x => ThenI DI SoftSt ((x.goal, R, γ) :: Gs)) := by
  have hc : NC (Map := Map) (runLC env sup nm goal region) := by
    rcases hn with ⟨ax, rfl⟩ | ⟨k, rfl, hk⟩
    · exact nc_runLC_n0 env sup ax goal region hg
    · exact nc_runLC_n1 env sup k goal region hk
  exact softSt_keepLift hc.fnj fun s x s' p e h =>
    softSt_topEnt h (nexEnt_of h fun q hq => by
      obtain ⟨q', hq', hqe⟩ := runLC_leafEnt env sup nm goal region hn (liftS_run e).1 q hq
      rw [← hqe]; exact Or.inl (h.ent q' (List.mem_append_left _ hq')))

/-! ## The soft steps that change `req` only -/

/-- **`+collapse-lazy-atom`**: the stack is kept. -/
theorem softSt_collapse {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (x : Option (Nat × Nat)) (s' : GenSf Map) (e : collapseLazyAtomLS nex s = some (x, s'))
    (D : AndI DI SoftSt ((nex.goal, R, γ) :: Gs) s) : SoftSt ((nex.goal, R, γ) :: Gs) s' :=
  softSt_ask (fun M0 => Compiler.kcs_collapseLazyAtomLS (keptAsk_softAs M0) nex)
    (hr_collapseLazyAtomLS (T := fun _ => True) (A := fun _ => False) 0 nex) D.1.rg
    ⟨D.1.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl, Nat.zero_le _⟩ e D.2 fun e' he' q hq => ⟨e', he', hq⟩

/-- **`+kerf`**: the new top's tree is sure (no entry). -/
theorem softSt_kerf {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (x : Nat × Nat) (s' : GenSf Map) (e : kerfS nex s = some (x, s')) (D : AndI DI SoftSt ((nex.goal, R, γ) :: Gs) s) :
    SoftSt ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' :=
  softSt_ask (fun M0 => Compiler.kcs_kerfS (keptAsk_softAs M0) nex)
    (hr_kerfS (T := fun _ => True) (A := fun _ => False) nex) D.1.rg
    ⟨D.1.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl, trivial⟩ e D.2 (elEnt_top elEnt_ofSure)

/-- **`+mede`**: the new top's tree is the bunt tree. -/
theorem softSt_mede {Γ : Type} (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (o : Nat) (s' : GenSf Map) (e : medeLS th som laz s = some (o, s'))
    (D : AndI DI SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s) :
    SoftSt ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s' :=
  softSt_ask (fun M0 => Compiler.kcs_medeLS (keptAsk_softAs M0) th som laz)
    (hr_medeLS (T := fun _ => True) (A := fun _ => False) th som laz) D.1.rg
    ⟨D.1.fit _ (List.mem_cons_self ..) laz th rfl, trivial⟩ e D.2 (elEnt_top elEnt_ofSure)

/-- **`+lazy-shut`'s rider**: the rider, or a sure one (no entry). -/
theorem lazyShutS_ent {o : Nat} {laz x : Lazy S} {s s' : GenSf Map} (e : lazyShutS o laz s = some (x, s')) :
    ∀ p ∈ entries x, p ∈ entries laz := by
  unfold lazyShutS withSoft at e
  dsimp only at e
  split at e
  · simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact fun p hp => hp
  · rw [bindS_apply] at e
    obtain ⟨⟨r, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
    simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    intro p hp; simp [entries_ofSure] at hp

/-- **`+lazy-shut`**: the rider's entries are the old rider's. -/
theorem softSt_lazyShut {Γ : Type} (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Lazy S) (s' : GenSf Map) (e : lazyShutS o laz s = some (x, s'))
    (D : AndI DI SoftSt ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s) :
    SoftSt ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' :=
  softSt_ask (fun M0 => Compiler.kcs_lazyShutS (keptAsk_softAs M0) o laz)
    (hr_lazyShutS (T := fun _ => True) (A := fun _ => False) (P := fun _ => True) (fun _ _ _ h => h) o laz) D.1.rg
    trivial e D.2 (elEnt_top fun p hp => by
      simp only [elEnt, List.flatMap_cons, List.mem_append] at hp ⊢
      rcases hp with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl (lazyShutS_ent e p hp))
      · exact Or.inr (Or.inr hp))

/-! ## `+fork-sure` -/

/-- **`forkSureO` keeps the soft map and the old blocks** (its two fresh labels and the label `+fork-sure`
takes are at least `bo`), and does not lower `bo`. -/
theorem forkSureO_keep {sur : Sure S} {o : Nat} {s s' : GenSf Map} {x : (Nat × Nat) × (Sure S × Sure S)}
    (e : forkSureO (fun m => liftS m) sur o s = some (x, s')) :
    s'.soft = s.soft ∧ s.g.bo ≤ s'.g.bo ∧ ∀ y, y < s.g.bo → HoonMap.get s'.g.blocks y = HoonMap.get s.g.blocks y := by
  unfold forkSureO at e
  obtain ⟨o0, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨o1, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨p, s3, e3, e⟩ := stateT_bind_some e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨e1', f1⟩ := liftS_run e1
  obtain ⟨e2', f2⟩ := liftS_run e2
  obtain ⟨e3', f3⟩ := liftS_run e3
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at e1' e2'
  obtain ⟨rfl, h1⟩ := e1'
  obtain ⟨rfl, h2⟩ := e2'
  rw [← h2, ← h1] at e3'
  obtain ⟨hbo, -, hk⟩ := forkSure_frame e3'
  dsimp only at hbo hk
  exact ⟨by rw [f3, f2, f1], by omega, fun y hy => hk y (by omega) (by omega) (by omega)⟩

/-- **`+fork-sure`**: the two branch trees are sure (no entry), the old blocks and the soft map kept. -/
theorem softSt_forkSure {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : (Nat × Nat) × (Sure S × Sure S)) (s' : GenSf Map)
    (e : forkSureO (fun m => liftS m) laz.sure th.there s = some (x, s'))
    (D : AndI DI SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s) :
    SoftSt ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s' := by
  obtain ⟨hs, hbo, hk⟩ := forkSureO_keep e
  refine D.2.as D.1.rg (Keep.ofSame fun y hy => ⟨fun b hb => ⟨b, by rw [hk y hy]; exact hb, rfl, rfl⟩,
    fun hn => by rw [hk y hy]; exact hn⟩) hbo (fun k => by rw [hs]) fun e2 he2 p hp => ?_
  simp only [List.mem_cons] at he2
  rcases he2 with rfl | rfl | rfl | he2
  · simp [elEnt, gEnt, entries_ofSure] at hp
  · simp [elEnt, gEnt, entries_ofSure] at hp
  · exact ⟨_, List.mem_cons_self .., elEnt_ofSure p hp⟩
  · exact ⟨e2, List.mem_cons_of_mem _ he2, hp⟩

/-! ## The steps that emit at fresh labels only: `+forl`, `+fork`, the join of two hops -/

/-- Old labels whose blocks are unchanged: `Keep` at `A = False`. -/
theorem keep_of_get {g g' : Comp.Gen Map} (h : ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) :
    Keep (fun _ => False) g g' :=
  Keep.ofSame fun k hk => ⟨fun b hb => ⟨b, by rw [h k hk]; exact hb, rfl, rfl⟩, fun hn => by rw [h k hk]; exact hn⟩

/-- **`+forl`**: three blocks at fresh labels; the stack is kept. -/
theorem softSt_forl {Γ : Type} (r o : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) (e : liftS (Comp.forl r o : CM Map (Nat × Nat)) s = some (x, s'))
    (D : AndI DI SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s) : SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s' := by
  obtain ⟨e', f⟩ := liftS_run e
  rw [forl_apply] at e'
  obtain ⟨-, hg⟩ := Prod.mk.inj (Option.some.inj e')
  refine D.2.as D.1.rg (keep_of_get fun k hk => ?_) (by rw [← hg]; simp) (fun k => by rw [f])
    fun e2 he2 p hp => ⟨e2, he2, hp⟩
  rw [← hg]
  dsimp only
  split
  · rfl
  · simp [HoonMap.get_put, show k ≠ s.g.bo by omega, show k ≠ s.g.bo + 1 by omega, show k ≠ s.g.bo + 2 by omega]

/-- **`+fork`**: the old blocks off the tree's entries kept (`rg_forkL`; no entry is a `plain` / `last`), the
branch trees' entries fresh. -/
theorem softSt_fork {Γ : Type} (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s')) (D : AndI DI SoftSt ((nex.goal, R, γ) :: Gs) s) :
    SoftSt ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) s' := by
  obtain ⟨e', f⟩ := liftS_run e
  have hj := D.1.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl
  obtain ⟨-, F, -, -, -, -, K, hN⟩ := rg_forkL nex rc D.1.rg hj
    (fun y hy => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact hL.2 p hp) e'
  have hA : ∀ y, PL s.soft y ∨ HL s.soft y → ¬ y ∈ Labs (entries nex.laz) := fun y hp hy => by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hy
    have q := D.2.ent p (List.mem_append_left _ hp')
    exact hp.elim q.2.2.1 q.2.2.2
  have T := D.2.keepSt D.1.rg K F.bo hA
  have fresh : ∀ y, y ∈ Labs (entries x.1.laz) ∨ y ∈ Labs (entries x.2.laz) → EntOK s' y := fun y hy => by
    obtain ⟨h1, h2⟩ := hN y hy
    exact ⟨by have := D.1.rg.rk.1; omega, h2, fun hp => by rw [f] at hp; have := D.2.1.pl hp; omega,
      fun hh => by rw [f] at hh; have := D.2.hl D.1.rg hh; omega⟩
  have old : ∀ y, EntOK s y → EntOK s' y := fun y q => ⟨q.1, Nat.lt_of_lt_of_le q.2.1 F.bo, by rw [f]; exact q.2.2⟩
  refine ⟨by rw [f]; exact T.1, by rw [f]; exact T.2, fun e2 he2 p hp => ?_⟩
  simp only [List.mem_cons] at he2
  rcases he2 with rfl | rfl | rfl | he2
  · simp only [elEnt, gEnt, NextL.goal, List.flatMap_nil, List.append_nil] at hp
    exact fresh _ (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · simp only [elEnt, gEnt, NextL.goal, List.flatMap_nil, List.append_nil] at hp
    exact fresh _ (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · exact old _ (D.2.ent p (elEnt_ofSure p hp))
  · exact old _ (D.2.2.2 e2 (List.mem_cons_of_mem _ he2) p hp)

/-- **The join of two hops** (`hopJoin`): two blocks at fresh labels; the rider's entries are the two fresh
labels and the branch trees' entries. -/
theorem softSt_hopJoin {Γ : Type} (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hj0 : ∀ j ∈ getJmps b0.fin, NoA j)
    (hj : ∀ j ∈ getJmps b.fin, NoA j) (s : GenSf Map) (y : Nat) (s1 : GenSf Map) (n : Nat) (s' : GenSf Map)
    (e0 : liftS (emit b0 : CM Map Nat) s = some (y, s1)) (e : liftS (emit b : CM Map Nat) s1 = some (n, s'))
    (D : AndI DI SoftSt ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s) :
    SoftSt ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' := by
  obtain ⟨e0', f0⟩ := liftS_run e0
  obtain ⟨e', f⟩ := liftS_run e
  have F0 := FreshNJ.emit' hj0 s.g y s1.g D.1.rg.lab e0'
  have F1 := FreshNJ.emit' hj s1.g n s'.g F0.2.1 e'
  obtain ⟨rfl, hg0⟩ := emit_lab e0'
  obtain ⟨rfl, hg1⟩ := emit_lab e'
  have hb0 : s1.g.bo = s.g.bo + 1 := by rw [hg0]; rfl
  have hb1 : s'.g.bo = s1.g.bo + 1 := by rw [hg1]; rfl
  have hsf : s'.soft = s.soft := by rw [f, f0]
  have K : Keep (fun _ => False) s.g s'.g := Keep.ofSame fun k hk =>
    (F0.2.2.1 k hk).trans (F1.2.2.1 k (Nat.lt_of_lt_of_le hk F0.1))
  have T := D.2.keepSt (A := fun _ => False) D.1.rg K (by omega) fun _ _ h => h
  have old : ∀ x, EntOK s x → EntOK s' x := fun x q => ⟨q.1, by have := q.2.1; omega, by rw [hsf]; exact q.2.2⟩
  have fresh : ∀ x, s.g.bo ≤ x → x < s'.g.bo → EntOK s' x := fun x h1 h2 =>
    ⟨Nat.le_trans D.1.rg.rk.1 h1, h2, fun hp => by rw [hsf] at hp; have := D.2.1.pl hp; omega,
      fun hh => by rw [hsf] at hh; have := D.2.hl D.1.rg hh; omega⟩
  refine ⟨by rw [hsf]; exact T.1, by rw [hsf]; exact T.2, fun e2 he2 p hp => ?_⟩
  rcases List.mem_cons.mp he2 with rfl | he2
  · simp only [elEnt, gEnt, List.flatMap_cons, entries, bondEntries, forkEntries, List.nil_append, List.append_nil,
      List.mem_append, List.mem_cons] at hp
    rcases hp with ((rfl | hp) | (rfl | hp)) | hp
    · exact fresh _ (Nat.le_refl _) (by omega)
    · exact old _ (D.2.ent p (by simp only [elEnt, gEnt, List.flatMap_nil, List.append_nil]; exact hp))
    · exact fresh _ (by omega) (by omega)
    · exact old _ (D.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) p
        (by simp only [elEnt, gEnt, List.flatMap_nil, List.append_nil]; exact hp))
    · exact old _ (D.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) p
        (List.mem_append_right _ hp))
  · exact old _ (D.2.2.2 e2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he2))) p hp)

/-- A state with no block and `bo = 0` frames every state of the same `drop` (at any `T`): `rg_sect`'s frame
from an earlier state, when only its last clause is read. -/
theorem fr_bot (T : Nat → Prop) (g : Comp.Gen Map) :
    Fr T { g with bo := 0, blocks := (HoonMap.empty : Map Blob) } g :=
  ⟨Nat.zero_le _, rfl, fun k b h => by simp [HoonMap.get_empty] at h, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ j _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **`+sect`'s `SoftSt` half** (track C9r; was the last field of `SoftStOpen`): `sectThread` re-points the two
branch ends `s0.bo`, `s0.bo + 1` and the join (the end's hop target), all labels the fork made (`sixJoin_of_hist`:
the join from `s0.bo + 2` on and below branch 1's start `s3.bo`), so no `plain` / `last` is one of them: the soft
map's labels are old at the arm's start (`< s0.bo`) or new since `s3` (`RunPost.grow` of both branch runs);
`rg_sect`'s frame keeps every other block.  The rider's entries: the two fresh hops and the branch trees'. -/
theorem softSt_sect {Γ : Type} {Rk : SixRunK S Map} (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S)
    (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat) (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S × Nat × Nat) (s' : GenSf Map)
    (d0 : AndI DI SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s0)
    (hh : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk)
    (e : liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s'))
    (D : AndI DI SoftSt ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s)
    (hR : RunOKK Rk := by exact runOKK_runLCS2) :
    SoftSt ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s' := by
  have pre := runPre_of_softAt d0.1 (softAt_of d0.2) hh.1 hh.2.1
  obtain ⟨rfl, rfl, s3, s4, env, snd, sup, q, r, hs3, -, -, -, -, -, -, J, -⟩ := sixJoin_of_hist hh e d0.1.rg pre hR
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hlt := J.lt
  obtain ⟨b0, t0, hb0, hf0, ht0⟩ := J.hop
  have hjn := (J.join b0 t0 hb0 hf0).1
  obtain ⟨-, -, bo7, hx, -, -, -, -, -, S7'⟩ := rg_sect (X := fun _ => True) J.post0.rg (fr_bot _ s.g)
    (by show s0.g.bo ≠ s0.g.bo + 1; omega) J.post0.jf (J.post1.jf.fr J.post0.fr) trivial trivial (Nat.zero_le _)
    (Nat.zero_le _) (by show s0.g.bo < s.g.bo; omega) (by show s0.g.bo + 1 < s.g.bo; omega)
    (fun k b h => by simp [HoonMap.get_empty] at h)
    (fun b0 t0 hb hf => ⟨Nat.zero_le _, (J.join b0 t0 hb hf).2⟩) e'
  subst hx
  have b34 := J.post1.fr.bo
  -- every `plain` / `last` is old at the arm's start or new since branch 1's start
  have gr : ∀ y, PL s.soft y → y < s0.g.bo ∨ s3.g.bo ≤ y := fun y hp =>
    (J.post0.grow y hp).elim (fun c => (J.post1.grow y c).elim (fun c => Or.inl (d0.2.1.pl c)) Or.inr)
      fun c => Or.inr (Nat.le_trans b34 c)
  have K : Keep (fun y => y = s0.g.bo ∨ y = s0.g.bo + 1 ∨ y = t0.there) s.g g' := fun y hy hA =>
    S7' y hy (fun c => hA (Or.inl c)) (fun c => hA (Or.inr (Or.inl c))) fun b0' t0' hb' hf' => by
      rw [hb0] at hb'; cases hb'
      rw [hf0] at hf'; cases hf'
      exact fun c => hA (Or.inr (Or.inr c))
  -- track C9v: the label after every key likewise, through its `last` (`SoftLay`: the key is `last + 1`), and
  -- `HeadHop` at the arm's start (an old key's next label is below `s0.bo`)
  have gk : ∀ y, HL s.soft y → y < s0.g.bo ∨ s3.g.bo + 1 < y := by
    rintro y ⟨k, c, hc, rfl⟩
    obtain ⟨-, hl⟩ := D.2.2.1.2 k c hc
    have hp : PL s.soft c.last := ⟨k, c, hc, Or.inr rfl⟩
    rcases J.post0.grow _ hp with c1 | c1
    · rcases J.post1.grow _ c1 with ⟨k0, c0, hc0, e0⟩ | c2
      · obtain ⟨hp0, hl0⟩ := d0.2.2.1.2 k0 c0 hc0
        obtain ⟨bk, hbk, -⟩ := d0.2.2.1.1 k0 c0 hc0
        have := d0.1.rg.lab _ _ hbk
        left; rcases e0 with e0 | e0 <;> omega
      · right; omega
    · right; omega
  have T := D.2.keepSt D.1.rg K (by omega) fun y hp hA => by
    rcases hp with hp | hp
    · rcases gr y hp with c | c <;> rcases hA with rfl | rfl | rfl <;> omega
    · rcases gk y hp with c | c <;> rcases hA with rfl | rfl | rfl <;> omega
  have old : ∀ y, EntOK s y → EntOK ⟨g', s.soft⟩ y := fun y q => ⟨q.1, by have := q.2.1; dsimp only; omega, q.2.2⟩
  have fresh : ∀ y, s.g.bo ≤ y → y < g'.bo → EntOK ⟨g', s.soft⟩ y := fun y h1 h2 =>
    ⟨Nat.le_trans D.1.rg.rk.1 h1, h2, fun hp => by have := D.2.1.pl hp; dsimp only at hp; omega,
      fun hh => by have := D.2.hl D.1.rg hh; dsimp only at hh; omega⟩
  refine ⟨T.1, T.2, fun e2 he2 p hp => ?_⟩
  rcases List.mem_cons.mp he2 with rfl | he2
  · simp only [elEnt, gEnt, List.flatMap_cons, entries, bondEntries, forkEntries, List.nil_append, List.append_nil,
      List.mem_append, List.mem_cons] at hp
    rcases hp with ((rfl | hp) | (rfl | hp)) | hp
    · exact fresh _ (Nat.le_refl _) (by omega)
    · exact old _ (D.2.ent p (by simp only [elEnt, gEnt, NextL.goal, List.flatMap_nil, List.append_nil]; exact hp))
    · exact fresh _ (by omega) (by omega)
    · exact old _ (D.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) p
        (by simp only [elEnt, gEnt, NextL.goal, List.flatMap_nil, List.append_nil]; exact hp))
    · exact old _ (D.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) p
        (List.mem_append_right _ hp))
  · exact old _ (D.2.2.2 e2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he2))) p hp)

#check @fr_bot
#check @softSt_sect
#print axioms softSt_sect
#check @SoftSt.as
#check @softSt_ask
#check @elEnt_top
#check @elEnt_ofSure
#check @nexEnt_of
#check @softSt_past
#check @softSt_pastIf
#check @softSt_lazyBound
#check @simpleNextL_ent
#check @softSt_simpleNext
#check @runLC_leafEnt
#check @softSt_leaf
#check @softSt_collapse
#check @softSt_kerf
#check @softSt_mede
#check @lazyShutS_ent
#check @softSt_lazyShut
#check @forkSureO_keep
#check @softSt_forkSure
#check @keep_of_get
#check @softSt_forl
#check @softSt_fork
#check @softSt_hopJoin

end Raw
end SkaModel
end Formalization

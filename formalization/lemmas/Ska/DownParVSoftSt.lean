import lemmas.Ska.DownParVRunAt
import lemmas.Ska.RunFamProd
import lemmas.Ska.DFEndStep

/-!
# The soft clause as a goal-stack family beside `DI` (track C9m)

`DISoftAt` (`DownParVRunAt.lean`) asked every `DI` state whose top is a `%next` goal to have the soft clause
`SoftAt` at the top's tree.  It is FALSE as stated (`not_diSoftAt`: a hand state, no block, `bo = 2`, the empty
soft map, the top's tree with one bond entry at the label `0`; `DI` reads no label of an entry and no `plain` /
`last`).  The clause holds along the run, so it is carried as a second family `SoftSt` beside `DI`.

* **`not_diSoftAt`**: the witness.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `DISoftAt` is false -/

/-- **`DISoftAt` is false** (track C9m, aim 0): at the state with no block, `bo = 2` and the empty soft map,
the stack `[(%next laz (jmp0 1), [], ())]` with `laz` one bond entry `(0, bunt)` holds `DI` (no block, no
register) and `LL laz` (its label `0` below `bo`), but `SoftAt laz` asks the entry's label at least `1`. -/
theorem not_diSoftAt : ¬ DISoftAt (S := S) (Map := Map) := by
  intro h
  let laz : Lazy S := Lazy.mk Sure.bunt [] [(0, ofSure Sure.bunt)]
  let s0 : GenSf Map := ⟨{ (gen0 : Comp.Gen Map) with bo := 2 }, HoonMap.empty⟩
  have hb : ∀ k, HoonMap.get s0.g.blocks k = (Option.none : Option Blob) := fun k => by
    simp [s0, gen0, HoonMap.get_empty]
  have hs : ∀ k, HoonMap.get s0.soft k = (Option.none : Option SoftCall) := fun k => by
    simp [s0, HoonMap.get_empty]
  have hE : ∀ x ∈ elEs ((CGoalL.next laz (jmp0 1), ([] : List (Lazy S)), ()) : GEl S Unit),
      flattenNeed x.2.sure.ned = [] := by
    intro x hx
    simp only [elEs, gTree, treeEs, laz, entries, bondEntries, forkEntries, ofSure, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  have hV : ∀ z q, q ∉ softV s0.soft z ∧
      q ∉ elsV [((CGoalL.next laz (jmp0 1), ([] : List (Lazy S)), ()) : GEl S Unit)] z := fun z q => by
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · simp [softV, hs] at hq
    · obtain ⟨e, he, x, hx, -, hr⟩ := mem_elsV.mp hq
      rw [List.mem_singleton] at he; subst he
      rw [hE x hx] at hr; cases hr
  have D : DI (S := S) [((CGoalL.next laz (jmp0 1), ([] : List (Lazy S)), ()) : GEl S Unit)] s0 :=
    { dpv := fun y b j e => by rw [hb] at e; cases e
      rg := { drop := rfl
              rk := ⟨Nat.le_succ 1, ⟨id, fun k b e => by rw [hb] at e; cases e⟩, fun k b e => by rw [hb] at e; cases e⟩
              lab := fun k b e => by rw [hb] at e; cases e
              ar := fun o b j b2 e => by rw [hb] at e; cases e
              two := fun o b j e => by rw [hb] at e; cases e }
      ab := fun k b e => by rw [hb] at e; cases e
      arg := fun y b j r e => by rw [hb] at e; cases e
      vlt := fun z q hq => by rcases hq with hq | hq; exact absurd hq (hV z q).1; exact absurd hq (hV z q).2
      vbo := fun z q _ => hV z q
      fit := fun e he laz' th hg => by
        rw [List.mem_singleton] at he; subst he; cases hg
        exact ⟨Nat.le_refl _, Nat.lt_succ_self 1, ⟨fun b e => (by rw [hb] at e; cases e), fun _ => rfl⟩⟩
      key := fun k c e => by rw [hs] at e; cases e
      el := fun e he => by rw [List.mem_singleton] at he; subst he; exact elOK_next _ _ _ _ _ }
  have L : LL laz s0.g := by
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [laz, entries, bondEntries, forkEntries, ofSure, List.append_nil, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [Lazy.bond, Lazy.fork]
    · simp only [laz, entries, bondEntries, forkEntries, ofSure, List.append_nil, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at he
      subst he; exact Nat.zero_lt_two
  have := ((h (Γ := Unit) laz (jmp0 1) [] () [] s0 D L).2 0 (by
    simp [Labs, laz, entries, bondEntries, forkEntries, ofSure])).1
  omega

#check @not_diSoftAt

/-! ## The soft clause over a goal stack -/

/-- **The entries of a goal's tree** (track C9m): a `%next` goal's, none for `%pick` and `%done`.  A target is
no entry (a call's goal targets its soft entry's `plain`). -/
def gEnt : CGoalL S → List (Nat × Lazy S)
  | CGoalL.next laz _ => entries laz
  | _ => []

/-- **The entries of a stack element**: of its goal's tree and of its riders' trees. -/
def elEnt {Γ : Type} (e : GEl S Γ) : List (Nat × Lazy S) := gEnt e.1 ++ e.2.1.flatMap entries

/-- **The label after a soft key** (track C9v): `k + 1` for a key `k`, where `+soft-bond` puts the head's hop
(O51j's `HeadHop`).  No entry of a tree is one (`EntOK`), so `+fork`'s re-pointing of the entries keeps `HeadHop`. -/
def HL (sm : Map SoftCall) (x : Nat) : Prop := ∃ k c, HoonMap.get sm k = some c ∧ x = k + 1

/-- **The layout `+soft-bond` gives an entry** (track C9v): its `plain` (the call block), its `last` (the first
hop) and its key (the middle hop) are consecutive labels.  With `RunPost.grow`, which speaks of `plain` / `last`
only, it places the keys a `%6` branch run leaves (`softSt_sect`). -/
def SoftLay (sm : Map SoftCall) : Prop := ∀ k c, HoonMap.get sm k = some c → c.plain + 2 = k ∧ c.last + 1 = k

/-- **A label an entry may take** at `s`: at least `1`, below `bo`, no `plain` / `last` of the soft map, and
(track C9v) no label after a soft key (`HL`). -/
def EntOK (s : GenSf Map) (x : Nat) : Prop := 1 ≤ x ∧ x < s.g.bo ∧ ¬ PL s.soft x ∧ ¬ HL s.soft x

/-- **The soft clause over a goal stack** (track C9m; C9l 3): the soft map's clause `SoftI`, and every entry
of every tree of the stack (goals and riders) `EntOK`.  Track C9v: also O51j's `HeadHop` (the block after every
soft key hops to it passing nothing) and the layout `SoftLay`. -/
def SoftSt {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop :=
  SoftI s.g s.soft ∧ (HeadHop s.g.blocks s.soft ∧ SoftLay s.soft) ∧ ∀ e ∈ Gs, ∀ p ∈ elEnt e, EntOK s p.1

/-- **`HeadHop` along a step that keeps every block off `A`** (track C9v; `HeadHop.keep`): no label after a key is
in `A`, and every key after is a key before. -/
theorem headHop_ofKeep {A : Nat → Prop} {g g' : Comp.Gen Map} {sm sm' : Map SoftCall} (H : HeadHop g.blocks sm)
    (h : RG g) (K : Keep A g g') (hA : ∀ x, HL sm x → ¬ A x)
    (hk : ∀ k c', HoonMap.get sm' k = some c' → ∃ c, HoonMap.get sm k = some c) : HeadHop g'.blocks sm' :=
  H.keep hk fun k c hc b hb => by
    obtain ⟨b', hb', -, hf⟩ := (K (k + 1) (h.lab _ _ hb) (hA _ ⟨k, c, hc, rfl⟩)).1 b hb
    exact ⟨b', hb', hf⟩

/-- **A label after a key is below `bo`** at `SoftSt` and `RG` (the block `HeadHop` puts there). -/
theorem SoftSt.hl {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : SoftSt Gs s) (hr : RG s.g) {x : Nat}
    (hx : HL s.soft x) : x < s.g.bo := by
  obtain ⟨k, c, hc, rfl⟩ := hx
  obtain ⟨b, hb, -⟩ := h.2.1.1 k c hc
  exact hr.lab _ _ hb

/-- **The state part of `SoftSt` along a step that keeps every block off `A` and the soft map** (track C9v;
`SoftI.keep` and `headHop_ofKeep`): `A` misses every `plain` / `last` and every label after a key. -/
theorem SoftSt.keepSt {A : Nat → Prop} {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map}
    (h : SoftSt Gs s) (hr : RG s.g) (K : Keep A s.g g') (hbo : s.g.bo ≤ g'.bo)
    (hA : ∀ x, PL s.soft x ∨ HL s.soft x → ¬ A x) :
    SoftI g' s.soft ∧ HeadHop g'.blocks s.soft ∧ SoftLay s.soft :=
  ⟨h.1.keep hr K hbo fun x hx => hA x (Or.inl hx),
   headHop_ofKeep h.2.1.1 hr K (fun x hx => hA x (Or.inr hx)) fun k c hc => ⟨c, hc⟩, h.2.1.2⟩

/-- `SoftSt` at a stack whose entries are entries of `Gs`. -/
theorem SoftSt.sub {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : SoftSt Gs s)
    (hs : ∀ e' ∈ Gs', ∀ p ∈ elEnt e', ∃ e ∈ Gs, p ∈ elEnt e) : SoftSt Gs' s :=
  ⟨h.1, h.2.1, fun e' he' p hp => let ⟨e, he, hp'⟩ := hs e' he' p hp; h.2.2 e he p hp'⟩

/-- `SoftSt.sub` for a change of the top element. -/
theorem SoftSt.top {Γ : Type} {e e' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : SoftSt (e :: Gs) s)
    (ht : ∀ p ∈ elEnt e', p ∈ elEnt e) : SoftSt (e' :: Gs) s :=
  h.sub fun e2 he2 p hp => by
    rcases List.mem_cons.mp he2 with rfl | he2
    · exact ⟨e, List.mem_cons_self .., ht p hp⟩
    · exact ⟨e2, List.mem_cons_of_mem _ he2, hp⟩

theorem elEnt_ghost {Γ : Type} (g : CGoalL S) (R : List (Lazy S)) (γ γ' : Γ) :
    elEnt ((g, R, γ') : GEl S Γ) = elEnt ((g, R, γ) : GEl S Γ) := rfl

/-- **The laws of `SoftSt`**: it reads the stack's entries as a set, the riders' and the goal's trees alike,
and no ghost; a goal with no tree and an element with no rider add no entry. -/
theorem gFam_softSt {Γ : Type} : GFam (S := S) (Γ := Γ) (SoftSt (Map := Map)) where
  perm s hp h := h.sub fun e' he' p hpe => ⟨e', hp.symm.subset he', hpe⟩
  swap s h := h.top fun p hp => by
    simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append] at hp ⊢
    rcases hp with hp | hp | hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inl hp
    · exact Or.inr (Or.inr hp)
  shelve s h := h.top fun p hp => by
    simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append, ofSure, entries, bondEntries, forkEntries,
      List.append_nil, List.not_mem_nil, false_or] at hp ⊢
    exact hp
  dup0 {G R γ Gs} s hG h := h.sub fun e' he' p hp => by
    rcases List.mem_cons.mp he' with rfl | he'
    · cases G with
      | next laz th => exact absurd rfl (hG laz th)
      | pick _ _ => simp [elEnt, gEnt] at hp
      | done => simp [elEnt, gEnt] at hp
    · exact ⟨e', he', hp⟩
  enter {g R γ0 Gs} s h := ⟨γ0, h.sub fun e' he' p hp => by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · simp [elEnt, gEnt] at hp
    · exact ⟨e', List.mem_cons_of_mem _ he', hp⟩⟩
  leave {x R γ γ0 Gs} s h := h.sub fun e' he' p hp => by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), hp⟩
  reset {g R γ Gs} s h := ⟨γ, h⟩

/-- `SoftSt` reads no ghost. -/
theorem gBlind_softSt {Γ : Type} : GBlind (S := S) (Γ := Γ) (SoftSt (Map := Map)) := fun s h => h.top fun p hp => hp

/-- **`SoftSt` where the run starts**: the empty soft map, the goal `%done` with no rider. -/
theorem softSt_gen0 {Γ : Type} (γ : Γ) :
    SoftSt (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) :=
  ⟨⟨⟨fun k e he => by simp [GenSf.ofGen, HoonMap.get_empty] at he,
      fun k e _ _ he => by simp [GenSf.ofGen, HoonMap.get_empty] at he⟩,
    fun k e he => by simp [GenSf.ofGen, HoonMap.get_empty] at he⟩,
   ⟨fun k c hc => by simp [GenSf.ofGen, HoonMap.get_empty] at hc,
    fun k c hc => by simp [GenSf.ofGen, HoonMap.get_empty] at hc⟩,
   fun e he p hp => by
    rw [List.mem_singleton] at he; subst he; simp [elEnt, gEnt] at hp⟩

/-- **The product `DI` and `SoftSt` projects to `DI`** (track C9m): `gFam_and`, its start `di_gen0` and
`softSt_gen0`. -/
theorem diFam_soft {Γ : Type} (γ : Γ) : DIFam (S := S) (Map := Map) (AndI DI SoftSt) γ :=
  ⟨gFam_and gFam_DI gFam_softSt gBlind_softSt, fun _ _ h => h.1, ⟨di_gen0 γ, softSt_gen0 γ⟩⟩

/-- **`SoftAt` off the product** (track C9m): at a `%next` top, the soft clause of the top's tree. -/
theorem softAt_of {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (h : SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s) : SoftAt laz s :=
  ⟨h.1, fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := h.2.2 _ (List.mem_cons_self ..) p (List.mem_append_left _ hp)
    exact ⟨this.1, this.2.2.1⟩⟩

/-! ## The state bundle of `SoftSt`: the neutral steps -/

/-- **`SoftSt` after a step of `CM` that keeps the old blocks (`FreshNJ`) and the stack**, from `RG` before
(the labels below `bo`, which `FreshNJ` reads). -/
theorem softSt_fnj {Γ : Type} {α : Type} {m : CM Map α} (hm : FreshNJ m) {Gs : List (GEl S Γ)} {s : GenSf Map}
    {x : α} {g' : Comp.Gen Map} (hr : RG s.g) (e : m s.g = some (x, g')) (h : SoftSt Gs s) :
    SoftSt Gs ⟨g', s.soft⟩ :=
  have F := hm s.g x g' hr.lab e
  have T := h.keepSt (A := fun _ => False) hr (fun x hx _ => F.2.2.1 x hx) F.1 fun _ _ h => h
  ⟨T.1, T.2, fun e' he' p hp => have q := h.2.2 e' he' p hp; ⟨q.1, Nat.lt_of_lt_of_le q.2.1 F.1, q.2.2⟩⟩

/-- **The neutral half of the state bundle** at the product (track C9m): a lifted `NCR` step keeps `SoftSt`
given `DI` before (its `RG`). -/
theorem softSt_neutral {Γ : Type} {Gs : List (GEl S Γ)} {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat}
    {m : CM Map α} (hm : NCR m) :
    KeepI GenSf.g (AndI DI SoftSt Gs) (fun s => P s.g) ri (liftS m) noD (fun _ => [])
      (fun _ => ThenI DI SoftSt Gs) := fun s x s' _ e i _ _ => by
  obtain ⟨e1, e2⟩ := liftS_run e
  have h := softSt_fnj hm.1.fnj i.1.rg e1 i.2
  rw [← e2] at h
  exact h

/-! ## The product's state bundle cannot exist as the calculus stands -/

/-- **`+soft-new`'s field breaks `SoftSt`** (track C9m): `KUStepsIS.new` puts ANY entry whose head is its key,
so no state bundle of a family that holds `SoftI` exists: at the run's start (`gen0`, `DI` and `SoftSt`), an entry
of kind `0` at `1` whose `plain` has no block.  The product's `sameS` needs a pre at `+soft-new` (the call path
puts an entry whose `plain` is the call block just emitted: `NewAt`, `Ska/RawStCall.lean`): a calculus change. -/
theorem not_kuStepsIS_softSt {Γ : Type} (γ : Γ) (b : Bell) {Rq : Map SoftCall → List Nat}
    {C : ∀ α : Type, CM Map α → Prop} {Sk : Prop} :
    ¬ KUStepsIS S Map (AndI DI SoftSt [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)]) Rq C Sk := by
  intro K
  let c : SoftCall := ⟨0, b, Option.none, Need.none, NeedOrd.none, 1, 1, 1, 0, 0, Option.none, []⟩
  have h := K.new (GenSf.ofGen (gen0 : Comp.Gen Map)) 1 c rfl rfl ⟨di_gen0 γ, softSt_gen0 γ⟩
  obtain ⟨bk, hb, -⟩ := (h.2.1.ok.1 1 c (by
    show HoonMap.get (HoonMap.put (HoonMap.empty : Map SoftCall) 1 c) 1 = some c
    simp [HoonMap.get_put])).plain0 rfl
  simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb

/-! ## The halves of `SoftSt` at the steps of the stack (relative to `DI`, `keepI_and`'s form) -/

/-- **`SoftSt` after a lifted step that keeps the old blocks** (`FreshNJ`), from `RG` before: every entry of
the stack after is an `EntOK` label before or a label the step took (from the old `bo` on: no `plain` /
`last`, which are below it, `SoftI.pl`). -/
theorem softSt_lift {Γ : Type} {α : Type} {m : CM Map α} (hm : FreshNJ m) {Gs Gs' : List (GEl S Γ)}
    {s s' : GenSf Map} {x : α} (hr : RG s.g) (e : liftS m s = some (x, s')) (h : SoftSt Gs s)
    (hs : ∀ e' ∈ Gs', ∀ p ∈ elEnt e', EntOK s p.1 ∨ (s.g.bo ≤ p.1 ∧ p.1 < s'.g.bo)) : SoftSt Gs' s' := by
  obtain ⟨e1, e2⟩ := liftS_run e
  have F := hm s.g x s'.g hr.lab e1
  have T := h.keepSt (A := fun _ => False) hr (fun x hx _ => F.2.2.1 x hx) F.1 fun _ _ h => h
  refine ⟨by rw [e2]; exact T.1, by rw [e2]; exact T.2, fun e' he' p hp => ?_⟩
  rcases hs e' he' p hp with q | ⟨q1, q2⟩
  · exact ⟨q.1, Nat.lt_of_lt_of_le q.2.1 F.1, by rw [e2]; exact q.2.2⟩
  · refine ⟨Nat.le_trans hr.rk.1 q1, q2, fun hpl => ?_, fun hh => ?_⟩
    · rw [e2] at hpl
      exact absurd (h.1.pl hpl) (Nat.not_lt.mpr q1)
    · rw [e2] at hh
      exact absurd (h.hl hr hh) (Nat.not_lt.mpr q1)

/-- **The half of `SoftSt` at a lifted step that keeps the old blocks**, in `keepI_and`'s relative form: the
label fact of the step (`hl`). -/
theorem softSt_keepLift {Γ α : Type} {m : CM Map α} (hm : FreshNJ m) {Gs : List (GEl S Γ)} {F : α → List (GEl S Γ)}
    {P : GenSf Map → Prop} {ri : List Nat} {D : Comp.Gen Map → Nat → Nat} {X : GenSf Map → List Nat}
    (hl : ∀ s x s', P s → liftS m s = some (x, s') → SoftSt Gs s →
      ∀ e' ∈ F x, ∀ p ∈ elEnt e', EntOK s p.1 ∨ (s.g.bo ≤ p.1 ∧ p.1 < s'.g.bo)) :
    KeepI GenSf.g (AndI DI SoftSt Gs) P ri (liftS m) D X (fun x => ThenI DI SoftSt (F x)) :=
  fun s x s' p e i _ _ => softSt_lift hm i.1.rg e i.2 (hl s x s' p e i.2)

/-- The label fact for a step that replaces the top element: the new top's entries, the rest kept. -/
theorem softSt_topEnt {Γ : Type} {e e' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} {lo hi : Nat}
    (h : SoftSt (e :: Gs) s) (ht : ∀ p ∈ elEnt e', EntOK s p.1 ∨ (lo ≤ p.1 ∧ p.1 < hi)) :
    ∀ e2 ∈ e' :: Gs, ∀ p ∈ elEnt e2, EntOK s p.1 ∨ (lo ≤ p.1 ∧ p.1 < hi) := fun e2 he2 p hp => by
  rcases List.mem_cons.mp he2 with rfl | he2
  · exact ht p hp
  · exact Or.inl (h.2.2 e2 (List.mem_cons_of_mem _ he2) p hp)

/-- The top element's entries are `EntOK`. -/
theorem SoftSt.ent {Γ : Type} {e : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : SoftSt (e :: Gs) s) :
    ∀ p ∈ elEnt e, EntOK s p.1 := h.2.2 e (List.mem_cons_self ..)

/-- **`hop`**: a hop block to the top's target retargets the tree; its entries are kept. -/
theorem softSt_hop {Γ : Type} (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hj : ∀ j ∈ getJmps b.fin, NoA j) :
    KeepI GenSf.g (AndI DI SoftSt ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) [] (liftS (emit b : CM Map Nat)) noD
      (fun _ => []) (fun o => ThenI DI SoftSt ((CGoalL.next laz (jmp0 o), R, γ) :: Gs)) :=
  softSt_keepLift (FreshNJ.emit' hj) fun s o s' _ _ h =>
    softSt_topEnt (e' := (CGoalL.next laz (jmp0 o), R, γ)) h fun p hp => Or.inl (h.ent p hp)

/-- **`tail`**: a block, then a goal at it with a sure tree and sure riders (no entry). -/
theorem softSt_tail {Γ : Type} (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (ri : List Nat) {P : GenSf Map → Prop}
    (hj : ∀ j ∈ getJmps b.fin, NoA j) :
    KeepI GenSf.g (AndI DI SoftSt ((G, R, γ) :: Gs)) P ri (liftS (emit b : CM Map Nat)) noD (fun _ => [])
      (fun o => ThenI DI SoftSt ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs)) :=
  softSt_keepLift (FreshNJ.emit' hj) fun s o s' _ _ h =>
    softSt_topEnt (e' := (CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ)) h fun p hp => by
    simp only [elEnt, gEnt, entries_ofSure, List.nil_append, List.flatMap_append, List.mem_append] at hp
    rcases hp with hp | hp
    · simp [List.flatMap_map, entries_ofSure] at hp
    · exact Or.inl (h.ent p (List.mem_append_right _ hp))

/-- **`+split`**: the head's and the tail's entries are the tree's (`lab_splitL` at `EntOK`). -/
theorem softSt_split {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hj : NoA nex.th) :
    KeepI GenSf.g (AndI DI SoftSt ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (Map := Map) (splitL nex)) noD (fun _ => [])
      (fun x => ThenI DI SoftSt ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs)) :=
  softSt_keepLift (nc_splitL (Map := Map) nex hj).fnj fun s x s' p e h => by
    obtain ⟨hed, tel, o⟩ := x
    have L := lab_splitL (Q := fun y => EntOK s y) (liftS_run e).1 p.1
      fun q hq => h.ent q (List.mem_append_left _ hq)
    refine softSt_topEnt (e' := (CGoalL.next hed (jmp0 o), tel :: R, γ)) h fun q hq => ?_
    simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append] at hq
    rcases hq with hq | hq | hq
    · exact Or.inl (L.2.2.1 q hq)
    · exact Or.inl (L.2.2.2 q hq)
    · exact Or.inl (h.ent q (List.mem_append_right _ hq))

/-- **`+into`**: the two trees' entries are the tree's (`lab_intoL` at `EntOK`). -/
theorem softSt_into {Γ : Type} (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hj : NoA nex.th) :
    KeepI GenSf.g (AndI DI SoftSt ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz)
      (liftS (Map := Map) (intoL nex axe)) noD (fun _ => [])
      (fun x => ThenI DI SoftSt ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs)) :=
  softSt_keepLift (nc_intoL (Map := Map) nex axe hj).fnj fun s x s' p e h => by
    obtain ⟨d, r, o⟩ := x
    have L := lab_intoL (Q := fun y => EntOK s y) (liftS_run e).1 p.1
      fun q hq => h.ent q (List.mem_append_left _ hq)
    refine softSt_topEnt (e' := (CGoalL.next r (jmp0 o), d :: R, γ)) h fun q hq => ?_
    simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append] at hq
    rcases hq with hq | hq | hq
    · exact Or.inl (L.2.2.2 q hq)
    · exact Or.inl (L.2.2.1 q hq)
    · exact Or.inl (h.ent q (List.mem_append_right _ hq))

/-- **`+copy`** of the first rider into the goal: the merged tree's entries are the two trees' (`lab_copyL` at
`EntOK`).  Track C9p: at any registers `ri` (the half reads none; `softSt_copyAll` runs it from none). -/
theorem softSt_copy {Γ : Type} (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hj : NoA first.th) {ri : List Nat} :
    KeepI GenSf.g (AndI DI SoftSt ((first.goal, second :: R, γ) :: Gs)) (fun s => LL first.laz s.g ∧ LL second s.g)
      ri (liftS (Map := Map) (copyL first second)) noD (fun _ => [])
      (fun x => ThenI DI SoftSt ((x.goal, R, γ) :: Gs)) :=
  softSt_keepLift (nc_copyL (Map := Map) first second hj).fnj fun s x s' p e h => by
    have L := lab_copyL (Q := fun y => EntOK s y) (liftS_run e).1 p.1.1 p.2.1
      (fun q hq => h.ent q (List.mem_append_left _ hq))
      (fun q hq => h.ent q (List.mem_append_right _ (List.mem_append_left _ hq)))
    refine softSt_topEnt (e' := (x.goal, R, γ)) h fun q hq => ?_
    simp only [elEnt, gEnt, NextL.goal, List.mem_append] at hq
    rcases hq with hq | hq
    · exact Or.inl (L.2 q hq)
    · exact Or.inl (h.ent q (List.mem_append_right _ (List.mem_append_right _ hq)))

/-- **`drop`** (a law): the bunt tree has no entry. -/
theorem softSt_drop {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (h : SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s) :
    SoftSt ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s :=
  h.top fun p hp => by
    simp only [elEnt, gEnt, ofSure, entries, bondEntries, forkEntries, List.append_nil, List.nil_append,
      List.mem_append] at hp ⊢
    exact Or.inr hp

/-- `SoftSt` at a new top element whose entries are `EntOK` (track C9p). -/
theorem SoftSt.topOK {Γ : Type} {e e' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : SoftSt (e :: Gs) s)
    (ht : ∀ p ∈ elEnt e', EntOK s p.1) : SoftSt (e' :: Gs) s :=
  ⟨h.1, h.2.1, fun e2 he2 p hp => by
    rcases List.mem_cons.mp he2 with rfl | he2
    · exact ht p hp
    · exact h.2.2 e2 (List.mem_cons_of_mem _ he2) p hp⟩

/-- **`leap`** (a law, track C9p): the rest's and the parts' entries are the tree's (`leap_lab` at `EntOK`). -/
theorem softSt_leap {Γ : Type} {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)} {th : Jmp} {R : List (Lazy S)}
    {γ : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (hl : leap laz q r = some (some (rest, bys)))
    (h : SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s) : SoftSt ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s := by
  have L := leap_lab (Q := fun y => EntOK s y) hl fun p hp => h.ent p (List.mem_append_left _ hp)
  refine h.topOK fun p hp => ?_
  simp only [elEnt, gEnt, List.flatMap_append, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · exact L.1 p hp
  · obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp hp
    exact L.2 b hb p hp
  · exact h.ent p (List.mem_append_right _ hp)

/-- **`pastFork`** (track C9p): the state is kept and the rider's entries are the old rider's (`pastFork_lab`). -/
theorem softSt_pastFork {Γ : Type} {cod : Bell → Option Bool} {laz : Lazy S} {nom : Nomm} {G : CGoalL S}
    {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} {x : Lazy S} {s' : GenSf Map}
    (e : liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s'))
    (h : SoftSt ((G, laz :: R, γ) :: Gs) s) : SoftSt ((G, x :: R, γ) :: Gs) s' := by
  obtain ⟨e1, e2⟩ := liftS_run e
  obtain ⟨hx, hg⟩ := liftO_eq e1
  have hs : s' = s := by cases s; cases s'; simp only at hg e2; rw [hg, e2]
  subst hs
  have L := pastFork_lab (Q := fun y => EntOK s' y) hx fun p hp =>
    h.ent p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨laz, List.mem_cons_self .., hp⟩))
  refine h.topOK fun p hp => ?_
  simp only [elEnt, List.flatMap_cons, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · exact h.ent p (List.mem_append_left _ hp)
  · exact L p hp
  · exact h.ent p (List.mem_append_right _ (List.mem_append_right _ hp))

/-! ## The combined call step (track C9o) -/

/-- **The epilogue of `tailBondS`'s entry is no `plain` / `last`** (track C9o): what the soft clause asks of a
kind-2 entry beyond `NewLab` (`+soft-emit` re-points the epilogue, so it is apart from every other entry's `plain`
and `last`, `SoftApart`).  Vacuous with no epilogue (kinds 0 and 1).  OPEN at the calculus for `%mean`: the
epilogue is emitted fresh before the formula's run, which makes only fresh `plain` / `last` (a run fact that
`kurs_meanS` does not carry; the field `KUStepsGS.tailBond` does not ask it). -/
def NewFree (c : Option SoftCall) (sm : Map SoftCall) : Prop := ∀ e ∈ c, ∀ a body, e.aux = some (a, body) → ¬ PL sm a

/-- **`runLCS2` makes only fresh `plain` / `last`** (track C9p; a RUN FACT, EXECUTED: every `plain` / `last`
of the soft map after a run is one before, or at least the `bo` before: `+soft-new` puts its entry at the block
just emitted, `+soft-bond` keeps `plain` and puts `last` at its fresh first hop, `+soft-ask` keeps both.  Asked
at every sub-run of the registered corpus (`RawStRunCheck.runG`, 257 / 171 / 55 records): nothing fails, and in
35 / 76 / 18 records an old `plain` / `last` is there after a sub-run, in as many a new one).  Track C9q: NO
LONGER A PREMISE: from a state with `RG` and the run's pre it is `RunPost.grow` of `runOK_runLCS2`, which
`newFree_of_epilHist` reads (the unconditional form here is kept as the statement `PLFreshCheck` executes). -/
def PLFresh (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (goal : CGoalL S)
    (region : List Nat) (s : GenSf Map) (x : NextL S) (s' : GenSf Map),
    runLCS2 env snd sup q goal region s = some (x, s') → ∀ a, PL s'.soft a → PL s.soft a ∨ s.g.bo ≤ a

/-- **`NewFree` from the run since the epilogue's emit** (track C9p; the product's `tailBond` half reads it):
at the pinned state the soft clause puts every `plain` / `last` below `bo`, which is the epilogue; the emit
and `+lazy-bound` keep the soft map; the formula's run makes only fresh ones, above the epilogue.  Track C9q:
the last fact is `RunPost.grow` of `runOK_runLCS2` (the run's pre at the epilogue from the product at the
pinned stack: `RG`, the top's target `JFit`, its entries `EntOK`), not the premise `PLFresh`. -/
theorem newFree_of_epilHist {Γ : Type} {c : Option SoftCall} {s : GenSf Map}
    (H : EpilHist (S := S) (Map := Map) (AndI (S := S) (Γ := Γ) DI SoftSt) runLCS2 c s) : NewFree c s.soft := by
  intro e he a body ha hpl
  obtain ⟨l, t, R0, γ0, Gs0, s0, s1, s2, ops, env, snd, sup, q, region, x1, x2, i0, ht, e0, e1, e2⟩ :=
    H e he a body ha
  obtain ⟨e0', h01⟩ := liftS_run e0
  obtain ⟨-, h2⟩ := liftS_run e2
  have hj : JFit s0.g t := i0.1.fit _ (List.mem_cons_self ..) l t rfl
  obtain ⟨hrg1, -, hj1⟩ :=
    (hr_hop (T := fun _ => True) (A := fun _ => False) ops t).run s0.g a s1.g i0.1.rg ⟨hj, trivial⟩ e0'
  have S1 := softSt_fnj (FreshNJ.emit' (by simp only [getJmps, List.mem_singleton]; rintro j rfl; exact ht))
    i0.1.rg e0' i0.2
  obtain ⟨rfl, hg⟩ := emit_lab e0'
  have hb : s1.g.bo = s0.g.bo + 1 := by rw [hg]; rfl
  have pre : RunPre (CGoalL.next l (jmp0 s0.g.bo)) s1.g s1.soft :=
    { fit := ⟨hj1, Or.inl rfl⟩
      args := fun _ _ h => by cases h; rfl
      ent := fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        have q := i0.2.ent p (List.mem_append_left _ hp)
        exact ⟨q.1, by have := q.2.1; omega⟩
      soft := by rw [h01]; exact S1.1
      sep := fun x hx hg' => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg'
        rw [h01] at hx
        exact (i0.2.ent p (List.mem_append_left _ hp)).2.2.1 hx }
  rw [h2] at hpl
  rcases (runOK_runLCS2 env snd q sup _ region s1 x1 s2 e1 hrg1 pre).grow _ hpl with h | h
  · dsimp only at h
    rw [h01] at h
    exact Nat.lt_irrefl _ (i0.2.1.pl h)
  · dsimp only at h
    omega

/-- **`SoftSt` after the combined call step** (track C9o, the product's `tailBond` half; `o_softBond`'s proof): with
no entry the block is no key (`SoftI.lab`), so no bond, and the tree at the fresh block has no entry (`softSt_tail`);
with an entry, `+soft-new` at the fresh block then `+soft-bond`: the moved entry meets `SoftEnt` (`plain` the block, by
`NewFit`; `last` the bond's first hop; the epilogue old, `NewLab`), is apart from the old entries (its new labels
fresh, the epilogue no `plain` / `last`, `NewFree`), and the bond's entry (the middle hop) is fresh and no `plain` /
`last`. -/
theorem softSt_tailBond {Γ : Type} {Rq : Map SoftCall → List Nat} (b : Blob) (c : Option SoftCall) (sur : Sure S)
    (region ri : List Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hb : b.par = [])
    (hj : ∀ j ∈ getJmps b.fin, NoA j) (hc : NewFit b c) :
    KeepI GenSf.g (AndI DI SoftSt ((G, R, γ) :: Gs)) (fun s => NewLab c s.g ∧ NewFree c s.soft)
      (ri ++ sarR (ofSure sur)) (tailBondS (Map := Map) b c sur region) noD (softX Rq)
      (fun x => ThenI DI SoftSt ((x.goal, R, γ) :: Gs)) := by
  intro s x s' p e i _
  have hr : RG s.g := i.1.rg
  have S := i.2
  have hnk : HoonMap.get s.soft s.g.bo = Option.none := by
    cases h : HoonMap.get s.soft s.g.bo with
    | none => rfl
    | some e' => exact absurd (S.1.lab _ _ h).1 (Nat.lt_irrefl _)
  have e0 : tailBondS (Map := Map) b c sur region s = some (x, s') := e
  clear e
  unfold tailBondS at e0
  obtain ⟨o, s1, e1, e⟩ := sbind_some e0
  have e1' := e1
  rw [liftS_emit] at e1'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1')
  obtain ⟨u, s2, e2, e3⟩ := sbind_some e
  clear e e0
  rcases c with _ | c
  · -- no entry: the block is no key, so no bond
    cases e2
    have hk : GenSf.isSoft (⟨s.g.emitted b, s.soft⟩ : GenSf Map) s.g.bo = false := by
      simp [GenSf.isSoft, hnk]
    simp only [withSoft, hk, Bool.false_eq_true, if_false, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl⟩ := e3
    exact softSt_tail b (fun _ => sur) (fun _ => []) G R γ Gs [] (P := fun _ => True) hj _ _ _ trivial e1 i (gxd_of_gxl (by simp [GXl]))
  · -- an entry: `+soft-new` at the block, then `+soft-bond` (the block is soft)
    obtain ⟨hg2, hs2⟩ := softNew_eq e2
    have hk : GenSf.isSoft s2 s.g.bo = true := by simp [GenSf.isSoft, hs2, HoonMap.get_put]
    simp only [withSoft, hk, if_true] at e3
    have hd2 : s2.g.drop = false := by rw [hg2]; exact hr.drop
    obtain ⟨c', hc', hs', hbo', ⟨bl, hbl, hfl⟩, hold', rfl⟩ := softBond_spec e3 hd2
    have hb2 : s2.g.bo = s.g.bo + 1 := by rw [hg2]; rfl
    have hbk : HoonMap.get s2.g.blocks s.g.bo = some b := by rw [hg2]; simp [Gen.emitted, hr.drop, HoonMap.get_put]
    have hlow : ∀ y, y < s.g.bo → HoonMap.get s2.g.blocks y = HoonMap.get s.g.blocks y := fun y hy => by
      rw [hg2]; simp [Gen.emitted, hr.drop, HoonMap.get_put, Nat.ne_of_lt hy]
    replace hc' : HoonMap.get s2.soft s.g.bo = some c' := hc'
    rw [hs2, HoonMap.get_put, if_pos rfl] at hc'
    cases hc'
    rw [hb2] at hs' hbo' hbl hold'
    have hget : ∀ k, HoonMap.get (HoonMap.del s2.soft s.g.bo) k = HoonMap.get s.soft k := fun k => by
      rw [HoonMap.get_del]
      split
      · rename_i hk; subst hk; exact hnk.symm
      · rw [hs2, HoonMap.get_put, if_neg ‹_›]
    have hsame : ∀ y, y < s.g.bo → SameAt y s.g.blocks s'.g.blocks := fun y hy => by
      exact SameAt.trans (⟨fun b0 hb0 => ⟨b0, by rw [hlow y hy]; exact hb0, rfl, rfl⟩,
        fun hn => by rw [hlow y hy]; exact hn⟩ : SameAt y s.g.blocks s2.g.blocks) (hold' y (by omega))
    have hbo : s.g.bo ≤ s'.g.bo := by omega
    have S0 : SoftI s'.g s.soft := S.1.keep (A := fun _ => False) hr (fun y hy _ => hsame y hy) hbo (fun _ _ h => h)
    have S1 : SoftI s'.g (HoonMap.del s2.soft s.g.bo) := (S0.as fun k => by rw [hget]).1
    -- the moved entry
    let E : SoftCall := ⟨c.kin, c.b, c.rin, c.ned, c.sur, s.g.bo, s.g.bo + 1 + 2, s.g.bo + 1, c.pro, c.out, c.aux, []⟩
    obtain ⟨b', hb', hp', hf'⟩ := (hold' s.g.bo (by omega)).1 b hbk
    have EE : SoftEnt s'.g E :=
      { plain0 := fun k => by
          rcases hc with ⟨_, hf⟩ | h1 | ⟨h2, _⟩
          · exact ⟨b', hb', hp'.trans hb, hf'.trans hf⟩
          · exact absurd (k.symm.trans h1) (by decide)
          · exact absurd (k.symm.trans h2) (by decide)
        plain2 := fun k => by
          rcases hc with ⟨h0, _⟩ | h1 | ⟨_, t, hf, ht⟩
          · exact absurd (k.symm.trans h0) (by decide)
          · exact absurd (k.symm.trans h1) (by decide)
          · exact ⟨b', t, hb', hf'.trans hf, ht⟩
        last := fun _ => ⟨bl, jmp0 s.g.bo, hbl, hfl, rfl⟩
        epil := fun _ a body ha => Nat.lt_of_lt_of_le (p.1 c rfl a body ha) hbo }
    have hl : s.g.bo + 1 + 1 < s'.g.bo ∧ ∀ x, SoftLab E x → x < s'.g.bo := by
      refine ⟨by omega, fun x hx => ?_⟩
      rcases hx with hx | hx | hx | ⟨body, ha⟩
      · rw [hx]; show s.g.bo + 1 + 2 < _; omega
      · rw [hx]; show s.g.bo + 1 < _; omega
      · rw [hx]; show s.g.bo < _; omega
      · exact Nat.lt_of_lt_of_le (p.1 c rfl x body ha) hbo
    have ha : ∀ k e', HoonMap.get (HoonMap.del s2.soft s.g.bo) k = some e' → k ≠ s.g.bo + 1 + 1 →
        SoftApart (s.g.bo + 1 + 1, E) (k, e') ∧ SoftApart (k, e') (s.g.bo + 1 + 1, E) := by
      intro k e' he' _
      rw [hget] at he'
      obtain ⟨-, hlab⟩ := S.1.lab k e' he'
      have pl : e'.plain < s.g.bo := hlab _ (Or.inr (Or.inr (Or.inl rfl)))
      have ll : e'.last < s.g.bo := hlab _ (Or.inr (Or.inl rfl))
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · show x ≠ e'.plain ∧ x ≠ e'.last
        rcases hx with hx | hx | hx | ⟨body, hab⟩
        · rw [hx]; show s.g.bo + 1 + 2 ≠ _ ∧ s.g.bo + 1 + 2 ≠ _; omega
        · rw [hx]; show s.g.bo + 1 ≠ _ ∧ s.g.bo + 1 ≠ _; omega
        · rw [hx]; show s.g.bo ≠ _ ∧ s.g.bo ≠ _; omega
        · exact ⟨fun h' => p.2 c rfl x body hab ⟨k, e', he', Or.inl h'⟩,
            fun h' => p.2 c rfl x body hab ⟨k, e', he', Or.inr h'⟩⟩
      · have := hlab x hx
        show x ≠ s.g.bo ∧ x ≠ s.g.bo + 1
        omega
    have Sx : SoftI s'.g s'.soft := by rw [hs']; exact S1.put EE hl ha
    have hpl : ∀ y, PL s'.soft y → PL s.soft y ∨ y = s.g.bo ∨ y = s.g.bo + 1 := by
      intro y hy
      rw [hs'] at hy
      rcases pl_put hy with hy | hy | hy
      · obtain ⟨k, e', he', hpe⟩ := hy
        replace he' : HoonMap.get (HoonMap.del s2.soft s.g.bo) k = some e' := he'
        rw [hget] at he'
        exact Or.inl ⟨k, e', he', hpe⟩
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy)
    -- track C9v: the keys after are the old ones and the middle hop, whose next label is the bond's third hop
    have hhl : ∀ y, HL s'.soft y → HL s.soft y ∨ y = s.g.bo + 1 + 1 + 1 := by
      rintro y ⟨k, c0, hc0, rfl⟩
      rw [hs', HoonMap.get_put] at hc0
      split at hc0
      · rename_i hk; exact Or.inr (by rw [hk])
      · replace hc0 : HoonMap.get (HoonMap.del s2.soft s.g.bo) k = some c0 := hc0
        rw [hget] at hc0; exact Or.inl ⟨k, c0, hc0, rfl⟩
    have hl2 : LabLt s2.g := by
      rw [hg2]; exact (FreshNJ.emit' hj s.g _ _ hr.lab (liftS_run e1).1).2.1
    have HH : HeadHop s'.g.blocks s'.soft := headHop_softBond e3 hd2 hl2 fun k c0 hk hc0 => by
      have hk' : k ≠ s.g.bo := hk
      rw [hs2, HoonMap.get_put, if_neg hk'] at hc0
      obtain ⟨b0, hb0, hf0⟩ := S.2.1.1 k c0 hc0
      exact ⟨b0, by rw [hlow _ (hr.lab _ _ hb0)]; exact hb0, hf0⟩
    have LY : SoftLay s'.soft := fun k c0 hc0 => by
      rw [hs', HoonMap.get_put] at hc0
      split at hc0
      · cases hc0; rename_i hk; subst hk; exact ⟨rfl, rfl⟩
      · replace hc0 : HoonMap.get (HoonMap.del s2.soft s.g.bo) k = some c0 := hc0
        rw [hget] at hc0; exact S.2.1.2 k c0 hc0
    have up : ∀ y, EntOK s y → EntOK s' y := fun y q =>
      ⟨q.1, Nat.lt_of_lt_of_le q.2.1 hbo, fun hy => by
        rcases hpl y hy with h | h | h
        · exact q.2.2.1 h
        · have := q.2.1; omega
        · have := q.2.1; omega,
       fun hh => (hhl y hh).elim q.2.2.2 fun e => by have := q.2.1; omega⟩
    intro _
    refine ⟨Sx, ⟨HH, LY⟩, fun e' he' q hq => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · simp only [NextL.goal, elEnt, gEnt, entries, bondEntries, forkEntries, ofSure, List.map_cons, List.map_nil,
        List.append_nil, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with hq | hq
      · subst hq
        refine ⟨by omega, by omega, fun hy => ?_, fun hh => ?_⟩
        · rcases hpl _ hy with h | h | h
          · have := S.1.pl h; omega
          · simp at h; omega
          · simp at h; omega
        · rcases hhl _ hh with h | h
          · have := S.hl hr h; simp at this; omega
          · simp at h; omega
      · exact up _ (S.ent q (by simp only [elEnt, List.mem_append]; exact Or.inr hq))
    · exact up _ (S.2.2 e' (List.mem_cons_of_mem _ he') q hq)

/-- **The product's state bundle at `Nw = true`** (track C9o; `hsame` of `kuStepsGS_of` at `AndI DI SoftSt`): the
neutral steps by `keepI_and` of `DI`'s (`di_same`) and `softSt_neutral`; `+forl`, `+soft-ask`, `+soft-bond`'s move
under the flag `False`, and `+soft-new` asked of no entry at `Nw = true` (`NewReq`): the obstruction
`not_kuStepsIS_softSt` is gone with the switch.  Track C13: at every potential `Rq` of the soft map with its laws
(`SoftPot`; the product runs at the req potential `reqPot`, `softPot_req`). -/
theorem kuStepsIS_prod {Γ : Type} {Rq : Map SoftCall → List Nat} (hR : SoftPot Rq) (Gs : List (GEl S Γ)) :
    KUStepsIS S Map (AndI DI SoftSt Gs) Rq (fun _ m => NCR m) False true where
  neutral := fun hb h => keepI_and (F := fun _ => Gs) ((di_same Gs).neutral hb h) (softSt_neutral hb)
  forl := fun h => h.elim
  ask := fun h => h.elim
  new := fun _ _ _ h => (h : False).elim
  move := fun h => h.elim
  pot := hR

/-! ## `DFSide` off the product (track C9v) -/

/-- **`DFSide.head` off `SoftSt`** (track C9v): `HeadNext` (in `DMO` at `Nw = true`) and the `HeadHop` that
`SoftSt` carries (O51j's `head_of_headHop`). -/
theorem SoftSt.dfHead {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : SoftSt Gs s) (hN : HeadNext s.soft) :
    ∀ o c, HoonMap.get s.soft o = some c → ∃ b, HoonMap.get s.g.blocks c.head = some b ∧
      b.fin = Termin.hop (jmp0 o) :=
  head_of_headHop hN h.2.1.1

/-- **`DFSide` at the product `AndI DI SoftSt`** (track C9v): O51j's `dfSide_of_DI` with its premises `hhop` (the
`HeadHop` of `SoftSt`) and `hsoft` (`SoftI.lab`: every key, `last` and `plain` below `bo`) discharged. -/
theorem dfSide_of_prod {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : AndI DI SoftSt Gs s)
    (hment : ∀ x b z, HoonMap.get s.g.blocks x = some b →
      BlockRF (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) z ∨
        z ∈ blockDefs (post (vOpsL id ((softCalls s.soft).map Prod.snd) x) b) → z < s.g.re)
    (hcond : ∀ r w l, HoonMap.get s.g.cond r = some (w, l) → w < s.g.re)
    (hN : HeadNext s.soft) : DFSide Gs s :=
  dfSide_of_DI D.1 (fun o c hc => have L := D.2.1.lab o c hc
      ⟨L.1, L.2 _ (Or.inr (Or.inl rfl)), L.2 _ (Or.inr (Or.inr (Or.inl rfl)))⟩)
    hment hcond hN D.2.2.1.1

#check @HL
#check @SoftLay
#check @headHop_ofKeep
#check @SoftSt.hl
#check @SoftSt.keepSt
#check @SoftSt.dfHead
#check @dfSide_of_prod
#print axioms dfSide_of_prod
#check @gEnt
#check @elEnt
#check @EntOK
#check @SoftSt
#check @SoftSt.sub
#check @SoftSt.top
#check @gFam_softSt
#check @gBlind_softSt
#check @softSt_gen0
#check @diFam_soft
#check @softAt_of
#check @softSt_fnj
#check @softSt_neutral
#check @not_kuStepsIS_softSt
#check @softSt_lift
#check @softSt_keepLift
#check @softSt_topEnt
#check @SoftSt.ent
#check @softSt_hop
#check @softSt_tail
#check @softSt_split
#check @softSt_into
#check @softSt_copy
#check @softSt_drop
#check @SoftSt.topOK
#check @softSt_leap
#check @softSt_pastFork
#check @NewFree
#check @softSt_tailBond
#check @PLFresh
#check @newFree_of_epilHist
#print axioms newFree_of_epilHist
#print axioms softSt_tailBond
#check @kuStepsIS_prod
#print axioms kuStepsIS_prod

end Raw
end SkaModel
end Formalization

import lemmas.Ska.DownParVRunAt
import lemmas.Ska.RunFamProd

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

/-- **A label an entry may take** at `s`: at least `1`, below `bo`, no `plain` / `last` of the soft map. -/
def EntOK (s : GenSf Map) (x : Nat) : Prop := 1 ≤ x ∧ x < s.g.bo ∧ ¬ PL s.soft x

/-- **The soft clause over a goal stack** (track C9m; C9l 3): the soft map's clause `SoftI`, and every entry
of every tree of the stack (goals and riders) `EntOK`. -/
def SoftSt {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop :=
  SoftI s.g s.soft ∧ ∀ e ∈ Gs, ∀ p ∈ elEnt e, EntOK s p.1

/-- `SoftSt` at a stack whose entries are entries of `Gs`. -/
theorem SoftSt.sub {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : SoftSt Gs s)
    (hs : ∀ e' ∈ Gs', ∀ p ∈ elEnt e', ∃ e ∈ Gs, p ∈ elEnt e) : SoftSt Gs' s :=
  ⟨h.1, fun e' he' p hp => let ⟨e, he, hp'⟩ := hs e' he' p hp; h.2 e he p hp'⟩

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
    have := h.2 _ (List.mem_cons_self ..) p (List.mem_append_left _ hp)
    exact ⟨this.1, this.2.2⟩⟩

/-! ## The state bundle of `SoftSt`: the neutral steps -/

/-- **A step that keeps every block below `bo` (parameters and end) and does not lower `bo` keeps the soft
clause.** -/
theorem SoftI.same {g g' : Comp.Gen Map} {sm : Map SoftCall} (H : SoftI g sm) (hbo : g.bo ≤ g'.bo)
    (hk : ∀ k, k < g.bo → SameAt k g.blocks g'.blocks) : SoftI g' sm :=
  ⟨⟨fun k e he => have E := H.ok.1 k e he
      { plain0 := fun k0 => by
          obtain ⟨b, hb, p, f⟩ := E.plain0 k0
          obtain ⟨b', hb', p', f'⟩ := (hk _ ((H.lab k e he).2 _ (Or.inr (Or.inr (Or.inl rfl))))).1 b hb
          exact ⟨b', hb', p'.trans p, f'.trans f⟩
        plain2 := fun k0 => by
          obtain ⟨b, t, hb, f, ht⟩ := E.plain2 k0
          obtain ⟨b', hb', -, f'⟩ := (hk _ ((H.lab k e he).2 _ (Or.inr (Or.inr (Or.inl rfl))))).1 b hb
          exact ⟨b', t, hb', f'.trans f, ht⟩
        last := fun k0 => by
          obtain ⟨b, t, hb, f, ht⟩ := E.last k0
          obtain ⟨b', hb', -, f'⟩ := (hk _ ((H.lab k e he).2 _ (Or.inr (Or.inl rfl)))).1 b hb
          exact ⟨b', t, hb', f'.trans f, ht⟩
        epil := fun k0 a body ha => Nat.lt_of_lt_of_le (E.epil k0 a body ha) hbo }, H.ok.2⟩,
   fun k e he => ⟨Nat.lt_of_lt_of_le (H.lab k e he).1 hbo, fun x hx => Nat.lt_of_lt_of_le ((H.lab k e he).2 x hx) hbo⟩⟩

/-- **`SoftSt` after a step of `CM` that keeps the old blocks (`FreshNJ`) and the stack**, from `RG` before
(the labels below `bo`, which `FreshNJ` reads). -/
theorem softSt_fnj {Γ : Type} {α : Type} {m : CM Map α} (hm : FreshNJ m) {Gs : List (GEl S Γ)} {s : GenSf Map}
    {x : α} {g' : Comp.Gen Map} (hr : RG s.g) (e : m s.g = some (x, g')) (h : SoftSt Gs s) :
    SoftSt Gs ⟨g', s.soft⟩ :=
  have F := hm s.g x g' hr.lab e
  ⟨h.1.same F.1 F.2.2.1, fun e' he' p hp => have q := h.2 e' he' p hp; ⟨q.1, Nat.lt_of_lt_of_le q.2.1 F.1, q.2.2⟩⟩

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
#check @SoftI.same
#check @softSt_fnj
#check @softSt_neutral
#check @not_kuStepsIS_softSt

end Raw
end SkaModel
end Formalization

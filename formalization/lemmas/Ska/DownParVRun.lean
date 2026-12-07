import lemmas.Ska.RawInvCLKUStack
import lemmas.Ska.RawInvCLKURunCases
import lemmas.Ska.DownParVFin

/-!
# `DPV` over the goal stack: the invariant `DI` and its laws (track C9)

`RunEndDPV` (`DownParVFin.lean`) is `DownParV` where `+soft-done` starts with the soft map's virtual
parameters (`softV`).  Along the run it needs the virtual parameters of every tree still to be met: the
goals of the stack and their riders (track C8, section 7).  This file states that invariant over the run
calculus's stack elements (`GEl S Γ`: goal, riders, ghost) and proves the laws `GFam` of the calculus.

* `gTgts`: the targets of a goal (where its riders are read): a `%next` goal's, both of a `%pick`, none
  of `%done`.
* `riderEs g r`: a rider `r` of the goal `g`: its root at each target of `g`, and its entries at their
  own labels (the entries do not depend on the target, so a rider of `%done` keeps them).
* `elEs e`: the tree of an element: the goal's (`gTree`, C8) and its riders'.
* `elsV Gs z`: the registers at `z` of every element's tree (C8's `stackV` with riders), `mem_elsV`.
* **`DI Gs s`**: `DPV` at `softV ++ elsV Gs`, and the side facts the fields read (C8 section 7.2):
  `RG`, `AB` (`ParLt`, `ParNodup`), `ArgLt` at `re`, the virtual parameters below `re` and none at a label from `bo` on,
  `JFit` of every `%next` goal of the stack (`+fork`'s `JFit`, G1c 7.1).  The ghost is not read.
* `DI.sub`: `DI` at a stack whose trees are within another's (an entry with no need is no tree), and
  **`gFam_DI`**: the seven laws (`perm`, `swap`, `shelve`, `dup0`, `enter`, `leave`, `reset`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The trees of a stack -/

/-- **The targets of a goal**: where the trees riding on it are read. -/
def gTgts : CGoalL S → List Nat
  | CGoalL.next _ th => [th.there]
  | CGoalL.pick y n => [y.there, n.there]
  | CGoalL.done => []

/-- **A rider's tree**: its root at each target of the goal it rides on, its entries at their labels. -/
def riderEs (g : CGoalL S) (r : Lazy S) : List (Nat × Lazy S) := (gTgts g).map (fun t => (t, r)) ++ entries r

/-- **The tree of a stack element**: the goal's (`gTree`) and its riders'. -/
def elEs {Γ : Type} (e : GEl S Γ) : List (Nat × Lazy S) := gTree e.1 ++ e.2.1.flatMap (riderEs e.1)

/-- **The virtual parameters of a stack**: at `z`, the registers at `z` of every element's tree. -/
def elsV {Γ : Type} (Gs : List (GEl S Γ)) (z : Nat) : List Nat :=
  Gs.flatMap fun e => (elEs e).flatMap fun p => if p.1 = z then flattenNeed p.2.sure.ned else []

theorem mem_elsV {Γ : Type} {Gs : List (GEl S Γ)} {z r : Nat} : r ∈ elsV Gs z ↔ ∃ e ∈ Gs, TW (elEs e) z r := by
  simp only [elsV, List.mem_flatMap, TW]
  constructor
  · rintro ⟨e, he, p, hp, hr⟩
    by_cases hz : p.1 = z
    · rw [if_pos hz] at hr; exact ⟨e, he, p, hp, hz, hr⟩
    · rw [if_neg hz] at hr; cases hr
  · rintro ⟨e, he, p, hp, hz, hr⟩
    exact ⟨e, he, p, hp, by rw [if_pos hz]; exact hr⟩

/-- A rider of a `%next` goal is a tree at the goal's target (`treeEs`). -/
theorem riderEs_next (laz r : Lazy S) (th : Jmp) : riderEs (CGoalL.next laz th) r = treeEs r th.there := rfl

theorem gTree_next (laz : Lazy S) (th : Jmp) : gTree (CGoalL.next laz th) = treeEs laz th.there := rfl

/-- The bunt tree has no register. -/
theorem tw_bunt_nil {t z r : Nat} : ¬ TW (treeEs (ofSure (Sure.bunt : Sure S)) t) z r := by
  rintro ⟨e, he, -, hr⟩
  simp only [treeEs, entries_ofSure, List.mem_singleton] at he
  subst he
  simp [ofSure, Sure.bunt, flattenNeed] at hr

/-- **Inclusion of trees**: every entry of `es'` is one of `es` or has no need. -/
theorem tw_sub {es es' : List (Nat × Lazy S)} (h : ∀ x ∈ es', x ∈ es ∨ flattenNeed x.2.sure.ned = []) {z r : Nat}
    (hw : TW es' z r) : TW es z r := by
  obtain ⟨x, hx, h1, h2⟩ := hw
  rcases h x hx with h' | h'
  · exact ⟨x, h', h1, h2⟩
  · rw [h'] at h2; cases h2

/-! ## The invariant -/

/-- **The key clause of the soft map** (track C9d): the head of every soft entry reaches its key
(`+soft-new` makes the head the key, `+soft-bond` a fresh hop into it; every step keeps paths, `RPres`,
`+fork` by `rpres_pendHop`).  EXECUTED at every sub-run by `checks/Ska/SoftKeyRunCheck.lean`. -/
def SoftKey (bl : Map Blob) (sf : Map SoftCall) : Prop := ∀ k c, HoonMap.get sf k = some c → RFrom bl c.head k

theorem SoftKey.pres {bl bl' : Map Blob} {sf : Map SoftCall} (h : SoftKey bl sf) (hp : RPres bl bl') : SoftKey bl' sf :=
  fun k c hc => hp _ _ (h k c hc)

/-- **What `DI` asks of an element's goal besides `JFit` of a `%next` goal's jump** (track C9e, for the
block of `tail`, which jumps to the old top's targets and takes its riders): the jumps of a `%pick` goal
fit, and a `%done` goal has no rider (no target of `%done` reads a rider's root). -/
def ElOK {Γ : Type} (g : Comp.Gen Map) (e : GEl S Γ) : Prop :=
  (∀ y n, e.1 = CGoalL.pick y n → JFit g y ∧ JFit g n) ∧ (e.1 = CGoalL.done → e.2.1 = [])

theorem ElOK.fit {Γ : Type} {g g' : Comp.Gen Map} {e : GEl S Γ} (h : ElOK g e) (hf : ∀ j, JFit g j → JFit g' j) :
    ElOK g' e :=
  ⟨fun y n hg => (h.1 y n hg).imp (hf y) (hf n), h.2⟩

/-- `JFit` is kept where `bo` grows and the blocks below the old `bo` are kept (track C9e). -/
theorem jfit_hold {g g' : Comp.Gen Map} {j : Jmp} (h : JFit g j) (hbo : g.bo ≤ g'.bo)
    (hold : ∀ x, x < g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x) : JFit g' j := by
  obtain ⟨j1, j2, j3, j4⟩ := h
  exact ⟨j1, Nat.lt_of_lt_of_le j2 hbo, fun b hb => j3 b (by rw [← hold _ j2]; exact hb),
    fun hb => j4 (by rw [← hold _ j2]; exact hb)⟩

theorem elOK_next {Γ : Type} (g : Comp.Gen Map) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) :
    ElOK g ((CGoalL.next laz th, R, γ) : GEl S Γ) :=
  ⟨fun _ _ h => (by cases h), fun h => (by cases h)⟩

/-- **`DPV` over the goal stack** (C8's `DI`, section 7.2 of its report, with riders and ghosts): `DPV`
with the soft map's virtual parameters and every element's tree, and the side facts its fields read:
`RG`, `AB` (`ParLt` and `ParNodup`), every jump argument below `re` (`ArgLt`, `+fork`'s premise (iv)), the virtual parameters
below `re` and none at a label from `bo` on, `JFit` of every `%next` goal of the stack, and (track
C9d) the key clause `SoftKey`; (track C9e) `ElOK` of every element. -/
structure DI {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  dpv : DownParV s.g.blocks (fun z => softV s.soft z ++ elsV Gs z)
  rg : RG s.g
  ab : AB s.g
  arg : ArgLt s.g.blocks s.g.re
  vlt : ∀ z q, q ∈ softV s.soft z ∨ q ∈ elsV Gs z → q < s.g.re
  vbo : ∀ z q, s.g.bo ≤ z → q ∉ softV s.soft z ∧ q ∉ elsV Gs z
  fit : ∀ e ∈ Gs, ∀ laz th, e.1 = CGoalL.next laz th → JFit s.g th
  key : SoftKey s.g.blocks s.soft
  el : ∀ e ∈ Gs, ElOK s.g e

/-- **`DPV` needs no virtual parameter that no jump passes**: at the virtual parameters below a bound
`R` of every jump's arguments (`ArgLt`), `DPV` holds at all of them. -/
theorem DownParV.of_lt {bl : Map Blob} {V : Nat → List Nat} {R : Nat} (hA : ArgLt bl R)
    (h : DownParV bl fun z => (V z).filter (· < R)) : DownParV bl V := by
  intro y b j hb hj r hr z hz
  obtain ⟨h1, h2⟩ := h y b j hb hj r hr z hz
  exact ⟨fun hm => h1 (List.mem_filter.mpr ⟨hm, decide_eq_true (hA y b j r hb hj hr)⟩), h2⟩

/-- **`DI` at a smaller stack**: the trees of `Gs'` within those of `Gs`, its `%next` goals fit, its
elements `ElOK`. -/
theorem DI.sub {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : DI Gs s)
    (hv : ∀ z r, r ∈ elsV Gs' z → r ∈ elsV Gs z)
    (hf : ∀ e ∈ Gs', ∀ laz th, e.1 = CGoalL.next laz th → JFit s.g th) (hel : ∀ e ∈ Gs', ElOK s.g e) : DI Gs' s where
  dpv := h.dpv.mono fun z r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ (hv z r hr)
  rg := h.rg
  ab := h.ab
  arg := h.arg
  vlt z q hq := h.vlt z q (hq.imp_right (hv z q))
  vbo z q hz := ⟨(h.vbo z q hz).1, fun hm => (h.vbo z q hz).2 (hv z q hm)⟩
  fit := hf
  key := h.key
  el := hel

/-- **`DI.sub` element by element, with fresh registers** (track C9g): each tree of `Gs'` within a tree of
`Gs`, or a register at least a bound `R0` of every jump's arguments (`ArgLt`: no jump passes it), below
`re`, at a label below `bo` (`+kern`'s register at the kerf's hop); each element `ElOK` if one of `Gs` is. -/
theorem DI.subFresh {Γ : Type} {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} {R0 : Nat} (h : DI Gs s)
    (hA : ArgLt s.g.blocks R0)
    (hv : ∀ e' ∈ Gs', ∀ z r, TW (elEs e') z r → (∃ e ∈ Gs, TW (elEs e) z r) ∨ (R0 ≤ r ∧ r < s.g.re ∧ z < s.g.bo))
    (hf : ∀ e' ∈ Gs', ∀ laz th, e'.1 = CGoalL.next laz th → ∃ e ∈ Gs, ∃ laz0, e.1 = CGoalL.next laz0 th)
    (hel : ∀ e' ∈ Gs', ∃ e ∈ Gs, ElOK s.g e → ElOK s.g e') : DI Gs' s where
  dpv := DownParV.of_lt hA (h.dpv.up fun z r _ hr => by
    obtain ⟨hr, hlt⟩ := List.mem_filter.mp hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨z, RFrom.refl _, List.mem_append_left _ hr⟩
    · obtain ⟨e', he', hw⟩ := mem_elsV.mp hr
      rcases hv e' he' z r hw with ⟨e, he, hw'⟩ | ⟨h0, -⟩
      · exact ⟨z, RFrom.refl _, List.mem_append_right _ (mem_elsV.mpr ⟨e, he, hw'⟩)⟩
      · exact absurd (of_decide_eq_true hlt) (Nat.not_lt.mpr h0))
  rg := h.rg
  ab := h.ab
  arg := h.arg
  vlt z q hq := by
    rcases hq with hq | hq
    · exact h.vlt z q (Or.inl hq)
    · obtain ⟨e', he', hw⟩ := mem_elsV.mp hq
      rcases hv e' he' z q hw with ⟨e, he, hw'⟩ | ⟨-, hl, -⟩
      · exact h.vlt z q (Or.inr (mem_elsV.mpr ⟨e, he, hw'⟩))
      · exact hl
  vbo z q hz := ⟨(h.vbo z q hz).1, fun hq => by
    obtain ⟨e', he', hw⟩ := mem_elsV.mp hq
    rcases hv e' he' z q hw with ⟨e, he, hw'⟩ | ⟨-, -, hl⟩
    · exact (h.vbo z q hz).2 (mem_elsV.mpr ⟨e, he, hw'⟩)
    · exact absurd hz (Nat.not_le.mpr hl)⟩
  fit e' he' laz th hg := by
    obtain ⟨e, he, laz0, hg'⟩ := hf e' he' laz th hg
    exact h.fit e he laz0 th hg'
  key := h.key
  el e' he' := by
    obtain ⟨e, he, hk⟩ := hel e' he'
    exact hk (h.el e he)

/-- `DI.sub` element by element: each tree of `Gs'` within a tree of `Gs`, each element `ElOK` if one of
`Gs` is (`DI.subFresh` with no fresh register). -/
theorem DI.subEl {Γ : Type} {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} (h : DI Gs s)
    (hv : ∀ e' ∈ Gs', ∀ z r, TW (elEs e') z r → ∃ e ∈ Gs, TW (elEs e) z r)
    (hf : ∀ e' ∈ Gs', ∀ laz th, e'.1 = CGoalL.next laz th → ∃ e ∈ Gs, ∃ laz0, e.1 = CGoalL.next laz0 th)
    (hel : ∀ e' ∈ Gs', ∃ e ∈ Gs, ElOK s.g e → ElOK s.g e') : DI Gs' s :=
  h.subFresh h.arg (fun e' he' z r hw => Or.inl (hv e' he' z r hw)) hf hel

/-- An element with no tree and no rider (a frame) adds nothing. -/
theorem elEs_done {Γ : Type} (γ : Γ) : elEs ((CGoalL.done, [], γ) : GEl S Γ) = [] := rfl

/-- `DI.subEl`'s `ElOK` premise when only the top element changes, to one that is `ElOK`. -/
theorem elOK_top {Γ : Type} {g : Comp.Gen Map} {e0 e1 : GEl S Γ} {Gs : List (GEl S Γ)} (h : ElOK g e1) :
    ∀ e' ∈ e1 :: Gs, ∃ e ∈ e0 :: Gs, ElOK g e → ElOK g e' := fun e' he' => by
  rcases List.mem_cons.mp he' with rfl | he'
  · exact ⟨e0, List.mem_cons_self .., fun _ => h⟩
  · exact ⟨e', List.mem_cons_of_mem _ he', id⟩

/-! ## The laws -/

/-- **`DI` meets the laws of a goal-indexed invariant** (`GFam`, seven): the order of the stack is not
read (`perm`); a rider of a `%next` goal and the goal's tree are read alike at its target (`swap`,
`shelve`: the bunt tree left on the goal has no register); a goal with no tree pushed again with no
rider adds nothing (`dup0`); a frame element `(%done, [], γ)` adds nothing, and the ghost is not read
(`enter`, `leave`, `reset`). -/
theorem gFam_DI {Γ : Type} : GFam (S := S) (Γ := Γ) (DI (Map := Map)) where
  perm s hp h := by
    refine h.subEl (fun e' he' z r hw => ⟨e', hp.symm.subset he', hw⟩) (fun e' he' laz th hg => ⟨e', hp.symm.subset he', laz, hg⟩)
      fun e' he' => ⟨e', hp.symm.subset he', id⟩
  swap {a b th R γ Gs} s h := by
    refine h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz' th' hg => ?_) (elOK_top (elOK_next _ _ _ _ _))
    · rcases List.mem_cons.mp he' with rfl | he'
      · refine ⟨_, List.mem_cons_self .., hw.mono fun x hx => ?_⟩
        simp only [elEs, gTree_next, List.flatMap_cons, riderEs_next, List.mem_append] at hx ⊢
        rcases hx with hx | hx | hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
      · exact ⟨e', List.mem_cons_of_mem _ he', hw⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · cases hg; exact ⟨_, List.mem_cons_self .., _, rfl⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', laz', hg⟩
  shelve {a th R γ Gs} s h := by
    refine h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz' th' hg => ?_) (elOK_top (elOK_next _ _ _ _ _))
    · rcases List.mem_cons.mp he' with rfl | he'
      · refine ⟨_, List.mem_cons_self .., ?_⟩
        obtain ⟨x, hx, h1, h2⟩ := hw
        simp only [elEs, gTree_next, List.flatMap_cons, riderEs_next, List.mem_append] at hx
        rcases hx with hx | hx | hx
        · exact absurd ⟨x, hx, h1, h2⟩ tw_bunt_nil
        · exact ⟨x, List.mem_append_left _ hx, h1, h2⟩
        · exact ⟨x, List.mem_append_right _ hx, h1, h2⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', hw⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · cases hg; exact ⟨_, List.mem_cons_self .., _, rfl⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', laz', hg⟩
  dup0 {G R γ Gs} s hG h := by
    refine h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz th hg => ?_) fun e' he' => ?_
    rotate_left 2
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., fun k => ⟨k.1, fun _ => rfl⟩⟩
      · exact ⟨e', he', id⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · obtain ⟨x, hx, -⟩ := hw
        cases G with
        | next laz th => exact absurd rfl (hG laz th)
        | pick y n => simp [elEs, gTree] at hx
        | done => simp [elEs, gTree] at hx
      · exact ⟨e', he', hw⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact absurd hg (hG laz th)
      · exact ⟨e', he', laz, hg⟩
  enter {g R γ0 Gs} s h := by
    refine ⟨γ0, h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz th hg => ?_) fun e' he' => ?_⟩
    rotate_left 2
    · simp only [List.mem_cons] at he'
      rcases he' with rfl | rfl | he'
      · exact ⟨_, List.mem_cons_self .., id⟩
      · exact ⟨_, List.mem_cons_self .., fun _ => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', id⟩
    · simp only [List.mem_cons] at he'
      rcases he' with rfl | rfl | he'
      · exact ⟨_, List.mem_cons_self .., hw⟩
      · obtain ⟨x, hx, -⟩ := hw; simp [elEs_done] at hx
      · exact ⟨e', List.mem_cons_of_mem _ he', hw⟩
    · simp only [List.mem_cons] at he'
      rcases he' with rfl | rfl | he'
      · exact ⟨_, List.mem_cons_self .., laz, hg⟩
      · cases hg
      · exact ⟨e', List.mem_cons_of_mem _ he', laz, hg⟩
  leave {x R γ γ0 Gs} s h := by
    refine h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz th hg => ?_) fun e' he' => ?_
    rotate_left 2
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., id⟩
      · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), id⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., hw⟩
      · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), hw⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self .., laz, hg⟩
      · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), laz, hg⟩
  reset {g R γ Gs} s h := ⟨γ, h⟩

#check @gTgts
#check @riderEs
#check @elEs
#check @elsV
#check @mem_elsV
#check @riderEs_next
#check @gTree_next
#check @tw_bunt_nil
#check @tw_sub
#check @SoftKey
#check @SoftKey.pres
#check @DI
#check @DI.sub
#check @DI.subEl
#check @elEs_done
#check @ElOK
#check @ElOK.fit
#check @jfit_hold
#check @elOK_next
#check @elOK_top
#check @gFam_DI
#print axioms gFam_DI

end Raw
end SkaModel
end Formalization

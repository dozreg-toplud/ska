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

/-- **`DPV` over the goal stack** (C8's `DI`, section 7.2 of its report, with riders and ghosts): `DPV`
with the soft map's virtual parameters and every element's tree, and the side facts its fields read:
`RG`, `AB` (`ParLt` and `ParNodup`), every jump argument below `re` (`ArgLt`, `+fork`'s premise (iv)), the virtual parameters
below `re` and none at a label from `bo` on, `JFit` of every `%next` goal of the stack, and (track
C9d) the key clause `SoftKey`. -/
structure DI {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  dpv : DownParV s.g.blocks (fun z => softV s.soft z ++ elsV Gs z)
  rg : RG s.g
  ab : AB s.g
  arg : ArgLt s.g.blocks s.g.re
  vlt : ∀ z q, q ∈ softV s.soft z ∨ q ∈ elsV Gs z → q < s.g.re
  vbo : ∀ z q, s.g.bo ≤ z → q ∉ softV s.soft z ∧ q ∉ elsV Gs z
  fit : ∀ e ∈ Gs, ∀ laz th, e.1 = CGoalL.next laz th → JFit s.g th
  key : SoftKey s.g.blocks s.soft

/-- **`DI` at a smaller stack**: the trees of `Gs'` within those of `Gs`, and its `%next` goals fit. -/
theorem DI.sub {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : DI Gs s)
    (hv : ∀ z r, r ∈ elsV Gs' z → r ∈ elsV Gs z)
    (hf : ∀ e ∈ Gs', ∀ laz th, e.1 = CGoalL.next laz th → JFit s.g th) : DI Gs' s where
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

/-- `DI.sub` element by element: each tree of `Gs'` within a tree of `Gs`. -/
theorem DI.subEl {Γ : Type} {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} (h : DI Gs s)
    (hv : ∀ e' ∈ Gs', ∀ z r, TW (elEs e') z r → ∃ e ∈ Gs, TW (elEs e) z r)
    (hf : ∀ e' ∈ Gs', ∀ laz th, e'.1 = CGoalL.next laz th → ∃ e ∈ Gs, ∃ laz0, e.1 = CGoalL.next laz0 th) : DI Gs' s :=
  h.sub (fun z r hr => by
      obtain ⟨e', he', hw⟩ := mem_elsV.mp hr
      exact mem_elsV.mpr (hv e' he' z r hw))
    fun e' he' laz th he => by
      obtain ⟨e, he, laz0, hg⟩ := hf e' he' laz th he
      exact h.fit e he laz0 th hg

/-- An element with no tree and no rider (a frame) adds nothing. -/
theorem elEs_done {Γ : Type} (γ : Γ) : elEs ((CGoalL.done, [], γ) : GEl S Γ) = [] := rfl

/-! ## The laws -/

/-- **`DI` meets the laws of a goal-indexed invariant** (`GFam`, seven): the order of the stack is not
read (`perm`); a rider of a `%next` goal and the goal's tree are read alike at its target (`swap`,
`shelve`: the bunt tree left on the goal has no register); a goal with no tree pushed again with no
rider adds nothing (`dup0`); a frame element `(%done, [], γ)` adds nothing, and the ghost is not read
(`enter`, `leave`, `reset`). -/
theorem gFam_DI {Γ : Type} : GFam (S := S) (Γ := Γ) (DI (Map := Map)) where
  perm s hp h := by
    refine h.subEl (fun e' he' z r hw => ⟨e', hp.symm.subset he', hw⟩) (fun e' he' laz th hg => ⟨e', hp.symm.subset he', laz, hg⟩)
  swap {a b th R γ Gs} s h := by
    refine h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz' th' hg => ?_)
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
    refine h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz' th' hg => ?_)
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
    refine h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz th hg => ?_)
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
    refine ⟨γ0, h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz th hg => ?_)⟩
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
    refine h.subEl (fun e' he' z r hw => ?_) (fun e' he' laz th hg => ?_)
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
#check @gFam_DI
#print axioms gFam_DI

end Raw
end SkaModel
end Formalization

import lemmas.Ska.MeanSafeOf
import lemmas.Ska.DownParVRun
import lemmas.Ska.RunTreeFrame

/-!
# `MeanTieAsk` as a goal-stack run invariant: the family, its laws and the neutral steps (track W28k)

W28j's `MeanTie` and `SrcOut` (`MeanSafeOf.lean`) are facts of the state where `+soft-done` starts;
`checks/Ska/MeanRunCheck.lean` executes them, with a clause on the trees in flight, before and after
every sub-run.  This file states them as a goal-stack invariant (`MI`, a second consumer of the
calculus of `RawInvCLKUStack.lean` beside `DI`).

* `MeanTie.mono` along `TieKeep` (op definitions and keys of `cond` grow); `TieKeep` and `TieGrow` live in
  `TieGrow.lean` (moved there by track C9f: `NC` carries `TieGrow`, `NC.tg`), **`tieKeep_insertHop`**
  (`+insert-hop` moves the body to a label with no block).
* `MeanTreeAt`: the tree clause at one entry `(k, l)` (`MeanSureAt` at `k` and `l.sure`): for a `%mean`
  entry `c` at `k` whose head is not `k` (after its `+soft-bond`), the sure need of `l` is bunt or has
  the root of `c.ned` at a PURE PATH with no looks (`SureRoot`, `PRoot`; track W28l, was "a register of
  the need": a cut of `+leap` may leave such a root in one part and the rest of the need in the other),
  or the root is in `reqRegsC c` or `OpDefd` (`MeanRunCheck` mode 8192, also at every `%6` before
  `+leap`; the bunt tree and the entries between `+soft-new` and `+soft-bond` exempt).
* Track W28l: `needCut_proot`, `sureRoot_lzS` (one node of `+lazy-leap`), `leapKeeps_mean`, `MI.top`,
  **`mi_leap`** (`hleap`, an instance of `allE_leap` of `RunTreeFrame.lean`).
* **`MI`**: `MeanTie []` at every `%mean` entry with a `req`, `SrcOut`, the tree clause at every
  entry of every element of the stack, `LabLt`, and the key of every moved entry below `bo`.
  **`MI.frame`** (the frame of every field: `TieKeep`, `bo` grows, each new entry old, bunt or at a
  fresh label), `MI.subEl`, **`gFam_MI`** (the seven laws), `mi_gen0`, **`mi_neutral`** (an `NC` step
  that is `TieGrow`), **`mi_new`** (`+soft-new`: no `req`, its head its key), **`mi_same`** (`hsame`
  of `kuStepsGS_of` at the class `NCR`), and two fields: **`mi_hop`**, **`mi_drop`**.

Not here (report W28k, section 7): the other fields of
`kuStepsGS_of`, and the finish (`+coerce-lazy` from `g2`, then `MeanTieAsk`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## What `MeanTie` reads of the state grows -/

/-- **`MeanTie` grows with the state** (at any final need). -/
theorem MeanTie.mono {fin : List Nat} {g g' : Comp.Gen Map} {c : SoftCall} (k : TieKeep g g') (h : MeanTie fin g c) :
    MeanTie fin g' c :=
  ⟨fun r hr => (h.1 r hr).imp_right (k.ops r), fun p hp => (h.2 p hp).imp (k.ops _) (Or.imp_left (k.cond _))⟩

/-- An op definition is at a block, so below `bo`. -/
theorem opDefd_lt {g : Comp.Gen Map} {r : Nat} (L : LabLt g) (h : OpDefd g.blocks r) :
    ∃ o i, o < g.bo ∧ DefSite g.blocks r (o, some i) := by
  obtain ⟨o, i, b, op, hb, hi, hd⟩ := h
  exact ⟨o, i, L o b hb, b, op, hb, hi, hd⟩

/-- **`+insert-hop` keeps what `MeanTie` reads** when its new label has no block: the body of `a`
moves to `o2`. -/
theorem tieKeep_insertHop {a o1 o2 : Nat} {g g' : Comp.Gen Map} {u : Unit} (h2 : HoonMap.get g.blocks o2 = Option.none)
    (e : insertHop a o1 o2 g = some (u, g')) : TieKeep g g' := by
  unfold insertHop at e
  split at e
  · cases e; exact TieKeep.refl g
  · obtain ⟨b0, hb0, e'⟩ := Option.bind_eq_some_iff.mp e
    split at e'
    · split at e'
      · cases e'
      · cases e'
        refine ⟨fun r hr => ?_, fun _ h => h⟩
        obtain ⟨k, i, b, op, hb, hi, hd⟩ := hr
        have hk2 : k ≠ o2 := fun h => by rw [h, h2] at hb; cases hb
        have ha2 : a ≠ o2 := fun h => by rw [h, h2] at hb0; cases hb0
        by_cases hk : k = a
        · subst hk
          rw [hb0] at hb; cases hb
          exact ⟨o2, i, ⟨[], b0.body, b0.fin⟩, op, by simp [HoonMap.get_put, Ne.symm ha2], hi, hd⟩
        · exact ⟨k, i, b, op, by simp [HoonMap.get_put, hk, hk2, hb], hi, hd⟩
    · cases e'

/-! ## The invariant -/

/-- **The root at a pure path of a need** (track W28l): `fromPath m a` with `m` rooted at `r` (`this r` or
`both r _ _`).  A cut of `+leap` leaves it whole in one part and nothing in the other (`needCut_proot`). -/
inductive PRoot : Need → Nat → Prop
  | this (r : Nat) : PRoot (Need.this r) r
  | both (r : Nat) (h t : Need) : PRoot (Need.both r h t) r
  | hd {p : Need} {r : Nat} : PRoot p r → PRoot (Need.pair p Need.none) r
  | tl {q : Need} {r : Nat} : PRoot q r → PRoot (Need.pair Need.none q) r

theorem PRoot.nmem {n : Need} {r : Nat} (h : PRoot n r) : NMem n r := by
  induction h with
  | this => exact rfl
  | both => exact Or.inl rfl
  | hd _ ih => exact Or.inl ih
  | tl _ ih => exact Or.inr ih

theorem PRoot.ne_none {n : Need} {r : Nat} (h : PRoot n r) : n ≠ Need.none := by
  cases h <;> exact fun e => by cases e

theorem proot_fromPath {m : Need} {r : Nat} (h : PRoot m r) : ∀ a, PRoot (fromPath m a) r := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a ≤ 1
    · rw [fromPath, dif_pos h1]; exact h
    · rw [fromPath_step m (by omega)]
      split
      · exact PRoot.hd (ih _ (mas_lt a (by omega)))
      · exact PRoot.tl (ih _ (mas_lt a (by omega)))

/-- **`+need-cut` of a need with the root at a pure path**: no cut, or the root's part whole and nothing
left, or nothing taken. -/
theorem needCut_proot {n : Need} {r : Nat} (h : PRoot n r) : ∀ {p : Nat} {cut : Option (Need × Need)},
    needCut p n = some cut → cut = Option.none ∨ (∃ don, cut = some (don, Need.none) ∧ PRoot don r) ∨
      cut = some (Need.none, n) := by
  induction h with
  | this x =>
    intro p cut e
    simp only [needCut] at e
    split at e <;> simp only [Option.some.injEq] at e <;> subst e
    · exact Or.inr (Or.inl ⟨_, rfl, PRoot.this x⟩)
    · exact Or.inl rfl
  | both x hh tt =>
    intro p cut e
    simp only [needCut] at e
    split at e <;> simp only [Option.some.injEq] at e <;> subst e
    · exact Or.inr (Or.inl ⟨_, rfl, PRoot.both x hh tt⟩)
    · exact Or.inl rfl
  | @hd q x hq ih =>
    intro p cut e
    simp only [needCut] at e
    split at e
    · simp only [Option.some.injEq] at e; subst e; exact Or.inr (Or.inl ⟨_, rfl, PRoot.hd hq⟩)
    split at e
    · cases e
    split at e
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp e
      rcases ih hk with rfl | ⟨d, rfl, hd⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨d, by simp [consNeed], hd⟩)
      · exact Or.inr (Or.inr (by simp [consNeed, hq.ne_none]))
    · split at e <;> simp only [Option.map_some, Option.some.injEq] at e <;> subst e <;>
        exact Or.inr (Or.inr (by simp [consNeed, hq.ne_none]))
  | @tl q x hq ih =>
    intro p cut e
    simp only [needCut] at e
    split at e
    · simp only [Option.some.injEq] at e; subst e; exact Or.inr (Or.inl ⟨_, rfl, PRoot.tl hq⟩)
    split at e
    · cases e
    split at e
    · split at e <;> simp only [Option.map_some, Option.some.injEq] at e <;> subst e <;>
        exact Or.inr (Or.inr (by simp [consNeed, hq.ne_none]))
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp e
      rcases ih hk with rfl | ⟨d, rfl, hd⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨d, by simp [consNeed], hd⟩)
      · exact Or.inr (Or.inr (by simp [consNeed, hq.ne_none]))

/-- **The sure need at an entry keeps the root of a `%mean` entry** (track W28l): bunt, or the root at a
pure path of its need with no looks. -/
def SureRoot (sur : Sure S) (r : Nat) : Prop :=
  sur = Sure.bunt ∨ (PRoot sur.ned r ∧ HoonSet.toList sur.lok = [])

theorem toList_empty : HoonSet.toList (HoonSet.empty : S) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr HoonSet.mem_empty

theorem leapLok_nil {p s : Nat} {lok : S} (h : HoonSet.toList lok = []) :
    leapLok p s lok = some (HoonSet.empty, HoonSet.empty) := by
  unfold leapLok; rw [h]; rfl

/-- **One node of `+lazy-leap` keeps `SureRoot`**: both parts of the cut. -/
theorem sureRoot_lzS {p s r : Nat} {sur sb sr : Sure S} {cut : Option (Need × Need)} (hc : needCut p sur.ned = some cut)
    (hs : lzS p s sur cut = some (sb, sr)) (h : SureRoot sur r) : SureRoot sb r ∧ SureRoot sr r := by
  have hl : HoonSet.toList sur.lok = [] := by
    rcases h with rfl | h
    · exact toList_empty
    · exact h.2
  cases cut with
  | none =>
    simp only [lzS, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨Or.inl rfl, h⟩
  | some dr =>
    obtain ⟨don, rec⟩ := dr
    simp only [lzS, leapLok_nil hl, Option.bind_some] at hs
    obtain ⟨nf, ef, hs⟩ := Option.map_eq_some_iff.mp hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hcases : (don = Need.none ∧ rec = Need.none) ∨ (PRoot don r ∧ rec = Need.none) ∨
        (don = Need.none ∧ PRoot rec r) := by
      rcases h with rfl | h
      · simp only [Sure.bunt, needCut] at hc
        split at hc <;> simp only [Option.some.injEq, Prod.mk.injEq] at hc <;> exact Or.inl ⟨hc.1.symm, hc.2.symm⟩
      · rcases needCut_proot h.1 hc with h1 | ⟨d, h1, h2⟩ | h1
        · cases h1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact Or.inr (Or.inl ⟨h2, rfl⟩)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact Or.inr (Or.inr ⟨rfl, h.1⟩)
    rcases hcases with ⟨rfl, rfl⟩ | ⟨hd, rfl⟩ | ⟨rfl, hr⟩
    · simp only [needFrom, if_pos] at ef
      cases ef
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · unfold needFrom at ef
      rw [if_neg hd.ne_none] at ef
      split at ef
      · cases ef
      · cases ef
        exact ⟨Or.inr ⟨proot_fromPath hd s, toList_empty⟩, Or.inl rfl⟩
    · simp only [needFrom, if_pos] at ef
      cases ef
      exact ⟨Or.inl rfl, Or.inr ⟨hr, toList_empty⟩⟩

/-- **The tree clause at one label and sure need** (tracks W28k, W28l; `MeanRunCheck`'s mode 8192): for a
`%mean` entry `c` keyed at `k` whose head is not `k` (after its `+soft-bond`), the root of `c.ned` is kept
by the sure need (`SureRoot`: bunt, or at a pure path with no looks; no ask is made at a bunt sure), or
is in a need of `c.req` (not as the source) or an op defines it. -/
def MeanSureAt (g : Comp.Gen Map) (sf : Map SoftCall) (k : Nat) (sur : Sure S) : Prop :=
  ∀ c, HoonMap.get sf k = some c → c.kin = 2 → c.head ≠ k → ∀ r, NRoot c.ned r →
    SureRoot sur r ∨ r ∈ reqRegsC c ∨ OpDefd g.blocks r

/-- **The tree clause at one entry** `(k, l)`: `MeanSureAt` at its label and sure need. -/
def MeanTreeAt (g : Comp.Gen Map) (sf : Map SoftCall) (p : Nat × Lazy S) : Prop := MeanSureAt g sf p.1 p.2.sure

/-- **`+lazy-leap` keeps the tree clause at every node** (`RunTreeFrame.lean`'s `LeapKeeps`). -/
theorem leapKeeps_mean {p s : Nat} {g : Comp.Gen Map} {sf : Map SoftCall} : LeapKeeps p s (MeanSureAt (S := S) g sf) := by
  intro o sur cut sb sr hc hs hQ
  constructor <;> intro c hc' hk hh r hr <;> rcases hQ c hc' hk hh r hr with h | h
  · exact Or.inl (sureRoot_lzS hc hs h).1
  · exact Or.inr h
  · exact Or.inl (sureRoot_lzS hc hs h).2
  · exact Or.inr h

/-- **The `%mean` run invariant over a goal stack** (track W28k): W28j's state part (`MeanTie []` at every
`%mean` entry with a `req`, `SrcOut`), the tree clause at every entry of every element of the stack,
every block below `bo` (what `TieGrow` reads), and every moved entry's key below `bo` (an entry at a
fresh label is new to the tree clause).  The ghost is not read. -/
structure MI {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  tie : ∀ o c, HoonMap.get s.soft o = some c → c.kin = 2 → c.req ≠ [] → MeanTie [] s.g c
  out : SrcOut s.soft
  tree : ∀ e ∈ Gs, ∀ p ∈ elEs e, MeanTreeAt s.g s.soft p
  lab : LabLt s.g
  /-- An entry whose head is not its key (moved by `+soft-bond` to an emitted label) is below `bo`. -/
  klt : ∀ k c, HoonMap.get s.soft k = some c → c.head ≠ k → k < s.g.bo

/-- **`MI` after a step of the state and the stack** (the frame of every field): what `MeanTie` reads
grows (`TieKeep`), `bo` grows, and every entry of the new stack is an entry of the old one, bunt, or at
a label from the old `bo` on (no moved entry is keyed there). -/
theorem MI.frame {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} {g' : Comp.Gen Map}
    (h : MI Gs s) (hk : TieKeep s.g g') (hl : LabLt g') (hbo : s.g.bo ≤ g'.bo)
    (hv : ∀ e' ∈ Gs', ∀ p ∈ elEs e', (∃ e ∈ Gs, p ∈ elEs e) ∨ p.2.sure = Sure.bunt ∨ s.g.bo ≤ p.1) :
    MI Gs' ⟨g', s.soft⟩ where
  tie o c hc hq hr := (h.tie o c hc hq hr).mono hk
  out := h.out
  tree e' he' p hp c hc hkin hh r hr := by
    rcases hv e' he' p hp with ⟨e, he, hp'⟩ | hb | hf
    · exact (h.tree e he p hp' c hc hkin hh r hr).imp_right (Or.imp_right (hk.ops r))
    · exact Or.inl (Or.inl hb)
    · exact absurd (h.klt _ c hc hh) (Nat.not_lt.mpr hf)
  lab := hl
  klt k c hc hh := Nat.lt_of_lt_of_le (h.klt k c hc hh) hbo

/-- **`MI` at another stack**: every entry of its trees is an entry of a tree of `Gs`, or bunt. -/
theorem MI.subEl {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : MI Gs s)
    (hv : ∀ e' ∈ Gs', ∀ p ∈ elEs e', (∃ e ∈ Gs, p ∈ elEs e) ∨ p.2.sure = Sure.bunt) : MI Gs' s :=
  h.frame (TieKeep.refl _) h.lab (Nat.le_refl _) fun e' he' p hp => (hv e' he' p hp).imp_right Or.inl

/-- **`MI` at a new top element, at one state**: the tree clause at every entry of its trees. -/
theorem MI.top {Γ : Type} {e e' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : MI (e :: Gs) s)
    (h : AllE (MeanSureAt s.g s.soft) (elEs e')) : MI (e' :: Gs) s where
  tie := D.tie
  out := D.out
  tree x hx p hp := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h p hp
    · exact D.tree x (List.mem_cons_of_mem _ hx) p hp
  lab := D.lab
  klt := D.klt

/-- The entries of a `%next` element: the goal's tree and each rider's, at the target. -/
theorem elEs_next {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) :
    elEs ((CGoalL.next laz th, R, γ) : GEl S Γ) = treeEs laz th.there ++ R.flatMap fun r => treeEs r th.there := rfl

/-- The bunt tree's entries are bunt. -/
theorem treeEs_bunt {t : Nat} {p : Nat × Lazy S} (h : p ∈ treeEs (ofSure (Sure.bunt : Sure S)) t) :
    p.2.sure = Sure.bunt := by
  simp only [treeEs, entries_ofSure, List.mem_singleton] at h
  subst h; rfl

/-- **`MI` meets the laws of a goal-indexed invariant** (`GFam`, seven): the stack is read as the
collection of its entries (`perm`, `swap`: a rider and the goal's tree alike at the target); the goal
`shelve` leaves is bunt; `dup0` pushes a goal with no tree; frames add nothing; the ghost is not read. -/
theorem gFam_MI {Γ : Type} : GFam (S := S) (Γ := Γ) (MI (Map := Map)) where
  perm s hp h := h.subEl fun e' he' p hp' => Or.inl ⟨e', hp.symm.subset he', hp'⟩
  swap {a b th R γ Gs} s h := by
    refine h.subEl fun e' he' p hp => Or.inl ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      simp only [elEs_next, List.flatMap_cons, List.mem_append] at hp ⊢
      rcases hp with hp | hp | hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp)
    · exact ⟨e', List.mem_cons_of_mem _ he', hp⟩
  shelve {a th R γ Gs} s h := by
    refine h.subEl fun e' he' p hp => ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · simp only [elEs_next, List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp | hp
      · exact Or.inr (treeEs_bunt hp)
      · exact Or.inl ⟨_, List.mem_cons_self .., by rw [elEs_next]; exact List.mem_append_left _ hp⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., by rw [elEs_next]; exact List.mem_append_right _ hp⟩
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', hp⟩
  dup0 {G R γ Gs} s hG h := by
    refine h.subEl fun e' he' p hp => Or.inl ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · cases G with
      | next laz th => exact absurd rfl (hG laz th)
      | pick y n => simp [elEs, gTree] at hp
      | done => simp [elEs, gTree] at hp
    · exact ⟨e', he', hp⟩
  enter {g R γ0 Gs} s h := by
    refine ⟨γ0, h.subEl fun e' he' p hp => Or.inl ?_⟩
    simp only [List.mem_cons] at he'
    rcases he' with rfl | rfl | he'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · simp [elEs_done] at hp
    · exact ⟨e', List.mem_cons_of_mem _ he', hp⟩
  leave {x R γ γ0 Gs} s h := by
    refine h.subEl fun e' he' p hp => Or.inl ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), hp⟩
  reset {g R γ Gs} s h := ⟨γ, h⟩

/-- **`MI` where the run starts**: no block, the empty soft map, the goal `%done` with no rider. -/
theorem mi_gen0 {Γ : Type} (γ : Γ) :
    MI (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) where
  tie := fun o c hc => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc
  out := fun k c hc => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc
  tree := fun e he p hp => by
    simp only [List.mem_singleton] at he; subst he
    simp [elEs, gTree] at hp
  lab := fun k b hb => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  klt := fun k c hc => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc

/-- **A neutral step that keeps what `MeanTie` reads keeps `MI`** at any stack: the soft map and the
stack are the same, `TieKeep`, `FreshNJ` keeps `LabLt`. -/
theorem mi_neutral {Γ : Type} {Gs : List (GEl S Γ)} {α : Type} {m : CM Map α} (hm : FreshNJ m) (ho : TieGrow m)
    {s : GenSf Map} {x : α} {g' : Comp.Gen Map} (e : m s.g = some (x, g')) (D : MI Gs s) : MI Gs ⟨g', s.soft⟩ :=
  have F := hm s.g x g' D.lab e
  D.frame (ho s.g x g' D.lab e) F.2.1 F.1 fun e' he' p hp => Or.inl ⟨e', he', hp⟩

/-- **`+soft-new` keeps `MI`**: the new entry has no `req` and its head is its key. -/
theorem mi_new {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {o : Nat} {c : SoftCall} (hc : c.req = [])
    (hh : c.head = o) (D : MI Gs s) : MI Gs ⟨s.g, HoonMap.put s.soft o c⟩ where
  tie k c' hk := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk; exact fun _ hq => absurd hc hq
    · exact D.tie k c' hk
  out k c' hk := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk; rw [hc]; exact fun q hq => by cases hq
    · exact D.out k c' hk
  tree e he p hp c' hk := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · rename_i e1; cases hk; exact fun _ hh' => absurd (hh.trans e1.symm) hh'
    · exact D.tree e he p hp c' hk
  lab := D.lab
  klt k c' hk := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · rename_i e1; cases hk; exact fun hh' => absurd (hh.trans e1.symm) hh'
    · exact D.klt k c' hk

/-- **`hsame` of `kuStepsGS_of` at `MI`**, at the class `NCR` of the goal-stack run (`NC` carries `TieGrow`
since track C9f, `NC.tg`) and flag `False` (`+forl`, `+soft-ask` and the move of `+soft-bond` are asked at
the stack-level fields). -/
theorem mi_same {Γ : Type} (Gs : List (GEl S Γ)) :
    KUStepsIS S Map (MI (Map := Map) Gs) (fun _ => []) (fun _ m => NCR m) False where
  neutral := fun hm hr s x s' p e D _ => by
    unfold liftS at e
    obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
    cases h'
    exact mi_neutral hm.1.fnj hm.1.tg e' D
  forl := False.elim
  ask := False.elim
  new := fun _ _ _ hc hh D => mi_new hc hh D
  move := False.elim
  pot := softPot_nil

/-! ## Two fields of `kuStepsGS_of` -/

/-- **`hhop` at `MI`**: a hop block to the top's target retargets its tree to the new label, which is
`bo` before the step (no moved entry is keyed there); the entries below the root are the old ones. -/
theorem mi_hop {Γ : Type} (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hb : b.par = []) (hj : ∀ j ∈ getJmps b.fin, NoA j) (hf : b.fin = Termin.hop th) (s : GenSf Map) (o : Nat)
    (s' : GenSf Map) (e : liftS (emit b : CM Map Nat) s = some (o, s')) (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) :
    MI ((CGoalL.next laz (jmp0 o), R, γ) :: Gs) s' := by
  unfold liftS at e
  obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
  cases h'
  obtain ⟨rfl, -⟩ := emit_lab e'
  obtain ⟨hbo, hl, -, -⟩ := FreshNJ.emit' hj s.g _ g' D.lab e'
  refine D.frame (tieGrow_emit b s.g _ g' D.lab e') hl hbo fun e1 he1 p hp => ?_
  rcases List.mem_cons.mp he1 with rfl | he1
  · rw [elEs_next] at hp
    simp only [List.mem_append, treeEs, List.mem_cons, List.mem_flatMap] at hp
    rcases hp with (rfl | hp) | ⟨r, hr, rfl | hp⟩
    · exact Or.inr (Or.inr (Nat.le_refl _))
    · exact Or.inl ⟨_, List.mem_cons_self .., by
        rw [elEs_next]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)⟩
    · exact Or.inr (Or.inr (Nat.le_refl _))
    · exact Or.inl ⟨_, List.mem_cons_self .., by
        rw [elEs_next]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_of_mem _ hp⟩)⟩
  · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩

/-- **`hdrop` at `MI`**: the top's tree is replaced by the bunt tree; the riders stay at the target. -/
theorem mi_drop {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (hn : noneEquivalentL laz = true) (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) :
    MI ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s :=
  D.subEl fun e1 he1 p hp => by
    rcases List.mem_cons.mp he1 with rfl | he1
    · rw [elEs_next, List.mem_append] at hp
      rcases hp with hp | hp
      · exact Or.inr (treeEs_bunt hp)
      · exact Or.inl ⟨_, List.mem_cons_self .., by rw [elEs_next]; exact List.mem_append_right _ hp⟩
    · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩

/-! ## `+leap` (track W28l) -/

/-- **`hleap` of `kuStepsGS_of` at `MI`** (a law): the rest and the parts, rooted at the target, meet the
tree clause where the goal's tree does (`allE_leap` of `RunTreeFrame.lean` at `MeanSureAt`, kept by every
node: `leapKeeps_mean`); the old riders are kept. -/
theorem mi_leap {Γ : Type} (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (h : leap laz q r = some (some (rest, bys)))
    (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) : MI ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s := by
  have T : AllE (MeanSureAt s.g s.soft) (fEs (laz :: R) th.there) := by
    rw [← elEs_nextF laz th R γ]; exact fun p hp => D.tree _ (List.mem_cons_self ..) p hp
  rw [fEs, List.flatMap_cons, AllE.append] at T
  have A := allE_leap (fun _ _ => leapKeeps_mean) (fun c _ _ _ r _ => Or.inl (Or.inl rfl)) h T.1
  refine MI.top D ?_
  rw [elEs_nextF, ← List.cons_append, fEs, List.flatMap_append, AllE.append]
  exact ⟨A, T.2⟩

/-! ## A wrapped root: `+lazy-bound`, `+past-if`, `+past` (track W28l) -/

/-- **A wrapped root at `MI`** (`di_nextStep`'s counterpart for `+lazy-bound`, `+past-if`, `+past`): an `NC`
step to a new `%next` top at the fresh hop `o` (`bo` before the step) whose tree has `wrapEs`'s shape;
the riders move to `o`.  Every new entry is old or at `o`, where no moved entry is keyed (`klt`). -/
theorem mi_wrap {Γ : Type} {laz laz' : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {α : Type}
    {m : CM Map α} (hm : NC m) {s : GenSf Map} {x : α} {g' : Comp.Gen Map} (e : m s.g = some (x, g'))
    (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) {o : Nat} (ho : o = s.g.bo)
    (hw : ∀ y ∈ treeEs laz' o, (y.1 = o ∧ (y.2.sure = laz.sure ∨ y.2.sure = Sure.bunt)) ∨ y ∈ entries laz) :
    MI ((CGoalL.next laz' (jmp0 o), R, γ) :: Gs) ⟨g', s.soft⟩ := by
  have F := hm.fnj s.g x g' D.lab e
  have old : ∀ l ∈ laz :: R, ∀ y ∈ entries l, ∃ e ∈ (CGoalL.next laz th, R, γ) :: Gs, y ∈ elEs e := fun l hl y hy =>
    ⟨_, List.mem_cons_self .., by rw [elEs_nextF, fEs]; exact List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ hy⟩⟩
  refine D.frame (hm.tg s.g x g' D.lab e) F.2.1 F.1 fun e1 he1 p hp => ?_
  rcases List.mem_cons.mp he1 with rfl | he1
  · rw [elEs_nextF, fEs] at hp
    obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hl with rfl | hl
    · rcases hw p hpl with ⟨h1, -⟩ | h2
      · exact Or.inr (Or.inr (by rw [h1, ho]; exact Nat.le_refl _))
      · exact Or.inl (old _ (List.mem_cons_self ..) p h2)
    · rw [treeEs, List.mem_cons] at hpl
      rcases hpl with rfl | hpe
      · exact Or.inr (Or.inr (by rw [ho]; exact Nat.le_refl _))
      · exact Or.inl (old l (List.mem_cons_of_mem _ hl) p hpe)
  · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩

/-- **`hlazyBound` of `kuStepsGS_of` at `MI`** (`mi_wrap`, the shape `wrapEs` as at `DI`). -/
theorem mi_lazyBound {Γ : Type} (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (Comp.lazyBound nex region) s = some (x, s')) (D : MI ((nex.goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz)) : MI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  unfold Comp.lazyBound at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨u, g2, e2, e0⟩ := bind_some e0
  have ho : o = s.g.bo := by rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1; exact e1.1.symm
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact mi_wrap (laz := nex.laz) (th := nex.th) (nc_lazyBound nex region hn) e' D ho
      (wrapEs rfl fun y hy => by simpa [bondEntries, forkEntries] using hy)
  · rename_i hne; exact absurd hn hne

/-- **`hpastIf` of `kuStepsGS_of` at `MI`**: the goal kept, or `mi_wrap` at `pastIf_wrapEs`. -/
theorem mi_pastIf {Γ : Type} (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (hL : LL nex.laz s.g) (e : liftS (pastIfL snd nex nom region) s = some (x, s')) (D : MI ((nex.goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz)) : MI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  unfold pastIfL at e0
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact D
  · obtain ⟨o, g1, e1, e0⟩ := bind_some e0
    obtain ⟨u, g2, e2, e0⟩ := bind_some e0
    have ho : o = s.g.bo := by rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1; exact e1.1.symm
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact mi_wrap (laz := nex.laz) (th := nex.th) (nc_pastIfL snd nex nom region hn) e' D ho (pastIf_wrapEs nex.laz o)

/-- **`hpast` of `kuStepsGS_of` at `MI`**: the goal kept, or `mi_wrap` at `past_wrapEs`. -/
theorem mi_past {Γ : Type} (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (hL : LL nex.laz s.g) (e : liftS (pastL cod nex nom region) s = some (x, s')) (D : MI ((nex.goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz)) : MI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  unfold pastL at e0
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact D
  · cases hh : hinted cod nom with
    | none => simp [hh] at e0
    | some b =>
    cases b with
    | false =>
      simp only [hh, pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact D
    | true =>
      simp only [hh] at e0
      obtain ⟨o, g1, e1, e0⟩ := bind_some e0
      obtain ⟨u, g2, e2, e0⟩ := bind_some e0
      have ho : o = s.g.bo := by rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1; exact e1.1.symm
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact mi_wrap (laz := nex.laz) (th := nex.th) (nc_pastL cod nex nom region hn) e' D ho (past_wrapEs nex.laz o)

/-! ## `+past-fork` (track W28l; a law: the state is kept) -/

/-- **`hpastFork` of `kuStepsGS_of` at `MI`**: the rider keeps its sure need at the goal's targets, and
its entries are old or bunt (`pastFork_entries`, shared with `di_pastFork`). -/
theorem mi_pastFork {Γ : Type} (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S) (R : List (Lazy S))
    (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S) (s' : GenSf Map)
    (e : liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s')) (D : MI ((G, laz :: R, γ) :: Gs) s) :
    MI ((G, x :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold liftO at e'
  obtain ⟨y, hy, e2⟩ := Option.map_eq_some_iff.mp e'
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨hs, he⟩ := pastFork_entries hy
  have hold : ∀ q ∈ gTree G ++ (riderEs G laz ++ R.flatMap (riderEs G)), MeanSureAt s.g s.soft q.1 q.2.sure :=
    fun q hq => D.tree _ (List.mem_cons_self ..) q (by unfold elEs; rw [List.flatMap_cons]; exact hq)
  refine MI.top D fun p hp => ?_
  unfold elEs at hp
  rw [List.flatMap_cons] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hold p (List.mem_append_left _ hp)
  rcases List.mem_append.mp hp with hp | hp
  · rw [riderEs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩ | hp
    · have h := hold (t, laz) (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))
      show MeanSureAt s.g s.soft t y.sure
      rw [hs]; exact h
    · rcases he p hp with h | h
      · exact hold p (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h)))
      · exact fun c _ _ _ r _ => Or.inl (Or.inl h)
  · exact hold p (List.mem_append_right _ (List.mem_append_right _ hp))

#check @mi_pastFork
#print axioms mi_pastFork
#check @mi_wrap
#check @mi_lazyBound
#check @mi_pastIf
#check @mi_past
#print axioms mi_past
#check @PRoot
#check @PRoot.nmem
#check @proot_fromPath
#check @needCut_proot
#check @SureRoot
#check @sureRoot_lzS
#check @MeanSureAt
#check @leapKeeps_mean
#check @MI.top
#check @mi_leap
#print axioms mi_leap
#check @MeanTie.mono
#check @opDefd_lt
#check @tieKeep_insertHop
#check @MeanTreeAt
#check @MI
#check @MI.frame
#check @MI.subEl
#check @mi_hop
#check @mi_drop
#check @elEs_next
#check @treeEs_bunt
#check @gFam_MI
#check @mi_gen0
#check @mi_neutral
#check @mi_new
#check @mi_same
#print axioms gFam_MI
#print axioms mi_same
#print axioms tieKeep_insertHop

end Raw
end SkaModel
end Formalization

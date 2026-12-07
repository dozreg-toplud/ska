import lemmas.Ska.MeanSafeOf
import lemmas.Ska.DownParVRun

/-!
# `MeanTieAsk` as a goal-stack run invariant: the family, its laws and the neutral steps (track W28k)

W28j's `MeanTie` and `SrcOut` (`MeanSafeOf.lean`) are facts of the state where `+soft-done` starts;
`checks/Ska/MeanRunCheck.lean` executes them, with a clause on the trees in flight, before and after
every sub-run.  This file states them as a goal-stack invariant (`MI`, a second consumer of the
calculus of `RawInvCLKUStack.lean` beside `DI`).

* `TieKeep g g'` (op definitions and keys of `cond` grow; `MeanTie.mono`) and `TieGrow m` (a step
  meets it from a state whose blocks are below `bo`, `LabLt`, as `FreshNJ`): `TieGrow.ofSame`,
  `.pure'`, `.bind'`, `tieGrow_oo`, `tieGrow_proxy`, **`tieGrow_emit`**, **`tieGrow_addOps`** (the ops
  move up by the prepended ones), **`tieKeep_insertHop`** (`+insert-hop` moves the body to a label with
  no block).  `NCR` does not give it: `FreshNJ` keeps the parameters and the end of an old block, not
  its body, and nothing of `cond`.
* `MeanTreeAt`: the tree clause at one entry `(k, l)`: for a `%mean` entry `c` at `k` whose head is
  not `k` (after its `+soft-bond`), the sure need of `l` is bunt or has the root of `c.ned`, or the
  root is in `reqRegsC c` or `OpDefd` (`MeanRunCheck` mode 1024, with the bunt tree and the entries
  between `+soft-new` and `+soft-bond` exempt).
* **`MI`**: `MeanTie []` at every `%mean` entry with a `req`, `SrcOut`, the tree clause at every
  entry of every element of the stack, `LabLt`, and the key of every moved entry below `bo`.
  **`MI.frame`** (the frame of every field: `TieKeep`, `bo` grows, each new entry old, bunt or at a
  fresh label), `MI.subEl`, **`gFam_MI`** (the seven laws), `mi_gen0`, **`mi_neutral`** (an `NC` step
  that is `TieGrow`), **`mi_new`** (`+soft-new`: no `req`, its head its key), **`mi_same`** (`hsame`
  of `kuStepsGS_of` at the class `NCR ∧ TieGrow`), and two fields: **`mi_hop`**, **`mi_drop`**.

Not here (report W28k, section 7): `NC` carrying `TieGrow` (C9e), the other fields of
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

/-- **What `MeanTie` reads of the state grows** (track W28k): every op definition stays one (at
another label or index), every key of `cond` stays a key. -/
structure TieKeep (g g' : Comp.Gen Map) : Prop where
  ops : ∀ r, OpDefd g.blocks r → OpDefd g'.blocks r
  cond : ∀ r, (HoonMap.get g.cond r).isSome = true → (HoonMap.get g'.cond r).isSome = true

theorem TieKeep.refl (g : Comp.Gen Map) : TieKeep g g := ⟨fun _ h => h, fun _ h => h⟩

theorem TieKeep.trans {g0 g1 g2 : Comp.Gen Map} (a : TieKeep g0 g1) (b : TieKeep g1 g2) : TieKeep g0 g2 :=
  ⟨fun r h => b.ops r (a.ops r h), fun r h => b.cond r (a.cond r h)⟩

/-- **`MeanTie` grows with the state** (at any final need). -/
theorem MeanTie.mono {fin : List Nat} {g g' : Comp.Gen Map} {c : SoftCall} (k : TieKeep g g') (h : MeanTie fin g c) :
    MeanTie fin g' c :=
  ⟨fun r hr => (h.1 r hr).imp_right (k.ops r), fun p hp => (h.2 p hp).imp (k.ops _) (Or.imp_left (k.cond _))⟩

/-- **A step that keeps what `MeanTie` reads** (track W28k), from a state whose blocks are below `bo`
(`LabLt`, as `FreshNJ`). -/
def TieGrow {α : Type} (m : CM Map α) : Prop :=
  ∀ g x g', LabLt g → m g = some (x, g') → TieKeep g g'

theorem TieGrow.ofSame {α : Type} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g'.blocks = g.blocks ∧ g'.cond = g.cond) : TieGrow m :=
  fun g x g' _ e => by
    obtain ⟨h1, h2⟩ := h g x g' e
    exact ⟨fun r hr => by rw [h1]; exact hr, fun r hr => by rw [h2]; exact hr⟩

theorem TieGrow.pure' {α : Type} (a : α) : TieGrow (pure a : CM Map α) :=
  TieGrow.ofSame fun g x g' e => by cases e; exact ⟨rfl, rfl⟩

theorem TieGrow.bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : TieGrow m) (hl : FreshNJ m)
    (hf : ∀ a, TieGrow (f a)) : TieGrow (m >>= f) := by
  intro g x g' L e
  simp only [bind, StateT.bind] at e
  obtain ⟨⟨a, g1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  exact (hm g a g1 L e1).trans (hf a g1 x g' (hl g a g1 L e1).2.1 e2)

theorem tieGrow_oo : TieGrow (oo : CM Map Nat) := TieGrow.ofSame fun g x g' e => by cases e; exact ⟨rfl, rfl⟩

/-- **`+proxy` keeps what `MeanTie` reads**: a new key of `cond`. -/
theorem tieGrow_proxy (r o : Nat) : TieGrow (proxy r o : CM Map Nat) := by
  intro g x g' _ e
  unfold proxy at e
  simp only at e
  split at e
  · cases e; exact ⟨fun _ h => h, fun _ h => h⟩
  · obtain ⟨tag, -, e'⟩ := Option.map_eq_some_iff.mp e
    cases e'
    refine ⟨fun _ h => h, fun y hy => ?_⟩
    simp only [HoonMap.get_put]
    split
    · rfl
    · exact hy

/-- An op definition is at a block, so below `bo`. -/
theorem opDefd_lt {g : Comp.Gen Map} {r : Nat} (L : LabLt g) (h : OpDefd g.blocks r) :
    ∃ o i, o < g.bo ∧ DefSite g.blocks r (o, some i) := by
  obtain ⟨o, i, b, op, hb, hi, hd⟩ := h
  exact ⟨o, i, L o b hb, b, op, hb, hi, hd⟩

/-- **`+emit` keeps what `MeanTie` reads**: it writes at `bo`, where no block is. -/
theorem tieGrow_emit (b : Blob) : TieGrow (emit b : CM Map Nat) := by
  intro g x g' L e
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨o, i, ho, b0, op, hb, hi, hd⟩ := opDefd_lt L hr
    exact ⟨o, i, b0, op, by rw [emit_get e ho]; exact hb, hi, hd⟩
  · obtain ⟨-, rfl⟩ := emit_lab e
    exact hr

/-- **`+add-ops` keeps what `MeanTie` reads**: the ops of its block move up by the prepended ones. -/
theorem tieGrow_addOps (o : Nat) (A : List Pole) : TieGrow (addOps o A : CM Map Unit) := by
  intro g x g' _ e
  unfold addOps at e
  split at e
  · cases e; exact TieKeep.refl g
  · obtain ⟨b0, hb0, e'⟩ := Option.map_eq_some_iff.mp e
    cases e'
    refine ⟨fun r hr => ?_, fun _ h => h⟩
    obtain ⟨k, i, b, op, hb, hi, hd⟩ := hr
    by_cases hk : k = o
    · subst hk
      rw [hb0] at hb; cases hb
      refine ⟨k, A.length + i, { b0 with body := A ++ b0.body }, op, by simp [HoonMap.get_put], ?_, hd⟩
      rw [List.getElem?_append_right (by omega)]
      simpa using hi
    · exact ⟨k, i, b, op, by simp [HoonMap.get_put, hk, hb], hi, hd⟩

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

/-- **The tree clause at one entry** `(k, l)` (track W28k; `MeanRunCheck`'s mode 1024): for a `%mean`
entry `c` keyed at `k` whose head is not its key (after its `+soft-bond`), the sure need of `l` is bunt
(no ask is made at it) or has the root of `c.ned`, or the root is in a need of `c.req` (not as the
source) or an op defines it. -/
def MeanTreeAt (g : Comp.Gen Map) (sf : Map SoftCall) (p : Nat × Lazy S) : Prop :=
  ∀ c, HoonMap.get sf p.1 = some c → c.kin = 2 → c.head ≠ p.1 → p.2.sure = Sure.bunt ∨
    ∀ r, NRoot c.ned r → NMem p.2.sure.ned r ∨ r ∈ reqRegsC c ∨ OpDefd g.blocks r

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
  tree e' he' p hp c hc hkin hh := by
    rcases hv e' he' p hp with ⟨e, he, hp'⟩ | hb | hf
    · exact (h.tree e he p hp' c hc hkin hh).imp_right fun f r hr => (f r hr).imp_right (Or.imp_right (hk.ops r))
    · exact Or.inl hb
    · exact absurd (h.klt _ c hc hh) (Nat.not_lt.mpr hf)
  lab := hl
  klt k c hc hh := Nat.lt_of_lt_of_le (h.klt k c hc hh) hbo

/-- **`MI` at another stack**: every entry of its trees is an entry of a tree of `Gs`, or bunt. -/
theorem MI.subEl {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : MI Gs s)
    (hv : ∀ e' ∈ Gs', ∀ p ∈ elEs e', (∃ e ∈ Gs, p ∈ elEs e) ∨ p.2.sure = Sure.bunt) : MI Gs' s :=
  h.frame (TieKeep.refl _) h.lab (Nat.le_refl _) fun e' he' p hp => (hv e' he' p hp).imp_right Or.inl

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

/-- **`hsame` of `kuStepsGS_of` at `MI`**, at the class `NCR ∧ TieGrow` (the class of the goal-stack run
is `NCR`: `kuStepsGS_of` takes this bundle once `NC` carries `TieGrow`, `KUStepsIS.weak`) and flag
`False` (`+forl`, `+soft-ask` and the move of `+soft-bond` are asked at the stack-level fields). -/
theorem mi_same {Γ : Type} (Gs : List (GEl S Γ)) :
    KUStepsIS S Map (MI (Map := Map) Gs) (fun _ => []) (fun _ m => NCR m ∧ TieGrow m) False where
  neutral := fun hm hr s x s' p e D _ => by
    unfold liftS at e
    obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
    cases h'
    exact mi_neutral hm.1.1.fnj hm.2 e' D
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

#check @TieKeep
#check @TieKeep.refl
#check @TieKeep.trans
#check @MeanTie.mono
#check @TieGrow
#check @TieGrow.ofSame
#check @TieGrow.pure'
#check @TieGrow.bind'
#check @tieGrow_oo
#check @tieGrow_proxy
#check @opDefd_lt
#check @tieGrow_emit
#check @tieGrow_addOps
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

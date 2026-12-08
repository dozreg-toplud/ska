import lemmas.Ska.DFEndKern
import lemmas.Ska.DFEndBare
import lemmas.Ska.DownParVSoftStep

/-!
# The reach clause of the def-first family (track DF6)

The clause the fields `kerf`, `collapse`, `lazyShut` of `DFStepOpen` (`Ska/DFEndRun.lean`) need, as a predicate of its
own over LABELS only (`DFReach`), beside `DFG ∧ DFSide ∧ DFBare`.  In the compiler's terms (confirmed by its author as
the intended design, at the entry and return of every call of the compile function and after each helper as a whole;
not inside `+fork`):

  "From the target of one live goal, a lazy block of another goal is reached only through the join block of a `%6`
  whose branches are still being compiled."

A live goal is an unmarked element (`UnM`); a `%6` whose branches are still being compiled is a pending element
(`PendE`, marked `%next`); the lazy blocks of an element are the NON-ROOT entries of its trees (`elEnt`: the goal's
`entries` and the riders'); the root of a tree is at the element's target.

* `KlE e k`: `k` is the label of a lazy block of `e`; `KlH sf e k`: or the head of a soft entry keyed at one (where
  `+soft-ask`'s pair is read, `HeadC`); `PendT Gs y`: `y` is the target of a pending element.
* **`DFReach Gs s`**:
  - `ent`: the lazy blocks are below `bo`;
  - `r` (R): from no target of an unmarked element is a lazy block (or its head) of ANY element `e` reached by a path
    that avoids the pending targets and the targets of `e`;
  - `t` (T): at two positions, both unmarked: if `e` has a lazy block, no target of the other reaches a target of `e`
    avoiding the pending targets.  (T) is what keeps (R) through a new block: a path from an old live target to a
    lazy block of the top that avoids the top's NEW target must be shown to avoid the OLD one.
  EXECUTED in this form before the proof (scratch `track-df6/mk8.py`, codes `q`, `H` of track DF5 and `X` = (T) with
  "has a lazy block"; DF5's (T) asked "a lazy block off its targets", which is not kept by `%1 0` at `%pick`).
* `RFr T g g'`: the frame of a step as the clause reads it: the blocks below the old `bo` keep their ends, a block
  from the old `bo` on jumps to a label from the old `bo` on or into `T`.  `RFr.old`, `RFr.new`, `RFr.back`: a path
  of the new blocks to an old label is an old path from its start or from a label of `T`.
* **`DFReach.top`**: the clause when the top element is replaced, across a step whose new blocks jump into the old
  top's targets: the new top's lazy blocks are old ones of the top or fresh, its old targets are the old top's.
  `DFReach.topSame` (no step), `DFReach.perm`, `DFReach.inert` (an element with no lazy block and no target),
  `DFReach.park`.
* **`candC_of_reach`**: `CandC` (`Ska/DFEndStep.lean`) for exempt reads at the lazy blocks of the top of a stack
  with the clause, after a walk whose paths from the rest are old paths, when the top's new tree kills the read's original (no orphan) at
  the top's target: the premise of `dfGS_kerf`, `dfGS_lazyShut`, `dfGS_collapse`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Paths that avoid a set -/

/-- The start of a path that avoids `A` is not in `A`. -/
theorem RAv.start {bl : Map Blob} {A : Nat → Prop} {x k : Nat} (h : RAv bl A x k) : ¬ A x := by
  cases h <;> assumption

/-- A path that avoids `A` avoids every smaller set. -/
theorem RAv.mono {bl : Map Blob} {A A' : Nat → Prop} (hA : ∀ y, A' y → A y) {x k : Nat} (h : RAv bl A x k) :
    RAv bl A' x k := by
  induction h with
  | refl ha => exact RAv.refl fun h => ha (hA _ h)
  | step hb hj ha _ ih => exact RAv.step hb hj (fun h => ha (hA _ h)) ih

/-- **A path that avoids `A` avoids `B` too, or its first part ends at a label of `B`.** -/
theorem RAv.split {bl : Map Blob} {A : Nat → Prop} (B : Nat → Prop) {x k : Nat} (h : RAv bl A x k) :
    RAv bl (fun y => A y ∨ B y) x k ∨ ∃ u, B u ∧ RAv bl A x u := by
  induction h with
  | @refl x ha =>
    by_cases hb : B x
    · exact Or.inr ⟨x, hb, RAv.refl ha⟩
    · exact Or.inl (RAv.refl fun h => h.elim ha hb)
  | @step x k b j hb hj ha hr ih =>
    by_cases hbx : B x
    · exact Or.inr ⟨x, hbx, RAv.refl ha⟩
    · rcases ih with ih | ⟨u, hu, ih⟩
      · exact Or.inl (RAv.step hb hj (fun h => h.elim ha hbx) ih)
      · exact Or.inr ⟨u, hu, RAv.step hb hj ha ih⟩

/-- **The frame of a step as the reach clause reads it** (track DF6): `bo` grows, the blocks below the old `bo`
keep their ends (`SameAt`), and a block from the old `bo` on jumps to a label from the old `bo` on or into `T` (the
targets of the goal the step runs at). -/
structure RFr (T : Nat → Prop) (g g' : Comp.Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  same : ∀ k, k < g.bo → SameAt k g.blocks g'.blocks
  jt : ∀ k b, HoonMap.get g'.blocks k = some b → g.bo ≤ k → ∀ j ∈ getJmps b.fin, g.bo ≤ j.there ∨ T j.there

/-- No step: the frame at every `T`. -/
theorem RFr.refl (T : Nat → Prop) {g : Comp.Gen Map} (hl : LabLt g) : RFr T g g :=
  ⟨Nat.le_refl _, fun k _ => SameAt.refl k _, fun k b hb hk => absurd (hl k b hb) (Nat.not_lt.mpr hk)⟩

/-- The frame at the same blocks and `bo`. -/
theorem RFr.ofEq (T : Nat → Prop) {g g' : Comp.Gen Map} (hl : LabLt g) (hb : g'.blocks = g.blocks) (hbo : g'.bo = g.bo) :
    RFr T g g' :=
  ⟨Nat.le_of_eq hbo.symm, fun k _ => by rw [hb]; exact SameAt.refl k _,
    fun k b hb' hk => by rw [hb] at hb'; exact absurd (hl k b hb') (Nat.not_lt.mpr hk)⟩

theorem RFr.mono {T T' : Nat → Prop} {g g' : Comp.Gen Map} (F : RFr T g g') (hT : ∀ u, T u → T' u) : RFr T' g g' :=
  ⟨F.bo, F.same, fun k b hb hk j hj => (F.jt k b hb hk j hj).imp_right (hT _)⟩

/-- **A path of the new blocks from an old label** is a path of the old blocks, and ends at an old label. -/
theorem RFr.old {T : Nat → Prop} {g g' : Comp.Gen Map} (F : RFr T g g') (hj : JmpLt g) {A : Nat → Prop} {x k : Nat}
    (h : RAv g'.blocks A x k) : x < g.bo → RAv g.blocks A x k ∧ k < g.bo := by
  induction h with
  | refl ha => exact fun hx => ⟨RAv.refl ha, hx⟩
  | @step x k b j hb hjj ha _ ih =>
    intro hx
    cases e : HoonMap.get g.blocks x with
    | none => rw [(F.same x hx).2 e] at hb; cases hb
    | some b0 =>
      obtain ⟨b', hb', -, hf⟩ := (F.same x hx).1 b0 e
      rw [hb] at hb'; cases hb'
      rw [hf] at hjj
      have h2 := ih (hj x b0 j e hjj)
      exact ⟨RAv.step e hjj ha h2.1, h2.2⟩

/-- **A path of the new blocks from a new label to an old one** passes a label of `T`. -/
theorem RFr.new {T : Nat → Prop} {g g' : Comp.Gen Map} (F : RFr T g g') {A : Nat → Prop} {x k : Nat}
    (h : RAv g'.blocks A x k) : g.bo ≤ x → k < g.bo → ∃ u, T u ∧ RAv g'.blocks A u k := by
  induction h with
  | refl ha => exact fun hx hk => absurd hk (Nat.not_lt.mpr hx)
  | @step x k b j hb hjj ha hr ih =>
    intro hx hk
    rcases F.jt x b hb hx j hjj with h | h
    · exact ih h hk
    · exact ⟨j.there, h, hr⟩

/-- **A path of the new blocks to an old label** is an old path from its start (an old label) or from a label of
`T`. -/
theorem RFr.back {T : Nat → Prop} {g g' : Comp.Gen Map} (F : RFr T g g') (hj : JmpLt g) (hT : ∀ u, T u → u < g.bo)
    {A : Nat → Prop} {x k : Nat} (h : RAv g'.blocks A x k) (hk : k < g.bo) :
    (x < g.bo ∧ RAv g.blocks A x k) ∨ ∃ u, T u ∧ RAv g.blocks A u k := by
  by_cases hx : x < g.bo
  · exact Or.inl ⟨hx, (F.old hj h hx).1⟩
  · obtain ⟨u, hu, h'⟩ := F.new h (Nat.le_of_not_lt hx) hk
    exact Or.inr ⟨u, hu, (F.old hj h' (hT u hu)).1⟩

/-! ## The clause -/

/-- **`k` is the label of a lazy block of the element `e`**: a non-root entry of its goal's tree or of a rider's. -/
def KlE {Γ : Type} (e : GEl S Γ) (k : Nat) : Prop := ∃ p ∈ elEnt e, p.1 = k

/-- **A lazy block of `e`, or the head of a soft entry keyed at one** (where a req pair asked at the key is read). -/
def KlH {Γ : Type} (sf : Map SoftCall) (e : GEl S Γ) (k : Nat) : Prop :=
  KlE e k ∨ ∃ k' c, HoonMap.get sf k' = some c ∧ c.head = k ∧ KlE e k'

/-- **The target of a pending element**: the label the join block of a `%6` whose branches are still being compiled
hops to. -/
def PendT {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (y : Nat) : Prop := ∃ p ∈ Gs, PendE p ∧ y ∈ gTgts p.1

/-- **(T) for one ordered pair**: both unmarked, `e` with a lazy block: no target of `a` is or reaches a target of
`e` avoiding `P`. -/
def TSide {Γ : Type} [GMark Γ] (bl : Map Blob) (P : Nat → Prop) (e a : GEl S Γ) : Prop :=
  UnM e → UnM a → (∃ k, KlE e k) → ∀ x ∈ gTgts e.1, ∀ t ∈ gTgts a.1, ¬ RAv bl P t x

/-- **The reach clause** (track DF6; see the header). -/
structure DFReach {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  ent : ∀ e ∈ Gs, ∀ k, KlE e k → k < s.g.bo
  r : ∀ e ∈ Gs, ∀ k, KlH s.soft e k → ∀ a ∈ Gs, UnM a → ∀ t ∈ gTgts a.1,
    ¬ RAv s.g.blocks (fun y => PendT Gs y ∨ y ∈ gTgts e.1) t k
  t : Gs.Pairwise fun e a => TSide s.g.blocks (PendT Gs) e a ∧ TSide s.g.blocks (PendT Gs) a e

/-- **The state facts the clause's steps read** (all of `DFSide`): labels, jump targets, the stack's targets, the
soft keys and heads below `bo`. -/
structure RSide {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  lab : LabLt s.g
  jmp : JmpLt s.g
  tgt : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t < s.g.bo
  soft : ∀ o c, HoonMap.get s.soft o = some c → o < s.g.bo ∧ c.head < s.g.bo

theorem DFSide.rside {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (St : DFSide Gs s) : RSide Gs s :=
  ⟨St.lab, St.jmp, St.tgt, fun o c hc => ⟨(St.soft o c hc).1, by
    obtain ⟨b, hb, -⟩ := St.head o c hc
    exact St.lab _ b hb⟩⟩

theorem RSide.sub {Γ : Type} {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} (h : RSide Gs s)
    (ht : ∀ e' ∈ Gs', ∀ t ∈ gTgts e'.1, ∃ e ∈ Gs, t ∈ gTgts e.1) : RSide Gs' s :=
  ⟨h.lab, h.jmp, fun e' he' t ht' => let ⟨e, he, hte⟩ := ht e' he' t ht'; h.tgt e he t hte, h.soft⟩

/-- An unmarked element adds no pending target. -/
theorem pendT_cons_unM {Γ : Type} [GMark Γ] {e : GEl S Γ} {Gs : List (GEl S Γ)} (h : ¬ PendE e) (y : Nat) :
    PendT (e :: Gs) y ↔ PendT Gs y :=
  ⟨fun ⟨p, hp, hpe, hy⟩ => by
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp] at hpe; exact (h hpe).elim
      · exact ⟨p, hp, hpe, hy⟩,
    fun ⟨p, hp, hpe, hy⟩ => ⟨p, List.mem_cons_of_mem _ hp, hpe, hy⟩⟩

theorem not_pendE_of_unM {Γ : Type} [GMark Γ] {e : GEl S Γ} (h : UnM e) : ¬ PendE e := fun hp => hp.not_unM h

/-- A lazy block or a head of one comes with a lazy block. -/
theorem KlH.ex {Γ : Type} {sf : Map SoftCall} {e : GEl S Γ} {k : Nat} (h : KlH sf e k) : ∃ k, KlE e k :=
  h.elim (fun h => ⟨_, h⟩) fun ⟨k', _, _, _, h⟩ => ⟨k', h⟩

/-- The labels of `KlH` are below `bo`. -/
theorem DFReach.hlt {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s : GenSf Map} (R : DFReach Gs s) (Sd : RSide Gs s)
    {e : GEl S Γ} (he : e ∈ Gs) {k : Nat} (hk : KlH s.soft e k) : k < s.g.bo := by
  rcases hk with hk | ⟨k', c, hc, hh, -⟩
  · exact R.ent e he k hk
  · rw [← hh]; exact (Sd.soft k' c hc).2

/-- **The clause's two claims at a label `u` in place of a live target** (track DF6): from `u`, avoiding `P` (the
pending targets) and the element's targets, no lazy block (or its head) of an element of `Gs` is reached, and avoiding
`P` no target of an unmarked element of `Gs` with a lazy block.  It is what the clause after a tail block says of a
label the block jumps to that is no target of the old top (`TailJ`'s `LabNil` labels: the blocks `+forl` and
`doneBlocks` return). -/
def RLike {Γ : Type} [GMark Γ] (Gs : List (GEl S Γ)) (s : GenSf Map) (P : Nat → Prop) (u : Nat) : Prop :=
  (∀ e ∈ Gs, ∀ k, KlH s.soft e k → ¬ RAv s.g.blocks (fun y => P y ∨ y ∈ gTgts e.1) u k) ∧
  (∀ e ∈ Gs, UnM e → (∃ k, KlE e k) → ∀ x ∈ gTgts e.1, ¬ RAv s.g.blocks P u x)

/-- **The clause when the top element is replaced** (track DF6), across a step with the frame `RFr` at the old top's
targets: both tops unmarked; a target of the new top below the old `bo` is one of the old top (`htg`); a lazy block
of the new top is one of the old top or at a fresh label (`hent`); a soft entry keeps its head or is at a fresh key
with a fresh head (`hsf`); and if the new top has a lazy block, the old one has one or every target of the new top
is fresh (`hT`). -/
theorem DFReach.topL {Γ : Type} [GMark Γ] {e0 e1 : GEl S Γ} {Gs : List (GEl S Γ)} {s s' : GenSf Map}
    {T : Nat → Prop} (R : DFReach (e0 :: Gs) s) (Sd : RSide (e0 :: Gs) s)
    (F : RFr T s.g s'.g)
    (hTT : ∀ u, T u → u < s.g.bo ∧ (u ∈ gTgts e0.1 ∨ RLike Gs s (PendT (e0 :: Gs)) u)) (h0 : UnM e0) (h1 : UnM e1)
    (htg : ∀ t ∈ gTgts e1.1, t < s.g.bo → t ∈ gTgts e0.1)
    (hent : ∀ k, KlE e1 k → KlE e0 k ∨ (s.g.bo ≤ k ∧ k < s'.g.bo))
    (hsf : ∀ k c, HoonMap.get s'.soft k = some c →
      (∃ c0, HoonMap.get s.soft k = some c0 ∧ c0.head = c.head) ∨ (s.g.bo ≤ k ∧ s.g.bo ≤ c.head))
    (hT : (∃ k, KlE e1 k) → (∃ k, KlE e0 k) ∨ ∀ x ∈ gTgts e1.1, s.g.bo ≤ x) :
    DFReach (e1 :: Gs) s' := by
  have m0 : e0 ∈ e0 :: Gs := List.mem_cons_self ..
  have hTlt : ∀ u, T u → u < s.g.bo := fun u hu => (hTT u hu).1
  have hP : ∀ y, PendT (e0 :: Gs) y → PendT (e1 :: Gs) y := fun y hy =>
    (pendT_cons_unM (not_pendE_of_unM h1) y).mpr ((pendT_cons_unM (not_pendE_of_unM h0) y).mp hy)
  have hH : ∀ e ∈ Gs, ∀ k, KlH s'.soft e k → KlH s.soft e k := fun e he k hk => by
    rcases hk with hk | ⟨k', c, hc, hh, hk'⟩
    · exact Or.inl hk
    · rcases hsf k' c hc with ⟨c0, hc0, hh0⟩ | ⟨hb, -⟩
      · exact Or.inr ⟨k', c0, hc0, hh0.trans hh, hk'⟩
      · exact absurd (R.ent e (List.mem_cons_of_mem _ he) k' hk') (Nat.not_lt.mpr hb)
  have hH1 : ∀ k, KlH s'.soft e1 k → KlH s.soft e0 k ∨ s.g.bo ≤ k := fun k hk => by
    rcases hk with hk | ⟨k', c, hc, hh, hk'⟩
    · exact (hent k hk).imp Or.inl fun h => h.1
    · rcases hent k' hk' with h | ⟨hb, -⟩
      · rcases hsf k' c hc with ⟨c0, hc0, hh0⟩ | ⟨hb, -⟩
        · exact Or.inl (Or.inr ⟨k', c0, hc0, hh0.trans hh, h⟩)
        · exact absurd (R.ent e0 m0 k' h) (Nat.not_lt.mpr hb)
      · rcases hsf k' c hc with ⟨c0, hc0, -⟩ | ⟨-, hb2⟩
        · exact absurd (Sd.soft k' c0 hc0).1 (Nat.not_lt.mpr hb)
        · exact Or.inr (hh ▸ hb2)
  obtain ⟨hT0, hTr⟩ := List.pairwise_cons.mp R.t
  refine ⟨fun e he k hk => ?_, fun e he k hk a ha hu t ht hp => ?_,
    List.pairwise_cons.mpr ⟨fun a ha => ⟨fun _ hu hex1 x hx t ht hp => ?_, fun hu _ hexa x hx t ht hp => ?_⟩,
      hTr.imp_of_mem fun {a b} ha hb h => ⟨fun hu hv hex x hx t ht hp => ?_, fun hu hv hex x hx t ht hp => ?_⟩⟩⟩
  · rcases List.mem_cons.mp he with he | he
    · rw [he] at hk
      exact (hent k hk).elim (fun h => Nat.lt_of_lt_of_le (R.ent e0 m0 k h) F.bo) fun h => h.2
    · exact Nat.lt_of_lt_of_le (R.ent e (List.mem_cons_of_mem _ he) k hk) F.bo
  · rcases List.mem_cons.mp he with he | he
    · rw [he] at hk hp
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha] at ht
        exact hp.start (Or.inr ht)
      · have htb := Sd.tgt a (List.mem_cons_of_mem _ ha) t ht
        obtain ⟨hp1, hkb⟩ := F.old Sd.jmp (hp.mono (A' := PendT (e0 :: Gs)) fun y hy => Or.inl (hP y hy)) htb
        rcases hH1 k hk with hk0 | hb
        · rcases hp1.split (fun y => y ∈ gTgts e0.1) with h | ⟨x, hx, h⟩
          · exact R.r e0 m0 k hk0 a (List.mem_cons_of_mem _ ha) hu t ht h
          · exact (hT0 a ha).1 h0 hu hk0.ex x hx t ht h
        · exact absurd hkb (Nat.not_lt.mpr hb)
    · have hk0 := hH e he k hk
      have hkb := R.hlt Sd (List.mem_cons_of_mem _ he) hk0
      have hp' := hp.mono (A' := fun y => PendT (e0 :: Gs) y ∨ y ∈ gTgts e.1) fun y hy => hy.imp_left (hP y)
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha] at ht
        rcases F.back Sd.jmp hTlt hp' hkb with ⟨htb, h⟩ | ⟨u, hu', h⟩
        · exact R.r e (List.mem_cons_of_mem _ he) k hk0 e0 m0 h0 t (htg t ht htb) h
        · rcases (hTT u hu').2 with hu' | hL
          · exact R.r e (List.mem_cons_of_mem _ he) k hk0 e0 m0 h0 u hu' h
          · exact hL.1 e he k hk0 h
      · exact R.r e (List.mem_cons_of_mem _ he) k hk0 a (List.mem_cons_of_mem _ ha) hu t ht
          (F.old Sd.jmp hp' (Sd.tgt a (List.mem_cons_of_mem _ ha) t ht)).1
  · have htb := Sd.tgt a (List.mem_cons_of_mem _ ha) t ht
    obtain ⟨hp1, hxb⟩ := F.old Sd.jmp (hp.mono (A' := PendT (e0 :: Gs)) fun y hy => hP y hy) htb
    rcases hT hex1 with h | h
    · exact (hT0 a ha).1 h0 hu h x (htg x hx hxb) t ht hp1
    · exact absurd hxb (Nat.not_lt.mpr (h x hx))
  · have hxb := Sd.tgt a (List.mem_cons_of_mem _ ha) x hx
    rcases F.back Sd.jmp hTlt (hp.mono (A' := PendT (e0 :: Gs)) fun y hy => hP y hy) hxb with ⟨htb, h⟩ | ⟨u, hu', h⟩
    · exact (hT0 a ha).2 hu h0 hexa x hx t (htg t ht htb) h
    · rcases (hTT u hu').2 with hu' | hL
      · exact (hT0 a ha).2 hu h0 hexa x hx u hu' h
      · exact hL.2 a ha hu hexa x hx h
  · exact h.1 hu hv hex x hx t ht (F.old Sd.jmp (hp.mono (A' := PendT (e0 :: Gs)) fun y hy => hP y hy)
      (Sd.tgt b (List.mem_cons_of_mem _ hb) t ht)).1
  · exact h.2 hu hv hex x hx t ht (F.old Sd.jmp (hp.mono (A' := PendT (e0 :: Gs)) fun y hy => hP y hy)
      (Sd.tgt a (List.mem_cons_of_mem _ ha) t ht)).1

/-- `DFReach.topL` at a step whose new blocks jump only into the old top's targets. -/
theorem DFReach.top {Γ : Type} [GMark Γ] {e0 e1 : GEl S Γ} {Gs : List (GEl S Γ)} {s s' : GenSf Map}
    (R : DFReach (e0 :: Gs) s) (Sd : RSide (e0 :: Gs) s)
    (F : RFr (fun u => u ∈ gTgts e0.1) s.g s'.g) (h0 : UnM e0) (h1 : UnM e1)
    (htg : ∀ t ∈ gTgts e1.1, t < s.g.bo → t ∈ gTgts e0.1)
    (hent : ∀ k, KlE e1 k → KlE e0 k ∨ (s.g.bo ≤ k ∧ k < s'.g.bo))
    (hsf : ∀ k c, HoonMap.get s'.soft k = some c →
      (∃ c0, HoonMap.get s.soft k = some c0 ∧ c0.head = c.head) ∨ (s.g.bo ≤ k ∧ s.g.bo ≤ c.head))
    (hT : (∃ k, KlE e1 k) → (∃ k, KlE e0 k) ∨ ∀ x ∈ gTgts e1.1, s.g.bo ≤ x) :
    DFReach (e1 :: Gs) s' :=
  R.topL Sd F (fun u hu => ⟨Sd.tgt e0 (List.mem_cons_self ..) u hu, Or.inl hu⟩) h0 h1 htg hent hsf hT

/-- `RSide` reads the top through its targets only. -/
theorem RSide.top {Γ : Type} {e0 e1 : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : RSide (e0 :: Gs) s)
    (ht : ∀ t ∈ gTgts e1.1, t ∈ gTgts e0.1) : RSide (e1 :: Gs) s :=
  h.sub fun e' he' t ht' => by
    rcases List.mem_cons.mp he' with he' | he'
    · rw [he'] at ht'; exact ⟨e0, List.mem_cons_self .., ht t ht'⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', ht'⟩

/-- **The clause over a step that keeps the old blocks' ends, whose new blocks jump only to new labels, and that
keeps every soft entry's head**, at any stack (the steps of the class `NeuK`: `re`, `doneBlocks`, ...). -/
theorem DFReach.frame {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s s' : GenSf Map} (R : DFReach Gs s)
    (Sd : RSide Gs s) (F : RFr (fun _ => False) s.g s'.g)
    (hsf : ∀ k c, HoonMap.get s'.soft k = some c → ∃ c0, HoonMap.get s.soft k = some c0 ∧ c0.head = c.head) :
    DFReach Gs s' := by
  have hH : ∀ (e : GEl S Γ) k, KlH s'.soft e k → KlH s.soft e k := fun e k hk => by
    rcases hk with hk | ⟨k', c, hc, hh, hk'⟩
    · exact Or.inl hk
    · obtain ⟨c0, hc0, hh0⟩ := hsf k' c hc
      exact Or.inr ⟨k', c0, hc0, hh0.trans hh, hk'⟩
  refine ⟨fun e he k hk => Nat.lt_of_lt_of_le (R.ent e he k hk) F.bo,
    fun e he k hk a ha hu t ht hp => R.r e he k (hH e k hk) a ha hu t ht (F.old Sd.jmp hp (Sd.tgt a ha t ht)).1,
    R.t.imp_of_mem fun {a b} ha hb h => ?_⟩
  exact ⟨fun hu hv hex x hx t ht hp => h.1 hu hv hex x hx t ht (F.old Sd.jmp hp (Sd.tgt b hb t ht)).1,
    fun hu hv hex x hx t ht hp => h.2 hu hv hex x hx t ht (F.old Sd.jmp hp (Sd.tgt a ha t ht)).1⟩

/-- **The clause when the top is replaced and the state kept**: the new top's lazy blocks and targets are the old
top's (`swap`, `shelve`, `leap`, `drop`, a change of the top's ghost). -/
theorem DFReach.topSame {Γ : Type} [GMark Γ] {e0 e1 : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    (R : DFReach (e0 :: Gs) s) (Sd : RSide (e0 :: Gs) s) (h0 : UnM e0) (h1 : UnM e1)
    (htg : ∀ t ∈ gTgts e1.1, t ∈ gTgts e0.1) (hent : ∀ k, KlE e1 k → KlE e0 k) : DFReach (e1 :: Gs) s :=
  R.top Sd (RFr.refl _ Sd.lab) h0 h1 (fun t ht _ => htg t ht) (fun k hk => Or.inl (hent k hk))
    (fun k c hc => Or.inl ⟨c, hc, rfl⟩) fun ⟨k, hk⟩ => Or.inl ⟨k, hent k hk⟩

/-- **The clause reads the stack as a multiset.** -/
theorem DFReach.perm {Γ : Type} [GMark Γ] {Gs Gs' : List (GEl S Γ)} {s : GenSf Map} (R : DFReach Gs s)
    (hp : Gs.Perm Gs') : DFReach Gs' s := by
  have hP : ∀ y, PendT Gs y → PendT Gs' y := fun y ⟨p, hpm, h⟩ => ⟨p, hp.mem_iff.mp hpm, h⟩
  refine ⟨fun e he => R.ent e (hp.mem_iff.mpr he), fun e he k hk a ha hu t ht hpa =>
    R.r e (hp.mem_iff.mpr he) k hk a (hp.mem_iff.mpr ha) hu t ht (hpa.mono fun y hy => hy.imp_left (hP y)), ?_⟩
  refine (hp.pairwise_iff fun h => ⟨h.2, h.1⟩).mp (R.t.imp fun h => ?_)
  exact ⟨fun hu hv hex x hx t ht hpa => h.1 hu hv hex x hx t ht (hpa.mono hP),
    fun hu hv hex x hx t ht hpa => h.2 hu hv hex x hx t ht (hpa.mono hP)⟩

/-- **An element with no lazy block and no target does not matter** (`enter`'s frame `(%done, [], γ0)`). -/
theorem DFReach.inert {Γ : Type} [GMark Γ] {f : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    (hE : elEnt f = []) (hT : gTgts f.1 = []) : DFReach (f :: Gs) s ↔ DFReach Gs s := by
  have hP : ∀ y, PendT (f :: Gs) y ↔ PendT Gs y := fun y =>
    ⟨fun ⟨p, hp, hpe, hy⟩ => by
        rcases List.mem_cons.mp hp with hp | hp
        · rw [hp, hT] at hy; cases hy
        · exact ⟨p, hp, hpe, hy⟩,
      fun ⟨p, hp, hpe, hy⟩ => ⟨p, List.mem_cons_of_mem _ hp, hpe, hy⟩⟩
  have hK : ∀ k, ¬ KlE f k := fun k ⟨p, hp, _⟩ => by rw [hE] at hp; cases hp
  constructor
  · intro R
    refine ⟨fun e he => R.ent e (List.mem_cons_of_mem _ he), fun e he k hk a ha hu t ht hpa =>
      R.r e (List.mem_cons_of_mem _ he) k hk a (List.mem_cons_of_mem _ ha) hu t ht
        (hpa.mono fun y hy => hy.imp_left (hP y).mp), ?_⟩
    exact (List.pairwise_cons.mp R.t).2.imp fun h =>
      ⟨fun hu hv hex x hx t ht hpa => h.1 hu hv hex x hx t ht (hpa.mono fun y => (hP y).mp),
        fun hu hv hex x hx t ht hpa => h.2 hu hv hex x hx t ht (hpa.mono fun y => (hP y).mp)⟩
  · intro R
    refine ⟨fun e he k hk => ?_, fun e he k hk a ha hu t ht hpa => ?_, List.pairwise_cons.mpr ⟨fun a ha =>
      ⟨fun _ _ hex => absurd hex.choose_spec (hK _), fun _ _ _ x hx t ht => by rw [hT] at ht; cases ht⟩, ?_⟩⟩
    · rcases List.mem_cons.mp he with he | he
      · rw [he] at hk; exact absurd hk (hK k)
      · exact R.ent e he k hk
    · rcases List.mem_cons.mp he with he | he
      · rw [he] at hk; exact absurd hk.ex.choose_spec (hK _)
      · rcases List.mem_cons.mp ha with ha | ha
        · rw [ha, hT] at ht; cases ht
        · exact R.r e he k hk a ha hu t ht (hpa.mono fun y hy => hy.imp_left (hP y).mpr)
    · exact R.t.imp fun h =>
        ⟨fun hu hv hex x hx t ht hpa => h.1 hu hv hex x hx t ht (hpa.mono fun y => (hP y).mpr),
          fun hu hv hex x hx t ht hpa => h.2 hu hv hex x hx t ht (hpa.mono fun y => (hP y).mpr)⟩

/-- A goal that is no `%next` has no lazy block of its own. -/
theorem klE_bare {Γ : Type} {G : CGoalL S} {γ : Γ} (hG : ∀ laz th, G ≠ CGoalL.next laz th) (k : Nat) :
    ¬ KlE ((G, [], γ) : GEl S Γ) k := fun ⟨p, hp, _⟩ => by
  cases G with
  | next laz th => exact absurd rfl (hG laz th)
  | pick y n => simp [elEnt, gEnt] at hp
  | done => simp [elEnt, gEnt] at hp

/-- **`KUStepsG.park` at the clause** (track DF6): the goal of a `%6` at a goal that is no `%next` is parked with
the mark under two copies with no rider.  The copies have no lazy block and the parked element's targets; the parked
element is marked and is no `%next`, so it is no pending element and (T) asks nothing of it. -/
theorem DFReach.park {Γ : Type} [GMark Γ] {G : CGoalL S} {R : List (Lazy S)} {γ γp : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (hG : ∀ laz th, G ≠ CGoalL.next laz th) (hγ : GMark.mark γ = false) (hγp : GMark.mark γp = true)
    (h : DFReach ((G, R, γ) :: Gs) s) : DFReach ((G, [], γ) :: (G, [], γ) :: (G, R, γp) :: Gs) s := by
  have m0 : ((G, R, γ) : GEl S Γ) ∈ (G, R, γ) :: Gs := List.mem_cons_self ..
  have h0 : UnM ((G, R, γ) : GEl S Γ) := hγ
  have hc : UnM ((G, [], γ) : GEl S Γ) := hγ
  have hnp : ¬ PendE ((G, R, γp) : GEl S Γ) := fun ⟨_, laz, th, e⟩ => hG laz th e
  have hmp : ¬ UnM ((G, R, γp) : GEl S Γ) := fun hu => by rw [UnM, hγp] at hu; cases hu
  have hP : ∀ y, PendT ((G, R, γ) :: Gs) y → PendT ((G, [], γ) :: (G, [], γ) :: (G, R, γp) :: Gs) y := fun y hy =>
    (pendT_cons_unM (not_pendE_of_unM hc) y).mpr ((pendT_cons_unM (not_pendE_of_unM hc) y).mpr
      ((pendT_cons_unM hnp y).mpr ((pendT_cons_unM (not_pendE_of_unM h0) y).mp hy)))
  -- every new element with a lazy block is an old one with the same blocks and targets; every new unmarked one is
  -- an old unmarked one with the same targets
  have hE : ∀ e ∈ (G, [], γ) :: (G, [], γ) :: (G, R, γp) :: Gs, ∀ k, KlE e k →
      ∃ e0 ∈ (G, R, γ) :: Gs, KlE e0 k ∧ gTgts e0.1 = gTgts e.1 := fun e he k hk => by
    rcases List.mem_cons.mp he with he | he
    · rw [he] at hk; exact absurd hk (klE_bare hG k)
    rcases List.mem_cons.mp he with he | he
    · rw [he] at hk; exact absurd hk (klE_bare hG k)
    rcases List.mem_cons.mp he with he | he
    · rw [he] at hk ⊢; exact ⟨_, m0, hk, rfl⟩
    · exact ⟨e, List.mem_cons_of_mem _ he, hk, rfl⟩
  have hA : ∀ a ∈ (G, [], γ) :: (G, [], γ) :: (G, R, γp) :: Gs, UnM a →
      ∃ a0 ∈ (G, R, γ) :: Gs, UnM a0 ∧ gTgts a0.1 = gTgts a.1 := fun a ha hu => by
    rcases List.mem_cons.mp ha with ha | ha
    · rw [ha]; exact ⟨_, m0, h0, rfl⟩
    rcases List.mem_cons.mp ha with ha | ha
    · rw [ha]; exact ⟨_, m0, h0, rfl⟩
    rcases List.mem_cons.mp ha with ha | ha
    · rw [ha] at hu; exact absurd hu hmp
    · exact ⟨a, List.mem_cons_of_mem _ ha, hu, rfl⟩
  obtain ⟨hT0, hTr⟩ := List.pairwise_cons.mp h.t
  have copy : ∀ a ∈ (G, R, γp) :: Gs, TSide s.g.blocks (PendT ((G, [], γ) :: (G, [], γ) :: (G, R, γp) :: Gs))
      ((G, [], γ) : GEl S Γ) a ∧ TSide s.g.blocks (PendT ((G, [], γ) :: (G, [], γ) :: (G, R, γp) :: Gs)) a
      ((G, [], γ) : GEl S Γ) := fun a ha => by
    refine ⟨fun _ _ hex => absurd hex.choose_spec (klE_bare hG _), fun hu _ hex x hx t ht hpa => ?_⟩
    rcases List.mem_cons.mp ha with ha | ha
    · rw [ha] at hu; exact absurd hu hmp
    · exact (hT0 a ha).2 hu h0 hex x hx t ht (hpa.mono hP)
  refine ⟨fun e he k hk => ?_, fun e he k hk a ha hu t ht hpa => ?_, List.pairwise_cons.mpr ⟨fun a ha => ?_,
    List.pairwise_cons.mpr ⟨copy, List.pairwise_cons.mpr ⟨fun a ha =>
      ⟨fun hu => absurd hu hmp, fun _ hu => absurd hu hmp⟩, hTr.imp fun h' =>
      ⟨fun hu hv hex x hx t ht hpa => h'.1 hu hv hex x hx t ht (hpa.mono hP),
        fun hu hv hex x hx t ht hpa => h'.2 hu hv hex x hx t ht (hpa.mono hP)⟩⟩⟩⟩⟩
  · obtain ⟨e0, he0, hk0, -⟩ := hE e he k hk
    exact h.ent e0 he0 k hk0
  · have hk' : ∃ e0 ∈ (G, R, γ) :: Gs, KlH s.soft e0 k ∧ gTgts e0.1 = gTgts e.1 := by
      rcases hk with hk | ⟨k', c, hc, hh, hk'⟩
      · obtain ⟨e0, he0, hk0, ht0⟩ := hE e he k hk
        exact ⟨e0, he0, Or.inl hk0, ht0⟩
      · obtain ⟨e0, he0, hk0, ht0⟩ := hE e he k' hk'
        exact ⟨e0, he0, Or.inr ⟨k', c, hc, hh, hk0⟩, ht0⟩
    obtain ⟨e0, he0, hk0, ht0⟩ := hk'
    obtain ⟨a0, ha0, hu0, hta⟩ := hA a ha hu
    exact h.r e0 he0 k hk0 a0 ha0 hu0 t (hta ▸ ht) (hpa.mono fun y hy => hy.elim (fun h => Or.inl (hP y h))
      fun h => Or.inr (ht0 ▸ h))
  · rcases List.mem_cons.mp ha with ha | ha
    · rw [ha]
      exact ⟨fun _ _ hex => absurd hex.choose_spec (klE_bare hG _), fun _ _ hex => absurd hex.choose_spec (klE_bare hG _)⟩
    · exact copy a ha

/-- **`CandC` from the clause** (track DF6): the premise of `dfGS_kerf`, `dfGS_lazyShut`, `dfGS_collapse`.  The clause
holds at the stack `e1 :: Gs` and the state `s1` (for `+kerf`: after its hop); a path of the blocks after the walk
from a target of the rest is a path of `s1` (`hb`), and the walk keeps the soft entries' heads (`hsf`); the stack
after the walk is `e2 :: Gs` with the targets of `e1`; every exempt read `E k z` is at a lazy block of `e1` (`hE`),
and unless the original of `z` is an orphan it is a register of the stack after the walk at every target of `e1`
(`hK`: the walk's new tree `%this r` at the root). -/
theorem candC_of_reach {Γ : Type} [GMark Γ] {e1 e2 : GEl S Γ} {Gs : List (GEl S Γ)} {s1 : GenSf Map}
    {g2 : Comp.Gen Map} {sf2 : Map SoftCall} {E : Nat → Nat → Prop} (R : DFReach (e1 :: Gs) s1)
    (h1 : UnM e1) (h2 : UnM e2) (ht : gTgts e2.1 = gTgts e1.1)
    (hb : ∀ (A : Nat → Prop) (x k : Nat), (∃ e ∈ Gs, x ∈ gTgts e.1) → RAv g2.blocks A x k → RAv s1.g.blocks A x k)
    (hsf : ∀ k c, HoonMap.get sf2 k = some c → ∃ c0, HoonMap.get s1.soft k = some c0 ∧ c0.head = c.head)
    (hE : ∀ k z, E k z → KlE e1 k)
    (hK : ∀ k z, E k z → ¬ OrphA (e2 :: Gs) g2 sf2 z → ∀ y ∈ gTgts e1.1, unproxy g2.cond z ∈ elsV (e2 :: Gs) y) :
    CandC (e2 :: Gs) g2 sf2 E := by
  intro e he t hte hu k z hk hno hp
  have hkz : KlH s1.soft e1 k ∧ ∀ y ∈ gTgts e1.1, unproxy g2.cond z ∈ elsV (e2 :: Gs) y := by
    rcases hk with hk | ⟨k', c, hc, hh, hk⟩
    · exact ⟨Or.inl (hE k z hk), hK k z hk hno⟩
    · obtain ⟨c0, hc0, hh0⟩ := hsf k' c hc
      exact ⟨Or.inr ⟨k', c0, hc0, hh0.trans hh, hE k' z hk⟩, hK k' z hk hno⟩
  have hp2 : RAv g2.blocks (fun y => PendT (e1 :: Gs) y ∨ y ∈ gTgts e1.1) t k :=
    hp.mono fun y hy => hy.elim
      (fun h => Or.inl ((pendT_cons_unM (not_pendE_of_unM h2) y).mpr ((pendT_cons_unM (not_pendE_of_unM h1) y).mp h)))
      fun h => Or.inr (hkz.2 y h)
  rcases List.mem_cons.mp he with he | he
  · rw [he, ht] at hte
    exact hp2.start (Or.inr hte)
  · exact R.r e1 (List.mem_cons_self ..) k hkz.1 e (List.mem_cons_of_mem _ he) hu t hte (hb _ t k ⟨e, he, hte⟩ hp2)

#check @RAv.start
#check @RAv.mono
#check @RAv.split
#check @RFr
#check @RFr.refl
#check @RFr.ofEq
#check @RFr.mono
#check @RFr.old
#check @RFr.new
#check @RFr.back
#check @KlE
#check @KlH
#check @PendT
#check @TSide
#check @DFReach
#check @RSide
#check @DFSide.rside
#check @RSide.sub
#check @pendT_cons_unM
#check @DFReach.hlt
#check @RLike
#check @DFReach.topL
#check @DFReach.top
#check @RSide.top
#check @DFReach.frame
#check @DFReach.topSame
#check @DFReach.perm
#check @DFReach.inert
#check @klE_bare
#check @DFReach.park
#check @candC_of_reach
#print axioms DFReach.top
#print axioms DFReach.park
#print axioms candC_of_reach

end Raw
end SkaModel
end Formalization

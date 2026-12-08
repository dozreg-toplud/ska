import lemmas.Ska.TieGrow
import lemmas.Ska.DownParVCond
import lemmas.Ska.RunTotalBody

/-!
# The body frame of a step (track U7)

`BodyKeepAt` (`Ska/DownParVRunAt.lean`) asks, of every branch run of a `%6` arm, `BodyKeep` off its goal's
entries: every block at an old label keeps its body up to ops put in front.  It is a whole-run fact.  Its
EXACT FRAME at the level of a step, EXECUTED by track U7 at every step of every run of
`checks/Ska/SectCountCheck.lean`'s stack-aware copy (both sides, `scratch-2026-12-07/track-u2/u7-frame*.lean`):
every step keeps every old body up to ops in front, but `+fork` (`forkL`), which does so off the entries of
the tree it forks (its `+insert-hop`s move an entry's body behind a new branch block).  Without that
exclusion the frame fails at the fork of 10 of the 50 `MeanForkCheck` witnesses at stride 8; with it, it
holds at every step of the 346 unary and 897 n-ary runs.  `+sect`'s `jabBlock`s change parameters and
ends only.  Here, the step facts a whole-run proof of `BodyKeepAt` takes:

* `BodyKeep.refl`, `BodyKeep.trans`, `BodyKeep.mono`, `BodyKeep.of_blocks`, `BodyKeep.put`.
* `BK E m`: every run of the step `m` grows `bo` and has `BodyKeep E` (partial correctness, no
  precondition; `+add-ops` at any label, unlike `FB`'s exact frame of `RunTotal.lean`, which also leaves
  out the tagged labels).  Combinators `mono`, `pure'`, `fail`, `ite'`, `bindF`, `bind'`, `ofBlocks`,
  `ooF`, `emitF`, `foldlM'`; primitives `re'`, `oo'`, `idM'`, `getCond'`, `get'`, `liftO'`, `proxy'`,
  `setTag'`, `copyTag'`, `emir'` (at a label of the set), `emit'`, `addOps'` (any label), `insertHop'`
  (at labels of the set), `jabBlock'` (a gate that keeps the body).
* The fork's walk, as `fb_forkLoop`: `bk_forkNeedGo`, `bk_forkNeed` / `bk_forkSure` (at the two kids),
  `bk_forkLoop`, `bk_forkForks`, `bk_forkBonds`; **`bk_forkL`**: `+fork` off the entries of its tree
  (`bk_forkL_labs` at `Labs`).
* **`bk_sect`**: `+sect` keeps every body (`bk_sectStep`, `bk_sectThread`).
* **`bodyKeep_ofSim`**: a step that does not read the bodies (`SimM`, `CompSimBody.lean`) and keeps the
  old blocks (`FreshNJ`) keeps every old body up to ops in front, from a state whose blocks are below
  `bo` (the pattern of `tieGrow_ofSim`): the neutral steps of the run calculus (class `NC`), once `NC`
  carries `SimM` (it carries `FreshNJ` as `NC.fnj`).
* `simM_lazyBound`, `simM_pastIfL`, `simM_collapseHead`, `simM_copyAll`: with `CompSimBody.lean`'s, every
  constructor lemma of `NC` has a `SimM` twin, so the field is mechanical (`NC.ofQM` then takes `SimM m`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The laws of `BodyKeep` -/

section Laws
variable {E E' : Nat → Prop} {g g1 g2 : Comp.Gen Map}

theorem BodyKeep.refl (E : Nat → Prop) (g : Comp.Gen Map) : BodyKeep E g g :=
  fun _ b _ _ hb => ⟨b, [], hb, rfl⟩

theorem BodyKeep.trans (h1 : BodyKeep E g g1) (h2 : BodyKeep E g1 g2) (hb : g.bo ≤ g1.bo) : BodyKeep E g g2 :=
  fun o b ho hE e => by
    obtain ⟨b1, p1, e1, q1⟩ := h1 o b ho hE e
    obtain ⟨b2, p2, e2, q2⟩ := h2 o b1 (Nat.lt_of_lt_of_le ho hb) hE e1
    exact ⟨b2, p2 ++ p1, e2, by rw [q2, q1, List.append_assoc]⟩

theorem BodyKeep.mono (h : BodyKeep E g g1) (hE : ∀ x, E x → E' x) : BodyKeep E' g g1 :=
  fun o b ho hE' e => h o b ho (fun hx => hE' (hE o hx)) e

/-- Equal blocks keep every body. -/
theorem BodyKeep.of_blocks (h : g1.blocks = g.blocks) : BodyKeep E g g1 :=
  fun _ b _ _ hb => ⟨b, [], by rw [h]; exact hb, rfl⟩

/-- One block written at a label of the set. -/
theorem BodyKeep.put {o : Nat} {b' : Blob} (h : g1.blocks = HoonMap.put g.blocks o b') (ho : E o) :
    BodyKeep E g g1 :=
  fun x b _ hx hb => ⟨b, [], by rw [h, HoonMap.get_put, if_neg (fun h' => hx (by rw [h']; exact ho))]; exact hb, rfl⟩

end Laws

/-! ## The class of steps -/

/-- **The body frame of a step off `E`** (track U7): every run of `m` grows `bo` and keeps every old
body off `E` up to ops put in front. -/
def BK {α : Type} (E : Nat → Prop) (m : CM Map α) : Prop :=
  ∀ g x g', m g = some (x, g') → g.bo ≤ g'.bo ∧ BodyKeep E g g'

namespace BK
variable {E E' : Nat → Prop}

theorem mono {α : Type} {m : CM Map α} (h : BK E m) (hE : ∀ x, E x → E' x) : BK E' m :=
  fun g x g' e => let ⟨a, b⟩ := h g x g' e; ⟨a, b.mono hE⟩

theorem pure' {α : Type} (a : α) : BK E (pure a : CM Map α) := fun g x g' e => by
  cases e; exact ⟨Nat.le_refl _, BodyKeep.refl E g⟩

theorem fail {α : Type} : BK E (fun _ => Option.none : CM Map α) := fun _ _ _ e => by cases e

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : BK E a) (hb : BK E b) :
    BK E (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- **A bind whose second step is off labels the first made** (`FB.bindF`). -/
theorem bindF {α β : Type} {m : CM Map α} {f : α → CM Map β} {E' : α → Nat → Prop} (hm : BK E m)
    (hf : ∀ a, BK (E' a) (f a)) (hE : ∀ g a g1, m g = some (a, g1) → ∀ y, E' a y → y < g.bo → E y) :
    BK E (m >>= f) := fun g x g' e => by
  obtain ⟨a, g1, h1, h2⟩ := bind_some e
  obtain ⟨b1, k1⟩ := hm g a g1 h1
  obtain ⟨b2, k2⟩ := hf a g1 x g' h2
  refine ⟨Nat.le_trans b1 b2, fun o b ho hEo eb => ?_⟩
  obtain ⟨c1, p1, e1, q1⟩ := k1 o b ho hEo eb
  obtain ⟨c2, p2, e2, q2⟩ := k2 o c1 (Nat.lt_of_lt_of_le ho b1) (fun h => hEo (hE g a g1 h1 o h ho)) e1
  exact ⟨c2, p2 ++ p1, e2, by rw [q2, q1, List.append_assoc]⟩

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : BK E m) (hf : ∀ a, BK E (f a)) :
    BK E (m >>= f) := bindF (E' := fun _ => E) hm hf fun _ _ _ _ _ h _ => h

/-- A step that keeps the blocks. -/
theorem ofBlocks {α : Type} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g.bo ≤ g'.bo ∧ g'.blocks = g.blocks) : BK E m :=
  fun g x g' e => let ⟨a, b⟩ := h g x g' e; ⟨a, BodyKeep.of_blocks b⟩

theorem re' : BK E (re : CM Map Nat) := ofBlocks fun g x g' e => by cases e; exact ⟨Nat.le_refl _, rfl⟩
theorem oo' : BK E (oo : CM Map Nat) := ofBlocks fun g x g' e => by cases e; exact ⟨Nat.le_succ _, rfl⟩
theorem idM' : BK E (idM : CM Map Nat) := ofBlocks fun g x g' e => by cases e; exact ⟨Nat.le_refl _, rfl⟩
theorem getCond' : BK E (getCond : CM Map (Map (Nat × List Nat))) :=
  ofBlocks fun g x g' e => by cases e; exact ⟨Nat.le_refl _, rfl⟩

theorem get' : BK E (get : CM Map (Comp.Gen Map)) := ofBlocks fun g x g' e => by
  have e' : some (g, g) = some (x, g') := e
  cases e'; exact ⟨Nat.le_refl _, rfl⟩

theorem liftO' {α : Type} (x : Option α) : BK E (liftO x : CM Map α) := ofBlocks fun g a g' e => by
  obtain ⟨b, -, e'⟩ := Option.map_eq_some_iff.mp e
  cases e'; exact ⟨Nat.le_refl _, rfl⟩

theorem proxy' (r o : Nat) : BK E (proxy r o : CM Map Nat) := ofBlocks fun g x g' e => by
  by_cases hd : g.drop = true
  · simp only [proxy, hd, if_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨Nat.le_refl _, rfl⟩
  · simp only [proxy, hd, Bool.false_eq_true, if_false] at e
    obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.mp e
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨Nat.le_refl _, rfl⟩

theorem setTag' (o : Nat) (region : List Nat) : BK E (setTag o region : CM Map Unit) :=
  ofBlocks fun g x g' e => by
    unfold setTag at e
    cases e
    split <;> exact ⟨Nat.le_refl _, rfl⟩

theorem copyTag' (frm : Nat) (tos : List Nat) : BK E (copyTag frm tos : CM Map Unit) :=
  ofBlocks fun g x g' e => by
    unfold copyTag at e
    split at e
    · cases e; exact ⟨Nat.le_refl _, rfl⟩
    · obtain ⟨rg, -, e'⟩ := Option.map_eq_some_iff.mp e
      cases e'; exact ⟨Nat.le_refl _, rfl⟩

theorem emir' {o : Nat} (b : Blob) (ho : E o) : BK E (emir o b : CM Map Unit) := fun g x g' e => by
  unfold emir at e
  cases e
  split
  · exact ⟨Nat.le_refl _, BodyKeep.refl E g⟩
  · exact ⟨Nat.le_refl _, BodyKeep.put rfl ho⟩

/-- **`+oo`, then a step off its label.** -/
theorem ooF {β : Type} {f : Nat → CM Map β} (hf : ∀ o, BK (fun y => E y ∨ y = o) (f o)) : BK E (oo >>= f) :=
  bindF oo' hf fun g a g1 e y hy hlt => by
    simp only [oo, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact hy.resolve_right (Nat.ne_of_lt hlt)

theorem emit' (b : Blob) : BK E (emit b : CM Map Nat) := by
  unfold emit
  exact ooF fun o => bind' (emir' b (Or.inr rfl)) fun _ => pure' o

/-- **`+emit`, then a step off its label.** -/
theorem emitF {β : Type} {b : Blob} {f : Nat → CM Map β} (hf : ∀ o, BK (fun y => E y ∨ y = o) (f o)) :
    BK E (emit b >>= f) :=
  bindF (emit' b) hf fun g a g1 e y hy hlt => by
    rw [emit_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact hy.resolve_right (Nat.ne_of_lt hlt)

/-- `+add-ops` at any label: ops in front. -/
theorem addOps' (o : Nat) (ops : List Pole) : BK E (addOps o ops : CM Map Unit) := fun g x g' e => by
  unfold addOps at e
  split at e
  · cases e; exact ⟨Nat.le_refl _, BodyKeep.refl E g⟩
  · obtain ⟨b, eb, e'⟩ := Option.map_eq_some_iff.mp e
    cases e'
    refine ⟨Nat.le_refl _, fun y c _ _ ec => ?_⟩
    show ∃ c' pre, HoonMap.get (HoonMap.put g.blocks o { b with body := ops ++ b.body }) y = some c' ∧ _
    rw [HoonMap.get_put]
    split
    · rename_i h; subst h; rw [eb] at ec; cases ec; exact ⟨_, ops, rfl, rfl⟩
    · exact ⟨c, [], ec, rfl⟩

/-- `+insert-hop` at labels of the set. -/
theorem insertHop' {a o1 o2 : Nat} (ha : E a) (h2 : E o2) : BK E (insertHop a o1 o2 : CM Map Unit) :=
  fun g x g' e => by
    unfold insertHop at e
    split at e
    · cases e; exact ⟨Nat.le_refl _, BodyKeep.refl E g⟩
    · obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.mp e
      split at e
      · split at e
        · cases e
        · cases e
          refine ⟨Nat.le_refl _, fun y b0 _ hy e0 => ⟨b0, [], ?_, rfl⟩⟩
          show HoonMap.get (HoonMap.put (HoonMap.put g.blocks o2 _) a _) y = _
          rw [HoonMap.get_put, if_neg (fun h => hy (by rw [h]; exact ha)), HoonMap.get_put,
            if_neg (fun h => hy (by rw [h]; exact h2))]
          exact e0
      · cases e

/-- `~(jab by blocks)` with a gate that keeps the body. -/
theorem jabBlock' {o : Nat} {f : Blob → Option Blob} (hf : ∀ b b', f b = some b' → b'.body = b.body) :
    BK E (jabBlock o f : CM Map Unit) := fun g x g' e => by
  unfold jabBlock at e
  obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b', fb, e⟩ := Option.map_eq_some_iff.mp e
  cases e
  refine ⟨Nat.le_refl _, fun y b0 _ _ e0 => ?_⟩
  show ∃ b1 pre, HoonMap.get (HoonMap.put g.blocks o b') y = some b1 ∧ _
  rw [HoonMap.get_put]
  split
  · rename_i h; subst h; rw [eb] at e0; cases e0; exact ⟨b', [], rfl, by rw [hf _ _ fb]; rfl⟩
  · exact ⟨b0, [], e0, rfl⟩

theorem foldlM' {α β : Type} {f : α → β → CM Map α} (hf : ∀ a b, BK E (f a b)) :
    ∀ (l : List β) (a : α), BK E (l.foldlM f a : CM Map α)
  | [], a => pure' a
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact bind' (hf a b) fun a' => foldlM' hf l a'

end BK

/-! ## `+fork`: off the entries of its tree -/

section Fork
variable {E : Nat → Prop}

theorem bk_forkNeedGo : ∀ (ned : Need), BK E (forkNeedGo ned : CM Map (Need × Need))
  | Need.none => by rw [forkNeedGo]; exact BK.pure' _
  | Need.this _ => by rw [forkNeedGo]; exact BK.bind' BK.re' fun _ => BK.bind' BK.re' fun _ => BK.pure' _
  | Need.pair p q => by
    rw [forkNeedGo]
    refine BK.bind' (bk_forkNeedGo p) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine BK.bind' (bk_forkNeedGo q) fun y => ?_
    rcases y with ⟨t0, t1⟩
    exact BK.pure' _
  | Need.both _ h t => by
    rw [forkNeedGo]
    refine BK.bind' BK.re' fun _ => BK.bind' BK.re' fun _ => BK.bind' (bk_forkNeedGo h) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine BK.bind' (bk_forkNeedGo t) fun y => ?_
    rcases y with ⟨t0, t1⟩
    exact BK.pure' _

/-- `+fork-need` writes its two kids `o0`, `o1` and a fresh join. -/
theorem bk_forkNeed {o o0 o1 : Nat} (ned : Need) (h0 : E o0) (h1 : E o1) :
    BK E (forkNeed ned o o0 o1 : CM Map (Need × Need)) := by
  unfold forkNeed
  refine BK.bind' (bk_forkNeedGo ned) fun x => ?_
  rcases x with ⟨n0, n1⟩
  exact BK.bind' (BK.emit' _) fun _ => BK.bind' (BK.emir' _ h0) fun _ => BK.bind' (BK.emir' _ h1) fun _ => BK.pure' _

theorem bk_forkSure {o o0 o1 : Nat} (sur : Sure S) (h0 : E o0) (h1 : E o1) :
    BK E (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) := by
  unfold forkSure
  refine BK.bind' (bk_forkNeed _ h0 h1) fun x => ?_
  rcases x with ⟨n0, n1⟩
  exact BK.pure' _

mutual
/-- **The walk of `+fork`**: at its two kids, the tree's entries, and labels it makes (`fb_forkLoop`). -/
theorem bk_forkLoop (rc : Nat) : ∀ (l : Lazy S) (E : Nat → Prop) (o o0 o1 : Nat), E o0 → E o1 →
    (∀ e ∈ entries l, E e.1) → BK E (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S))
  | mk sur fk bd, E, o, o0, o1, h0, h1, he => by
    rw [forkLoop]
    obtain ⟨hf, hb⟩ := fb_entries_mk he
    refine BK.bind' (bk_forkSure sur h0 h1) fun x => ?_
    rcases x with ⟨s0, s1⟩
    refine BK.bind' (bk_forkForks rc fk E hf) fun x => ?_
    rcases x with ⟨f0, f1⟩
    refine BK.bind' (bk_forkBonds rc bd E hb) fun x => ?_
    rcases x with ⟨b0, b1⟩
    exact BK.pure' _

theorem bk_forkForks (rc : Nat) : ∀ (l : List (ForkE S)) (E : Nat → Prop), (∀ e ∈ forkEntries l, E e.1) →
    BK E (forkForks rc l : CM Map (List (ForkE S) × List (ForkE S)))
  | [], E, _ => by rw [forkForks]; exact BK.pure' _
  | ((oy, y), (on, n)) :: rest, E, h => by
    rw [forkForks]
    obtain ⟨⟨hy, hy'⟩, ⟨hn, hn'⟩, hr⟩ := fb_entries_fork h
    refine BK.ooF fun o0ky => BK.ooF fun o1ky => BK.ooF fun o0kn => BK.ooF fun o1kn => BK.ooF fun oi2y =>
      BK.ooF fun oi2n => ?_
    refine BK.bind' (BK.copyTag' _ _) fun _ => BK.bind' (BK.copyTag' _ _) fun _ => ?_
    refine BK.bind' (bk_forkLoop rc y _ oi2y o0ky o1ky (by simp) (by simp) fun e he => by simp [hy' e he])
      fun x => ?_
    rcases x with ⟨ly0, ly1⟩
    refine BK.bind' (bk_forkLoop rc n _ oi2n o0kn o1kn (by simp) (by simp) fun e he => by simp [hn' e he])
      fun x => ?_
    rcases x with ⟨ln0, ln1⟩
    refine BK.bind' (BK.proxy' _ _) fun _ => BK.bind' (BK.proxy' _ _) fun _ => BK.bind' (BK.emit' _) fun _ =>
      BK.bind' (BK.emit' _) fun _ => ?_
    refine BK.bind' (BK.insertHop' (by simp [hy]) (by simp)) fun _ =>
      BK.bind' (BK.insertHop' (by simp [hn]) (by simp)) fun _ => ?_
    refine BK.bind' ((bk_forkForks rc rest E hr).mono fun x hx => by simp [hx]) fun x => ?_
    rcases x with ⟨r0, r1⟩
    exact BK.pure' _

theorem bk_forkBonds (rc : Nat) : ∀ (l : List (Nat × Lazy S)) (E : Nat → Prop), (∀ e ∈ bondEntries l, E e.1) →
    BK E (forkBonds rc l : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S)))
  | [], E, _ => by rw [forkBonds]; exact BK.pure' _
  | (ob, lb) :: rest, E, h => by
    rw [forkBonds]
    obtain ⟨⟨ho, hl⟩, hr⟩ := fb_entries_bond h
    refine BK.ooF fun o0k => BK.ooF fun o1k => BK.ooF fun oi2 => ?_
    refine BK.bind' (BK.copyTag' _ _) fun _ => ?_
    refine BK.bind' (bk_forkLoop rc lb _ oi2 o0k o1k (by simp) (by simp) fun e he => by simp [hl e he]) fun x => ?_
    rcases x with ⟨l0, l1⟩
    refine BK.bind' (BK.proxy' _ _) fun _ => BK.bind' (BK.emit' _) fun _ => ?_
    refine BK.bind' (BK.insertHop' (by simp [ho]) (by simp)) fun _ => ?_
    refine BK.bind' ((bk_forkBonds rc rest E hr).mono fun x hx => by simp [hx]) fun x => ?_
    rcases x with ⟨r0, r1⟩
    exact BK.pure' _
end

/-- **`+fork` keeps every old body off the entries of its tree** (its `+insert-hop`s move those). -/
theorem bk_forkL {nex : NextL S} {rc : Nat} (he : ∀ e ∈ entries nex.laz, E e.1) :
    BK E (forkL nex rc : CM Map (NextL S × NextL S)) := by
  unfold forkL
  refine BK.ooF fun o0 => BK.ooF fun o1 => BK.ite' _ BK.fail ?_
  refine BK.bind' (bk_forkLoop rc _ _ _ _ _ (by simp) (by simp) fun e h => by simp [he e h]) fun x => ?_
  rcases x with ⟨l0, l1⟩
  exact BK.pure' _

/-- `bk_forkL` at the frame of `BodyKeepAt` (the labels of the tree's entries). -/
theorem bk_forkL_labs (nex : NextL S) (rc : Nat) :
    BK (fun x => x ∈ Labs (entries nex.laz)) (forkL nex rc : CM Map (NextL S × NextL S)) :=
  bk_forkL fun e he => List.mem_map_of_mem he

end Fork

/-! ## `+sect`: every body kept -/

section Sect
variable {E : Nat → Prop}

theorem bk_sectStep {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)} (acc : SectAcc Map) (k : Nat) :
    BK E (sectStep rid yes made acc k : CM Map (SectAcc Map)) :=
  BK.ofBlocks fun g x g' e => by
    unfold sectStep at e
    split at e
    · cases e; exact ⟨Nat.le_refl _, rfl⟩
    · split at e
      · cases e; exact ⟨Nat.le_refl _, rfl⟩
      · split at e
        · cases e; exact ⟨Nat.le_refl _, rfl⟩
        · cases e; exact ⟨Nat.le_refl _, rfl⟩

/-- **The thread of `+sect` keeps every body**: it changes the join's parameters and the ends' arguments
only. -/
theorem bk_sectThread {rid o0end o1end : Nat} {cB cW : Map (Nat × List Nat)} :
    BK E (sectThread rid o0end o1end cB cW : CM Map Unit) := fun g x g' e => by
  unfold sectThread at e
  obtain ⟨b0, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, -, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · split at e
    · cases e
    · obtain ⟨bt, -, e⟩ := Option.bind_eq_some_iff.mp e
      have hl : ∀ args b b', lensHop args b = some b' → b'.body = b.body := fun args b b' h => by
        unfold lensHop at h
        split at h
        · cases h; rfl
        · cases h
      exact (BK.bind' (BK.foldlM' (fun a k => bk_sectStep a k) _ _) fun _ =>
        BK.bind' (BK.foldlM' (fun a k => bk_sectStep a k) _ _) fun _ =>
        BK.bind' (BK.jabBlock' fun b b' h => by cases h; rfl) fun _ =>
        BK.bind' (BK.jabBlock' (hl _)) fun _ => BK.jabBlock' (hl _)) g x g' e
  · cases e

/-- **`+sect` keeps every old body**: it writes only its two fresh blocks. -/
theorem bk_sect {nex0 nex1 : NextL S} {o0end o1end : Nat} {rb : List Nat} {cB cW : Map (Nat × List Nat)} :
    BK E (sect nex0 nex1 o0end o1end rb cB cW : CM Map (Lazy S × Nat × Nat)) := by
  unfold sect
  split
  · exact BK.fail
  · refine BK.emitF fun o0b => BK.emitF fun o1b => ?_
    refine BK.bind' (BK.setTag' _ _) fun _ => BK.bind' (BK.setTag' _ _) fun _ => ?_
    refine BK.bind' BK.get' fun g => ?_
    dsimp only
    split
    · exact BK.ite' _ BK.fail (BK.ite' _ BK.fail (BK.pure' _))
    · exact BK.bind' bk_sectThread fun _ => BK.ite' _ BK.fail (BK.ite' _ BK.fail (BK.pure' _))

end Sect

/-! ## The neutral steps: a step that does not read the bodies -/

/-- **A step that does not read the bodies and keeps the old blocks keeps every old body up to ops in
front** (track U7; `tieGrow_ofSim`'s pattern): run from the state with every body stripped
(`simB_strip`), it puts the same ops in front of each old body. -/
theorem bodyKeep_ofSim {α : Type} {m : CM Map α} (hf : FreshNJ m) (hs : SimM m) (E : Nat → Prop) :
    ∀ g x g', LabLt g → m g = some (x, g') → g.bo ≤ g'.bo ∧ BodyKeep E g g' := by
  intro g x g' L e
  have hX : ∀ o ∈ HoonMapKeys.keys g.blocks, o < g.bo := fun o ho => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((HoonMapKeys.mem_keys _ _).mp ho)
    exact L o b hb
  obtain ⟨g1, -, sb⟩ := hs.sim _ g _ x g' (simB_strip hX) e
  obtain ⟨hbo, -, hsame, -⟩ := hf g x g' L e
  refine ⟨hbo, fun o b ho _ hb => ?_⟩
  obtain ⟨b', hb', -, -⟩ := (hsame o ho).1 b hb
  have hk := sb.blocks o
  have hmem : o ∈ HoonMapKeys.keys g.blocks := (HoonMapKeys.mem_keys _ _).mpr (by rw [hb]; rfl)
  have hbd : stripBd (HoonMapKeys.keys g.blocks) g o = b.body := by simp [stripBd, hmem, hb]
  rw [hb', hbd] at hk
  cases h1 : HoonMap.get g1.blocks o with
  | none => rw [h1] at hk; cases hk
  | some b1 =>
    rw [h1] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    exact ⟨b', b1.body, hb', by rw [hk]; rfl⟩

/-! ## `SimM` of the neutral steps `CompSimBody.lean` did not cover

With these, every constructor lemma of the class `NC` (`Ska/RawInvCLKURunS.lean`, `nc_runLC_n0` / `_n1`)
has a `SimM` twin: `SimM.re'` .. `SimM.proxy'`, `simM_sureRequireLook`, `simM_kernLoop`, `simM_splitL`,
`simM_intoL`, `simM_copyL`, `simM_pastL`, `simM_simpleNextL`, `simM_bombL`, `simM_doneBlocks`,
`simM_runLC`, and the four below; `NC.ofQM` takes any quiet step, so a field `SimM m` of `NC` makes it take
`SimM m` too. -/

theorem simM_lazyBound (nex : NextL S) (region : List Nat) : SimM (lazyBound nex region : CM Map (NextL S)) := by
  unfold lazyBound; simb

theorem simM_pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    SimM (pastIfL snd nex nom region : CM Map (NextL S)) := by
  unfold pastIfL; simb

theorem simM_collapseHead (nedSure : Need) (there : Nat) : SimM (collapseHead nedSure there : CM Map (Nat × Nat)) := by
  unfold collapseHead; simb

theorem simM_copyAll : ∀ (nex : NextL S) (bys : List (Lazy S)), SimM (copyAll nex bys : CM Map (NextL S))
  | nex, [] => by rw [copyAll]; exact SimM.pure' _
  | nex, b :: rest => by rw [copyAll]; exact SimM.bind' (simM_copyL _ _) fun n => simM_copyAll n rest

#check @simM_lazyBound
#check @simM_pastIfL
#check @simM_collapseHead
#check @simM_copyAll
#check @BodyKeep.refl
#check @BodyKeep.trans
#check @BodyKeep.mono
#check @BodyKeep.of_blocks
#check @BodyKeep.put
#check @BK
#check @BK.bindF
#check @BK.ooF
#check @BK.emitF
#check @BK.addOps'
#check @BK.insertHop'
#check @BK.jabBlock'
#check @bk_forkNeed
#check @bk_forkSure
#check @bk_forkLoop
#check @bk_forkL
#check @bk_forkL_labs
#check @bk_sect
#check @bodyKeep_ofSim

end Raw
end SkaModel
end Formalization

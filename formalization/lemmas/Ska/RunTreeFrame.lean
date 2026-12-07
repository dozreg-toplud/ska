import lemmas.Ska.DownParTree
import lemmas.Ska.RunTotalLeap
import lemmas.Ska.RawInvCLCopyMerge
import lemmas.Ska.CompGenConsC

/-!
# The trees of a goal stack, one entry at a time: the frame every consumer of the run calculus shares (track W28l)

A consumer of `kuStepsGS_of` (`DI` of `DownParV*.lean`, `MI` of `MeanRun.lean`) reads the trees of the
stack through a clause on each ENTRY: its label and its sure need.  `DI`'s is "each register of the entry
is one of the old trees' at that label" (`TW`, `ESub`), `MI`'s is `MeanSureAt` (the root of a `%mean`
entry keyed there).  The walks over a tree that keep the state (`+lazy-leap`, the loop of `+leap`) are
stated here ONCE over any clause `Q : Nat → Sure S → Prop` kept by one node of the walk; `DI`'s register
lemmas of `DownParTreeLeap.lean` are their instances at `Q := regsIn M` (`allE_regsIn`).

* `AllE Q L` (`Q` at every entry of `L`), `.append`, `.cons`, `.sub`, `allE_fEs`, `allE_treeEs`.
* **`allE_regsIn`**: `AllE (regsIn M) L` is "every register of `L` at a label is one of `M`'s there".
* `LeapKeeps p s Q` (one node of `+lazy-leap`), **`allE_lazyLeap`** (mutual with `allE_leapForks`,
  `allE_leapBonds`), **`allE_leapLoop`**, **`allE_leap`** (`+leap`: the rest and the parts, rooted at
  the target, meet `Q` where the goal's tree does).
* Track W28m: `Walk2` (moved from `DownParTreeSplit.lean`), `WalkKeeps node K Q` (one node of `split-loop`
  keeps a clause `Q g` that may READ THE STATE, moved along a preorder `K`), **`allE_walkLoop`** (mutual
  with `allE_walkForks`, `allE_walkBonds`): the walk of `+split` / `+into` once; `DI`'s `tw_walkLoop` is its
  instance at `RegsFresh` (`DownParTreeSplit.lean`), `MI`'s split at `MeanSureAt` (`MeanRun.lean`).
* Track W28n, the merge of `+copy` per label: `JoinSure` (one node of `+copy-lazy`: `+copy-need-make-ops` of
  the two needs, the union of the looks), `JoinsOf La Lb Lc` (every entry of `Lc` is one of `La` or of `Lb`,
  or at its label a join of one of each), **`joins_copyLazyL`** (mutual with `joins_mergeForks`,
  `joins_mergeBonds`), **`allE_joins`** (a clause kept by a merge, from a join law at the joined pairs).
* Track W28p: **`allE_fromL`** (mutual with `allE_fromForks`, `allE_fromBonds`): `+from` per entry, from a
  node law of `+from-sure`; `DI`'s `tw_fromL` (`DownParTreeLeaf.lean`) is its instance at `regsIn`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S]

/-! ## A clause at every entry -/

/-- **A per-entry clause on a list of entries**: `Q` at the label and the sure need of every entry. -/
def AllE (Q : Nat → Sure S → Prop) (L : List (Nat × Lazy S)) : Prop := ∀ e ∈ L, Q e.1 e.2.sure

theorem AllE.append {Q : Nat → Sure S → Prop} {A B : List (Nat × Lazy S)} :
    AllE Q (A ++ B) ↔ AllE Q A ∧ AllE Q B := by
  simp only [AllE, List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

theorem AllE.cons {Q : Nat → Sure S → Prop} {e : Nat × Lazy S} {L : List (Nat × Lazy S)} :
    AllE Q (e :: L) ↔ Q e.1 e.2.sure ∧ AllE Q L := by
  simp only [AllE, List.mem_cons, forall_eq_or_imp]

theorem AllE.sub {Q : Nat → Sure S → Prop} {L L' : List (Nat × Lazy S)} (h : AllE Q L) (hs : ∀ e ∈ L', e ∈ L) :
    AllE Q L' := fun e he => h e (hs e he)

/-- A forest rooted at `t`: the clause at each tree. -/
theorem allE_fEs {Q : Nat → Sure S → Prop} {Ls : List (Lazy S)} {t : Nat} :
    AllE Q (fEs Ls t) ↔ ∀ l ∈ Ls, AllE Q (treeEs l t) := by
  simp only [AllE, fEs, List.mem_flatMap]
  constructor
  · intro h l hl e he; exact h e ⟨l, hl, he⟩
  · rintro h e ⟨l, hl, he⟩; exact h l hl e he

theorem allE_fEs_append {Q : Nat → Sure S → Prop} {A B : List (Lazy S)} {t : Nat} :
    AllE Q (fEs (A ++ B) t) ↔ AllE Q (fEs A t) ∧ AllE Q (fEs B t) := by
  rw [fEs, List.flatMap_append]; exact AllE.append

/-- A tree rooted at `t`: the clause at its root and at its entries. -/
theorem allE_treeEs {Q : Nat → Sure S → Prop} {l : Lazy S} {t : Nat} :
    AllE Q (treeEs l t) ↔ Q t l.sure ∧ AllE Q (bondEntries l.bond ++ forkEntries l.fork) := by
  rw [treeEs, AllE.cons, entries_parts]

/-- **`DI`'s clause** (track C10's `TW`, `ESub`): each register of the entry is one of `M`'s at its label. -/
def regsIn (M : List (Nat × Lazy S)) (z : Nat) (sur : Sure S) : Prop := ∀ q ∈ flattenNeed sur.ned, TW M z q

/-- **`AllE (regsIn M) L` is the per-label inclusion of the registers.** -/
theorem allE_regsIn {L M : List (Nat × Lazy S)} : AllE (regsIn M) L ↔ ∀ z q, TW L z q → TW M z q := by
  constructor
  · rintro h z q ⟨e, he, rfl, hq⟩; exact h e he q hq
  · intro h e he q hq; exact h e.1 q ⟨e, he, rfl, hq⟩

/-! ## The trace of a cut of a tree (track W28q) -/

/-- **One node of a walk, as its trace records it** (track W28q): the label, the sure need read there and
the two halves made of it. -/
structure WNode (α : Type) where
  lab : Nat
  src : Sure α
  sh : Sure α
  st : Sure α

/-- An entry's label and sure need. -/
def labSure (e : Nat × Lazy S) : Nat × Sure S := (e.1, e.2.sure)

/-- **The trace of a cut of a tree into two halves** (track W28q): over the entries `L`, making the halves'
entries `Lh`, `Lt`, one node per entry of `L`, IN ORDER, each meeting the node predicate `N`; each half's
entries are, in order, a part of the nodes' halves (a pruned node has none).  `split-loop` (`trace_walkLoop`,
at `WNode.Ran`) and `+lazy-leap` (`trace_lazyLeap`, at `LeapNode`) are its instances. -/
def WTrace (N : WNode S → Prop) (L Lh Lt : List (Nat × Lazy S)) : Prop :=
  ∃ T : List (WNode S), T.map (fun t => (t.lab, t.src)) = L.map labSure ∧ (∀ t ∈ T, N t) ∧
    (Lh.map labSure).Sublist (T.map fun t => (t.lab, t.sh)) ∧ (Lt.map labSure).Sublist (T.map fun t => (t.lab, t.st))

section WTraceL
variable {N : WNode S → Prop}

theorem WTrace.nil : WTrace N [] [] [] :=
  ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, List.Sublist.slnil, List.Sublist.slnil⟩

theorem WTrace.append {L1 Lh1 Lt1 L2 Lh2 Lt2 : List (Nat × Lazy S)}
    (h1 : WTrace N L1 Lh1 Lt1) (h2 : WTrace N L2 Lh2 Lt2) : WTrace N (L1 ++ L2) (Lh1 ++ Lh2) (Lt1 ++ Lt2) := by
  obtain ⟨T1, m1, r1, a1, b1⟩ := h1
  obtain ⟨T2, m2, r2, a2, b2⟩ := h2
  refine ⟨T1 ++ T2, by rw [List.map_append, List.map_append, m1, m2], fun t ht => ?_, ?_, ?_⟩
  · exact (List.mem_append.mp ht).elim (r1 t) (r2 t)
  · rw [List.map_append, List.map_append]; exact a1.append a2
  · rw [List.map_append, List.map_append]; exact b1.append b2

theorem WTrace.cons {L Lh Lt : List (Nat × Lazy S)} {t : WNode S} {l lh lt : Lazy S}
    (hr : N t) (hl : l.sure = t.src) (hh : lh.sure = t.sh) (ht : lt.sure = t.st) (h : WTrace N L Lh Lt) :
    WTrace N ((t.lab, l) :: L) ((t.lab, lh) :: Lh) ((t.lab, lt) :: Lt) := by
  obtain ⟨T, m, r, a, b⟩ := h
  refine ⟨t :: T, by simp [m, labSure, hl], fun u hu => ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact hr
    · exact r u hu
  · simp only [List.map_cons, labSure, hh]; exact a.cons₂ _
  · simp only [List.map_cons, labSure, ht]; exact b.cons₂ _

/-- Fewer entries of the halves (in order). -/
theorem WTrace.sub {L Lh Lt Lh' Lt' : List (Nat × Lazy S)} (h : WTrace N L Lh Lt)
    (hh : Lh'.Sublist Lh) (ht : Lt'.Sublist Lt) : WTrace N L Lh' Lt' := by
  obtain ⟨T, m, r, a, b⟩ := h
  exact ⟨T, m, r, (hh.map _).trans a, (ht.map _).trans b⟩

/-- A weaker node predicate. -/
theorem WTrace.mono {N' : WNode S → Prop} {L Lh Lt : List (Nat × Lazy S)} (h : WTrace N L Lh Lt)
    (hN : ∀ t, N t → N' t) : WTrace N' L Lh Lt := by
  obtain ⟨T, m, r, a, b⟩ := h
  exact ⟨T, m, fun t ht => hN t (r t ht), a, b⟩

/-- **Every entry of a half is that half of a node of the trace**, whose source is an entry of `L`. -/
theorem WTrace.mem {L Lh Lt : List (Nat × Lazy S)} (h : WTrace N L Lh Lt) :
    (∀ e ∈ Lh, ∃ t : WNode S, N t ∧ (t.lab, t.src) ∈ L.map labSure ∧ t.lab = e.1 ∧ t.sh = e.2.sure) ∧
    (∀ e ∈ Lt, ∃ t : WNode S, N t ∧ (t.lab, t.src) ∈ L.map labSure ∧ t.lab = e.1 ∧ t.st = e.2.sure) := by
  obtain ⟨T, m, r, a, b⟩ := h
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨t, ht, he'⟩ := List.mem_map.mp (a.subset (List.mem_map_of_mem he))
    simp only [labSure, Prod.mk.injEq] at he'
    exact ⟨t, r t ht, m ▸ List.mem_map_of_mem ht, he'.1, he'.2⟩
  · obtain ⟨t, ht, he'⟩ := List.mem_map.mp (b.subset (List.mem_map_of_mem he))
    simp only [labSure, Prod.mk.injEq] at he'
    exact ⟨t, r t ht, m ▸ List.mem_map_of_mem ht, he'.1, he'.2⟩

/-- **The node predicate with the source**: each node's source is an entry of `L`. -/
theorem WTrace.withSrc {L Lh Lt : List (Nat × Lazy S)} (h : WTrace N L Lh Lt) :
    WTrace (fun t => N t ∧ (t.lab, t.src) ∈ L.map labSure) L Lh Lt := by
  obtain ⟨T, m, r, a, b⟩ := h
  exact ⟨T, m, fun t ht => ⟨r t ht, m ▸ List.mem_map_of_mem ht⟩, a, b⟩

/-- **A per-entry clause from the trace**: what one node makes of its source holds at every entry of the
halves. -/
theorem WTrace.allE {L Lh Lt : List (Nat × Lazy S)} (h : WTrace N L Lh Lt) {Q : Nat → Sure S → Prop}
    (hN : ∀ t : WNode S, N t → (t.lab, t.src) ∈ L.map labSure → Q t.lab t.sh ∧ Q t.lab t.st) : AllE Q (Lh ++ Lt) := by
  refine AllE.append.mpr ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨t, n, hm, hl, hs⟩ := h.mem.1 e he
    rw [← hl, ← hs]; exact (hN t n hm).1
  · obtain ⟨t, n, hm, hl, hs⟩ := h.mem.2 e he
    rw [← hl, ← hs]; exact (hN t n hm).2

/-- **Every entry of a half has a source**: an entry of `L` at its label of which it is a half. -/
theorem WTrace.source {L Lh Lt : List (Nat × Lazy S)} (h : WTrace N L Lh Lt)
    (P : Nat → Sure S → Sure S → Prop) (hP : ∀ t : WNode S, N t → P t.lab t.src t.sh ∧ P t.lab t.src t.st) :
    ∀ e ∈ Lh ++ Lt, ∃ l ∈ L, l.1 = e.1 ∧ P e.1 l.2.sure e.2.sure := by
  have src : ∀ t : WNode S, (t.lab, t.src) ∈ L.map labSure → ∃ l ∈ L, l.1 = t.lab ∧ l.2.sure = t.src := fun t ht => by
    obtain ⟨l, hl, he⟩ := List.mem_map.mp ht
    simp only [labSure, Prod.mk.injEq] at he
    exact ⟨l, hl, he.1, he.2⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨t, n, hm, hl, hs⟩ := h.mem.1 e he
    obtain ⟨l, hl', h1, h2⟩ := src t hm
    exact ⟨l, hl', h1.trans hl, by rw [← hl, h2, ← hs]; exact (hP t n).1⟩
  · obtain ⟨t, n, hm, hl, hs⟩ := h.mem.2 e he
    obtain ⟨l, hl', h1, h2⟩ := src t hm
    exact ⟨l, hl', h1.trans hl, by rw [← hl, h2, ← hs]; exact (hP t n).2⟩

/-- Two different members of a pairwise list, for a symmetric relation. -/
theorem pairwise_of_ne {α : Type} {R : α → α → Prop} (hs : ∀ {x y}, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: l, P, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at P
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]; exact P.1 b h2
    · rw [h2]; exact hs (P.1 a h1)
    · exact pairwise_of_ne hs P.2 h1 h2 hne

/-- **The two halves are apart where their sources are** (track W28q, for `OS` at `+split` and `+leap`):
a symmetric clause `C` between the nodes' sources, pairwise along `L` (two nodes are two entries), carried
to the halves by a node law (a node's own two halves meet `C`) and a law per half (a half meets what its
source meets). -/
theorem WTrace.cross {L Lh Lt : List (Nat × Lazy S)} (h : WTrace N L Lh Lt)
    (C : Nat × Sure S → Nat × Sure S → Prop) (hs : ∀ {a b}, C a b → C b a) (hL : (L.map labSure).Pairwise C)
    (hn : ∀ t : WNode S, N t → C (t.lab, t.sh) (t.lab, t.st))
    (hh : ∀ t : WNode S, N t → ∀ b, C (t.lab, t.src) b → C (t.lab, t.sh) b ∧ C (t.lab, t.st) b) :
    ∀ l ∈ Lh, ∀ m ∈ Lt, C (labSure l) (labSure m) := by
  obtain ⟨T, m, r, a, b⟩ := h
  rw [← m, List.pairwise_map] at hL
  intro l hl m' hm
  obtain ⟨t1, h1, e1⟩ := List.mem_map.mp (a.subset (List.mem_map_of_mem hl))
  obtain ⟨t2, h2, e2⟩ := List.mem_map.mp (b.subset (List.mem_map_of_mem hm))
  rw [← e1, ← e2]
  by_cases e12 : t1 = t2
  · subst e12; exact hn t1 (r t1 h1)
  · have c12 := pairwise_of_ne hs hL h1 h2 e12
    exact (hh t2 (r t2 h2) _ (hs ((hh t1 (r t1 h1) _ c12).1))).2 |> hs

/-- **Each half is apart within itself where the tree is** (track W28q, for `+leap`'s next cut): a
symmetric clause between the sources, pairwise along `L`, carried to each half's entries by the law per
half. -/
theorem WTrace.within {L Lh Lt : List (Nat × Lazy S)} (h : WTrace N L Lh Lt)
    (C : Nat × Sure S → Nat × Sure S → Prop) (hs : ∀ {a b}, C a b → C b a) (hL : (L.map labSure).Pairwise C)
    (hh : ∀ t : WNode S, N t → ∀ b, C (t.lab, t.src) b → C (t.lab, t.sh) b ∧ C (t.lab, t.st) b) :
    (Lh.map labSure).Pairwise C ∧ (Lt.map labSure).Pairwise C := by
  obtain ⟨T, m, r, a, b⟩ := h
  rw [← m, List.pairwise_map] at hL
  refine ⟨List.Pairwise.sublist a ?_, List.Pairwise.sublist b ?_⟩ <;> rw [List.pairwise_map] <;>
    refine hL.imp_of_mem fun {t u} ht hu c => ?_
  · exact hs ((hh u (r u hu) _ (hs ((hh t (r t ht) _ c).1))).1)
  · exact hs ((hh u (r u hu) _ (hs ((hh t (r t ht) _ c).2))).2)

end WTraceL

theorem bondEntries_filter_sublist (p : Nat × Lazy S → Bool) :
    ∀ b : List (Nat × Lazy S), (bondEntries (b.filter p)).Sublist (bondEntries b)
  | [] => List.Sublist.slnil
  | (o, l) :: rest => by
    rw [List.filter_cons]
    split
    · simp only [bondEntries]; exact (bondEntries_filter_sublist p rest).append_left _
    · simp only [bondEntries]; exact (bondEntries_filter_sublist p rest).trans (List.sublist_append_right _ _)

theorem forkEntries_filter_sublist (p : ForkE S → Bool) :
    ∀ f : List (ForkE S), (forkEntries (f.filter p)).Sublist (forkEntries f)
  | [] => List.Sublist.slnil
  | ((oy, y), (on, n)) :: rest => by
    rw [List.filter_cons]
    split
    · simp only [forkEntries]; exact (forkEntries_filter_sublist p rest).append_left _
    · simp only [forkEntries]; exact (forkEntries_filter_sublist p rest).trans (List.sublist_append_right _ _)

/-- **The entries of a pruned tree are, in order, a part of the tree's** (`entries_prune_sub` in order). -/
theorem entries_prune_sublist (s : Sure S) (f : List (ForkE S)) (b : List (Nat × Lazy S)) :
    (entries (lazyPrune (mk s f b))).Sublist (bondEntries b ++ forkEntries f) := by
  simp only [lazyPrune, sure_mk, fork_mk, bond_mk, entries]
  exact (bondEntries_filter_sublist _ b).append (forkEntries_filter_sublist _ f)

/-! ## `+lazy-leap` and `+leap` over any clause -/

/-- **One node of `+lazy-leap` keeps `Q`**: both parts of a cut sure need meet `Q` at the node's label. -/
def LeapKeeps (p s : Nat) (Q : Nat → Sure S → Prop) : Prop :=
  ∀ (o : Nat) (sur : Sure S) cut (sb sr : Sure S), needCut p sur.ned = some cut → lzS p s sur cut = some (sb, sr) →
    Q o sur → Q o sb ∧ Q o sr

/-- The entries of a pruned tree are the tree's. -/
theorem AllE.prune {Q : Nat → Sure S → Prop} {sur : Sure S} {f : List (ForkE S)} {b : List (Nat × Lazy S)}
    (h : AllE Q (bondEntries b ++ forkEntries f)) : AllE Q (entries (lazyPrune (mk sur f b))) :=
  fun e he => h e (by have := entries_prune_sub _ e he; rwa [entries_parts] at this)

/-- **One node of `+lazy-leap`** at the axes `p`, `s` (track W28q: the node predicate of its trace). -/
def LeapNode (p s : Nat) (t : WNode S) : Prop :=
  ∃ cut, needCut p t.src.ned = some cut ∧ lzS p s t.src cut = some (t.sh, t.st)

mutual
/-- **The trace of `+lazy-leap`** (track W28q, the shared part of `allE_lazyLeap`): one node per entry of
the tree (rooted at `t`), each a cut of its sure need. -/
theorem trace_lazyLeap (p s : Nat) : ∀ (l b r : Lazy S) (t : Nat), lazyLeap p s l = some (b, r) →
    WTrace (LeapNode p s) ((t, l) :: entries l) ((t, b) :: entries b) ((t, r) :: entries r)
  | mk sur fk bd, b, r, t, h => by
    obtain ⟨cut, sb, sr, fs, bs, hc, hs, hf, hb, rfl, rfl⟩ := lazyLeap_some h
    have BF := (trace_leapBonds p s bd bs hb).append (trace_leapForks p s fk fs hf)
    have C := WTrace.cons (t := WNode.mk t sur sb sr) (l := mk sur fk bd)
      (lh := lazyPrune (mk sb (fs.map Prod.fst) (bs.map Prod.fst)))
      (lt := lazyPrune (mk sr (fs.map Prod.snd) (bs.map Prod.snd))) ⟨cut, hc, hs⟩ rfl rfl rfl BF
    rw [entries_parts]
    exact C.sub ((entries_prune_sublist _ _ _).cons₂ _) ((entries_prune_sublist _ _ _).cons₂ _)

theorem trace_leapForks (p s : Nat) : ∀ (fk : List (ForkE S)) (fs : List (ForkE S × ForkE S)),
    leapForks p s fk = some fs →
    WTrace (LeapNode p s) (forkEntries fk) (forkEntries (fs.map Prod.fst)) (forkEntries (fs.map Prod.snd))
  | [], fs, h => by rw [leapForks_nil h]; exact WTrace.nil
  | ((oy, y), (on, n)) :: rest, fs, h => by
    obtain ⟨yb, yr, nb, nr, rs, hy, hn, hr, rfl⟩ := leapForks_cons h
    simp only [List.map_cons, forkEntries]
    exact ((trace_lazyLeap p s y yb yr oy hy).append (trace_lazyLeap p s n nb nr on hn)).append
      (trace_leapForks p s rest rs hr)

theorem trace_leapBonds (p s : Nat) : ∀ (bd : List (Nat × Lazy S)) (bs : List ((Nat × Lazy S) × (Nat × Lazy S))),
    leapBonds p s bd = some bs →
    WTrace (LeapNode p s) (bondEntries bd) (bondEntries (bs.map Prod.fst)) (bondEntries (bs.map Prod.snd))
  | [], bs, h => by rw [leapBonds_nil h]; exact WTrace.nil
  | (o, l) :: rest, bs, h => by
    obtain ⟨lb, lr, rs, hl, hr, rfl⟩ := leapBonds_cons h
    simp only [List.map_cons, bondEntries]
    exact (trace_lazyLeap p s l lb lr o hl).append (trace_leapBonds p s rest rs hr)
end

/-- What a clause at the entries says at a node of the trace (its source is one of them). -/
theorem allE_labSure {Q : Nat → Sure S → Prop} {L : List (Nat × Lazy S)} (h : AllE Q L) {o : Nat} {sur : Sure S}
    (hm : (o, sur) ∈ L.map labSure) : Q o sur := by
  obtain ⟨l, hl, he⟩ := List.mem_map.mp hm
  simp only [labSure, Prod.mk.injEq] at he
  rw [← he.1, ← he.2]; exact h l hl

/-- **`+lazy-leap` keeps a per-entry clause** that one node keeps: every entry of the two results (rooted
at `t`) meets `Q` when the tree's entries do.  (Track W28q: the instance of `trace_lazyLeap`, statement
unchanged.) -/
theorem allE_lazyLeap {p s : Nat} {Q : Nat → Sure S → Prop} (hQ : LeapKeeps p s Q)
    (l b r : Lazy S) (t : Nat) (h : lazyLeap p s l = some (b, r)) (hA : AllE Q ((t, l) :: entries l)) :
    AllE Q (((t, b) :: entries b) ++ ((t, r) :: entries r)) :=
  (trace_lazyLeap p s l b r t h).allE fun u ⟨cut, hc, hs⟩ hm => hQ u.lab u.src cut u.sh u.st hc hs (allE_labSure hA hm)

theorem allE_leapForks {p s : Nat} {Q : Nat → Sure S → Prop} (hQ : LeapKeeps p s Q)
    (fk : List (ForkE S)) (fs : List (ForkE S × ForkE S)) (h : leapForks p s fk = some fs) (hA : AllE Q (forkEntries fk)) :
    AllE Q (forkEntries (fs.map Prod.fst) ++ forkEntries (fs.map Prod.snd)) :=
  (trace_leapForks p s fk fs h).allE fun u ⟨cut, hc, hs⟩ hm => hQ u.lab u.src cut u.sh u.st hc hs (allE_labSure hA hm)

theorem allE_leapBonds {p s : Nat} {Q : Nat → Sure S → Prop} (hQ : LeapKeeps p s Q)
    (bd : List (Nat × Lazy S)) (bs : List ((Nat × Lazy S) × (Nat × Lazy S))) (h : leapBonds p s bd = some bs)
    (hA : AllE Q (bondEntries bd)) : AllE Q (bondEntries (bs.map Prod.fst) ++ bondEntries (bs.map Prod.snd)) :=
  (trace_leapBonds p s bd bs h).allE fun u ⟨cut, hc, hs⟩ hm => hQ u.lab u.src cut u.sh u.st hc hs (allE_labSure hA hm)

/-- **The loop of `+leap` keeps `Q`**: the rest keeps the sure need it is given, its entries and the parts
(rooted at `t`) meet `Q` when the label tree and the parts found so far do. -/
theorem allE_leapLoop {Q : Nat → Sure S → Prop} (hQ : ∀ p s, LeapKeeps p s Q) (sur : Sure S) (t : Nat) :
    ∀ (pas : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S)) (rest : Lazy S) (bys' : List (Lazy S)),
      leapLoop sur pas lab bys = some (some (rest, bys')) → AllE Q (fEs (lab :: bys) t) →
      rest.sure = sur ∧ AllE Q (entries rest) ∧ AllE Q (fEs bys' t)
  | [], lab, bys, rest, bys', h, hI => by
    simp only [leapLoop] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [fEs, List.flatMap_cons, AllE.append, treeEs, AllE.cons] at hI
      refine ⟨rfl, ?_, hI.2⟩
      rw [entries_parts]; rw [entries_parts] at hI; exact hI.1.2
  | (p, s) :: ps, lab, bys, rest, bys', h, hI => by
    simp only [leapLoop] at h
    obtain ⟨⟨b, r⟩, hbr, h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at h
    split at h
    · exact allE_leapLoop hQ sur t ps lab bys rest bys' h hI
    · refine allE_leapLoop hQ sur t ps r (b :: bys) rest bys' h ?_
      rw [fEs, List.flatMap_cons, AllE.append] at hI
      have E := AllE.append.mp (allE_lazyLeap (hQ p s) lab b r t hbr hI.1)
      simp only [fEs, List.flatMap_cons, AllE.append]
      exact ⟨E.2, E.1, hI.2⟩

/-- **`+leap` keeps a per-entry clause** that every node of `+lazy-leap` keeps and the bunt sure meets at the
target: the rest and the parts, rooted at `t`, meet `Q` where the goal's tree does. -/
theorem allE_leap {Q : Nat → Sure S → Prop} (hQ : ∀ p s, LeapKeeps p s Q) {t : Nat} (hb : Q t Sure.bunt)
    {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)} (h : leap laz q r = some (some (rest, bys)))
    (hA : AllE Q (treeEs laz t)) : AllE Q (fEs (rest :: bys) t) := by
  unfold leap at h
  split at h
  · cases h
  obtain ⟨pas, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [allE_treeEs] at hA
  obtain ⟨hs, he, hb'⟩ := allE_leapLoop hQ laz.sure t pas (mk Sure.bunt laz.fork laz.bond) [] rest bys h
    (by simp only [fEs, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact allE_treeEs.mpr ⟨hb, hA.2⟩)
  simp only [fEs, List.flatMap_cons, AllE.append]
  exact ⟨AllE.cons.mpr ⟨by rw [hs]; exact hA.1, he⟩, hb'⟩

/-! ## `+from` (track W28p) -/

mutual
/-- **`+from` keeps a per-entry clause** (track W28p): `+from-sure` at every node, the labels kept; every
entry of the new tree (rooted at `t`) meets `Q'` where the old tree's meet `Q` and one node takes `Q` to
`Q'`.  `DI`'s `tw_fromL` is its instance at `regsIn`, `MI`'s at `MeanSureAt`. -/
theorem allE_fromL {Q Q' : Nat → Sure S → Prop} (axe : Nat)
    (hQ : ∀ o s s', fromSure axe s = some s' → Q o s → Q' o s') :
    ∀ (l l' : Lazy S) (t : Nat), fromL axe l = some l' → AllE Q ((t, l) :: entries l) → AllE Q' ((t, l') :: entries l')
  | mk s f b, l', t, h, hA => by
    unfold fromL at h
    rw [AllE.cons] at hA
    split at h
    · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [entries_ofSure]
      exact AllE.cons.mpr ⟨hQ _ _ _ hs hA.1, fun e he => absurd he List.not_mem_nil⟩
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f', hf, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h0, hE⟩ := hA
      simp only [entries] at hE ⊢
      obtain ⟨hB, hF⟩ := AllE.append.mp hE
      exact AllE.cons.mpr ⟨hQ _ _ _ hs h0,
        AllE.append.mpr ⟨allE_fromBonds axe hQ b b' hb hB, allE_fromForks axe hQ f f' hf hF⟩⟩

theorem allE_fromForks {Q Q' : Nat → Sure S → Prop} (axe : Nat)
    (hQ : ∀ o s s', fromSure axe s = some s' → Q o s → Q' o s') :
    ∀ (f f' : List (ForkE S)), fromForks axe f = some f' → AllE Q (forkEntries f) → AllE Q' (forkEntries f')
  | [], f', h, hA => by
    simp only [fromForks, Option.some.injEq] at h
    subst h; exact fun e he => by simp [forkEntries] at he
  | ((oy, y), (on, n)) :: rest, f', h, hA => by
    simp only [fromForks] at h
    obtain ⟨y', hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n', hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [forkEntries] at hA ⊢
    obtain ⟨hA1, hR⟩ := AllE.append.mp hA
    obtain ⟨hY, hN⟩ := AllE.append.mp hA1
    exact AllE.append.mpr ⟨AllE.append.mpr ⟨allE_fromL axe hQ y y' oy hy hY, allE_fromL axe hQ n n' on hn hN⟩,
      allE_fromForks axe hQ rest r' hr hR⟩

theorem allE_fromBonds {Q Q' : Nat → Sure S → Prop} (axe : Nat)
    (hQ : ∀ o s s', fromSure axe s = some s' → Q o s → Q' o s') :
    ∀ (b b' : List (Nat × Lazy S)), fromBonds axe b = some b' → AllE Q (bondEntries b) → AllE Q' (bondEntries b')
  | [], b', h, hA => by
    simp only [fromBonds, Option.some.injEq] at h
    subst h; exact fun e he => by simp [bondEntries] at he
  | (o, l) :: rest, b', h, hA => by
    simp only [fromBonds] at h
    obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [bondEntries] at hA ⊢
    obtain ⟨hL, hR⟩ := AllE.append.mp hA
    exact AllE.append.mpr ⟨allE_fromL axe hQ l l' o hl hL, allE_fromBonds axe hQ rest r' hr hR⟩
end

/-! ## The walk of `split-loop` over a clause that reads the state (track W28m) -/

variable {Map : Type → Type} [HoonMap Map]

/-- **The walk of `split-loop`** at a node step `node` (`+split-sure`, `+into-sure`): the unfolding
equations of a loop and its turns over the forks and the bonds.  `splitLoop` and `intoLoopL axe` are its
instances (`walk2_split`, `walk2_into`).  (Moved here from `DownParTreeSplit.lean` by track W28m.) -/
structure Walk2 (node : Sure S → Nat → CM Map (Sure S × Sure S)) (loop : Lazy S → Nat → CM Map (Lazy S × Lazy S))
    (forks : List (ForkE S) → CM Map (List (ForkE S) × List (ForkE S)))
    (bonds : List (Nat × Lazy S) → CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) : Prop where
  eqLoop : ∀ s f b o, loop (mk s f b) o = (do
    let (sh, st) ← node s o
    if f.isEmpty && b.isEmpty then pure (ofSure sh, ofSure st) else do
    let (fh, ft) ← forks f
    let (bh, bt) ← bonds b
    pure (lazyPrune (mk sh fh bh), lazyPrune (mk st ft bt)))
  eqForks0 : forks [] = pure ([], [])
  eqForks1 : ∀ oy y on n rest, forks (((oy, y), (on, n)) :: rest) = (do
    let (yh, yt) ← loop y oy
    let (nh, nt) ← loop n on
    let (rh, rt) ← forks rest
    pure (((oy, yh), (on, nh)) :: rh, ((oy, yt), (on, nt)) :: rt))
  eqBonds0 : bonds [] = pure ([], [])
  eqBonds1 : ∀ o l rest, bonds ((o, l) :: rest) = (do
    let (lh, lt) ← loop l o
    let (rh, rt) ← bonds rest
    pure ((o, lh) :: rh, (o, lt) :: rt))

theorem walk2_split : Walk2 (Map := Map) (splitSure (S := S)) splitLoop splitForks splitBonds where
  eqLoop s f b o := by rw [splitLoop]
  eqForks0 := by rw [splitForks]
  eqForks1 oy y on n rest := by rw [splitForks]
  eqBonds0 := by rw [splitBonds]
  eqBonds1 o l rest := by rw [splitBonds]

theorem walk2_into (axe : Nat) : Walk2 (Map := Map) (intoSure (S := S) axe) (intoLoopL axe) (intoForks axe) (intoBonds axe) where
  eqLoop s f b o := by rw [intoLoopL]
  eqForks0 := by rw [intoForks]
  eqForks1 oy y on n rest := by rw [intoForks]
  eqBonds0 := by rw [intoBonds]
  eqBonds1 o l rest := by rw [intoBonds]

theorem AllE.mono {Q Q' : Nat → Sure S → Prop} {L : List (Nat × Lazy S)} (h : AllE Q L)
    (hq : ∀ o s, Q o s → Q' o s) : AllE Q' L := fun e he => hq _ _ (h e he)

/-- **One node of the walk keeps a clause that reads the state** (track W28m): `Q g` at the node before
gives `Q g'` at both halves after, and the step meets `K`; `Q` moves along `K`, a preorder (so a clause
met part way holds at the final state).  `DI`'s instance: the registers old at the label or fresh
(`walkKeeps_regs`); `MI`'s: the tree clause, with the root defined by `+split`'s `con`. -/
structure WalkKeeps (node : Sure S → Nat → CM Map (Sure S × Sure S)) (K : Comp.Gen Map → Comp.Gen Map → Prop)
    (Q : Comp.Gen Map → Nat → Sure S → Prop) : Prop where
  refl : ∀ g, K g g
  trans : ∀ {a b c : Comp.Gen Map}, K a b → K b c → K a c
  mono : ∀ {g g' : Comp.Gen Map}, K g g' → ∀ o s, Q g o s → Q g' o s
  node : ∀ (s : Sure S) (o : Nat) (g g' : Comp.Gen Map) (sh st : Sure S), node s o g = some ((sh, st), g') →
    Q g o s → K g g' ∧ Q g' o sh ∧ Q g' o st

section WalkE
variable {node : Sure S → Nat → CM Map (Sure S × Sure S)} {loop : Lazy S → Nat → CM Map (Lazy S × Lazy S)}
  {forks : List (ForkE S) → CM Map (List (ForkE S) × List (ForkE S))}
  {bonds : List (Nat × Lazy S) → CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))}
  {K : Comp.Gen Map → Comp.Gen Map → Prop} {Q : Comp.Gen Map → Nat → Sure S → Prop}


/-- **The node of a trace ran between `g` and `g'`** (a walk's node predicate): from a state the walk
reached from `g` (`K`), at the clause `Q` there, the node step made the halves, and the walk went on to `g'`
(`K`). -/
def WNode.Ran (node : Sure S → Nat → CM Map (Sure S × Sure S)) (K : Comp.Gen Map → Comp.Gen Map → Prop)
    (Q : Comp.Gen Map → Nat → Sure S → Prop) (g g' : Comp.Gen Map) (t : WNode S) : Prop :=
  ∃ g1 g2, K g g1 ∧ Q g1 t.lab t.src ∧ node t.src t.lab g1 = some ((t.sh, t.st), g2) ∧ K g2 g'

/-- **A node run between wider states.** -/
theorem WNode.Ran.widen {node : Sure S → Nat → CM Map (Sure S × Sure S)} {K : Comp.Gen Map → Comp.Gen Map → Prop}
    {Q : Comp.Gen Map → Nat → Sure S → Prop} (hK : WalkKeeps node K Q) {g0 g g' g1 : Comp.Gen Map} {t : WNode S}
    (h : t.Ran node K Q g g') (ka : K g0 g) (kb : K g' g1) : t.Ran node K Q g0 g1 := by
  obtain ⟨u1, u2, k1, q, e, k2⟩ := h
  exact ⟨u1, u2, hK.trans ka k1, q, e, hK.trans k2 kb⟩

mutual
/-- **The trace of the walk** (`split-loop` of `+split` and of `+into`; track W28q, the shared part of
`allE_walkLoop`): one node per entry of the tree (rooted at `o`), each run between the two states at the
clause `Q`. -/
theorem trace_walkLoop (W : Walk2 node loop forks bonds) (hK : WalkKeeps node K Q) :
    ∀ (l : Lazy S) (o : Nat) (g g' : Comp.Gen Map) (x : Lazy S × Lazy S),
    loop l o g = some (x, g') → AllE (Q g) ((o, l) :: entries l) →
    K g g' ∧ WTrace (WNode.Ran node K Q g g') ((o, l) :: entries l) ((o, x.1) :: entries x.1) ((o, x.2) :: entries x.2)
  | mk s f b, o, g, g', x, h, hA => by
    rw [W.eqLoop] at h
    obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    rw [AllE.cons, entries_parts, AllE.append] at hA
    obtain ⟨h0, hB, hF⟩ := hA
    obtain ⟨k1, -, -⟩ := hK.node s o g g1 sh st h1 h0
    have root : ∀ {g2 : Comp.Gen Map}, K g1 g2 → (WNode.mk o s sh st).Ran node K Q g g2 :=
      fun k => ⟨g, g1, hK.refl g, h0, h1, k⟩
    split at h
    · rename_i hfb
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨rfl, rfl⟩ := hfb
      refine ⟨k1, ?_⟩
      rw [entries_ofSure, entries_ofSure]
      exact WTrace.cons (t := WNode.mk o s sh st) (root (hK.refl _)) rfl rfl rfl WTrace.nil
    · obtain ⟨⟨fh, ft⟩, g2, h2, h⟩ := bind_some h
      dsimp only at h
      obtain ⟨⟨bh, bt⟩, g3, h3, h⟩ := bind_some h
      dsimp only at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k2, F⟩ := trace_walkForks W hK f g1 g2 _ h2 (hF.mono fun o s => hK.mono k1 o s)
      obtain ⟨k3, B⟩ := trace_walkBonds W hK b g2 g3 _ h3 (hB.mono fun o s => hK.mono (hK.trans k1 k2) o s)
      have k23 := hK.trans k2 k3
      refine ⟨hK.trans k1 k23, ?_⟩
      have BF := (B.mono fun t h => h.widen hK (hK.trans k1 k2) (hK.refl _)).append (F.mono fun t h => h.widen hK k1 k3)
      have C := WTrace.cons (t := WNode.mk o s sh st) (l := mk s f b) (lh := lazyPrune (mk sh fh bh))
        (lt := lazyPrune (mk st ft bt)) (root k23) rfl rfl rfl BF
      rw [entries_parts]
      exact C.sub ((entries_prune_sublist _ _ _).cons₂ _) ((entries_prune_sublist _ _ _).cons₂ _)

theorem trace_walkForks (W : Walk2 node loop forks bonds) (hK : WalkKeeps node K Q) :
    ∀ (f : List (ForkE S)) (g g' : Comp.Gen Map) (x : List (ForkE S) × List (ForkE S)),
    forks f g = some (x, g') → AllE (Q g) (forkEntries f) →
    K g g' ∧ WTrace (WNode.Ran node K Q g g') (forkEntries f) (forkEntries x.1) (forkEntries x.2)
  | [], g, g', x, h, _ => by
    rw [W.eqForks0] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hK.refl _, WTrace.nil⟩
  | ((oy, y), (on, n)) :: rest, g, g', x, h, hA => by
    rw [W.eqForks1] at h
    obtain ⟨⟨yh, yt⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨nh, nt⟩, g2, h2, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨rh, rt⟩, g3, h3, h⟩ := bind_some h
    dsimp only at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [forkEntries, AllE.append] at hA
    obtain ⟨⟨hY, hN⟩, hR⟩ := hA
    obtain ⟨k1, Y⟩ := trace_walkLoop W hK y oy g g1 _ h1 hY
    obtain ⟨k2, N⟩ := trace_walkLoop W hK n on g1 g2 _ h2 (hN.mono fun o s => hK.mono k1 o s)
    obtain ⟨k3, Rr⟩ := trace_walkForks W hK rest g2 g3 _ h3 (hR.mono fun o s => hK.mono (hK.trans k1 k2) o s)
    have k23 := hK.trans k2 k3
    refine ⟨hK.trans k1 k23, ?_⟩
    dsimp only at Y N Rr ⊢
    simp only [forkEntries]
    exact ((Y.mono fun t h => h.widen hK (hK.refl _) k23).append (N.mono fun t h => h.widen hK k1 k3)).append
      (Rr.mono fun t h => h.widen hK (hK.trans k1 k2) (hK.refl _))

theorem trace_walkBonds (W : Walk2 node loop forks bonds) (hK : WalkKeeps node K Q) :
    ∀ (b : List (Nat × Lazy S)) (g g' : Comp.Gen Map) (x : List (Nat × Lazy S) × List (Nat × Lazy S)),
    bonds b g = some (x, g') → AllE (Q g) (bondEntries b) →
    K g g' ∧ WTrace (WNode.Ran node K Q g g') (bondEntries b) (bondEntries x.1) (bondEntries x.2)
  | [], g, g', x, h, _ => by
    rw [W.eqBonds0] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hK.refl _, WTrace.nil⟩
  | (o, l) :: rest, g, g', x, h, hA => by
    rw [W.eqBonds1] at h
    obtain ⟨⟨lh, lt⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨rh, rt⟩, g2, h2, h⟩ := bind_some h
    dsimp only at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [bondEntries, AllE.append] at hA
    obtain ⟨hL, hR⟩ := hA
    obtain ⟨k1, Lt⟩ := trace_walkLoop W hK l o g g1 _ h1 hL
    obtain ⟨k2, Rr⟩ := trace_walkBonds W hK rest g1 g2 _ h2 (hR.mono fun o s => hK.mono k1 o s)
    refine ⟨hK.trans k1 k2, ?_⟩
    dsimp only at Lt Rr ⊢
    simp only [bondEntries]
    exact (Lt.mono fun t h => h.widen hK (hK.refl _) k2).append (Rr.mono fun t h => h.widen hK k1 (hK.refl _))
end

/-- **The walk keeps a per-entry clause** (`split-loop` of `+split` and of `+into`): every entry of the two
halves (rooted at `o`) meets `Q` at the final state when the tree's entries meet it at the first.  (Track
W28q: the instance of `trace_walkLoop`, statement unchanged.) -/
theorem allE_walkLoop (W : Walk2 node loop forks bonds) (hK : WalkKeeps node K Q)
    (l : Lazy S) (o : Nat) (g g' : Comp.Gen Map) (x : Lazy S × Lazy S)
    (h : loop l o g = some (x, g')) (hA : AllE (Q g) ((o, l) :: entries l)) :
    K g g' ∧ AllE (Q g') (((o, x.1) :: entries x.1) ++ ((o, x.2) :: entries x.2)) :=
  have T := trace_walkLoop W hK l o g g' x h hA
  ⟨T.1, T.2.allE fun t ⟨_, _, _, q, en, k2⟩ _ =>
    ⟨hK.mono k2 _ _ (hK.node _ _ _ _ _ _ en q).2.1, hK.mono k2 _ _ (hK.node _ _ _ _ _ _ en q).2.2⟩⟩

theorem allE_walkForks (W : Walk2 node loop forks bonds) (hK : WalkKeeps node K Q)
    (f : List (ForkE S)) (g g' : Comp.Gen Map) (x : List (ForkE S) × List (ForkE S))
    (h : forks f g = some (x, g')) (hA : AllE (Q g) (forkEntries f)) :
    K g g' ∧ AllE (Q g') (forkEntries x.1 ++ forkEntries x.2) :=
  have T := trace_walkForks W hK f g g' x h hA
  ⟨T.1, T.2.allE fun t ⟨_, _, _, q, en, k2⟩ _ =>
    ⟨hK.mono k2 _ _ (hK.node _ _ _ _ _ _ en q).2.1, hK.mono k2 _ _ (hK.node _ _ _ _ _ _ en q).2.2⟩⟩

theorem allE_walkBonds (W : Walk2 node loop forks bonds) (hK : WalkKeeps node K Q)
    (b : List (Nat × Lazy S)) (g g' : Comp.Gen Map) (x : List (Nat × Lazy S) × List (Nat × Lazy S))
    (h : bonds b g = some (x, g')) (hA : AllE (Q g) (bondEntries b)) :
    K g g' ∧ AllE (Q g') (bondEntries x.1 ++ bondEntries x.2) :=
  have T := trace_walkBonds W hK b g g' x h hA
  ⟨T.1, T.2.allE fun t ⟨_, _, _, q, en, k2⟩ _ =>
    ⟨hK.mono k2 _ _ (hK.node _ _ _ _ _ _ en q).2.1, hK.mono k2 _ _ (hK.node _ _ _ _ _ _ en q).2.2⟩⟩
end WalkE

/-! ## The merge of `+copy`, per label (track W28n) -/

section Join
variable [HoonMapKeys Map]

/-- **A join of two sure needs** (one node of `+copy-lazy`): the need `+copy-need-make-ops` makes of theirs
from some state, the union of their looks. -/
def JoinSure (s1 s2 s : Sure S) : Prop :=
  ∃ (g g1 : Comp.Gen Map) (ops : List Pole), copyNeed s1.ned s2.ned [] g = some ((s.ned, ops), g1) ∧
    s.lok = HoonSet.uni s1.lok s2.lok

/-- **The joins of a merge**: every entry of `Lc` is one of `La` or of `Lb`, or at its label a join of one
of each. -/
def JoinsOf (La Lb Lc : List (Nat × Lazy S)) : Prop :=
  ∀ e ∈ Lc, e ∈ La ∨ e ∈ Lb ∨ ∃ l m, (e.1, l) ∈ La ∧ (e.1, m) ∈ Lb ∧ JoinSure (Map := Map) l.sure m.sure e.2.sure

theorem JoinsOf.mono {La Lb Lc La' Lb' Lc' : List (Nat × Lazy S)} (h : JoinsOf (Map := Map) La Lb Lc)
    (ha : ∀ e ∈ La, e ∈ La') (hb : ∀ e ∈ Lb, e ∈ Lb') (hc : ∀ e ∈ Lc', e ∈ Lc) : JoinsOf (Map := Map) La' Lb' Lc' :=
  fun e he => (h e (hc e he)).imp (ha e) (Or.imp (hb e) fun ⟨l, m, h1, h2, h3⟩ => ⟨l, m, ha _ h1, hb _ h2, h3⟩)

theorem JoinsOf.append {La Lb L1 L2 : List (Nat × Lazy S)} (h1 : JoinsOf (Map := Map) La Lb L1)
    (h2 : JoinsOf (Map := Map) La Lb L2) : JoinsOf (Map := Map) La Lb (L1 ++ L2) :=
  fun e he => (List.mem_append.mp he).elim (h1 e) (h2 e)

theorem JoinsOf.left {La Lb Lc : List (Nat × Lazy S)} (h : ∀ e ∈ Lc, e ∈ La) : JoinsOf (Map := Map) La Lb Lc :=
  fun e he => Or.inl (h e he)

theorem JoinsOf.right {La Lb Lc : List (Nat × Lazy S)} (h : ∀ e ∈ Lc, e ∈ Lb) : JoinsOf (Map := Map) La Lb Lc :=
  fun e he => Or.inr (Or.inl (h e he))

/-- **A clause kept by a merge**: at every entry of `Lc`, from the clause at `La` and `Lb` and a join law at
each joined pair (which may read the pair's places in `La` and `Lb`). -/
theorem allE_joins {Q : Nat → Sure S → Prop} {La Lb Lc : List (Nat × Lazy S)} (h : JoinsOf (Map := Map) La Lb Lc)
    (ha : AllE Q La) (hb : AllE Q Lb)
    (hj : ∀ k l m s, (k, l) ∈ La → (k, m) ∈ Lb → JoinSure (Map := Map) l.sure m.sure s → Q k s) : AllE Q Lc :=
  fun e he => match h e he with
  | Or.inl h1 => ha e h1
  | Or.inr (Or.inl h2) => hb e h2
  | Or.inr (Or.inr ⟨l, m, h1, h2, h3⟩) => hj e.1 l m e.2.sure h1 h2 h3

/-! ## Entries inserted into a list (track W28r) -/

/-- **Entries inserted into a list** (track W28r): `E'` is `E` and some entries meeting `P`, up to order. -/
def Ins (P : Nat × Lazy S → Prop) (E E' : List (Nat × Lazy S)) : Prop :=
  ∃ B : List (Nat × Lazy S), (∀ y ∈ B, P y) ∧ E'.Perm (B ++ E)

theorem Ins.refl (P : Nat × Lazy S → Prop) (E : List (Nat × Lazy S)) : Ins P E E :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, List.Perm.refl _⟩

theorem Ins.mem {P : Nat × Lazy S → Prop} {E E' : List (Nat × Lazy S)} (h : Ins P E E') : ∀ y ∈ E', y ∈ E ∨ P y :=
  fun y hy => let ⟨B, hB, hp⟩ := h
    (List.mem_append.mp (hp.mem_iff.mp hy)).elim (fun h => Or.inr (hB y h)) Or.inl

theorem Ins.append {P : Nat × Lazy S → Prop} {E1 E1' E2 E2' : List (Nat × Lazy S)} (h1 : Ins P E1 E1')
    (h2 : Ins P E2 E2') : Ins P (E1 ++ E2) (E1' ++ E2') := by
  obtain ⟨B1, b1, p1⟩ := h1
  obtain ⟨B2, b2, p2⟩ := h2
  refine ⟨B1 ++ B2, fun y hy => (List.mem_append.mp hy).elim (b1 y) (b2 y), (p1.append p2).trans ?_⟩
  simp only [List.append_assoc]
  refine List.Perm.append_left B1 ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right E2 List.perm_append_comm

theorem Ins.cons_ins {P : Nat × Lazy S → Prop} {E E' : List (Nat × Lazy S)} {x : Nat × Lazy S} (hx : P x)
    (h : Ins P E E') : Ins P E (x :: E') :=
  let ⟨B, b, p⟩ := h
  ⟨x :: B, fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hx) (b y), p.cons x⟩

theorem Ins.perm {P : Nat × Lazy S → Prop} {E E' E'' : List (Nat × Lazy S)} (h : Ins P E E') (hp : E''.Perm E') :
    Ins P E E'' :=
  let ⟨B, b, p⟩ := h; ⟨B, b, hp.trans p⟩

/-! ## The positional trace of `+copy`'s merge (track W28r) -/

/-- **One entry of a merged tree with its sources** (track W28r): the entry, the first tree's entry it comes
from, and the second's. -/
structure JNode (α : Type) where
  e : Nat × Lazy α
  a : Option (Nat × Lazy α)
  b : Option (Nat × Lazy α)

/-- **The node law of a merge**: one source taken whole, or a join of one of each at the entry's label. -/
def JNode.Ok (t : JNode S) : Prop :=
  (t.a = some t.e ∧ t.b = none) ∨ (t.a = none ∧ t.b = some t.e) ∨
    ∃ x y, t.a = some x ∧ t.b = some y ∧ x.1 = t.e.1 ∧ y.1 = t.e.1 ∧ JoinSure (Map := Map) x.2.sure y.2.sure t.e.2.sure

/-- **The positional trace of a merge** (track W28r): one node per entry of `Lc`, in order, each meeting the
node law; the first tree's sources, in node order, are `La` up to order, the second's `Lb` (so each source
entry is used ONCE).  `+copy-lazy` of two `LabUniq` trees is its instance (`trace_copyLazyL`); `JoinsOf` is its
membership reading (`JTrace.joins`), a pair clause its positional one (`JTrace.pairwise`). -/
def JTrace (La Lb Lc : List (Nat × Lazy S)) : Prop :=
  ∃ T : List (JNode S), T.map JNode.e = Lc ∧ (∀ t ∈ T, JNode.Ok (Map := Map) t) ∧
    (T.filterMap JNode.a).Perm La ∧ (T.filterMap JNode.b).Perm Lb

theorem JTrace.nil : JTrace (Map := Map) ([] : List (Nat × Lazy S)) [] [] :=
  ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, List.Perm.refl _, List.Perm.refl _⟩

theorem JTrace.append {La1 Lb1 Lc1 La2 Lb2 Lc2 : List (Nat × Lazy S)} (h1 : JTrace (Map := Map) La1 Lb1 Lc1)
    (h2 : JTrace (Map := Map) La2 Lb2 Lc2) : JTrace (Map := Map) (La1 ++ La2) (Lb1 ++ Lb2) (Lc1 ++ Lc2) := by
  obtain ⟨T1, m1, o1, a1, b1⟩ := h1
  obtain ⟨T2, m2, o2, a2, b2⟩ := h2
  refine ⟨T1 ++ T2, by rw [List.map_append, m1, m2], fun t ht => (List.mem_append.mp ht).elim (o1 t) (o2 t), ?_, ?_⟩
  · rw [List.filterMap_append]; exact a1.append a2
  · rw [List.filterMap_append]; exact b1.append b2

theorem JTrace.perm {La Lb Lc La' Lb' : List (Nat × Lazy S)} (h : JTrace (Map := Map) La Lb Lc) (ha : La.Perm La')
    (hb : Lb.Perm Lb') : JTrace (Map := Map) La' Lb' Lc :=
  let ⟨T, m, o, a, b⟩ := h; ⟨T, m, o, a.trans ha, b.trans hb⟩

/-- Entries of the first tree taken whole. -/
theorem JTrace.left (L : List (Nat × Lazy S)) : JTrace (Map := Map) L [] L := by
  refine ⟨L.map fun x => ⟨x, some x, none⟩, by simp [List.map_map, Function.comp_def], fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht; exact Or.inl ⟨rfl, rfl⟩
  · simp [List.filterMap_map, Function.comp_def]
  · simp [List.filterMap_map, Function.comp_def]

/-- Entries of the second tree taken whole. -/
theorem JTrace.right (L : List (Nat × Lazy S)) : JTrace (Map := Map) [] L L := by
  refine ⟨L.map fun x => ⟨x, none, some x⟩, by simp [List.map_map, Function.comp_def], fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · simp [List.filterMap_map, Function.comp_def]
  · simp [List.filterMap_map, Function.comp_def]

/-- One more node, the join of one entry of each. -/
theorem JTrace.join {x y e : Nat × Lazy S} {La Lb Lc : List (Nat × Lazy S)} (hx : x.1 = e.1) (hy : y.1 = e.1)
    (hj : JoinSure (Map := Map) x.2.sure y.2.sure e.2.sure) (h : JTrace (Map := Map) La Lb Lc) :
    JTrace (Map := Map) (x :: La) (y :: Lb) (e :: Lc) := by
  obtain ⟨T, m, o, a, b⟩ := h
  refine ⟨⟨e, some x, some y⟩ :: T, by rw [List.map_cons, m], fun t ht => ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact Or.inr (Or.inr ⟨x, y, rfl, rfl, hx, hy, hj⟩)
    · exact o t ht
  · simp only [List.filterMap_cons]; exact a.cons x
  · simp only [List.filterMap_cons]; exact b.cons y

/-- **The membership reading of a merge's trace.** -/
theorem JTrace.joins {La Lb Lc : List (Nat × Lazy S)} (h : JTrace (Map := Map) La Lb Lc) : JoinsOf (Map := Map) La Lb Lc := by
  obtain ⟨T, m, o, a, b⟩ := h
  intro e he
  rw [← m] at he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  have ma : ∀ x, t.a = some x → x ∈ La := fun x hx => a.mem_iff.mp (List.mem_filterMap.mpr ⟨t, ht, hx⟩)
  have mb : ∀ y, t.b = some y → y ∈ Lb := fun y hy => b.mem_iff.mp (List.mem_filterMap.mpr ⟨t, ht, hy⟩)
  rcases o t ht with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨x, y, h1, h2, hx, hy, hj⟩
  · exact Or.inl (ma _ h1)
  · exact Or.inr (Or.inl (mb _ h2))
  · refine Or.inr (Or.inr ⟨x.2, y.2, ?_, ?_, hj⟩)
    · have e1 : (t.e.1, x.2) = x := by rw [← hx]
      rw [e1]; exact ma x h1
    · have e1 : (t.e.1, y.2) = y := by rw [← hy]
      rw [e1]; exact mb y h2

/-- **A merge keeps a pair clause positionally** (track W28r): at a label `k`, no two entries of the merged
list both fail `Q`, where no two entries of `La` do, no two of `Lb`, no entry of `La` with one of `Lb`, and a
join of two sure needs that meet `Q` meets it.  Each source entry is used once, so two merged entries that fail
`Q` have two distinct failing sources. -/
theorem JTrace.pairwise {Q : Sure S → Prop} (hq : ∀ s1 s2 s, JoinSure (Map := Map) s1 s2 s → Q s1 → Q s2 → Q s)
    {k : Nat} {La Lb Lc : List (Nat × Lazy S)} (h : JTrace (Map := Map) La Lb Lc)
    (ha : La.Pairwise fun l m => l.1 = k → m.1 = k → Q l.2.sure ∨ Q m.2.sure)
    (hb : Lb.Pairwise fun l m => l.1 = k → m.1 = k → Q l.2.sure ∨ Q m.2.sure)
    (hab : ∀ l ∈ La, ∀ m ∈ Lb, l.1 = k → m.1 = k → Q l.2.sure ∨ Q m.2.sure) :
    Lc.Pairwise fun l m => l.1 = k → m.1 = k → Q l.2.sure ∨ Q m.2.sure := by
  obtain ⟨T, rfl, o, a, b⟩ := h
  have symm : ∀ {l m : Nat × Lazy S}, (l.1 = k → m.1 = k → Q l.2.sure ∨ Q m.2.sure) →
      m.1 = k → l.1 = k → Q m.2.sure ∨ Q l.2.sure := fun h h1 h2 => (h h2 h1).symm
  have PA := List.pairwise_filterMap.mp (ha.perm a.symm symm)
  have PB := List.pairwise_filterMap.mp (hb.perm b.symm symm)
  have ma : ∀ t ∈ T, ∀ x, t.a = some x → x ∈ La := fun t ht x hx => a.mem_iff.mp (List.mem_filterMap.mpr ⟨t, ht, hx⟩)
  have mb : ∀ t ∈ T, ∀ y, t.b = some y → y ∈ Lb := fun t ht y hy => b.mem_iff.mp (List.mem_filterMap.mpr ⟨t, ht, hy⟩)
  have src : ∀ t ∈ T, ¬ Q t.e.2.sure → ∃ x, (t.a = some x ∨ t.b = some x) ∧ x.1 = t.e.1 ∧ ¬ Q x.2.sure := by
    intro t ht hn
    rcases o t ht with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨x, y, h1, h2, hx, hy, hj⟩
    · exact ⟨t.e, Or.inl h1, rfl, hn⟩
    · exact ⟨t.e, Or.inr h2, rfl, hn⟩
    · by_cases qx : Q x.2.sure
      · by_cases qy : Q y.2.sure
        · exact absurd (hq _ _ _ hj qx qy) hn
        · exact ⟨y, Or.inr h2, hy, qy⟩
      · exact ⟨x, Or.inl h1, hx, qx⟩
  rw [List.pairwise_map]
  refine (PA.and PB).imp_of_mem fun {t u} ht hu P ht1 hu1 => ?_
  by_cases qt : Q t.e.2.sure
  · exact Or.inl qt
  by_cases qu : Q u.e.2.sure
  · exact Or.inr qu
  exfalso
  obtain ⟨x, hx, ex, nx⟩ := src t ht qt
  obtain ⟨y, hy, ey, ny⟩ := src u hu qu
  have kx : x.1 = k := ex.trans ht1
  have ky : y.1 = k := ey.trans hu1
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (P.1 x hx y hy kx ky).elim nx ny
  · exact (hab x (ma t ht x hx) y (mb u hu y hy) kx ky).elim nx ny
  · exact (hab y (ma u hu y hy) x (mb t ht x hx) ky kx).elim ny nx
  · exact (P.2 x hx y hy kx ky).elim nx ny

/-- The first child trees of a node's forks and bonds are `LabUniq` where the node is. -/
theorem labUniq_forks {l : Lazy S} (h : LabUniq l) : ∀ v ∈ l.fork, LabUniq v.1.2 ∧ LabUniq v.2.2 := fun v hv => by
  have hs := fe_sub hv
  rw [fe_single] at hs
  have he : ∀ e ∈ forkEntries l.fork, e ∈ entries l := fun e he => by
    rw [entries_parts]; exact List.mem_append_right _ he
  exact ⟨labUniq_of h fun e he' => he e (hs e (List.mem_append_left _ he')),
    labUniq_of h fun e he' => he e (hs e (List.mem_append_right _ he'))⟩

theorem labUniq_bonds {l : Lazy S} (h : LabUniq l) : ∀ v ∈ l.bond, LabUniq v.2 := fun v hv => by
  have hs := be_sub hv
  rw [be_single] at hs
  exact labUniq_of h fun e he' => by rw [entries_parts]; exact List.mem_append_left _ (hs e he')

mutual
/-- **`+copy-lazy`, positionally** (track W28r): the merge of two `LabUniq` trees (rooted at `t`) has a trace
whose sources are the two trees' entries, each used once (the forks or bonds of the second that the first
names are merged once each, the others kept: `Comp.match_perm`). -/
theorem trace_copyLazyL (t : Nat) : ∀ (a b : Lazy S) (g g' : Comp.Gen Map) (c : Lazy S), LabUniq a → LabUniq b →
    copyLazyL t a b g = some (c, g') →
    JTrace (Map := Map) ((t, a) :: entries a) ((t, b) :: entries b) ((t, c) :: entries c)
  | mk s1 f1 b1, second, g, g', c, ua, ub, h => by
    rw [copyLazyL] at h
    obtain ⟨⟨ned, ops⟩, g1, h1, h⟩ := bind_some h
    obtain ⟨u, g2, h2, h⟩ := bind_some h
    obtain ⟨fork, g3, h3, h⟩ := bind_some h
    obtain ⟨bond, g4, h4, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨nb1, nf1⟩ := ua (0, mk s1 f1 b1) (List.mem_cons_self ..)
    obtain ⟨nb2, nf2⟩ := ub (0, second) (List.mem_cons_self ..)
    have JF : JTrace (Map := Map) (forkEntries f1) (forkEntries second.fork) (forkEntries fork) := by
      by_cases c1 : second.fork.isEmpty = true
      · rw [if_pos c1] at h3
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        rw [List.isEmpty_iff.mp c1]
        exact JTrace.left _
      rw [if_neg c1] at h3
      by_cases c2 : f1.isEmpty = true
      · rw [if_pos c2] at h3
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        rw [List.isEmpty_iff.mp c2]
        exact JTrace.right _
      rw [if_neg c2] at h3
      obtain ⟨merged, g3', hm, h3⟩ := bind_some h3
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rw [Raw.fe_append]
      have P := Comp.match_perm (S := S) (Map := Map) (fun e : ForkE S => e.1.1) nf1 nf2
      refine ((trace_mergeForks _ f1 g2 g3' merged hm (fun k v hk => ?_) (labUniq_forks ua)).append
        (JTrace.right _)).perm (List.Perm.of_eq (List.append_nil _)) ?_
      · obtain ⟨hv, hkv⟩ := gm_index_get _ hk
        exact ⟨hkv, labUniq_forks ub v hv⟩
      · rw [← Raw.fe_append]; exact Raw.fe_perm P
    have JB : JTrace (Map := Map) (bondEntries b1) (bondEntries second.bond) (bondEntries bond) := by
      by_cases c1 : second.bond.isEmpty = true
      · rw [if_pos c1] at h4
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        rw [List.isEmpty_iff.mp c1]
        exact JTrace.left _
      rw [if_neg c1] at h4
      by_cases c2 : b1.isEmpty = true
      · rw [if_pos c2] at h4
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        rw [List.isEmpty_iff.mp c2]
        exact JTrace.right _
      rw [if_neg c2] at h4
      obtain ⟨merged, g4', hm, h4⟩ := bind_some h4
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      rw [Raw.be_append]
      have P := Comp.match_perm (S := S) (Map := Map) (fun e : Nat × Lazy S => e.1) nb1 nb2
      refine ((trace_mergeBonds _ b1 g3 g4' merged hm (fun k v hk => ?_) (labUniq_bonds ua)).append
        (JTrace.right _)).perm (List.Perm.of_eq (List.append_nil _)) ?_
      · obtain ⟨hv, hkv⟩ := gm_index_get _ hk
        exact ⟨hkv, labUniq_bonds ub v hv⟩
      · rw [← Raw.be_append]; exact Raw.be_perm P
    rw [entries_parts second]
    exact JTrace.join rfl rfl ⟨g, g1, ops, h1, rfl⟩ (JB.append JF)

/-- The forks of the merge, positionally: the second's sources are the forks the index gives, in order. -/
theorem trace_mergeForks (idx : Map (ForkE S)) :
    ∀ (fs : List (ForkE S)) (g g' : Comp.Gen Map) (fs' : List (ForkE S)), mergeForks idx fs g = some (fs', g') →
    (∀ k v, HoonMap.get idx k = some v → v.1.1 = k ∧ LabUniq v.1.2 ∧ LabUniq v.2.2) →
    (∀ v ∈ fs, LabUniq v.1.2 ∧ LabUniq v.2.2) →
    JTrace (Map := Map) (forkEntries fs) (forkEntries (fs.filterMap fun e => HoonMap.get idx e.1.1)) (forkEntries fs')
  | [], g, g', fs', h, _, _ => by
    rw [mergeForks] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact JTrace.nil
  | ((oy, y), (on, n)) :: rest, g, g', fs', h, hidx, hu => by
    rw [mergeForks] at h
    obtain ⟨e, g1, h1, h⟩ := bind_some h
    obtain ⟨r, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hcons : ∀ (w : ForkE S) (ws : List (ForkE S)), forkEntries (w :: ws) = forkEntries [w] ++ forkEntries ws :=
      fun w ws => Raw.fe_append [w] ws
    have R := trace_mergeForks idx rest g1 g2 r h2 hidx fun v hv => hu v (List.mem_cons_of_mem _ hv)
    obtain ⟨uy, un⟩ := hu _ (List.mem_cons_self ..)
    have E : JTrace (Map := Map) (forkEntries [((oy, y), (on, n))])
        (forkEntries ([((oy, y), (on, n))].filterMap fun e => HoonMap.get idx e.1.1)) (forkEntries [e]) := by
      rcases hk : HoonMap.get idx oy with _ | ⟨⟨z, my⟩, ⟨mon, mn⟩⟩
      · rw [hk] at h1
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [List.filterMap_cons, List.filterMap_nil, hk]
        exact JTrace.left _
      · rw [hk] at h1
        obtain ⟨hz, uy2, un2⟩ := hidx oy _ hk
        dsimp only at hz
        subst hz
        dsimp only at h1
        by_cases ce : on = mon
        · rw [if_pos ce] at h1
          subst ce
          obtain ⟨y', g5, hy, h1⟩ := bind_some h1
          obtain ⟨n', g6, hn, h1⟩ := bind_some h1
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          simp only [List.filterMap_cons, List.filterMap_nil, hk, fe_single]
          exact (trace_copyLazyL z y my g g5 y' uy uy2 hy).append (trace_copyLazyL on n mn g5 g6 n' un un2 hn)
        · rw [if_neg ce] at h1; cases h1
    have hb : forkEntries ((((oy, y), (on, n)) :: rest).filterMap fun e => HoonMap.get idx e.1.1) =
        forkEntries ([((oy, y), (on, n))].filterMap fun e => HoonMap.get idx e.1.1) ++
          forkEntries (rest.filterMap fun e => HoonMap.get idx e.1.1) := by
      rw [← Raw.fe_append, ← List.filterMap_append]; rfl
    rw [hcons ((oy, y), (on, n)) rest, hcons e r, hb]
    exact E.append R

/-- The bonds of the merge, positionally: the second's sources are the bonds the index gives, in order. -/
theorem trace_mergeBonds (idx : Map (Nat × Lazy S)) :
    ∀ (bs : List (Nat × Lazy S)) (g g' : Comp.Gen Map) (bs' : List (Nat × Lazy S)), mergeBonds idx bs g = some (bs', g') →
    (∀ k v, HoonMap.get idx k = some v → v.1 = k ∧ LabUniq v.2) → (∀ v ∈ bs, LabUniq v.2) →
    JTrace (Map := Map) (bondEntries bs) (bondEntries (bs.filterMap fun e => HoonMap.get idx e.1)) (bondEntries bs')
  | [], g, g', bs', h, _, _ => by
    rw [mergeBonds] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact JTrace.nil
  | (ob, l) :: rest, g, g', bs', h, hidx, hu => by
    rw [mergeBonds] at h
    obtain ⟨e, g1, h1, h⟩ := bind_some h
    obtain ⟨r, g2, h2, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hcons : ∀ (w : Nat × Lazy S) (ws : List (Nat × Lazy S)), bondEntries (w :: ws) = bondEntries [w] ++ bondEntries ws :=
      fun w ws => Raw.be_append [w] ws
    have R := trace_mergeBonds idx rest g1 g2 r h2 hidx fun v hv => hu v (List.mem_cons_of_mem _ hv)
    have ul := hu _ (List.mem_cons_self ..)
    have E : JTrace (Map := Map) (bondEntries [(ob, l)])
        (bondEntries ([(ob, l)].filterMap fun e => HoonMap.get idx e.1)) (bondEntries [e]) := by
      rcases hk : HoonMap.get idx ob with _ | ⟨z, m⟩
      · rw [hk] at h1
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [List.filterMap_cons, List.filterMap_nil, hk]
        exact JTrace.left _
      · rw [hk] at h1
        obtain ⟨hz, um⟩ := hidx ob _ hk
        dsimp only at hz
        subst hz
        dsimp only at h1
        obtain ⟨l', g5, hl, h1⟩ := bind_some h1
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [List.filterMap_cons, List.filterMap_nil, hk, be_single]
        exact trace_copyLazyL z l m g g5 l' ul um hl
    have hb : bondEntries (((ob, l) :: rest).filterMap fun e => HoonMap.get idx e.1) =
        bondEntries ([(ob, l)].filterMap fun e => HoonMap.get idx e.1) ++
          bondEntries (rest.filterMap fun e => HoonMap.get idx e.1) := by
      rw [← Raw.be_append, ← List.filterMap_append]; rfl
    rw [hcons (ob, l) rest, hcons e r, hb]
    exact E.append R
end

/-- **`+copy-lazy` per label** (track W28n; since W28r the membership reading of `trace_copyLazyL`, so the two
trees are `LabUniq`): every entry of the merged tree (rooted at `t`) is one of the two trees' or a join of one
of each at its label. -/
theorem joins_copyLazyL (t : Nat) (a b : Lazy S) (g g' : Comp.Gen Map) (c : Lazy S) (ua : LabUniq a) (ub : LabUniq b)
    (h : copyLazyL t a b g = some (c, g')) :
    JoinsOf (Map := Map) ((t, a) :: entries a) ((t, b) :: entries b) ((t, c) :: entries c) :=
  (trace_copyLazyL t a b g g' c ua ub h).joins
end Join

#check @AllE
#check @WNode
#check @WNode.Ran
#check @WTrace
#check @WTrace.nil
#check @WTrace.append
#check @WTrace.cons
#check @WTrace.sub
#check @WTrace.mono
#check @WTrace.withSrc
#check @WTrace.mem
#check @WTrace.within
#check @WNode.Ran.widen
#check @labSure
#check @bondEntries_filter_sublist
#check @forkEntries_filter_sublist
#check @entries_prune_sublist
#check @LeapNode
#check @trace_lazyLeap
#check @trace_leapForks
#check @trace_leapBonds
#check @allE_labSure
#check @WTrace.allE
#check @WTrace.source
#check @pairwise_of_ne
#check @WTrace.cross
#check @trace_walkLoop
#check @trace_walkForks
#check @trace_walkBonds
#check @AllE.append
#check @AllE.cons
#check @AllE.sub
#check @AllE.prune
#check @allE_fEs
#check @allE_fEs_append
#check @allE_treeEs
#check @regsIn
#check @allE_regsIn
#check @LeapKeeps
#check @allE_lazyLeap
#check @allE_leapForks
#check @allE_leapBonds
#check @allE_leapLoop
#check @allE_leap
#check @allE_fromL
#check @allE_fromForks
#check @allE_fromBonds
#check @Walk2
#check @AllE.mono
#check @WalkKeeps
#check @allE_walkLoop
#check @allE_walkForks
#check @allE_walkBonds
#check @JoinSure
#check @JoinsOf
#check @JoinsOf.mono
#check @allE_joins
#check @joins_copyLazyL
#check @Ins
#check @Ins.refl
#check @Ins.mem
#check @Ins.append
#check @Ins.cons_ins
#check @Ins.perm
#check @JNode
#check @JNode.Ok
#check @JTrace
#check @JTrace.nil
#check @JTrace.append
#check @JTrace.perm
#check @JTrace.left
#check @JTrace.right
#check @JTrace.join
#check @JTrace.joins
#check @JTrace.pairwise
#check @labUniq_forks
#check @labUniq_bonds
#check @trace_copyLazyL
#check @trace_mergeForks
#check @trace_mergeBonds

end Raw
end SkaModel
end Formalization

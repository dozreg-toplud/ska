import lemmas.Ska.DownParTree
import lemmas.Ska.RunTotalLeap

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

/-! ## `+lazy-leap` and `+leap` over any clause -/

/-- **One node of `+lazy-leap` keeps `Q`**: both parts of a cut sure need meet `Q` at the node's label. -/
def LeapKeeps (p s : Nat) (Q : Nat → Sure S → Prop) : Prop :=
  ∀ (o : Nat) (sur : Sure S) cut (sb sr : Sure S), needCut p sur.ned = some cut → lzS p s sur cut = some (sb, sr) →
    Q o sur → Q o sb ∧ Q o sr

/-- The entries of a pruned tree are the tree's. -/
theorem AllE.prune {Q : Nat → Sure S → Prop} {sur : Sure S} {f : List (ForkE S)} {b : List (Nat × Lazy S)}
    (h : AllE Q (bondEntries b ++ forkEntries f)) : AllE Q (entries (lazyPrune (mk sur f b))) :=
  fun e he => h e (by have := entries_prune_sub _ e he; rwa [entries_parts] at this)

mutual
/-- **`+lazy-leap` keeps a per-entry clause** that one node keeps: every entry of the two results (rooted
at `t`) meets `Q` when the tree's entries do. -/
theorem allE_lazyLeap {p s : Nat} {Q : Nat → Sure S → Prop} (hQ : LeapKeeps p s Q) :
    ∀ (l b r : Lazy S) (t : Nat), lazyLeap p s l = some (b, r) → AllE Q ((t, l) :: entries l) →
      AllE Q (((t, b) :: entries b) ++ ((t, r) :: entries r))
  | mk sur fk bd, b, r, t, h, hA => by
    obtain ⟨cut, sb, sr, fs, bs, hc, hs, hf, hb, rfl, rfl⟩ := lazyLeap_some h
    rw [AllE.cons, entries_parts, AllE.append] at hA
    obtain ⟨h0, hB, hF⟩ := hA
    obtain ⟨hb1, hb2⟩ := AllE.append.mp (allE_leapBonds hQ bd bs hb hB)
    obtain ⟨hf1, hf2⟩ := AllE.append.mp (allE_leapForks hQ fk fs hf hF)
    obtain ⟨q1, q2⟩ := hQ t sur cut sb sr hc hs h0
    exact AllE.append.mpr ⟨AllE.cons.mpr ⟨q1, AllE.prune (AllE.append.mpr ⟨hb1, hf1⟩)⟩,
      AllE.cons.mpr ⟨q2, AllE.prune (AllE.append.mpr ⟨hb2, hf2⟩)⟩⟩

theorem allE_leapForks {p s : Nat} {Q : Nat → Sure S → Prop} (hQ : LeapKeeps p s Q) :
    ∀ (fk : List (ForkE S)) (fs : List (ForkE S × ForkE S)), leapForks p s fk = some fs → AllE Q (forkEntries fk) →
      AllE Q (forkEntries (fs.map Prod.fst) ++ forkEntries (fs.map Prod.snd))
  | [], fs, h, _ => by
    rw [leapForks_nil h]
    intro e he; simp [forkEntries] at he
  | ((oy, y), (on, n)) :: rest, fs, h, hA => by
    obtain ⟨yb, yr, nb, nr, rs, hy, hn, hr, rfl⟩ := leapForks_cons h
    simp only [forkEntries, AllE.append] at hA
    obtain ⟨⟨hY, hN⟩, hR⟩ := hA
    have IY := AllE.append.mp (allE_lazyLeap hQ y yb yr oy hy hY)
    have IN := AllE.append.mp (allE_lazyLeap hQ n nb nr on hn hN)
    have IR := AllE.append.mp (allE_leapForks hQ rest rs hr hR)
    simp only [List.map_cons, forkEntries, AllE.append]
    exact ⟨⟨⟨IY.1, IN.1⟩, IR.1⟩, ⟨⟨IY.2, IN.2⟩, IR.2⟩⟩

theorem allE_leapBonds {p s : Nat} {Q : Nat → Sure S → Prop} (hQ : LeapKeeps p s Q) :
    ∀ (bd : List (Nat × Lazy S)) (bs : List ((Nat × Lazy S) × (Nat × Lazy S))), leapBonds p s bd = some bs →
      AllE Q (bondEntries bd) → AllE Q (bondEntries (bs.map Prod.fst) ++ bondEntries (bs.map Prod.snd))
  | [], bs, h, _ => by
    rw [leapBonds_nil h]
    intro e he; simp [bondEntries] at he
  | (o, l) :: rest, bs, h, hA => by
    obtain ⟨lb, lr, rs, hl, hr, rfl⟩ := leapBonds_cons h
    simp only [bondEntries, AllE.append] at hA
    obtain ⟨hL, hR⟩ := hA
    have IL := AllE.append.mp (allE_lazyLeap hQ l lb lr o hl hL)
    have IR := AllE.append.mp (allE_leapBonds hQ rest rs hr hR)
    simp only [List.map_cons, bondEntries, AllE.append]
    exact ⟨⟨IL.1, IR.1⟩, ⟨IL.2, IR.2⟩⟩
end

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

#check @AllE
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

end Raw
end SkaModel
end Formalization

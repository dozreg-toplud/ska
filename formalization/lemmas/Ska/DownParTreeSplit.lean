import lemmas.Ska.DownParTree
import lemmas.Ska.RawInvCLLabCopy
import lemmas.Ska.RawInvCLLabSplit

/-!
# The tree steps that take the goal's tree apart or merge two trees, at `DI` (track C10)

`+split`, `+into`, `+copy` and `+copy` of each rider (`copyAll`): `di_nextStep` (`DownParTree.lean`)
with the registers of the result trees PER LABEL: every register of a result tree at a label is one of
the input trees' at that label, or fresh.

* `ESub L L' a b` (every register of `L'` at a label is one of `L` there, or in `[a, b)`), `ESub.nil`,
  `ESub.app`, `ESub.congr`; `tw_nil`, `tw_cons`, `tw_shuffle2`, `tw_shuffle3`, `tw_prune`.
* `esub_node`: one node of the two loops (the sure need's halves, the forks', the bonds', pruned).
* `tw_splitSure`, **`tw_splitLoop`** (mutual with `tw_splitForks`, `tw_splitBonds`); `tw_intoSure`,
  **`tw_intoLoopL`** (mutual with `tw_intoForks`, `tw_intoBonds`): the same walk over the two loops.
* `esub_copyLazyL` (the merge per label: `MergeR.ent` of `mr_copyLazyL`).
* `DI.vltTop`, `rfrom_hopQuiet`, **`di_halves`** (the shared step of `+split` and `+into`).
* **`di_split`** (`hsplit`), **`di_into`** (`hinto`), **`di_copy`** (`hcopy`), **`di_copyAll`**
  (`hcopyAll`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Registers per label -/

theorem tw_nil {z q : Nat} : ¬ TW ([] : List (Nat × Lazy S)) z q := fun ⟨_, h, _⟩ => List.not_mem_nil h

theorem tw_cons {e : Nat × Lazy S} {es : List (Nat × Lazy S)} {z q : Nat} :
    TW (e :: es) z q ↔ (e.1 = z ∧ q ∈ flattenNeed e.2.sure.ned) ∨ TW es z q := by
  simp only [TW, List.mem_cons, exists_eq_or_imp]

/-- **Registers per label within**: every register of `L'` at a label is one of `L` at that label, or
in `[a, b)`. -/
def ESub (L L' : List (Nat × Lazy S)) (a b : Nat) : Prop := ∀ z q, TW L' z q → TW L z q ∨ (a ≤ q ∧ q < b)

theorem ESub.nil (L : List (Nat × Lazy S)) (a b : Nat) : ESub L [] a b := fun _ _ hw => absurd hw tw_nil

theorem ESub.app {L1 L1' L2 L2' : List (Nat × Lazy S)} {a b c : Nat} (h1 : ESub L1 L1' a b) (h2 : ESub L2 L2' b c)
    (hab : a ≤ b) (hbc : b ≤ c) : ESub (L1 ++ L2) (L1' ++ L2') a c := fun z q hw => by
  rcases tw_append.mp hw with hw | hw
  · rcases h1 z q hw with h | h
    · exact Or.inl (tw_append.mpr (Or.inl h))
    · exact Or.inr ⟨h.1, by omega⟩
  · rcases h2 z q hw with h | h
    · exact Or.inl (tw_append.mpr (Or.inr h))
    · exact Or.inr ⟨by omega, h.2⟩

theorem ESub.congr {L L' M M' : List (Nat × Lazy S)} {a b : Nat} (h : ESub L L' a b)
    (hL : ∀ z q, TW L z q → TW M z q) (hM : ∀ z q, TW M' z q → TW L' z q) : ESub M M' a b := fun z q hw =>
  (h z q (hM z q hw)).imp_left (hL z q)

theorem tw_shuffle2 {A1 A2 C1 C2 : List (Nat × Lazy S)} {z q : Nat} (hw : TW ((A1 ++ C1) ++ (A2 ++ C2)) z q) :
    TW ((A1 ++ A2) ++ (C1 ++ C2)) z q := by
  simp only [tw_append] at hw ⊢
  rcases hw with (h | h) | (h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

theorem tw_shuffle3 {A1 A2 B1 B2 C1 C2 : List (Nat × Lazy S)} {z q : Nat}
    (hw : TW ((A1 ++ B1 ++ C1) ++ (A2 ++ B2 ++ C2)) z q) : TW (((A1 ++ A2) ++ (B1 ++ B2)) ++ (C1 ++ C2)) z q := by
  simp only [tw_append] at hw ⊢
  rcases hw with ((h | h) | h) | ((h | h) | h)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr h)

theorem tw_prune {l : Lazy S} {z q : Nat} (h : TW (entries (lazyPrune l)) z q) : TW (entries l) z q := by
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨e, entries_prune_sub l e he, h1, h2⟩

/-- **One node of `split-loop` (and of `+into`'s)**: the sure need's halves within the sure need or
fresh in `[a1, a2)`, the forks' halves in `[a2, a3)`, the bonds' in `[a3, a4)`; the halves pruned. -/
theorem esub_node {o : Nat} {s sh st : Sure S} {f fh ft : List (ForkE S)} {b bh bt : List (Nat × Lazy S)}
    {a1 a2 a3 a4 : Nat}
    (hs : ∀ y, NMem sh.ned y ∨ NMem st.ned y → NMem s.ned y ∨ (a1 ≤ y ∧ y < a2))
    (hF : ESub (forkEntries f) (forkEntries fh ++ forkEntries ft) a2 a3)
    (hB : ESub (bondEntries b) (bondEntries bh ++ bondEntries bt) a3 a4) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (h34 : a3 ≤ a4) :
    ESub ((o, mk s f b) :: entries (mk s f b))
      (((o, lazyPrune (mk sh fh bh)) :: entries (lazyPrune (mk sh fh bh))) ++
        ((o, lazyPrune (mk st ft bt)) :: entries (lazyPrune (mk st ft bt)))) a1 a4 := by
  intro z q hw
  have root : ∀ y, NMem sh.ned y ∨ NMem st.ned y → z = o →
      TW ((o, mk s f b) :: entries (mk s f b)) z y ∨ (a1 ≤ y ∧ y < a4) := by
    intro y hy hz
    rcases hs y hy with h | h
    · exact Or.inl (tw_cons.mpr (Or.inl ⟨hz.symm, (mem_flatten _ _).mpr h⟩))
    · exact Or.inr ⟨h.1, by omega⟩
  have ent : TW (bondEntries bh ++ forkEntries fh) z q ∨ TW (bondEntries bt ++ forkEntries ft) z q →
      TW ((o, mk s f b) :: entries (mk s f b)) z q ∨ (a1 ≤ q ∧ q < a4) := by
    intro h
    have hbf : TW (bondEntries bh ++ bondEntries bt) z q ∨ TW (forkEntries fh ++ forkEntries ft) z q := by
      simp only [tw_append] at h ⊢
      rcases h with (h | h) | (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    rcases hbf with h | h
    · rcases hB z q h with h | h
      · exact Or.inl (tw_cons.mpr (Or.inr (tw_append.mpr (Or.inl h))))
      · exact Or.inr ⟨by omega, h.2⟩
    · rcases hF z q h with h | h
      · exact Or.inl (tw_cons.mpr (Or.inr (tw_append.mpr (Or.inr h))))
      · exact Or.inr ⟨by omega, by omega⟩
  rcases tw_append.mp hw with hw | hw
  · rcases tw_cons.mp hw with ⟨h1, h2⟩ | hw
    · exact root q (Or.inl ((mem_flatten _ _).mp h2)) h1.symm
    · exact ent (Or.inl (tw_prune hw))
  · rcases tw_cons.mp hw with ⟨h1, h2⟩ | hw
    · exact root q (Or.inr ((mem_flatten _ _).mp h2)) h1.symm
    · exact ent (Or.inr (tw_prune hw))

/-- **`+split-sure`**: the halves' registers are the need's or fresh. -/
theorem tw_splitSure {s : Sure S} {o : Nat} {g g' : Comp.Gen Map} {sh st : Sure S}
    (h : (splitSure s o : CM Map (Sure S × Sure S)) g = some ((sh, st), g')) (hlt : ∀ y, NMem s.ned y → y < g.re) :
    g.re ≤ g'.re ∧ ∀ y, NMem sh.ned y ∨ NMem st.ned y → NMem s.ned y ∨ (g.re ≤ y ∧ y < g'.re) := by
  unfold splitSure at h
  obtain ⟨⟨lh, lt⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨nh, nt⟩, g2⟩, h2, e⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  obtain ⟨-, a1, a2⟩ := keepsA_splitNeed (P := fun y => NMem s.ned y ∨ g.re ≤ y) (fun y hy => Or.inl hy)
    (fun y hy => Or.inr hy) h2
  obtain ⟨k, b1, b2⟩ := keeps_splitNeed hlt h2
  refine ⟨k.le, fun y hy => ?_⟩
  rcases hy with hy | hy
  · rcases a1 y hy with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, b1 y hy⟩
  · rcases a2 y hy with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, b2 y hy⟩

/-- **`+into-sure`**: the halves' registers are the need's or fresh. -/
theorem tw_intoSure {axe : Nat} {s : Sure S} {o : Nat} {g g' : Comp.Gen Map} {sd sr : Sure S}
    (h : (intoSure axe s o : CM Map (Sure S × Sure S)) g = some ((sd, sr), g')) (hlt : ∀ y, NMem s.ned y → y < g.re) :
    g.re ≤ g'.re ∧ ∀ y, NMem sd.ned y ∨ NMem sr.ned y → NMem s.ned y ∨ (g.re ≤ y ∧ y < g'.re) := by
  unfold intoSure at h
  obtain ⟨⟨ld, lr⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨nd, nr⟩, g2⟩, h2, e⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  unfold intoNeed at h2
  by_cases a0 : axe = 0
  · simp [a0] at h2
  rw [if_neg a0] at h2
  by_cases a1 : axe = 1
  · rw [if_pos a1] at h2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    refine ⟨Nat.le_refl _, fun y hy => Or.inl ?_⟩
    rcases hy with hy | hy
    · exact hy
    · exact absurd hy (by simp [NMem])
  rw [if_neg a1] at h2
  obtain ⟨-, n1, n2⟩ := keepsA_intoLoop (P := fun y => NMem s.ned y ∨ g.re ≤ y) _ _ _ _ _ _ _ h2
    (fun y hy => Or.inl hy) (fun e he => by simp at he) (RegsIn.nil _) (fun y hy => Or.inr hy)
  obtain ⟨k, b1, b2⟩ := keeps_intoLoop _ _ _ _ _ _ _ h2 hlt (fun e he => by simp at he) (RegsIn.nil _)
  refine ⟨k.le, fun y hy => ?_⟩
  rcases hy with hy | hy
  · rcases n1 y hy with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, b1 y hy⟩
  · rcases n2 y hy with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, b2 y hy⟩

/-! ## The two loops -/

mutual
/-- **`split-loop` per label**: every register of the two halves (rooted at `o`) is one of the tree's at
the same label, or fresh. -/
theorem tw_splitLoop : ∀ (l : Lazy S) (o : Nat) (g g' : Comp.Gen Map) (x : Lazy S × Lazy S),
    splitLoop l o g = some (x, g') → (∀ z q, TW ((o, l) :: entries l) z q → q < g.re) →
    g.re ≤ g'.re ∧ ESub ((o, l) :: entries l) (((o, x.1) :: entries x.1) ++ ((o, x.2) :: entries x.2)) g.re g'.re
  | mk s f b, o, g, g', x, h, hlt => by
    rw [splitLoop] at h
    obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨le1, hs⟩ := tw_splitSure h1 (fun y hy => hlt o y (tw_cons.mpr (Or.inl ⟨rfl, (mem_flatten _ _).mpr hy⟩)))
    have hlt' : ∀ z q, TW (bondEntries b ++ forkEntries f) z q → q < g.re := fun z q hw => hlt z q (tw_cons.mpr (Or.inr hw))
    split at h
    · rename_i hfb
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨rfl, rfl⟩ := hfb
      exact ⟨le1, esub_node (f := []) (fh := []) (ft := []) (b := []) (bh := []) (bt := []) hs (ESub.nil _ _ _)
        (ESub.nil _ _ _) le1 (Nat.le_refl _) (Nat.le_refl _)⟩
    · obtain ⟨⟨fh, ft⟩, g2, h2, h⟩ := bind_some h
      dsimp only at h
      obtain ⟨⟨bh, bt⟩, g3, h3, h⟩ := bind_some h
      dsimp only at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨le2, F⟩ := tw_splitForks f g1 g2 _ h2
        (fun z q hw => Nat.lt_of_lt_of_le (hlt' z q (tw_append.mpr (Or.inr hw))) le1)
      obtain ⟨le3, B⟩ := tw_splitBonds b g2 g3 _ h3
        (fun z q hw => Nat.lt_of_lt_of_le (hlt' z q (tw_append.mpr (Or.inl hw))) (Nat.le_trans le1 le2))
      exact ⟨Nat.le_trans le1 (Nat.le_trans le2 le3), esub_node hs F B le1 le2 le3⟩

theorem tw_splitForks : ∀ (f : List (ForkE S)) (g g' : Comp.Gen Map) (x : List (ForkE S) × List (ForkE S)),
    splitForks f g = some (x, g') → (∀ z q, TW (forkEntries f) z q → q < g.re) →
    g.re ≤ g'.re ∧ ESub (forkEntries f) (forkEntries x.1 ++ forkEntries x.2) g.re g'.re
  | [], g, g', x, h, _ => by
    rw [splitForks] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, ESub.nil _ _ _⟩
  | ((oy, y), (on, n)) :: rest, g, g', x, h, hlt => by
    rw [splitForks] at h
    obtain ⟨⟨yh, yt⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨nh, nt⟩, g2, h2, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨rh, rt⟩, g3, h3, h⟩ := bind_some h
    dsimp only at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl : ∀ z q, TW (((oy, y) :: entries y) ++ ((on, n) :: entries n) ++ forkEntries rest) z q → q < g.re := hlt
    obtain ⟨l1, Y⟩ := tw_splitLoop y oy g g1 _ h1 (fun z q hw => hl z q (tw_append.mpr (Or.inl (tw_append.mpr (Or.inl hw)))))
    obtain ⟨l2, N⟩ := tw_splitLoop n on g1 g2 _ h2
      (fun z q hw => Nat.lt_of_lt_of_le (hl z q (tw_append.mpr (Or.inl (tw_append.mpr (Or.inr hw))))) l1)
    obtain ⟨l3, Rr⟩ := tw_splitForks rest g2 g3 _ h3
      (fun z q hw => Nat.lt_of_lt_of_le (hl z q (tw_append.mpr (Or.inr hw))) (Nat.le_trans l1 l2))
    exact ⟨Nat.le_trans l1 (Nat.le_trans l2 l3),
      ((Y.app N l1 l2).app Rr (Nat.le_trans l1 l2) l3).congr (fun _ _ h => h) fun z q hw =>
        tw_shuffle3 (A1 := (oy, yh) :: entries yh) (B1 := (on, nh) :: entries nh) (C1 := forkEntries rh)
          (A2 := (oy, yt) :: entries yt) (B2 := (on, nt) :: entries nt) (C2 := forkEntries rt) hw⟩

theorem tw_splitBonds : ∀ (b : List (Nat × Lazy S)) (g g' : Comp.Gen Map) (x : List (Nat × Lazy S) × List (Nat × Lazy S)),
    splitBonds b g = some (x, g') → (∀ z q, TW (bondEntries b) z q → q < g.re) →
    g.re ≤ g'.re ∧ ESub (bondEntries b) (bondEntries x.1 ++ bondEntries x.2) g.re g'.re
  | [], g, g', x, h, _ => by
    rw [splitBonds] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, ESub.nil _ _ _⟩
  | (o, l) :: rest, g, g', x, h, hlt => by
    rw [splitBonds] at h
    obtain ⟨⟨lh, lt⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨rh, rt⟩, g2, h2, h⟩ := bind_some h
    dsimp only at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl : ∀ z q, TW (((o, l) :: entries l) ++ bondEntries rest) z q → q < g.re := hlt
    obtain ⟨l1, L⟩ := tw_splitLoop l o g g1 _ h1 (fun z q hw => hl z q (tw_append.mpr (Or.inl hw)))
    obtain ⟨l2, Rr⟩ := tw_splitBonds rest g1 g2 _ h2
      (fun z q hw => Nat.lt_of_lt_of_le (hl z q (tw_append.mpr (Or.inr hw))) l1)
    exact ⟨Nat.le_trans l1 l2, (L.app Rr l1 l2).congr (fun _ _ h => h) fun z q hw =>
      tw_shuffle2 (A1 := (o, lh) :: entries lh) (C1 := bondEntries rh) (A2 := (o, lt) :: entries lt)
        (C2 := bondEntries rt) hw⟩
end

mutual
/-- **`+into`'s loop per label**: every register of the two halves (rooted at `o`) is one of the tree's at
the same label, or fresh. -/
theorem tw_intoLoopL : ∀ (axe : Nat) (l : Lazy S) (o : Nat) (g g' : Comp.Gen Map) (x : Lazy S × Lazy S),
    intoLoopL axe l o g = some (x, g') → (∀ z q, TW ((o, l) :: entries l) z q → q < g.re) →
    g.re ≤ g'.re ∧ ESub ((o, l) :: entries l) (((o, x.1) :: entries x.1) ++ ((o, x.2) :: entries x.2)) g.re g'.re
  | axe, mk s f b, o, g, g', x, h, hlt => by
    rw [intoLoopL] at h
    obtain ⟨⟨sh, st⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨le1, hs⟩ := tw_intoSure h1 (fun y hy => hlt o y (tw_cons.mpr (Or.inl ⟨rfl, (mem_flatten _ _).mpr hy⟩)))
    have hlt' : ∀ z q, TW (bondEntries b ++ forkEntries f) z q → q < g.re := fun z q hw => hlt z q (tw_cons.mpr (Or.inr hw))
    split at h
    · rename_i hfb
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨rfl, rfl⟩ := hfb
      exact ⟨le1, esub_node (f := []) (fh := []) (ft := []) (b := []) (bh := []) (bt := []) hs (ESub.nil _ _ _)
        (ESub.nil _ _ _) le1 (Nat.le_refl _) (Nat.le_refl _)⟩
    · obtain ⟨⟨fh, ft⟩, g2, h2, h⟩ := bind_some h
      dsimp only at h
      obtain ⟨⟨bh, bt⟩, g3, h3, h⟩ := bind_some h
      dsimp only at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨le2, F⟩ := tw_intoForks axe f g1 g2 _ h2
        (fun z q hw => Nat.lt_of_lt_of_le (hlt' z q (tw_append.mpr (Or.inr hw))) le1)
      obtain ⟨le3, B⟩ := tw_intoBonds axe b g2 g3 _ h3
        (fun z q hw => Nat.lt_of_lt_of_le (hlt' z q (tw_append.mpr (Or.inl hw))) (Nat.le_trans le1 le2))
      exact ⟨Nat.le_trans le1 (Nat.le_trans le2 le3), esub_node hs F B le1 le2 le3⟩

theorem tw_intoForks : ∀ (axe : Nat) (f : List (ForkE S)) (g g' : Comp.Gen Map) (x : List (ForkE S) × List (ForkE S)),
    intoForks axe f g = some (x, g') → (∀ z q, TW (forkEntries f) z q → q < g.re) →
    g.re ≤ g'.re ∧ ESub (forkEntries f) (forkEntries x.1 ++ forkEntries x.2) g.re g'.re
  | axe, [], g, g', x, h, _ => by
    rw [intoForks] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, ESub.nil _ _ _⟩
  | axe, ((oy, y), (on, n)) :: rest, g, g', x, h, hlt => by
    rw [intoForks] at h
    obtain ⟨⟨yh, yt⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨nh, nt⟩, g2, h2, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨rh, rt⟩, g3, h3, h⟩ := bind_some h
    dsimp only at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl : ∀ z q, TW (((oy, y) :: entries y) ++ ((on, n) :: entries n) ++ forkEntries rest) z q → q < g.re := hlt
    obtain ⟨l1, Y⟩ := tw_intoLoopL axe y oy g g1 _ h1 (fun z q hw => hl z q (tw_append.mpr (Or.inl (tw_append.mpr (Or.inl hw)))))
    obtain ⟨l2, N⟩ := tw_intoLoopL axe n on g1 g2 _ h2
      (fun z q hw => Nat.lt_of_lt_of_le (hl z q (tw_append.mpr (Or.inl (tw_append.mpr (Or.inr hw))))) l1)
    obtain ⟨l3, Rr⟩ := tw_intoForks axe rest g2 g3 _ h3
      (fun z q hw => Nat.lt_of_lt_of_le (hl z q (tw_append.mpr (Or.inr hw))) (Nat.le_trans l1 l2))
    exact ⟨Nat.le_trans l1 (Nat.le_trans l2 l3),
      ((Y.app N l1 l2).app Rr (Nat.le_trans l1 l2) l3).congr (fun _ _ h => h) fun z q hw =>
        tw_shuffle3 (A1 := (oy, yh) :: entries yh) (B1 := (on, nh) :: entries nh) (C1 := forkEntries rh)
          (A2 := (oy, yt) :: entries yt) (B2 := (on, nt) :: entries nt) (C2 := forkEntries rt) hw⟩

theorem tw_intoBonds : ∀ (axe : Nat) (b : List (Nat × Lazy S)) (g g' : Comp.Gen Map) (x : List (Nat × Lazy S) × List (Nat × Lazy S)),
    intoBonds axe b g = some (x, g') → (∀ z q, TW (bondEntries b) z q → q < g.re) →
    g.re ≤ g'.re ∧ ESub (bondEntries b) (bondEntries x.1 ++ bondEntries x.2) g.re g'.re
  | axe, [], g, g', x, h, _ => by
    rw [intoBonds] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, ESub.nil _ _ _⟩
  | axe, (o, l) :: rest, g, g', x, h, hlt => by
    rw [intoBonds] at h
    obtain ⟨⟨lh, lt⟩, g1, h1, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨rh, rt⟩, g2, h2, h⟩ := bind_some h
    dsimp only at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl : ∀ z q, TW (((o, l) :: entries l) ++ bondEntries rest) z q → q < g.re := hlt
    obtain ⟨l1, L⟩ := tw_intoLoopL axe l o g g1 _ h1 (fun z q hw => hl z q (tw_append.mpr (Or.inl hw)))
    obtain ⟨l2, Rr⟩ := tw_intoBonds axe rest g1 g2 _ h2
      (fun z q hw => Nat.lt_of_lt_of_le (hl z q (tw_append.mpr (Or.inr hw))) l1)
    exact ⟨Nat.le_trans l1 l2, (L.app Rr l1 l2).congr (fun _ _ h => h) fun z q hw =>
      tw_shuffle2 (A1 := (o, lh) :: entries lh) (C1 := bondEntries rh) (A2 := (o, lt) :: entries lt)
        (C2 := bondEntries rt) hw⟩
end

/-! ## The merge of `+copy` -/

/-- **`+copy-lazy` per label** (`MergeR.ent` of `mr_copyLazyL`): every register of the merged tree at a
label is one of the two input trees' there, or fresh. -/
theorem esub_copyLazyL {t : Nat} {a b c : Lazy S} {g g' : Comp.Gen Map} (h : copyLazyL t a b g = some (c, g'))
    (hd : g.drop = false) (hU : LabUniq b) :
    g.re ≤ g'.re ∧ ESub (((t, a) :: entries a) ++ ((t, b) :: entries b)) ((t, c) :: entries c) g.re g'.re := by
  obtain ⟨P, M⟩ := mr_copyLazyL (fun e => e ∈ ((t, a) :: entries a) ++ ((t, b) :: entries b)) t a b g g' c h hd
    (fun e he => List.mem_append_left _ he) (fun e he => List.mem_append_right _ he) hU
  refine ⟨M.le, fun z q hw => ?_⟩
  obtain ⟨e, he, h1, h2⟩ := hw
  rcases (M.ent e he).2 q ((mem_flatten _ _).mp h2) with ⟨e', he', h3, h4⟩ | hf
  · exact Or.inl ⟨e', he', h3.trans h1, (mem_flatten _ _).mpr h4⟩
  · exact Or.inr hf

/-! ## The steps -/

/-- A register of the top's forest (rooted anywhere) is below `re`. -/
theorem DI.vltTop {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) {o z q : Nat} (hw : TW (fEs (laz :: R) o) z q) : q < s.g.re := by
  rcases tw_fEs_move (t := th.there) hw with hw | ⟨-, hw⟩
  · exact D.vlt _ q (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., by rw [elEs_nextF]; exact hw⟩))
  · exact D.vlt _ q (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., by rw [elEs_nextF]; exact hw⟩))

/-- A hop emitted at `bo`, then a quiet step: `bo` still hops to the jump's target. -/
theorem rfrom_hopQuiet {g g2 : Comp.Gen Map} {th : Jmp} (hd : g.drop = false)
    (hq : Quiet (g.emitted ⟨[], [], Termin.hop th⟩) g2) : RFrom g2.blocks g.bo th.there := by
  obtain ⟨b', hb', -, hf⟩ := hq.1.keep g.bo _ (Nat.lt_succ_self _) (emitted_get g _ hd)
  exact RFrom.one (j := th) hb' (by rw [hf]; simp [getJmps])

/-- **The shared step of `+split` and `+into`**: the goal's tree split into `a` (the new goal at the
fresh hop `bo`) and `b` (a new rider), per label within the old tree at `bo` or fresh; their entries
below the old `bo`. -/
theorem di_halves {Γ : Type} {nex : NextL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {α : Type}
    {m : CM Map α} (hm : NC m) {s : GenSf Map} {x : α} {g' : Comp.Gen Map} (e : m s.g = some (x, g'))
    (D : DI ((nex.goal, R, γ) :: Gs) s) (hrg : RG g') (hfit : JFit g' (jmp0 s.g.bo))
    (hpath : RFrom g'.blocks s.g.bo nex.th.there) {a b : Lazy S} (hle : s.g.re ≤ g'.re)
    (hE : ESub (treeEs nex.laz s.g.bo) (treeEs a s.g.bo ++ treeEs b s.g.bo) s.g.re g'.re)
    (hlab : ∀ e ∈ entries a ++ entries b, e.1 < s.g.bo) :
    DI ((CGoalL.next a (jmp0 s.g.bo), b :: R, γ) :: Gs) ⟨g', s.soft⟩ := by
  have hbo : s.g.bo < g'.bo := hfit.2.1
  refine di_nextStep (laz := nex.laz) (th := nex.th) (R := R) hm e hle D hrg (fun z q hw => ?_) hpath hfit
  obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
  have old : TW (treeEs nex.laz s.g.bo) z q → TW (fEs (nex.laz :: R) s.g.bo) z q :=
    fun h => tw_fEs.mpr ⟨_, List.mem_cons_self .., h⟩
  have lab : TW (treeEs a s.g.bo ++ treeEs b s.g.bo) z q → z < g'.bo := by
    intro h
    rcases tw_append.mp h with h | h <;> rcases tw_treeEs.mp h with ⟨rfl, -⟩ | ⟨y, hy, h1, -⟩
    · exact hbo
    · rw [← h1]; exact Nat.lt_trans (hlab y (List.mem_append_left _ hy)) hbo
    · exact hbo
    · rw [← h1]; exact Nat.lt_trans (hlab y (List.mem_append_right _ hy)) hbo
  have two : TW (treeEs a s.g.bo ++ treeEs b s.g.bo) z q →
      TW (fEs (nex.laz :: R) s.g.bo) z q ∨ (s.g.re ≤ q ∧ q < g'.re ∧ z < g'.bo) := fun h =>
    (hE z q h).elim (fun h' => Or.inl (old h')) fun h' => Or.inr ⟨h'.1, h'.2, lab h⟩
  rcases List.mem_cons.mp hl with rfl | hl
  · exact two (tw_append.mpr (Or.inl hwl))
  rcases List.mem_cons.mp hl with rfl | hl
  · exact two (tw_append.mpr (Or.inr hwl))
  · exact Or.inl (tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, hwl⟩)

/-- **`hsplit` of `kuStepsGS_of` at `DI`**: the head half is the goal at the fresh hop, the tail half a
new rider there. -/
theorem di_split {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th)
    (s : GenSf Map) (x : Lazy S × Lazy S × Nat) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (splitL nex) s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s) (hx : GXl s.g.re (sarR nex.laz)) :
    DI ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hj0 : JFit s.g nex.th := D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl
  obtain ⟨hrg, -, hfit⟩ :=
    (hr_splitL (T := fun _ => True) (A := fun _ => False) nex).run s.g x g' D.rg ⟨hj0, trivial⟩ e'
  rcases x with ⟨hd, tl, o⟩
  obtain ⟨-, -, lh, lt⟩ := lab_splitL (Q := fun k => k < s.g.bo) e' hL.1 hL.2
  have e0 := e'
  unfold splitL at e0
  obtain ⟨o1, g1, e1, e0⟩ := bind_some e0
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨⟨h1, t1⟩, g2, e2, e0⟩ := bind_some e0
  dsimp only at e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e0
  obtain ⟨le, E⟩ := tw_splitLoop nex.laz s.g.bo _ _ _ e2
    (fun z q hw => D.vltTop ((tw_fEs (Ls := nex.laz :: R) (t := s.g.bo)).mpr ⟨nex.laz, List.mem_cons_self .., hw⟩))
  exact di_halves (nc_splitL nex hn) e' D hrg hfit (rfrom_hopQuiet D.rg.drop ((qm_splitLoop _ _).q _ _ _ e2)) le E
    fun y hy => (List.mem_append.mp hy).elim (lh y) (lt y)

/-- **`hinto` of `kuStepsGS_of` at `DI`**: the rest half is the goal at the fresh hop, the donor half a
new rider there. -/
theorem di_into {Γ : Type} (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (x : Lazy S × Lazy S × Nat) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (intoL nex axe) s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s) (hx : GXl s.g.re (sarR nex.laz)) :
    DI ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hj0 : JFit s.g nex.th := D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl
  obtain ⟨hrg, -, hfit⟩ :=
    (hr_intoL (T := fun _ => True) (A := fun _ => False) nex axe).run s.g x g' D.rg ⟨hj0, trivial⟩ e'
  rcases x with ⟨dn, rs, o⟩
  obtain ⟨-, -, ld, lr⟩ := lab_intoL (Q := fun k => k < s.g.bo) e' hL.1 hL.2
  have e0 := e'
  unfold intoL at e0
  obtain ⟨o1, g1, e1, e0⟩ := bind_some e0
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨⟨d1, r1⟩, g2, e2, e0⟩ := bind_some e0
  dsimp only at e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e0
  obtain ⟨le, E⟩ := tw_intoLoopL axe nex.laz s.g.bo _ _ _ e2
    (fun z q hw => D.vltTop ((tw_fEs (Ls := nex.laz :: R) (t := s.g.bo)).mpr ⟨nex.laz, List.mem_cons_self .., hw⟩))
  exact di_halves (nc_intoL nex axe hn) e' D hrg hfit (rfrom_hopQuiet D.rg.drop ((qm_intoLoopL _ _ _).q _ _ _ e2)) le
    (E.congr (fun _ _ h => h) fun z q hw => tw_append.mpr (tw_append.mp hw).symm)
    fun y hy => (List.mem_append.mp hy).elim (lr y) (ld y)

/-- `+copy` at `DI` (the field's form without its unused potential). -/
theorem di_copyL {Γ : Type} (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA first.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LL first.laz s.g ∧ LL second s.g)
    (e : liftS (copyL first second) s = some (x, s')) (D : DI ((first.goal, second :: R, γ) :: Gs) s) :
    DI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hj0 : JFit s.g first.th := D.fit _ (List.mem_cons_self ..) first.laz first.th rfl
  obtain ⟨hrg, -, hfit⟩ :=
    (hr_copyL (T := fun _ => True) (A := fun _ => False) first second).run s.g x g' D.rg ⟨hj0, trivial⟩ e'
  obtain ⟨-, hlab⟩ := lab_copyL (Q := fun k => k < s.g.bo) e' hL.1.1 hL.2.1 hL.1.2 hL.2.2
  have e0 := e'
  unfold copyL at e0
  obtain ⟨o1, g1, e1, e0⟩ := bind_some e0
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨laz, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨le, M⟩ := esub_copyLazyL e2 D.rg.drop hL.2.1
  have hbo := hfit.2.1
  refine di_nextStep (laz := first.laz) (th := first.th) (R := second :: R) (nc_copyL first second hn) e' le D hrg
    (fun z q hw => ?_) (rfrom_hopQuiet D.rg.drop ((qm_copyLazyL _ _ _).q _ _ _ e2)) hfit
  obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
  rcases List.mem_cons.mp hl with rfl | hl
  · rcases M z q hwl with h | h
    · refine Or.inl ?_
      rcases tw_append.mp h with h | h
      · exact (tw_fEs (Ls := first.laz :: second :: R) (t := s.g.bo)).mpr ⟨first.laz, List.mem_cons_self .., h⟩
      · exact (tw_fEs (Ls := first.laz :: second :: R) (t := s.g.bo)).mpr
          ⟨second, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩
    · refine Or.inr ⟨h.1, h.2, ?_⟩
      rcases tw_treeEs.mp hwl with ⟨rfl, -⟩ | ⟨y, hy, h1, -⟩
      · exact hbo
      · rw [← h1]; exact Nat.lt_trans (hlab y hy) hbo
  · exact Or.inl (tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl), hwl⟩)

/-- **`hcopy` of `kuStepsGS_of` at `DI`**: the first rider merged into the goal's tree at the fresh hop. -/
theorem di_copy {Γ : Type} (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA first.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LL first.laz s.g ∧ LL second s.g)
    (e : liftS (copyL first second) s = some (x, s')) (D : DI ((first.goal, second :: R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR first.laz ++ sarR second)) : DI ((x.goal, R, γ) :: Gs) s' :=
  di_copyL first second R γ Gs hn s x s' hL e D

/-- `+copy` returns a `jmp0`. -/
theorem noA_copyL {first : NextL S} {second : Lazy S} {g g' : Comp.Gen Map} {x : NextL S}
    (h : copyL first second g = some (x, g')) : NoA x.th := by
  unfold copyL at h
  obtain ⟨o, g1, -, h⟩ := bind_some h
  obtain ⟨laz, g2, -, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem di_copyAllAux {Γ : Type} (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    ∀ (bys : List (Lazy S)) (nex : NextL S) (s : GenSf Map) (x : NextL S) (s' : GenSf Map), NoA nex.th →
      LL nex.laz s.g → (∀ b ∈ bys, LL b s.g) → liftS (copyAll nex bys) s = some (x, s') →
      DI ((nex.goal, bys ++ R, γ) :: Gs) s → DI ((x.goal, R, γ) :: Gs) s'
  | [], nex, s, x, s', hn, hL, hB, e, D => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact D
  | b :: rest, nex, s, x, s', hn, hL, hB, e, D => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll] at e'
    obtain ⟨nex1, g1, e1, e2⟩ := bind_some e'
    have hbo : s.g.bo ≤ g1.bo := ((nc_copyL nex b hn).fnj s.g nex1 g1 D.rg.lab e1).1
    have hLb := hB b (List.mem_cons_self ..)
    have D1 := di_copyL nex b (rest ++ R) γ Gs hn s nex1 ⟨g1, s.soft⟩ ⟨hL, hLb⟩
      (by simp [liftS, e1]) D
    have hL1 := lab_copyL (Q := fun k => k < g1.bo) e1 hL.1 hLb.1 (fun y hy => Nat.lt_of_lt_of_le (hL.2 y hy) hbo)
      (fun y hy => Nat.lt_of_lt_of_le (hLb.2 y hy) hbo)
    exact di_copyAllAux R γ Gs rest nex1 ⟨g1, s.soft⟩ x ⟨g', s.soft⟩ (noA_copyL e1) hL1
      (fun b' hb' => ⟨(hB b' (List.mem_cons_of_mem _ hb')).1,
        fun y hy => Nat.lt_of_lt_of_le ((hB b' (List.mem_cons_of_mem _ hb')).2 y hy) hbo⟩)
      (by simp [liftS, e2]) D1

/-- **`hcopyAll` of `kuStepsGS_of` at `DI`**: `+copy` of each rider in turn. -/
theorem di_copyAll {Γ : Type} (nex : NextL S) (bys : List (Lazy S)) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LG nex.goal s.g ∧ ∀ b ∈ bys, LL b s.g)
    (e : liftS (copyAll nex bys) s = some (x, s')) (D : DI ((nex.goal, bys ++ R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz ++ bys.flatMap sarR)) : DI ((x.goal, R, γ) :: Gs) s' :=
  di_copyAllAux R γ Gs bys nex s x s' hn hL.1 hL.2 e D

#check @tw_nil
#check @tw_cons
#check @ESub
#check @ESub.nil
#check @ESub.app
#check @ESub.congr
#check @tw_shuffle2
#check @tw_shuffle3
#check @tw_prune
#check @esub_node
#check @tw_splitSure
#check @tw_intoSure
#check @tw_splitLoop
#check @tw_intoLoopL
#check @esub_copyLazyL
#check @DI.vltTop
#check @rfrom_hopQuiet
#check @di_halves
#check @di_split
#check @di_into
#check @di_copyL
#check @di_copy
#check @noA_copyL
#check @di_copyAllAux
#check @di_copyAll

end Raw
end SkaModel
end Formalization

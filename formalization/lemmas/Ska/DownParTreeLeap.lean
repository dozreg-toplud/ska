import lemmas.Ska.DownParTreeSplit
import lemmas.Ska.RunTotalLeap

/-!
# `+leap` at `DI` (track C10)

`kuStepsGS_of`'s `hleap` (a law: the state is kept): the parts that both branches take from one place
of the subject leave the goal's tree as new riders at the same target.  Per label, every register of
the rest and of the parts is one of the goal's tree there (`+lazy-leap` cuts needs, no fresh register).

* `lzS_regs` (one node), **`tw_lazyLeap`** (mutual with `tw_leapForks`, `tw_leapBonds`: the walk of
  `+lazy-leap`, `esub_node` with an empty fresh interval), `tw_leapLoop` (the loop over the parts),
  **`di_leap`** (`hleap`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `+lazy-leap` at one node: the two sure needs' registers are the node's. -/
theorem lzS_regs {p s : Nat} {sur sb sr : Sure S} {cut : Option (Need × Need)} (hc : needCut p sur.ned = some cut)
    (h : lzS p s sur cut = some (sb, sr)) : ∀ y, NMem sb.ned y ∨ NMem sr.ned y → NMem sur.ned y ∨ (0 ≤ y ∧ y < 0) := by
  intro y hy
  refine Or.inl ?_
  cases cut with
  | none =>
    simp only [lzS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases hy with hy | hy
    · exact absurd hy (by simp [Sure.bunt, NMem])
    · exact hy
  | some dr =>
    obtain ⟨don, rec⟩ := dr
    have key : ∀ r, r ∈ flattenNeed don ++ flattenNeed rec → NMem sur.ned r := fun r hr =>
      (mem_flatten _ r).mp (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hr)
        (Compiler.needCut_regs _ _ _ _ hc r)))
    simp only [lzS] at h
    obtain ⟨⟨lb, lr⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at h
    obtain ⟨nf, ef, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases hy with hy | hy
    · have hd : NMem don y := by
        unfold needFrom at ef
        split at ef
        · cases ef; exact hy
        · split at ef
          · cases ef
          · cases ef; exact nmem_fromPath don s y hy
      exact key y (List.mem_append_left _ ((mem_flatten _ _).mpr hd))
    · exact key y (List.mem_append_right _ ((mem_flatten _ _).mpr hy))

mutual
/-- **`+lazy-leap` per label**: every register of the two results (rooted at `t`) is one of the tree's at
the same label. -/
theorem tw_lazyLeap (p s : Nat) : ∀ (l b r : Lazy S) (t : Nat), lazyLeap p s l = some (b, r) →
    ESub ((t, l) :: entries l) (((t, b) :: entries b) ++ ((t, r) :: entries r)) 0 0
  | mk sur fk bd, b, r, t, h => by
    obtain ⟨cut, sb, sr, fs, bs, hc, hs, hf, hb, rfl, rfl⟩ := lazyLeap_some h
    exact esub_node (lzS_regs hc hs) (tw_leapForks p s fk fs hf) (tw_leapBonds p s bd bs hb) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _)

theorem tw_leapForks (p s : Nat) : ∀ (fk : List (ForkE S)) (fs : List (ForkE S × ForkE S)), leapForks p s fk = some fs →
    ESub (forkEntries fk) (forkEntries (fs.map Prod.fst) ++ forkEntries (fs.map Prod.snd)) 0 0
  | [], fs, h => by
    rw [leapForks_nil h]
    exact ESub.nil _ _ _
  | ((oy, y), (on, n)) :: rest, fs, h => by
    obtain ⟨yb, yr, nb, nr, rs, hy, hn, hr, rfl⟩ := leapForks_cons h
    exact (((tw_lazyLeap p s y yb yr oy hy).app (tw_lazyLeap p s n nb nr on hn) (Nat.le_refl _) (Nat.le_refl _)).app
      (tw_leapForks p s rest rs hr) (Nat.le_refl _) (Nat.le_refl _)).congr (fun _ _ h => h) fun z q hw =>
        tw_shuffle3 (A1 := (oy, yb) :: entries yb) (B1 := (on, nb) :: entries nb) (C1 := forkEntries (rs.map Prod.fst))
          (A2 := (oy, yr) :: entries yr) (B2 := (on, nr) :: entries nr) (C2 := forkEntries (rs.map Prod.snd)) hw

theorem tw_leapBonds (p s : Nat) : ∀ (bd : List (Nat × Lazy S)) (bs : List ((Nat × Lazy S) × (Nat × Lazy S))),
    leapBonds p s bd = some bs →
    ESub (bondEntries bd) (bondEntries (bs.map Prod.fst) ++ bondEntries (bs.map Prod.snd)) 0 0
  | [], bs, h => by
    rw [leapBonds_nil h]
    exact ESub.nil _ _ _
  | (o, l) :: rest, bs, h => by
    obtain ⟨lb, lr, rs, hl, hr, rfl⟩ := leapBonds_cons h
    exact ((tw_lazyLeap p s l lb lr o hl).app (tw_leapBonds p s rest rs hr) (Nat.le_refl _) (Nat.le_refl _)).congr
      (fun _ _ h => h) fun z q hw =>
        tw_shuffle2 (A1 := (o, lb) :: entries lb) (C1 := bondEntries (rs.map Prod.fst)) (A2 := (o, lr) :: entries lr)
          (C2 := bondEntries (rs.map Prod.snd)) hw
end

/-- An `ESub` with an empty fresh interval is an inclusion. -/
theorem ESub.sub0 {L L' : List (Nat × Lazy S)} (h : ESub L L' 0 0) {z q : Nat} (hw : TW L' z q) : TW L z q :=
  (h z q hw).elim id fun h' => absurd h'.2 (Nat.not_lt_zero _)

/-- **The loop of `+leap`**: the label tree and the parts found so far stay within the start tree; the
rest keeps the sure need it is given. -/
theorem tw_leapLoop (sur : Sure S) (t : Nat) (lab0 : Lazy S) :
    ∀ (pas : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S)) (rest : Lazy S) (bys' : List (Lazy S)),
      leapLoop sur pas lab bys = some (some (rest, bys')) →
      (∀ z q, TW (fEs (lab :: bys) t) z q → TW (treeEs lab0 t) z q) →
      rest.sure = sur ∧ (∀ z q, TW (entries rest) z q → TW (treeEs lab0 t) z q) ∧
        ∀ z q, TW (fEs bys' t) z q → TW (treeEs lab0 t) z q
  | [], lab, bys, rest, bys', h, hI => by
    simp only [leapLoop] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, fun z q hw => hI z q (tw_fEs.mpr ⟨lab, List.mem_cons_self .., ?_⟩), fun z q hw => hI z q (tw_fEs.mpr ?_)⟩
      · have hw' : TW (entries lab) z q := by rw [entries_parts]; exact hw
        exact tw_treeEs.mpr (Or.inr hw')
      · obtain ⟨l, hl, hw⟩ := tw_fEs.mp hw
        exact ⟨l, List.mem_cons_of_mem _ hl, hw⟩
  | (p, s) :: ps, lab, bys, rest, bys', h, hI => by
    simp only [leapLoop] at h
    obtain ⟨⟨b, r⟩, hbr, h⟩ := Option.bind_eq_some_iff.mp h
    have E := tw_lazyLeap p s lab b r t hbr
    try dsimp only at h
    split at h
    · exact tw_leapLoop sur t lab0 ps lab bys rest bys' h hI
    · refine tw_leapLoop sur t lab0 ps r (b :: bys) rest bys' h fun z q hw => ?_
      obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hI z q (tw_fEs.mpr ⟨lab, List.mem_cons_self .., E.sub0 (tw_append.mpr (Or.inr hwl))⟩)
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hI z q (tw_fEs.mpr ⟨lab, List.mem_cons_self .., E.sub0 (tw_append.mpr (Or.inl hwl))⟩)
      · exact hI z q (tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, hwl⟩)

/-- **`hleap` of `kuStepsGS_of` at `DI`** (a law): the rest is the goal, the parts new riders at the same
target; their registers are the goal's tree's, at the same labels. -/
theorem di_leap {Γ : Type} (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (h : leap laz q r = some (some (rest, bys)))
    (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) : DI ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s := by
  unfold leap at h
  split at h
  · cases h
  obtain ⟨pas, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hs, he, hb⟩ := tw_leapLoop laz.sure th.there (mk Sure.bunt laz.fork laz.bond) pas _ [] rest bys h
    fun z q hw => by
      obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hwl
      · cases hl
  have base : ∀ z q, TW (treeEs (mk Sure.bunt laz.fork laz.bond) th.there) z q → TW (treeEs laz th.there) z q :=
    fun z q hw => by
      rcases tw_treeEs.mp hw with ⟨-, hq⟩ | hw
      · exact absurd hq (by simp [Sure.bunt, flattenNeed])
      · have hw' : TW (entries laz) z q := by rw [entries_parts]; exact hw
        exact tw_treeEs.mpr (Or.inr hw')
  refine D.subEl (fun e' he' z q hw => ?_) (fun e' he' laz' th' hg => ?_) (elOK_top (elOK_next _ _ _ _ _))
  · rcases List.mem_cons.mp he' with rfl | he'
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [elEs_nextF] at hw ⊢
      obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
      have old : TW (treeEs laz th.there) z q → TW (fEs (laz :: R) th.there) z q :=
        fun h => tw_fEs.mpr ⟨laz, List.mem_cons_self .., h⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · rcases tw_treeEs.mp hwl with ⟨h1, h2⟩ | hwe
        · exact old (tw_treeEs.mpr (Or.inl ⟨h1, by rw [hs] at h2; exact h2⟩))
        · exact old (base z q (he z q hwe))
      rcases List.mem_append.mp hl with hl | hl
      · exact old (base z q (hb z q (tw_fEs.mpr ⟨l, hl, hwl⟩)))
      · exact tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, hwl⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', hw⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · injection hg with hg1 hg2
      subst hg2
      exact ⟨_, List.mem_cons_self .., laz, rfl⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', laz', hg⟩

#check @lzS_regs
#check @tw_lazyLeap
#check @ESub.sub0
#check @tw_leapLoop
#check @di_leap

end Raw
end SkaModel
end Formalization

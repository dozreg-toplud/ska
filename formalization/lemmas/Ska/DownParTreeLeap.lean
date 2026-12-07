import lemmas.Ska.DownParTreeSplit
import lemmas.Ska.RunTotalLeap
import lemmas.Ska.RunTreeFrame

/-!
# `+leap` at `DI` (track C10)

`kuStepsGS_of`'s `hleap` (a law: the state is kept): the parts that both branches take from one place
of the subject leave the goal's tree as new riders at the same target.  Per label, every register of
the rest and of the parts is one of the goal's tree there (`+lazy-leap` cuts needs, no fresh register).

* `lzS_regs` (one node), `leapKeeps_regsIn`; **`tw_lazyLeap`**, `tw_leapForks`, `tw_leapBonds` (the walk
  of `+lazy-leap`), `tw_leapLoop` (the loop over the parts) and **`di_leap`** (`hleap`): since track W28l
  instances of the walks of `RunTreeFrame.lean` over any per-entry clause (`allE_lazyLeap`,
  `allE_leapLoop`, `allE_leap`) at `DI`'s clause `regsIn` (was one mutual walk per register).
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

/-- **`DI`'s clause is kept by one node of `+lazy-leap`** (`lzS_regs`): the parts' registers are the node's. -/
theorem leapKeeps_regsIn {p s : Nat} {M : List (Nat × Lazy S)} : LeapKeeps p s (regsIn M) := by
  intro o sur cut sb sr hc hs hQ
  have k : ∀ y, NMem sb.ned y ∨ NMem sr.ned y → TW M o y := fun y hy =>
    hQ y ((mem_flatten _ _).mpr ((lzS_regs hc hs y hy).resolve_right fun h => absurd h.2 (Nat.not_lt_zero _)))
  exact ⟨fun y hy => k y (Or.inl ((mem_flatten _ _).mp hy)), fun y hy => k y (Or.inr ((mem_flatten _ _).mp hy))⟩

/-- **`+lazy-leap` per label**: every register of the two results (rooted at `t`) is one of the tree's at
the same label (an instance of `allE_lazyLeap`, `RunTreeFrame.lean`). -/
theorem tw_lazyLeap (p s : Nat) (l b r : Lazy S) (t : Nat) (h : lazyLeap p s l = some (b, r)) :
    ESub ((t, l) :: entries l) (((t, b) :: entries b) ++ ((t, r) :: entries r)) 0 0 := fun z q hw =>
  Or.inl (allE_regsIn.mp (allE_lazyLeap leapKeeps_regsIn l b r t h (allE_regsIn.mpr fun _ _ h => h)) z q hw)

theorem tw_leapForks (p s : Nat) (fk : List (ForkE S)) (fs : List (ForkE S × ForkE S)) (h : leapForks p s fk = some fs) :
    ESub (forkEntries fk) (forkEntries (fs.map Prod.fst) ++ forkEntries (fs.map Prod.snd)) 0 0 := fun z q hw =>
  Or.inl (allE_regsIn.mp (allE_leapForks leapKeeps_regsIn fk fs h (allE_regsIn.mpr fun _ _ h => h)) z q hw)

theorem tw_leapBonds (p s : Nat) (bd : List (Nat × Lazy S)) (bs : List ((Nat × Lazy S) × (Nat × Lazy S)))
    (h : leapBonds p s bd = some bs) :
    ESub (bondEntries bd) (bondEntries (bs.map Prod.fst) ++ bondEntries (bs.map Prod.snd)) 0 0 := fun z q hw =>
  Or.inl (allE_regsIn.mp (allE_leapBonds leapKeeps_regsIn bd bs h (allE_regsIn.mpr fun _ _ h => h)) z q hw)

/-- An `ESub` with an empty fresh interval is an inclusion. -/
theorem ESub.sub0 {L L' : List (Nat × Lazy S)} (h : ESub L L' 0 0) {z q : Nat} (hw : TW L' z q) : TW L z q :=
  (h z q hw).elim id fun h' => absurd h'.2 (Nat.not_lt_zero _)

/-- **The loop of `+leap`**: the label tree and the parts found so far stay within the start tree; the
rest keeps the sure need it is given (an instance of `allE_leapLoop`). -/
theorem tw_leapLoop (sur : Sure S) (t : Nat) (lab0 : Lazy S) :
    ∀ (pas : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S)) (rest : Lazy S) (bys' : List (Lazy S)),
      leapLoop sur pas lab bys = some (some (rest, bys')) →
      (∀ z q, TW (fEs (lab :: bys) t) z q → TW (treeEs lab0 t) z q) →
      rest.sure = sur ∧ (∀ z q, TW (entries rest) z q → TW (treeEs lab0 t) z q) ∧
        ∀ z q, TW (fEs bys' t) z q → TW (treeEs lab0 t) z q := fun pas lab bys rest bys' h hI =>
  have A := allE_leapLoop (fun _ _ => leapKeeps_regsIn) sur t pas lab bys rest bys' h (allE_regsIn.mpr hI)
  ⟨A.1, allE_regsIn.mp A.2.1, allE_regsIn.mp A.2.2⟩

/-- **`hleap` of `kuStepsGS_of` at `DI`** (a law): the rest is the goal, the parts new riders at the same
target; their registers are the goal's tree's, at the same labels (an instance of `DI.nextLaw` and of
`allE_leap`). -/
theorem di_leap {Γ : Type} (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (h : leap laz q r = some (some (rest, bys)))
    (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) : DI ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s := by
  have A := allE_leap (Q := regsIn (fEs (laz :: R) th.there)) (fun _ _ => leapKeeps_regsIn)
    (fun q hq => by simp [Sure.bunt, flattenNeed] at hq) h
    (allE_regsIn.mpr fun z q hw => tw_fEs.mpr ⟨laz, List.mem_cons_self .., hw⟩)
  refine D.nextLaw fun z q hw => ?_
  rw [← List.cons_append, fEs, List.flatMap_append, tw_append] at hw
  rcases hw with hw | hw
  · exact allE_regsIn.mp A z q hw
  · obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
    exact tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, hwl⟩

#check @lzS_regs
#check @tw_lazyLeap
#check @ESub.sub0
#check @tw_leapLoop
#check @di_leap

end Raw
end SkaModel
end Formalization

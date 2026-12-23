import lemmas.RunS.RunBlkCelOps
import lemmas.RunS.RunMedeWalk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The walk of `+mede` with soft labels puts guarded ops in front (track W, 2026-12-23)

`WkM` (the law of the walk of `+mede` with soft labels, `RunMedeWalk.lean`) says what the ops in front of each
block do.  For the field `cel` of `BlkShape` the walk is read once more on the model, for the one fact that the
law does not say: the ops that it puts in front of a block hold no `%hed` and no `%tal` (`FrontCel`).

* `sureRequireLook_blocks`: `+sure-require-look` leaves the blocks alone (no premise on the need).
* `crashNeedS_front`, `medeLoopS_front`, `medeGateS_front`, `walkEntsS_front`, `walkLazyS_front`: the walk.
* `WkM.blkCel`: (CEL) after the walk.

Theorems; no row.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## `+sure-require-look` leaves the blocks alone -/

theorem lookPath_blocks : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') → g'.blocks = g.blocks
  | axe, hax, n, lop, g, g', n', lop', h => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        rfl
      | this r => cases h; rfl
      | pair p q => cases h; rfl
      | both r p q => cases h; rfl
      | lax g0 r p q => cases h; rfl
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop'), g') := h
        exact (lookPath_blocks axe hax (Need.this g.re) _ { g with re := g.re + 1 } g' n' lop' h').trans rfl
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          exact lookPath_blocks (mas axe) hm _ lop g g1 x lop1 hx
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          exact lookPath_blocks (mas axe) hm _ lop g g1 x lop1 hx
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

theorem lookFold_blocks : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n, lop) g = some ((n', lop'), g') → g'.blocks = g.blocks
  | [], n, lop, g, g', n', lop', h => by cases h; rfl
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : g1.blocks = g.blocks := by
      unfold lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        rfl
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          exact lookPath_blocks a (by omega) n lop g g1 n1 lop1 hs
    exact (lookFold_blocks l n1 lop1 g1 g' n' lop' h).trans step

/-- **`+sure-require-look` leaves the blocks alone.** -/
theorem sureRequireLook_blocks {sur : Sure LS} {g g' : Gen TM} {ned' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((ned', lop), g')) : g'.blocks = g.blocks := by
  rw [sureRequireLook_eq] at h
  exact lookFold_blocks _ _ _ g g' ned' lop h

/-! ## The walk of `+mede` with soft labels -/

theorem softAsk_g {l src : Nat} {ned : Need} {x : Nat} {s s' : GenSf TM} {u : Unit}
    (h : softAsk l src ned x s = some (u, s')) : s'.g = s.g := by
  unfold softAsk at h
  split at h
  · cases h; rfl
  · cases hp : HoonMap.get s.sofp l with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some p =>
      rw [hp] at h
      simp only [Option.bind_some] at h
      cases hr : softRel p.node p.pre x with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some np =>
        obtain ⟨node, pre⟩ := np
        rw [hr] at h
        simp only [Option.bind_some] at h
        cases hc : HoonMap.get s.soft p.o with
        | none => rw [hc] at h; exact absurd h (by simp)
        | some c =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]

/-- **`+crash-need` for an atom, at a block or at a soft label**: an immediate (and, at a block, the `%cel`
and the zeros) in front of one block. -/
theorem crashNeedS_front {o n x : Nat} {ned : Need} {s s' : GenSf TM}
    (h : crashNeedS o (Sum.inl n) ned x s = some ((), s')) : FrontCel s.g s'.g := by
  unfold crashNeedS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s1) := h0
  cases h0'
  obtain ⟨r, s2, h1, h⟩ := bind_some h
  obtain ⟨g2, h1', rfl⟩ := liftS_some h1
  have h1'' : some (s.g.re, ({ s.g with re := s.g.re + 1 } : Gen TM)) = some (r, g2) := h1'
  cases h1''
  have F0 : FrontCel s.g ({ s.g with re := s.g.re + 1 } : Gen TM) := FrontCel.ofBlocks rfl
  cases hs : HoonMap.get s.sofp o with
  | none =>
    rw [hs] at h
    obtain ⟨g3, h3, rfl⟩ := liftS_some h
    exact F0.trans (frontCel_addOps h3 (OpsCel.of_noSplit (fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp
      rfl)))
  | some sp =>
    rw [hs] at h
    obtain ⟨hh, s3, h2, h⟩ := bind_some h
    have h2' : (HoonMap.get s.soft sp.o).map (fun c => (c.head, (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ :
        GenSf TM))) = some (hh, s3) := h2
    cases hc : HoonMap.get s.soft sp.o with
    | none => rw [hc] at h2'; cases h2'
    | some c =>
      rw [hc] at h2'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      obtain ⟨u, s4, h3, h⟩ := bind_some h
      obtain ⟨g4, h3', rfl⟩ := liftS_some h3
      have e5 := softAsk_g h
      rw [e5]
      exact F0.trans (frontCel_addOps h3' (OpsCel.of_noSplit (by simp [splitOf])))

theorem medeLoopS_front (o blk : Nat) (soft : Bool) : ∀ (som : Noun) (ned : Need) (x : Nat) (s s' : GenSf TM),
    medeLoopS o blk soft som ned x s = some ((), s') → FrontCel s.g s'.g
  | som, Need.none, x, s, s', h => by
    simp only [medeLoopS] at h
    have h' : some ((), s) = some ((), s') := h
    cases h'
    exact FrontCel.refl _
  | som, Need.this r, x, s, s', h => by
    simp only [medeLoopS] at h
    obtain ⟨g1, h1, rfl⟩ := liftS_some h
    exact frontCel_addOps h1 (OpsCel.of_noSplit (by simp [splitOf]))
  | som, Need.lax gg r hh t, x, s, s', h => by
    simp only [medeLoopS] at h
    obtain ⟨g1, h1, rfl⟩ := liftS_some h
    exact frontCel_addOps h1 (OpsCel.of_noSplit (fun p hp => by
      simp only [laxWholeOps, List.tail_cons, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | rfl | ⟨y, _, rfl⟩ <;> rfl))
  | Noun.atom n, Need.pair p q, x, s, s', h => by
    simp only [medeLoopS] at h
    exact crashNeedS_front h
  | Noun.cell a b, Need.pair p q, x, s, s', h => by
    simp only [medeLoopS] at h
    obtain ⟨u, s1, h1, h2⟩ := bind_some h
    exact (medeLoopS_front o blk soft a p _ s s1 h1).trans (medeLoopS_front o blk soft b q _ s1 s' h2)
  | Noun.atom n, Need.both r hh t, x, s, s', h => by
    simp only [medeLoopS] at h
    exact crashNeedS_front h
  | Noun.cell a b, Need.both r hh t, x, s, s', h => by
    simp only [medeLoopS] at h
    obtain ⟨u, s0, h0, h⟩ := bind_some h
    obtain ⟨g0, h0', rfl⟩ := liftS_some h0
    obtain ⟨u1, s1, h1, h2⟩ := bind_some h
    exact ((frontCel_addOps h0' (OpsCel.of_noSplit (by simp [splitOf]))).trans
      (medeLoopS_front o blk soft a hh _ _ s1 h1)).trans (medeLoopS_front o blk soft b t _ s1 s' h2)

/-- **The gate of `+mede`, at a block or at a soft label**: the ops of the looks, the immediates of the loop. -/
theorem medeGateS_front {som : Noun} {o : Nat} {su : Sure LS} {s s' : GenSf TM}
    (h : medeGateS som o su s = some ((), s')) : FrontCel s.g s'.g := by
  unfold medeGateS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s1) := h0
  cases h0'
  obtain ⟨u, s2, hl, h⟩ := bind_some h
  have hs2 : s2 = s := by
    cases hp : HoonMap.get s.sofp o with
    | none =>
      rw [hp] at hl
      have hl' : some ((), s) = some (u, s2) := hl
      cases hl'; rfl
    | some sp => rw [hp] at hl; exact (softLookA_some hl).2
  subst hs2
  obtain ⟨⟨ned', lop⟩, s3, h3, h⟩ := bind_some h
  obtain ⟨g1, h3', rfl⟩ := liftS_some h3
  dsimp only at h
  have F1 : FrontCel s2.g g1 := FrontCel.ofBlocks (sureRequireLook_blocks h3')
  split at h
  · cases h
  · obtain ⟨u1, s4, h4, h⟩ := bind_some h
    obtain ⟨g4, h4', rfl⟩ := liftS_some h4
    have F4 : FrontCel g1 g4 := frontCel_addOps h4' (OpsCel.of_noSplit (sureRequireLook_noSplit h3'))
    obtain ⟨u2, s5, h5, h⟩ := bind_some h
    have F5 := medeLoopS_front _ _ _ _ _ _ _ _ h5
    have e6 : s'.g = s5.g := by
      cases hp : HoonMap.get s2.sofp o with
      | none =>
        rw [hp] at h
        have h' : some ((), s5) = some ((), s') := h
        cases h'; rfl
      | some sp =>
        rw [hp] at h
        rw [softEnd_some h]
    rw [e6]
    exact (F1.trans F4).trans F5

theorem walkEntsS_front {f : Nat → Sure LS → CMS TM Unit}
    (hf : ∀ o su s s', f o su s = some ((), s') → FrontCel s.g s'.g) :
    ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM), walkEntsS f es s = some ((), s') → FrontCel s.g s'.g
  | [], s, s', h => by
    simp only [walkEntsS] at h
    have h' : some ((), s) = some ((), s') := h
    cases h'
    exact FrontCel.refl _
  | e :: rest, s, s', h => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bind_some h
    exact (hf _ _ _ _ h1).trans (walkEntsS_front hf rest s1 s' h2)

theorem walkLazyS_front {f : Nat → Sure LS → CMS TM Unit}
    (hf : ∀ o su s s', f o su s = some ((), s') → FrontCel s.g s'.g) {o : Nat} {l : Lazy LS} {s s' : GenSf TM}
    (h : walkLazyS f o l s = some ((), s')) : FrontCel s.g s'.g := by
  unfold walkLazyS at h
  obtain ⟨u1, s1, h1, h2⟩ := bind_some h
  exact (hf _ _ _ _ h1).trans (walkEntsS_front hf _ s1 s' h2)

/-- **`+walk-lazy` with the gate of `+mede`** puts ops in front that are guarded among themselves. -/
theorem medeWalkS_front {k : Noun} {o : Nat} {l : Lazy LS} {s s' : GenSf TM}
    (h : walkLazyS (medeGateS k) o l s = some ((), s')) : FrontCel s.g s'.g :=
  walkLazyS_front (fun _ _ _ _ h => medeGateS_front h) h

/-- **(CEL) after the walk of `+mede` with soft labels.** -/
theorem WkM.blkCel {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R) (hok : StOK s)
    (h : BlkCel s) (hf : FrontCel s.g s'.g) : BlkCel s' :=
  h.wk (fun o => w.prep.blocks o) (hf.opsCel w.prep rfl)
    (fun o p hp d hd => by rw [w.cond]; exact (w.dfs o p hp d hd).1) hok.defs hok.cond
    (fun k _ => w.cond k) (fun k e hk => Or.inl (by rw [w.cond] at hk; exact hk))

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.sureRequireLook_blocks
#print axioms Formalization.SkaModel.RunSpec.medeWalkS_front
#print axioms Formalization.SkaModel.RunSpec.WkM.blkCel

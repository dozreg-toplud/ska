import lemmas.Ska.DownParVRunAsk
import lemmas.Ska.DownParVRunCoerce
import lemmas.Ska.DownParTreeJoin
import lemmas.Ska.DownParTreeLeap
import lemmas.Ska.DownParTreeLeaf
import lemmas.Ska.DownParVRunSect
import lemmas.Ska.DownParVCond
import lemmas.Ska.SectRunCond
import lemmas.Ska.RawInvSoftPot

/-!
# `RunEndDPV` assembled from the steps at `DI` (track C9h)

`runEndDPV_of` (`Ska/DownParVRunCoerce.lean`) gives `RunEndDPV` from the bundle `KUStepsGS` at `DI`, and
`kuStepsGS_of` (`Ska/RawInvCLKUStack.lean`) builds the bundle from one premise per step.  Here every premise
that is a theorem is plugged in: the laws `di_leap`, `di_drop`; `di_same`, `di_forl`, `di_fork`,
`di_forkSure`, `di_softBond`, `di_meanBond`, `di_hop`, `di_tail` (tracks C9 to C9f); the tree steps of tracks
C10 and C10b (`di_past`, `di_copy`, `di_split`, `di_into`, `di_simpleNext`, `di_pastIf`, `di_lazyBound`,
`di_copyAll`, `di_leaf`, `di_pastFork`, `di_hopJoin`); the soft asks `di_kerf`, `di_lazyShut`, `di_mede`
(track C9g) and `di_collapse` (here).  What is open is asked by name:

* `DISectF Ck` (track C9i; was `DISect`, `+sect` keeps `DI`): at every `+sect`, the run facts it reads
  (`SectFacts`); `DISect` is then a theorem (`diSect_of`, by `di_sect`);
* `DIRst Ck` and `hck`: a ghost may record the cond where a `%6` branch starts, and some ghost records each
  cond (`hrst`, `hck`); THEOREMS at the ghost of a state and a goal recording the state's cond
  (`diRst_cond`, `ckAny_cond`, track C9i).

* **`di_collapse`** (`hcollapse`, with the field's pre `LL`): `+collapse-head` at `DI` (`di_collapseHead`,
  `di_emitBomb`), then the walk at its label with `kcsDIW_collapseGate`;
* **`runEndDPV_at`**: `RunEndDPV` from those three; **`runEndDPV_cond`**: from `DISectF` alone, at the cond
  ghost.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `hcollapse` -/

/-- **A bomb block at `DI`**: `DI` holds after, the new label is below `bo`, `re` is kept, and no jump reaches
the new label. -/
theorem di_emitBomb {Γ : Type} {Gs : List (GEl S Γ)} {g g' : Comp.Gen Map} {sf : Map SoftCall} {o : Nat}
    (D : DI Gs ⟨g, sf⟩) (e : (emit ⟨[], [], Termin.bom Option.none⟩ : CM Map Nat) g = some (o, g')) :
    DI Gs ⟨g', sf⟩ ∧ o < g'.bo ∧ g.bo ≤ g'.bo ∧ g.re = g'.re ∧ ¬ Reached g'.blocks o := by
  have e' := e
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  have R1 := rg_emitS (T := fun _ => True) (g := g) (b := ⟨[], [], Termin.bom Option.none⟩) D.rg
    (fun j hj => by simp [finJumps] at hj) (fun _ _ => trivial) (fun _ j hj => by simp [finJumps] at hj)
  have hre : g.re = (g.emitted ⟨[], [], Termin.bom Option.none⟩).re := by unfold Comp.Gen.emitted; split <;> rfl
  exact ⟨di_neutral (NC.emit' rfl (by simp [getJmps])) e (Nat.le_of_eq hre) D R1.1, by rw [R1.2.2.2.1]; omega,
    by rw [R1.2.2.2.1]; omega, hre, not_reached_emitted D.rg (by simp [getJmps])⟩

/-- **`+collapse-head` at `DI`** (`collapseHead`): from a need whose registers are below `re` and meet
`AskV` at the goal's target, the register and label it returns: the label below `bo`, the register below
`re` and meeting `AskV` at the label (the need's, a fresh one, or at a fresh bomb block no jump reaches),
for some bound `R0'` of the jumps' arguments. -/
theorem di_collapseHead {Γ : Type} {Gs : List (GEl S Γ)} {g1 g2 : Comp.Gen Map} {sf : Map SoftCall} {ned : Need}
    {there0 r there : Nat} (D1 : DI Gs ⟨g1, sf⟩) (ht0 : there0 < g1.bo) {R0 : Nat} (hA : ArgLt g1.blocks R0)
    (h0 : R0 ≤ g1.re) (hned : ∀ p, NMem ned p → p < g1.re ∧ AskV Gs R0 g1.blocks there0 p)
    (e : collapseHead ned there0 g1 = some ((r, there), g2)) :
    DI Gs ⟨g2, sf⟩ ∧ there < g2.bo ∧ g1.bo ≤ g2.bo ∧ g1.re ≤ g2.re ∧
      ∃ R0', ArgLt g2.blocks R0' ∧ R0' ≤ g2.re ∧ r < g2.re ∧ AskV Gs R0' g2.blocks there r := by
  cases ned with
  | this r' =>
    simp only [collapseHead, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    obtain ⟨hlt, hv⟩ := hned r' rfl
    exact ⟨D1, ht0, Nat.le_refl _, Nat.le_refl _, R0, hA, h0, hlt, hv⟩
  | none =>
    simp only [collapseHead] at e
    obtain ⟨r1, g1', e1, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := re_eq e1
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact ⟨D1.quiet (quiet_re _) (Nat.le_succ _), ht0, Nat.le_refl _, Nat.le_succ _, R0, hA.quiet (quiet_re _),
      Nat.le_trans h0 (Nat.le_succ _), Nat.lt_succ_self _, Or.inr (Or.inl h0)⟩
  | pair a b =>
    simp only [collapseHead] at e
    obtain ⟨r1, g1', e1, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := re_eq e1
    obtain ⟨o, g2', e2, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    have D1' := D1.quiet (quiet_re _) (Nat.le_succ _)
    obtain ⟨D2, ho, hbo, hre, hnr⟩ := di_emitBomb D1' e2
    exact ⟨D2, ho, hbo, Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq hre), _, D2.arg, Nat.le_refl _,
      by rw [← hre]; exact Nat.lt_succ_self _, Or.inr (Or.inr hnr)⟩
  | both r' a b =>
    simp only [collapseHead] at e
    obtain ⟨o, g2', e2, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    obtain ⟨D2, ho, hbo, hre, hnr⟩ := di_emitBomb D1 e2
    exact ⟨D2, ho, hbo, Nat.le_of_eq hre, _, D2.arg, Nat.le_refl _,
      by rw [← hre]; exact (hned r' (Or.inl rfl)).1, Or.inr (Or.inr hnr)⟩

/-- **`hcollapse` of `kuStepsGS_of` at `DI`** (track C9h): the look and `+collapse-head` keep `DI`
(`D.quiet`, `di_collapseHead`); the walk at the returned label (`kcsN_walkLazyS` with `kcsDIW_collapseGate`)
meets the root `this r` there (`di_collapseHead`'s `AskV`) and the tree's other nodes at their labels
(below `bo` by `LL`, the field's pre; their registers the stack's, `nodes_tree`); the stack is kept. -/
theorem di_collapse {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Option (Nat × Nat)) (s' : GenSf Map) (hll : LL nex.laz s.g)
    (e : collapseLazyAtomLS nex s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s) :
    DI ((nex.goal, R, γ) :: Gs) s' := by
  unfold collapseLazyAtomLS at e
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at e; simp at e
  rw [if_neg ha] at e
  by_cases hne : noneEquivalentL nex.laz = true
  · rw [if_pos hne] at e
    simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact D
  rw [if_neg hne, bindS_apply] at e
  obtain ⟨⟨ned, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  have L := sureRequireLook_spec e1'
  have q1 : Quiet s.g g1 := by obtain ⟨n, rfl⟩ := L.gen; exact quiet_reg _ _
  have D1 := D.quiet q1 L.le
  rw [bindS_apply] at e
  obtain ⟨⟨⟨r, there⟩, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  dsimp only at e
  have hth : JFit s.g nex.th := D.fit _ (List.mem_cons_self ..) _ _ rfl
  have NT := nodes_tree D (List.mem_cons_self ..) (t := nex.th.there) (laz := nex.laz)
    (fun x hx => by simp only [elEs, NextL.goal, gTree_next, List.mem_append]; exact Or.inl hx)
  obtain ⟨D2, ht2, hbo2, hre2, R0, hA, h0, hr, hv⟩ := di_collapseHead D1
    (Nat.lt_of_lt_of_le hth.2.1 (Nat.le_of_eq q1.2.symm)) (D.arg.quiet q1) L.le
    (fun p hp => (L.mem p hp).elim (fun h => ⟨Nat.lt_of_lt_of_le (NT.1 p h).1 L.le, Or.inl (NT.1 p h).2⟩)
      fun h => ⟨h.2, Or.inr (Or.inl h.1)⟩) e2'
  rw [bindS_apply, getS_apply] at e
  dsimp only [Option.bind] at e
  split at e
  · simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact D2
  rw [bindS_apply] at e
  obtain ⟨⟨u, s3⟩, e3, e⟩ := Option.bind_eq_some_iff.mp e
  simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hbo : s.g.bo ≤ g2.bo := Nat.le_trans (Nat.le_of_eq q1.2.symm) hbo2
  have W := (kcsN_walkLazyS (I := DIW ((nex.goal, R, γ) :: Gs) R0 g2.re g2)
    (Q := fun oL sur => oL < g2.bo ∧ ∀ p, NMem sur.ned p → p < g2.re ∧ AskV ((nex.goal, R, γ) :: Gs) R0 g2.blocks oL p)
    (fun oL sur hq => kcsDIW_collapseGate r there oL sur hq.1 h0 hq.2) there
    (mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond)
    ⟨⟨ht2, fun p hp => by cases hp; exact ⟨hr, hv⟩⟩, fun e he => by
      rw [entries_mkSure] at he
      exact ⟨Nat.lt_of_lt_of_le (hll.2 e he) hbo, fun p hp =>
        ⟨Nat.lt_of_lt_of_le (NT.2 e he p hp).1 (Nat.le_trans L.le hre2), Or.inl (NT.2 e he p hp).2⟩⟩⟩).keep
    _ _ _ e3 ⟨D2, Quiet.refl _, Nat.le_refl _, hA, D2.rg.lab⟩
  exact W.1

/-- **`hsect` at `DI`** (open, track C9 7.4): `+sect` keeps `DI`, reading the conds its branch ghosts
recorded (`Ck`).  Track C9j: with `DI` at the arm's start `s0` and the arm's run since (`SixHist`); track U4:
its branch runs are runs of `Rk` (default `runLCS2`). -/
def DISect {Γ : Type} (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop) (Rk : SixRunK S Map := runLCS2) : Prop :=
  ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw → DI ((CGoalL.next laz th, R, γ) :: Gs) s0 →
    SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk →
    liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
    DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s →
    DI ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s'

/-- **What `hsect` asks of the run at `DI`** (open, track C9i): at every `+sect` whose branch ghosts
recorded its two conds, the facts `SectFacts` at the state it starts from.  Track C9j: with `DI` at the arm's
start `s0` and the arm's run since (`SixHist`); track U4: at the run kind `Rk`. -/
def DISectF {Γ : Type} (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop) (Rk : SixRunK S Map := runLCS2) : Prop :=
  ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw → DI ((CGoalL.next laz th, R, γ) :: Gs) s0 →
    SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk →
    liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
    DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s →
    SectFacts s ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) Gs
      nex0 nex1 th0.there th1.there rb cb cw

/-- **The soft clause where a `%6` arm forks** (open, track C9j): at the start `s0` of every `%6` arm on a
`%next` goal at `DI`, the soft clause of `RunPre` that `DI` does not carry (`SoftAt`: `SoftI`, the tree's labels
at least `1` and no `plain` / `last`).  NOT a consequence of `DI` (which reads no `plain` / `last` block): it holds
along the run (`RunPost.soft`, `OSt.soft` at every step of `runOK_runLCS2`'s cases) and is to be carried by the
calculus as an invariant beside `DI` (report C9j, section 7).  Track C9m: FALSE as stated (`not_diSoftAt`,
`DownParVSoftSt.lean`: a `DI` state whose top tree has an entry at the label `0`), so a theorem that asks it is
vacuous; the family `SoftSt` beside `DI` (same file) carries it. -/
def DISoftAt : Prop :=
  ∀ {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s0 : GenSf Map),
    DI ((CGoalL.next laz th, R, γ) :: Gs) s0 → LL laz s0.g → SoftAt laz s0

/-- **The cond fact of `+sect`** (open, track C9j: the clause (b) of `SectFacts`, what is left of `DISectF`): at
every `+sect`, where the end `th0` hops to the join, `SectCondOK` at the stack's virtual parameters.  Track U5: at
the run kind `Rk` (default `runLCS2`). -/
def DISectCond {Γ : Type} (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop) (Rk : SixRunK S Map := runLCS2) : Prop :=
  ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw → DI ((CGoalL.next laz th, R, γ) :: Gs) s0 →
    SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk →
    liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
    DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s →
    ∀ rid b0 t0, rb.head? = some rid → HoonMap.get s.g.blocks th0.there = some b0 → b0.fin = Termin.hop t0 →
      SectCondOK s.g (fun z => softV s.soft z ++
        elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z)
        rid t0.there cb cw

/-- **`DISectF` from the soft clause and the cond fact** (track C9j): `sectFacts_of_hist`.  Track U5: at every
run kind `Rk` whose runs meet their post (`hR`, by default `runOKK_runLCS2`). -/
theorem diSectF_of {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Rk : SixRunK S Map}
    (hs : DISoftAt (S := S) (Map := Map)) (hc : DISectCond (S := S) (Map := Map) Ck Rk)
    (hR : RunOKK Rk := by exact runOKK_runLCS2) : DISectF (S := S) (Map := Map) Ck Rk :=
  fun laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e D =>
    sectFacts_of_hist d0 (hs laz th R γ Gs s0 d0 hh.2.1) hh e
      (hc laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e D) hR

/-! ## `DISectCond` from run facts of the branch runs and a count (track C9k)

C8's `condSite_of_runs` gives `CondSite` from the run clause (`RunCond`) of both branch runs, the body frame
(`BodyKeep`) of branch 0's, and the posts `sixJoin_of_hist` hands over (`SixJoin`, now with the branch pres and
branch 0's entries below branch 1's start); `sectCondOK_of_site` turns it into the cond fact given the
definitions unique over the stack's virtual parameters (`GXD defD`). -/

/-- **The run clause of a sub-run** (open as a run fact): every `runLCS2` run for a `%next` goal in a region
`rid :: _`, from `RG` and `RunPre`.  Track U5: every run of the kind `Rk` (default `runLCS2`).  Track U6: with
the virtual alternative (`RunCondV`, `Ska/SectRunCond.lean`): C4's `RunCond` is FALSE on `runLCS2` (24 of
`MeanForkCheck`'s 396 witnesses: a branch run's proxy of its result's root register, defined in no block
yet); `RunCondV` is EXECUTED at every sub-run on both sides (`checks/Ska/SectCountCheck.lean`, bit `2048`).
Track U10: also from the calculus' start pre (the tree `LL`, its registers `GXl`), as `BodyKeepAt`; `SixHist`
carries it at both branches' starts (tracks C9t, C9v), so the premise asks less.  OPEN: a family over the
calculus' stack cannot carry its writers' clause, because a `+fork`'s proxies read the test register, which is
defined nowhere and in no tree of the stack until the `brn` tail (EXECUTED, bit `4096`: exactly the 24
witnesses where `RunCond` fails); a calculus change (report `track-U10.md`).  Track U12: after that change (C9w's `Pd`,
C9x's `Fr`) a THEOREM at both run kinds under ONE premise, `runCondAt_runLCS2` / `runCondAt_runKH` from `CondStepOpen`
(`Ska/CondFamRun.lean`; the family `CondFam`, `Ska/CondFam.lean`; OPEN, EXECUTED).  Track U13: that premise is FALSE as
quantified (`∀ rid`): its field `collapse` fails after `+collapse-lazy-atom` at a region head no tag holds
(`checks/Ska/SectCondFamStep.lean`); the cure, executed: the atom register pending until defined (a ghost mark).
Track CU1 (2026-12-09), FINDING: this statement is FALSE as stated, because it is at EVERY `snd` (the model's `+sound`).
At a `snd` that calls `[7 p q]` sound when `q` is, a `%6` hands a soft cell need to a branch that ends in `%3`;
`+collapse-lazy-atom` drops the need's leaf registers there, and the proxies an inner `%6` made of them keep
definitions that are defined in no block and are in no tree (`checks/Ska/SectCondDead.lean`, a kept witness; 216 of
4760 dead-branch variants of `MeanForkCheck.enumF`; none at the suite's `sndS`).  Two truthful forms, not chosen yet:
a law of `snd`, or one more alternative in `RunCondV` (the definition is dead: made by the sub-run, defined nowhere,
in no node of the result's tree, in no `req` need; EXECUTED, 0 of 4760 fail at both `snd`).  Track CU2 (the
coordinator's decision): RESTATED with that alternative, the definition is an ORPHAN (`RunCondV` at the req
potential of the end's soft map, `reqPot`, from a start whose req registers are below `re`): made by the sub-run, defined in no block, a register of no node of the
result's tree and of no req need.  EXECUTED after every step at the family level, both `snd`
(`checks/Ska/SectCondOrph.lean`). -/
def RunCondAt [MapKeys Map] (Rk : SixRunK S Map := runLCS2) : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp)
    (rb : List Nat) (rid : Nat) (s s' : GenSf Map) (nex : NextL S), rb.head? = some rid →
    Rk env snd sup q (CGoalL.next laz th) rb s = some (nex, s') → RG s.g →
    RunPre (CGoalL.next laz th) s.g s.soft → LL laz s.g → GXl s.g.re (sarR laz) →
    (∀ y ∈ reqPot s.soft, y < s.g.re) →
    RunCondV s.g s'.g laz rid nex (some (reqPot s'.soft))

/-- A register of the req potential is a virtual parameter of the soft map at its entry's head (track CU2). -/
theorem reqPot_softV [MapKeys Map] {sf : Map SoftCall} {y : Nat} (h : y ∈ reqPot sf) : ∃ z, y ∈ softV sf z := by
  have h' : y ∈ (MapKeys.keys sf).flatMap fun k => ((HoonMap.get sf k).map reqRegsC).getD [] := h
  obtain ⟨k, -, hy⟩ := List.mem_flatMap.mp h'
  cases hc : HoonMap.get sf k with
  | none => rw [hc] at hy; simp at hy
  | some c =>
    rw [hc] at hy
    simp only [Option.map_some, Option.getD_some, reqRegsC] at hy
    obtain ⟨p, hp, hy⟩ := List.mem_flatMap.mp hy
    exact ⟨c.head, softV_mem.mpr ⟨k, c, hc, rfl, p, hp, (List.mem_filter.mp hy).1⟩⟩

/-- A register no block defines counts zero in the definitions (track CU2). -/
theorem defD_zero [MapKeys Map] {g : Comp.Gen Map} {y : Nat} : defD g y = 0 ↔ ¬ Defd g.blocks y := by
  constructor
  · rintro h ⟨st, hs⟩
    obtain ⟨b, hb, hm⟩ := defSite_mem hs
    have := Nat.le_trans (List.count_pos_iff.mpr hm) (sar_count_le_dc hb y)
    unfold defD at h; omega
  · intro h
    refine List.count_eq_zero.mpr fun hm => h ?_
    obtain ⟨o, -, ho⟩ := List.mem_flatMap.mp hm
    cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at ho; cases ho
    | some b =>
      rw [hb] at ho
      obtain ⟨st, -, hs⟩ := defSite_of_mem hb ho
      exact ⟨st, hs⟩

/-- **The count of a sub-run at the definitions and the req needs** (track CU2; a THEOREM at both run kinds,
`runCntAt_runLCS2` here and `runCntAt_runKH` in `Ska/UnaryRunDI.lean`: the calculus' count of the whole run at the
measure `defD` and the req potential `reqPot`, the pattern of `du_runLCS2`): every run of the kind `Rk` for a `%next`
goal grows `re`, and at each register the definitions of the blocks, the req needs and the result's tree hold it at
most as often as before with the goal's tree, plus once at a register the run made.  So an ORPHAN of the start
(below `re`, defined nowhere, in no req need, not in the goal's tree) is one of the end: the frame `diSectCond_at`
reads through branch 0's run for an orphan branch 1 left. -/
def RunCntAt [MapKeys Map] (Rk : SixRunK S Map := runLCS2) : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp)
    (rb : List Nat) (s s' : GenSf Map) (nex : NextL S),
    Rk env snd sup q (CGoalL.next laz th) rb s = some (nex, s') → NoA th → LL laz s.g →
    s.g.re ≤ s'.g.re ∧ ∀ y, defD s'.g y + (reqPot s'.soft).count y + (sarR nex.laz).count y ≤
      defD s.g y + (reqPot s.soft).count y + (sarR laz).count y + fr s.g.re s'.g.re y

theorem runCntAt_runLCS2 [MapKeys Map] : RunCntAt (S := S) (Map := Map) runLCS2 :=
  fun env snd sup q laz th rb s s' nex e hth hl => by
    obtain ⟨hre, -, hc, -, -⟩ := kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_defD) (fun _ => kuSteps_defD)
      (fun _ => kuStepsS dAx_defD) (gFam_const _) (KUStepsIS.toG (kuStepsIS_true softPot_req) kuForkI_true) env snd
      (fun _ => false) q sup [] () [] (CGoalL.next laz th) rb (goalJ_next hth) s nex s' hl e
    exact ⟨hre, hc⟩

/-- **An orphan of a sub-run's start is one of its end** (track CU2; from `RunCntAt`): a register below the start's
`re` that no block defines, of no req need and not of the goal's tree is undefined at the end, of no req need there
and not of the result's tree. -/
theorem RunCntAt.frame [MapKeys Map] {Rk : SixRunK S Map} (h : RunCntAt (S := S) (Map := Map) Rk) {env : CallEnv}
    {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {q : Nomm} {laz : Lazy S} {th : Jmp} {rb : List Nat}
    {s s' : GenSf Map} {nex : NextL S} (e : Rk env snd sup q (CGoalL.next laz th) rb s = some (nex, s')) (hth : NoA th)
    (hl : LL laz s.g) {y : Nat} (hy : y < s.g.re) (hd : ¬ Defd s.g.blocks y) (hq : y ∉ reqPot s.soft)
    (ht : y ∉ sarR laz) : ¬ Defd s'.g.blocks y ∧ y ∉ reqPot s'.soft ∧ y ∉ sarR nex.laz := by
  have hc := (h env snd sup q laz th rb s s' nex e hth hl).2 y
  rw [defD_zero.mpr hd, List.count_eq_zero.mpr hq, List.count_eq_zero.mpr ht] at hc
  have hf : fr s.g.re s'.g.re y = 0 := by unfold fr; rw [if_neg (by omega)]
  rw [hf] at hc
  exact ⟨defD_zero.mp (by omega), List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩

/-- **The body frame of a sub-run** (EXECUTED, bit `1024` of `checks/Ska/DownParCondCheck.lean`, track C8): every
`runLCS2` run for a `%next` goal, from `RG` and `RunPre`.  Track U5: every run of the kind `Rk` (default `runLCS2`).
Track U9: also from the calculus' start pre (the tree `LL`, its registers `GXl`), which `SixHist` carries at branch
0's start (track C9t); a theorem (`bodyKeepAt_runLCS2`, `bodyKeepAt_runKH`,
`Ska/BodyKeepRun.lean`). -/
def BodyKeepAt (Rk : SixRunK S Map := runLCS2) : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (laz : Lazy S) (th : Jmp)
    (rb : List Nat) (s s' : GenSf Map) (nex : NextL S),
    Rk env snd sup q (CGoalL.next laz th) rb s = some (nex, s') → RG s.g →
    RunPre (CGoalL.next laz th) s.g s.soft → LL laz s.g → GXl s.g.re (sarR laz) →
    BodyKeep (fun x => x ∈ Labs (entries laz)) s.g s'.g

/-- **The count at `+sect`** (OPEN, track C9k; what `sectCondOK_of_site` asks beyond `CondSite`): at every `+sect`
as in `DISectCond`, where the end `th0` hops to the join, a list `l` holding every virtual parameter of the
stack, a register at two labels twice, over which the definitions are unique (`GXD defD`).  Track U5: at the
run kind `Rk` (default `runLCS2`).  Track U6: no drop case (C9k's second half, the cond fact at a state that
drops, is gone: `DI` at the state `+sect` starts from carries `RG`, so it does not drop, `RG.drop`).  EXECUTED
(track U6, `checks/Ska/SectCountCheck.lean`, with the calculus' goal stack) on both sides.  Track U11: C9w's caveat
holds: a register of a rider of an outer `%pick` goal (a `%6` on a `%pick` goal keeps it below its branches,
`dup0`) sits at both its targets, so the old clause "one label only" is FALSE (`SectCountCheck`, bit `4`, the shape
`[[6 [6 x [5 [6 a b c] w] r] b' c'] d]`: 192 of 256 runs); a register may now sit at two labels both below
the arm's start `s0.g.bo` (EXECUTED, bit `8192`, nothing fails), which `sectCondOK_of_site` reads against sites
the branches made.  Track C13: the n-ary side no longer asks it: the product runs at `Sm = true` and `reqPot`, where the
membership and the uniqueness are theorems (`sectCnt_at`) and only `DISectDefs` is asked; the unary side (`runKH`,
`UnaryRunDI.lean`) still asks it. -/
def DISectCount [MapKeys Map] {Γ : Type} (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop)
    (Rk : SixRunK S Map := runLCS2) : Prop :=
  ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw → DI ((CGoalL.next laz th, R, γ) :: Gs) s0 →
    SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk →
    liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
    DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s →
    ∀ rid b0 t0, rb.head? = some rid → HoonMap.get s.g.blocks th0.there = some b0 → b0.fin = Termin.hop t0 →
      ∃ l : List Nat, GXD defD s.g l ∧
        (∀ z r, r ∈ softV s.soft z ++
          elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z → r ∈ l) ∧
        (∀ z z' r, r ∈ softV s.soft z ++
            elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z →
          r ∈ softV s.soft z' ++
            elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z' →
          z = z' ∨ 2 ≤ l.count r ∨ (z < s0.g.bo ∧ z' < s0.g.bo))

/-- **The cond fact of one `+sect` from the soft clause at the arm's start** (track C9k's `diSectCond_of`, its body
taken out by track C9p with `SoftAt laz s0` in place of `DISoftAt`): `RunPre` at the arm's
start (`runPre_of_softAt`), the branch runs and `SixJoin` (`sixJoin_of_hist`), `CondSite` (`condSite_of_runs`:
the run clause of both branch runs, branch 0's body frame, branch 1's start above branch 0's entries, its
target and the join), the cond fact (`sectCondOK_of_site`).  Track U5: at every run kind `Rk` whose runs meet
their post (`hR`, by default `runOKK_runLCS2`).  Track CU2: with the orphan alternative of `RunCondAt`: the runs'
count (`hcn`, `RunCntAt`: an orphan branch 1 left stays one through branch 0's run), `DI` at the two branch starts
(the history's fact `SectB DI`, CU1's CALC-O51: the stack below a branch run and the other branch's tree are below
its start's `re`, so a register the run made is none of theirs), and no req's source register among its own need's
registers (`hsrc`, `DISectDefs`' last clause: a req need's register is one of `reqPot`). -/
theorem diSectCond_at [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Rk : SixRunK S Map}
    (hrc : RunCondAt (S := S) (Map := Map) Rk) (hbk : BodyKeepAt (S := S) (Map := Map) Rk) (hR : RunOKK Rk)
    (hcn : RunCntAt (S := S) (Map := Map) Rk)
    (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s'
    (c1 : Ck γ1 (CGoalL.next l1 th1) cb) (c0 : Ck γ0 (CGoalL.next l0 th0) cw) (d0 : DI ((CGoalL.next laz th, R, γ) :: Gs) s0)
    (hsa : SoftAt laz s0)
    (hh : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some (SectB DI l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs)))
    (e : liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s'))
    (D : DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s)
    (hn : SectCnt s.g (fun z => softV s.soft z ++
      elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z) s0.g.bo)
    (hsrc : ∀ k c, HoonMap.get s.soft k = some c → ∀ p ∈ c.req, p.1 ∉ flattenNeed p.2)
    (rid : Nat) (b0 : Blob) (t0 : Jmp) (hr : rb.head? = some rid) (hb : HoonMap.get s.g.blocks th0.there = some b0)
    (hf : b0.fin = Termin.hop t0) :
    SectCondOK s.g (fun z => softV s.soft z ++
      elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z)
      rid t0.there cb cw := by
  have hd : s.g.drop = false := D.rg.drop
  refine sectCondOK_of_site hn ?_
  have pre := runPre_of_softAt d0 hsa hh.1 hh.2.1
  obtain ⟨rfl, rfl, s3, s4, env, snd, sup, q, r, hs3, rfl, rfl, e4, e6, h0, h1, J, hB⟩ := sixJoin_of_hist hh e d0.rg pre hR
  obtain ⟨⟨γa, D3⟩, D4⟩ := hB _ rfl
  have P1 : RunPre (CGoalL.next l1 (jmp0 (s0.g.bo + 1))) s3.g s3.soft := hs3 ▸ J.pre1
  have C1 := hrc env snd sup r l1 _ rb rid s3 s4 nex1 hr e4 J.rg4 P1 h1.1 h1.2
    (fun y hy => let ⟨z, hz⟩ := reqPot_softV hy; D3.vlt z y (Or.inl hz))
  have C0 := hrc env snd sup q l0 _ rb rid s4 s nex0 hr e6 J.post1.rg J.pre0 h0.1 h0.2
    (fun y hy => let ⟨z, hz⟩ := reqPot_softV hy; D4.vlt z y (Or.inl hz))
  have B0 := hbk env snd sup q l0 _ rb s4 s nex0 e6 J.post1.rg J.pre0 h0.1 h0.2
  obtain ⟨b0', t0', hb', hf', ht'⟩ := J.hop
  have hb2 : HoonMap.get s.g.blocks s0.g.bo = some b0 := hb
  rw [hb2] at hb'
  cases hb'
  rw [hf] at hf'
  cases hf'
  have hf1 : s0.g.bo + 1 < s3.g.bo := J.pre1.fit.1.2.1
  have hV : ∀ (γ' : Γ) (nex : NextL S), (nex.goal, ([] : List (Lazy S)), γ') ∈
      ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) →
      ∀ z r, TW (treeEs nex.laz nex.th.there) z r → r ∈ softV s.soft z ++
        elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z :=
    fun γ' nex hm z r h => List.mem_append_right _ (mem_elsV.mpr ⟨_, hm, TW.mono (fun e he => by
      simp only [elEs, gTree, NextL.goal, List.flatMap_nil, List.append_nil]; exact he) h⟩)
  -- the orphan alternative: a virtual parameter is a req need's, a branch result's, or the stack's below
  have N0 := hcn env snd sup q l0 _ rb s4 s nex0 e6 rfl h0.1
  have hsv : ∀ z y, y ∈ softV s.soft z → y ∈ reqPot s.soft := fun z y h => by
    obtain ⟨k, c, hc, -, p, hp, hy⟩ := softV_mem.mp h
    have hm : y ∈ (MapKeys.keys s.soft).flatMap fun k => ((HoonMap.get s.soft k).map reqRegsC).getD [] :=
      List.mem_flatMap.mpr ⟨k, (MapKeys.mem_keys s.soft k).mpr (by rw [hc]; rfl), by
        rw [hc]
        show y ∈ c.req.flatMap fun p => reqRegs p.1 p.2
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_filter.mpr ⟨hy, by
          have : y ≠ p.1 := fun e => hsrc k c hc p hp (e ▸ hy)
          simpa using this⟩⟩⟩
    exact hm
  have hel : ∀ (γ' : Γ) (nex : NextL S) z y, TW (elEs ((nex.goal, ([] : List (Lazy S)), γ') : GEl S Γ)) z y →
      y ∈ sarR nex.laz := fun γ' nex z y h => tw_sarR.mp ⟨z, TW.mono (fun e he => by
        simpa only [elEs, gTree, NextL.goal, List.flatMap_nil, List.append_nil] using he) h⟩
  have hO : ∀ y, y ∉ reqPot s.soft → y ∉ sarR nex0.laz → (y ∉ sarR nex1.laz ∨ s4.g.re ≤ y) → s3.g.re ≤ y →
      ∀ z, y ∉ softV s.soft z ++
        elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z := by
    intro y hq h0' h1' h3 z hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hq (hsv z y hm)
    obtain ⟨el, hel', hw⟩ := mem_elsV.mp hm
    rcases List.mem_cons.mp hel' with rfl | hel'
    · exact h0' (hel γ0 nex0 z y hw)
    rcases List.mem_cons.mp hel' with rfl | hel'
    · rcases h1' with h1' | h1'
      · exact h1' (hel γ1 nex1 z y hw)
      · have := D4.vlt z y (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩))
        omega
    · have := D3.vlt z y (Or.inr (mem_elsV.mpr ⟨el, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hel'), hw⟩))
      omega
  exact condSite_of_runsV (by omega) C1 C0 (hV γ1 nex1 (by simp)) (hV γ0 nex0 (by simp))
    (fun X y hX h1 h2 h3 h4 h5 => by
      cases hX
      have hl0 : y ∉ sarR l0 := fun hm => by
        obtain ⟨z, hw⟩ := tw_sarR.mpr hm
        have := D3.vlt z y (Or.inr (mem_elsV.mpr ⟨(CGoalL.next l0 (jmp0 s0.g.bo), [], γa),
          List.mem_cons_of_mem _ (List.mem_cons_self ..), TW.mono (fun e he => by
            simpa only [elEs, gTree, List.flatMap_nil, List.append_nil] using he) hw⟩))
        omega
      obtain ⟨f1, f2, f3⟩ := hcn.frame e6 rfl h0.1 h2 h3 h5 hl0
      exact ⟨Nat.lt_of_lt_of_le h2 N0.1, f1, hO y f2 f3 (Or.inl h4) h1⟩)
    (fun X y hX g1 g2 g3 g4 g5 => by
      cases hX
      have h34 : s3.g.re ≤ s4.g.re := (hcn env snd sup r l1 _ rb s3 s4 nex1 e4 rfl h1.1).1
      exact hO y g5 g4 (Or.inr g1) (Nat.le_trans h34 g1))
    J.rg4 J.post1.rg hd J.post1.keep
    J.post0.fr J.post0.keep B0 J.post1.fr.bo
    J.ent0 (by show s0.g.bo < s3.g.bo; omega) ht' ⟨b0, t0.args, hb, by rw [hf]⟩

/-- **`DISectCond` from the soft clause, the two run facts and the count** (track C9k; track C9p: the body is
`diSectCond_at`, at the soft clause of the arm's start, so that a family carrying it supplies it).  Track CU2: no
proof calls it (the products call `diSectCond_at`); it takes what `diSectCond_at` reads since the orphan alternative
(`hcn`; `hB`: `DI` at the branch starts and no req's source among its own need's registers). -/
theorem diSectCond_of [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Rk : SixRunK S Map}
    (hs : DISoftAt (S := S) (Map := Map)) (hrc : RunCondAt (S := S) (Map := Map) Rk)
    (hbk : BodyKeepAt (S := S) (Map := Map) Rk) (hn : DISectCount (S := S) (Map := Map) Ck Rk)
    (hcn : RunCntAt (S := S) (Map := Map) Rk)
    (hB : ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
      (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
      (s : GenSf Map), SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk →
      SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk (some (SectB DI l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs)) ∧
        ∀ k c, HoonMap.get s.soft k = some c → ∀ p ∈ c.req, p.1 ∉ flattenNeed p.2)
    (hR : RunOKK Rk := by exact runOKK_runLCS2) : DISectCond (S := S) (Map := Map) Ck Rk :=
  fun laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e D rid b0 t0 hr hb hf =>
    diSectCond_at hrc hbk hR hcn laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0
      (hs laz th R γ Gs s0 d0 hh.2.1) (hB laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s hh).1 e D
      (by obtain ⟨_, hG, hVl, hVu⟩ := hn laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e D rid b0 t0 hr hb hf
          exact sectCnt_of_gxd hG hVl hVu)
      (hB laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s hh).2 rid b0 t0 hr hb hf


/-! ## `+sect`'s count from the run's measure (track C13, C9y 7.2 step 2)

At `Sm = true` the run hands `+sect`'s field the potential at most one of the stack below the arm (`TieD`), the
soft map's req registers (`reqPot`, the product's potential) and the two branch trees: `GXD noD` of `stackRegs R Gs
++ reqPot s.soft ++ sarR nex0.laz ++ sarR nex1.laz` (`gxd_tieD`).  That list holds every virtual parameter of the
stack and of the soft map, each once, so a virtual parameter sits at one place of the stack (a SLOT: an entry of a
tree, the root of a rider at its goal's targets, a req need of a soft call at its head); a slot's labels are one, or
the two targets of a `%pick` goal below the arm, which `DI` at the arm's start puts below its `bo` (`ElOK`).  What
the count cannot see is `DISectDefs`: the definitions unique and below `re`, no virtual parameter defined (C9z's test 0
(a), EXECUTED), and no req's source register among its own need's registers (`reqPot` drops the source). -/

/-- **The slots of a stack element**: each entry of the goal's tree at its label, each rider's root at the goal's
targets and its entries at their labels; the registers of each. -/
def elSlots {Γ : Type} (e : GEl S Γ) : List (List Nat × List Nat) :=
  (gTree e.1).map (fun p => ([p.1], flattenNeed p.2.sure.ned)) ++
    e.2.1.flatMap fun r => (gTgts e.1, flattenNeed r.sure.ned) :: (entries r).map fun p => ([p.1], flattenNeed p.2.sure.ned)

/-- **The slots of the soft map**: each req need of each entry at the entry's head, its registers but the source. -/
def softSlots [MapKeys Map] (sf : Map SoftCall) : List (List Nat × List Nat) :=
  (MapKeys.keys sf).flatMap fun k => ((HoonMap.get sf k).map fun c => c.req.map fun p => ([c.head], reqRegs p.1 p.2)).getD []

theorem regsL_map (L : List (Nat × Lazy S)) :
    (L.map fun p => (([p.1] : List Nat), flattenNeed p.2.sure.ned)).flatMap Prod.snd = regsL L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.flatMap_cons, regsL] at ih ⊢; rw [ih]

theorem elSlots_snd {Γ : Type} (e : GEl S Γ) : (elSlots e).flatMap Prod.snd = sarG e.1 ++ e.2.1.flatMap sarR := by
  have hg : regsL (gTree e.1) = sarG e.1 := by
    rcases e with ⟨g, R, γ⟩
    cases g with
    | next laz th => simp only [gTree, treeEs, sarG, sarR, regsL, List.flatMap_cons]
    | pick y n => rfl
    | done => rfl
  simp only [elSlots, List.flatMap_append, regsL_map, hg]
  congr 1
  induction e.2.1 with
  | nil => rfl
  | cons r R ih => simp only [List.flatMap_cons, List.flatMap_append, ih, sarR, regsL_map]

theorem stSlots_snd {Γ : Type} (St : List (GEl S Γ)) :
    (St.flatMap elSlots).flatMap Prod.snd = St.flatMap fun e => sarG e.1 ++ e.2.1.flatMap sarR := by
  rw [List.flatMap_assoc]; simp only [elSlots_snd]

theorem softSlots_snd [MapKeys Map] (sf : Map SoftCall) : (softSlots sf).flatMap Prod.snd = reqPot sf := by
  simp only [softSlots, reqPot, mapPot, List.flatMap_assoc]
  congr 1; funext k
  cases HoonMap.get sf k with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.getD_some, reqRegsC]
    induction c.req with
    | nil => rfl
    | cons p q ih => simp only [List.map_cons, List.flatMap_cons, ih]

/-- **A register once in the slots' registers sits in one slot.** -/
theorem slot_uniq : ∀ (W : List (List Nat × List Nat)) (r : Nat), (W.flatMap Prod.snd).count r ≤ 1 →
    ∀ p ∈ W, r ∈ p.2 → ∀ p' ∈ W, r ∈ p'.2 → p = p'
  | [], _, _, p, hp, _, _, _, _ => absurd hp List.not_mem_nil
  | a :: W, r, hc, p, hp, hr, p', hp', hr' => by
    simp only [List.flatMap_cons, List.count_append] at hc
    have inW : ∀ q ∈ W, r ∈ q.2 → 1 ≤ (W.flatMap Prod.snd).count r := fun q hq h =>
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨q, hq, h⟩)
    rcases List.mem_cons.mp hp with e1 | h1 <;> rcases List.mem_cons.mp hp' with e2 | h2
    · rw [e1, e2]
    · rw [e1] at hr; have := List.count_pos_iff.mpr hr; have := inW p' h2 hr'; omega
    · rw [e2] at hr'; have := List.count_pos_iff.mpr hr'; have := inW p h1 hr; omega
    · exact slot_uniq W r (by omega) p h1 hr p' h2 hr'

/-- **A virtual parameter of the stack sits in a slot** at its label. -/
theorem elsV_slot {Γ : Type} {St : List (GEl S Γ)} {z r : Nat} (h : r ∈ elsV St z) :
    ∃ e ∈ St, ∃ p ∈ elSlots e, z ∈ p.1 ∧ r ∈ p.2 := by
  obtain ⟨e, he, x, hx, rfl, hr⟩ := mem_elsV.mp h
  refine ⟨e, he, ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hx), List.mem_singleton_self _, hr⟩
  · obtain ⟨r', hr', hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r', hr', List.mem_cons_self ..⟩), ht, hr⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r', hr', List.mem_cons_of_mem _ (List.mem_map_of_mem hx)⟩),
        List.mem_singleton_self _, hr⟩

/-- **A virtual parameter of the soft map sits in a slot** at its head, when no req's source is among its need's
registers. -/
theorem softV_slot [MapKeys Map] {sf : Map SoftCall} {z r : Nat}
    (hsrc : ∀ k c, HoonMap.get sf k = some c → ∀ p ∈ c.req, p.1 ∉ flattenNeed p.2) (h : r ∈ softV sf z) :
    ∃ p ∈ softSlots sf, z ∈ p.1 ∧ r ∈ p.2 := by
  obtain ⟨k, c, hc, rfl, q, hq, hr⟩ := softV_mem.mp h
  refine ⟨([c.head], reqRegs q.1 q.2), List.mem_flatMap.mpr ⟨k, (MapKeys.mem_keys sf k).mpr (by rw [hc]; rfl), ?_⟩,
    List.mem_singleton_self _, ?_⟩
  · rw [hc]; exact List.mem_map_of_mem hq
  · refine List.mem_filter.mpr ⟨hr, ?_⟩
    have : r ≠ q.1 := fun e => hsrc k c hc q hq (e ▸ hr)
    simpa using this

/-- **The slots' labels**: one, or (a rider of a `%pick` goal) its targets, below `B` where the `%pick` goals' are. -/
theorem elSlots_lab {Γ : Type} {e : GEl S Γ} {B : Nat} (hp : ∀ y n, e.1 = CGoalL.pick y n → y.there < B ∧ n.there < B) :
    ∀ p ∈ elSlots e, (∀ a ∈ p.1, ∀ a' ∈ p.1, a = a') ∨ ∀ a ∈ p.1, a < B := by
  have one : ∀ (x : Nat) (L : List Nat), L = [x] → (∀ a ∈ L, ∀ a' ∈ L, a = a') := by
    rintro x L rfl a ha a' ha'; simp only [List.mem_singleton] at ha ha'; rw [ha, ha']
  intro p hp'
  rcases List.mem_append.mp hp' with hp' | hp'
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp'; exact Or.inl (one _ _ rfl)
  · obtain ⟨r, -, hp'⟩ := List.mem_flatMap.mp hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · rcases e with ⟨g, R, γ⟩
      cases g with
      | next laz th => exact Or.inl (one _ _ rfl)
      | pick y n =>
        obtain ⟨hy, hn⟩ := hp y n rfl
        exact Or.inr fun a ha => by
          simp only [gTgts, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> assumption
      | done => exact Or.inl fun a ha => absurd ha List.not_mem_nil
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp'; exact Or.inl (one _ _ rfl)

/-- **`SectCnt` from the run's count** (track C13): the definitions (`du`, `dlt`, none at a virtual parameter), no
req's source among its need's registers, and the potential at most one (`GXl`) of a list `L` that counts every
slot's registers; a `%pick` goal of the stack has its targets below `B`. -/
theorem sectCnt_of_slots [MapKeys Map] {Γ : Type} {g : Comp.Gen Map} {sf : Map SoftCall} {St : List (GEl S Γ)}
    {L : List Nat} {B : Nat} (du : DefUniq g.blocks) (dlt : ∀ y, Defd g.blocks y → y < g.re)
    (hd : ∀ z r, r ∈ softV sf z ++ elsV St z → ¬ Defd g.blocks r)
    (hsrc : ∀ k c, HoonMap.get sf k = some c → ∀ p ∈ c.req, p.1 ∉ flattenNeed p.2) (gx : GXl g.re L)
    (hL : ∀ r, ((softSlots sf ++ St.flatMap elSlots).flatMap Prod.snd).count r ≤ L.count r)
    (hpk : ∀ e ∈ St, ∀ y n, e.1 = CGoalL.pick y n → y.there < B ∧ n.there < B) :
    SectCnt g (fun z => softV sf z ++ elsV St z) B := by
  have slot : ∀ z r, r ∈ softV sf z ++ elsV St z → ∃ p ∈ softSlots sf ++ St.flatMap elSlots, z ∈ p.1 ∧ r ∈ p.2 ∧
      ((∀ a ∈ p.1, ∀ a' ∈ p.1, a = a') ∨ ∀ a ∈ p.1, a < B) := fun z r h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p, hp, hz, hr⟩ := softV_slot hsrc h
      refine ⟨p, List.mem_append_left _ hp, hz, hr, Or.inl ?_⟩
      obtain ⟨k, -, hp⟩ := List.mem_flatMap.mp hp
      cases hk : HoonMap.get sf k with
      | none => rw [hk] at hp; cases hp
      | some c =>
        rw [hk] at hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
        intro a ha a' ha'; simp only [List.mem_singleton] at ha ha'; rw [ha, ha']
    · obtain ⟨e, he, p, hp, hz, hr⟩ := elsV_slot h
      exact ⟨p, List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hp⟩), hz, hr, elSlots_lab (hpk e he) p hp⟩
  have inL : ∀ z r, r ∈ softV sf z ++ elsV St z → r ∈ L := fun z r h => by
    obtain ⟨p, hp, -, hr, -⟩ := slot z r h
    have := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨p, hp, hr⟩)
    exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le this (hL r))
  refine ⟨du, dlt, fun z r h => ⟨gx.2 r (inL z r h), hd z r h⟩, fun z z' r h h' => ?_⟩
  obtain ⟨p, hp, hz, hr, hl⟩ := slot z r h
  obtain ⟨p', hp', hz', hr', -⟩ := slot z' r h'
  have hc : ((softSlots sf ++ St.flatMap elSlots).flatMap Prod.snd).count r ≤ 1 :=
    Nat.le_trans (hL r) (List.nodup_iff_count.mp gx.1 r)
  cases slot_uniq _ r hc p hp hr p' hp' hr'
  rcases hl with hl | hl
  · exact Or.inl (hl z hz z' hz')
  · exact Or.inr ⟨hl z hz, hl z' hz'⟩

/-- **The definitions at `+sect`** (OPEN, track C13; what the run's count `gxd_tieD` cannot see of `DISectCount`): at
every `+sect` as in `DISectCount` (no premise on the branch ends), the definitions of the blocks unique and below
`re` (`DefUniq`: the count at `defD`, which the product runs without: it runs at `noD`), no virtual parameter of the
stack or of the soft map defined in a block (EXECUTED: C9z's test 0 (a), at every `+sect` of 346 unary, 512 `enumC`
and 897 n-ary runs), and no req need of a soft call holding its source register (`reqPot` drops it).  Track C14: ALL
FOUR clauses EXECUTED at every `+sect` (`scratch-2026-12-07/track-c9/c14/SCD.lean`, a hook before `sect` on
`checks/Ska/SectCountRun.lean`'s harness: `DefUniq` as `DefSite` reads it, every definition below `re`, the soft
clause, no virtual parameter defined): nothing fails on the 346 unary runs (28 reach a `+sect`), the 512 `enumC` runs
(all reach one) and the 897 n-ary runs whole (560 reach one; at 0 + 58 + 12 + 8 + 198 of them the soft map holds a
req need there, never on the unary side or in `enumC`). -/
def DISectDefs [MapKeys Map] {Γ : Type} (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop)
    (Rk : SixRunK S Map := runLCS2) : Prop :=
  ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw → DI ((CGoalL.next laz th, R, γ) :: Gs) s0 →
    SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk →
    liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
    DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s →
      DefUniq s.g.blocks ∧ (∀ y, Defd s.g.blocks y → y < s.g.re) ∧
      (∀ z r, r ∈ softV s.soft z ++
        elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z →
        ¬ Defd s.g.blocks r) ∧
      ∀ k c, HoonMap.get s.soft k = some c → ∀ p ∈ c.req, p.1 ∉ flattenNeed p.2

/-- **`SectCnt` at a `+sect` of the run at `Sm = true`** (track C13): `DISectDefs` there, the count the field receives
at a measure `D` that ties the stack below the arm (`gxd_tieD`) with the req potential, and the `%pick` goals below
the arm fitting at its start (`ElOK` of `DI` at `s0`). -/
theorem sectCnt_at [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Rk : SixRunK S Map}
    (hdf : DISectDefs (S := S) (Map := Map) Ck Rk)
    (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    {D : Comp.Gen Map → Nat → Nat} (hT : TieD true R Gs D) (s : GenSf Map) x s'
    (c1 : Ck γ1 (CGoalL.next l1 th1) cb) (c0 : Ck γ0 (CGoalL.next l0 th0) cw) (d0 : DI ((CGoalL.next laz th, R, γ) :: Gs) s0)
    (hh : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk)
    (e : liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s'))
    (Dst : DI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s)
    (gx : GXD D s.g (softX reqPot s ++ (sarR nex0.laz ++ sarR nex1.laz))) :
    SectCnt s.g (fun z => softV s.soft z ++
      elsV ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) z) s0.g.bo := by
  obtain ⟨du, dlt, hd, hsrc⟩ := hdf laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e Dst
  refine sectCnt_of_slots du dlt hd hsrc (gxl_of_gxd (gxd_tieD hT gx)) (fun r => ?_) ?_
  · have hb : sarR (ofSure (Sure.bunt : Sure S)) = [] := by rw [sarR_ofSure]; rfl
    simp only [List.flatMap_append, softSlots_snd, stSlots_snd, elSlots_snd, List.flatMap_cons, NextL.goal, sarG_next, hb,
      List.flatMap_nil, List.append_nil, List.nil_append, List.count_append, stackRegs, softX]
    omega
  · intro e he y n hg
    rcases List.mem_cons.mp he with rfl | he
    · cases hg
    rcases List.mem_cons.mp he with rfl | he
    · cases hg
    rcases List.mem_cons.mp he with rfl | he
    · cases hg
    obtain ⟨h1, h2⟩ := (d0.el e (List.mem_cons_of_mem _ he)).1 y n hg
    exact ⟨h1.2.1, h2.2.1⟩

/-- **`hsect` at `DI` from the run facts** (track C9i): `di_sect`. -/
theorem diSect_of {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Rk : SixRunK S Map}
    (h : DISectF (S := S) (Map := Map) Ck Rk) : DISect (S := S) (Map := Map) Ck Rk :=
  fun laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e D =>
    di_sect nex0 nex1 _ _ rb cb cw th γ0 γ1 R γ Gs s x s'
      (h laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e D) e D

/-- **`hrst` at `DI`** (open with `DISect`): the top ghost may be replaced by one that records the
state's cond. -/
def DIRst {Γ : Type} (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop) : Prop :=
  ∀ (g : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map), DI ((g, R, γ) :: Gs) s →
    ∃ γ', DI ((g, R, γ') :: Gs) s ∧ Ck γ' g s.g.cond

/-- **The cond ghost** (track C9i, C9 7.4): a ghost is a state and a goal, and it records the element's
goal and its state's cond. -/
def CondCk (γ : Comp.Gen Map × CGoalL S) (g : CGoalL S) (c : Map (Nat × List Nat)) : Prop := γ.1.cond = c ∧ γ.2 = g

/-- **`hrst` at the cond ghost** (track C9i): `DI` reads no ghost (`DI.sub`), so the top ghost may be the
state and the goal. -/
theorem diRst_cond : DIRst (S := S) (Map := Map) (CondCk (S := S)) := fun g R γ Gs s D =>
  ⟨(s.g, g), D.sub (fun z r h => by
      obtain ⟨e, he, hw⟩ := mem_elsV.mp h
      rcases List.mem_cons.mp he with rfl | he
      · exact mem_elsV.mpr ⟨_, List.mem_cons_self .., hw⟩
      · exact mem_elsV.mpr ⟨e, List.mem_cons_of_mem _ he, hw⟩)
    (fun e he laz th hg => by
      rcases List.mem_cons.mp he with rfl | he
      · exact D.fit _ (List.mem_cons_self ..) laz th hg
      · exact D.fit e (List.mem_cons_of_mem _ he) laz th hg)
    (fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact D.el (g, R, γ) (List.mem_cons_self ..)
      · exact D.el e (List.mem_cons_of_mem _ he)), rfl, rfl⟩

/-- **`hck` at the cond ghost** (track C9i): a state with the cond. -/
theorem ckAny_cond (g : CGoalL S) (c : Map (Nat × List Nat)) (γ : Comp.Gen Map × CGoalL S) :
    ∃ γ' : Comp.Gen Map × CGoalL S, CondCk γ' g c :=
  ⟨({ γ.1 with cond := c }, g), rfl, rfl⟩

/-- **`RunEndDPV` assembled** (track C9h): `runEndDPV_of` at `kuStepsGS_of` with every premise that is a
theorem plugged in; it asks only the open ones, `DISectF` (track C9i: was `DISect`), `DIRst` and `hck`, at a
ghost type `Γ` with an element `γ`. -/
theorem runEndDPV_at [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} (γ : Γ)
    (hsect : DISectF (S := S) Ck) (hrst : DIRst (S := S) Ck)
    (hck : ∀ (g : CGoalL S) (c : Map (Nat × List Nat)) (γ : Γ), ∃ γ', Ck γ' g c) {env : CallEnv}
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape} :
    RunEndDPV (S := S) (Map := Map) env snd nm ord less :=
  runEndDPV_of (Dl := Option.none) (diFam_DI γ) (kuStepsGS_of (DI := DI) (Rq := fun _ => []) (Ck := Ck) (Sm := false)
    di_same
    (forlTest_of_parts (fun _ _ _ _ _ _ _ hn _ _ _ ho e D gx => di_forl hn ho e D gx)
      (fun Gs => (di_same Gs).neutral (P := fun _ => True) ncr_re fun g x g' _ e => rb_re g x g' e) di_tail)
    (fun nex R γ Gs s x s' hll e D _ => di_collapse nex R γ Gs s x s' hll e D)
    di_past di_copy di_tail di_split di_into di_simpleNext di_pastIf di_lazyBound di_copyAll di_leaf
    di_hop di_fork
    (fun laz th R γ Gs hth _ s x s' e D gx => di_forkSure laz th R γ Gs hth s x s' e D gx)
    (fun laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e D =>
      diSect_of hsect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh.drop e D)
    (fun b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf _ _ _ s y s1 n s' e0 e _ D =>
      di_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf s y s1 n s' e0 e D) di_pastFork
    (fun o laz l0 R γ Gs s x s' hll e D _ => di_lazyShut o laz l0 R γ Gs s x s' hll e D)
    (fun nex R γ Gs hth s x s' hll e D _ => di_kerf nex R γ Gs hth s x s' hll e D)
    (fun nex region R γ Gs hn s x s' e D _ => di_softBond nex region R γ Gs hn s x s' e D)
    (fun prol b subNed t aux region R γ Gs s x s' e D _ => di_meanBond prol b subNed t aux region R γ Gs s x s' e D)
    (fun th som laz R γ Gs hth s o s' e D _ => di_mede th som laz R γ Gs hth s o s' e D)
    di_leap
    (fun laz th R γ Gs s _ D => di_drop laz th R γ Gs s D)
    hrst hck)

/-- **`RunEndDPV` from the run facts of `+sect` alone** (track C9i): `runEndDPV_at` at the cond ghost, whose
`hrst` and `hck` are theorems (`diRst_cond`, `ckAny_cond`).  `γ0` is any state: the ghost of the run's start. -/
theorem runEndDPV_cond [MapKeys Map] (γ0 : Comp.Gen Map) (hsect : DISectF (S := S) (Map := Map) (CondCk (S := S))) {env : CallEnv}
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape} :
    RunEndDPV (S := S) (Map := Map) env snd nm ord less :=
  runEndDPV_at (γ0, CGoalL.done) hsect diRst_cond ckAny_cond

#check @di_emitBomb
#check @di_collapseHead
#check @di_collapse
#check @DISect
#check @DIRst
#check @runEndDPV_at
#check @DISectF
#check @diSect_of
#check @DISoftAt
#check @DISectCond
#check @diSectF_of
#print axioms diSectF_of
#check @CondCk
#check @diRst_cond
#check @ckAny_cond
#check @runEndDPV_cond
#print axioms di_collapse
#print axioms runEndDPV_at
#print axioms runEndDPV_cond
#check @RunCondAt
#check @defD_zero
#check @reqPot_softV
#check @RunCntAt
#check @runCntAt_runLCS2
#check @RunCntAt.frame
#check @BodyKeepAt
#check @DISectCount
#check @diSectCond_at
#check @diSectCond_of
#print axioms diSectCond_of
#check @elSlots
#check @softSlots
#check @elSlots_snd
#check @stSlots_snd
#check @softSlots_snd
#check @slot_uniq
#check @elsV_slot
#check @softV_slot
#check @elSlots_lab
#check @sectCnt_of_slots
#check @DISectDefs
#check @sectCnt_at
#print axioms sectCnt_at

end Raw
end SkaModel
end Formalization

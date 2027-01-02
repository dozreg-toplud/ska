import proofs.Total.EntCoerce
import proofs.Total.PesNorm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (ENTRY-RUN) is a theorem

The clause `straight` of `TailHyp` (`ColDone.lean`) needs one fact of the run of a function body,
`EntryRun`: the block that the run toward `%done` hands back is no target behind the run.  This file proves it.

The clause through the run is `EntG` (`RetRun.lean`): the block handed back is new or a block the goal jumps to,
and it is no target behind the run if it is new or was none.  The cases of `+run` that end with `+copy` or with a
sub-run in the last position have it in their own files (`runKeepsE_cons`, `runKeepsE_n2`, `runKeepsE_n3`, .., `runKeepsE_mean`).  Here:

* the two leaves: `[%0 ax]` (`+bomb`, or the block of `+simple-next` and then `+soft-from`, which makes no block
  and changes no terminator) and `[%1 k]` (toward `%next` the block that `+mede` makes, whose walk puts ops into
  blocks and requests into `soft.gen`; toward `%done` a new block; toward `%pick` one of the goal's two blocks
  with the state as it was, or `+bomb`);
* the induction `runKeepsE_of` (the mirror of `runKeeps_of`, `RetInd.lean`);
* **`entryRun`**: `EntryRun env snd nm` under the statics of `runBody_ret`, and **`tailHyp_soft`**: `TailHyp` from
  its clause `soft` alone. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

variable {mine : Formalization.SkaModel.Rets}

/-! ## Steps that make no block and keep every terminator -/

theorem FinS.softEnd (l : Nat) : FinS (softEnd l : CMS TM Unit) :=
  FinS.of_same fun s a s' h => by
    have h' : some ((), ({ s with sofp := HoonMap.del s.sofp l } : GenSf TM)) = some (a, s') := h
    cases h'; rfl

theorem FinS.softSaneGot (l : Nat) (sur : Sure LS) : FinS (softSaneGot l sur : CMS TM SoftPart) :=
  FinS.of_same fun s a s' h => by
    unfold Comp.softSaneGot at h
    cases h1 : HoonMap.get s.sofp l with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      split at h
      · cases h; rfl
      · cases h

theorem finC_oo : FinC (oo : CM TM Nat) := fun g a g' h => by
  have h' : some (g.bo, ({ g with bo := g.bo + 1 } : Gen TM)) = some (a, g') := h
  cases h'; exact SameFin.refl _

theorem FinS.softName (p : SoftPart) : FinS (softName p : CMS TM Nat) :=
  FinS.bind (FinS.liftS finC_oo) fun n => FinS.of_same fun s a s' h => by
    have h' : some (n, ({ s with sofp := HoonMap.put s.sofp n p } : GenSf TM)) = some (a, s') := h
    cases h'; rfl

theorem FinS.softFromEnt (ax : Nat) (e : LazyEnt LS) : FinS (softFromEnt ax e : CMS TM (LazyEnt LS)) := by
  unfold Comp.softFromEnt
  repeat (first | exact FinS.softSaneGot _ _ | exact FinS.softEnd _ | exact FinS.softName _ | fins_step)

theorem FinS.softFromEnts (ax : Nat) : ∀ l : List (LazyEnt LS),
    FinS (softFromEnts ax l : CMS TM (List (LazyEnt LS)))
  | [] => FinS.pure _
  | e :: rest => FinS.bind (FinS.softFromEnt ax e) fun _ =>
      FinS.bind (FinS.softFromEnts ax rest) fun _ => FinS.pure _

/-- **`+soft-from` makes no block and keeps every terminator** (it names soft labels anew: `sofp.gen` and
`bo-gen`). -/
theorem FinS.softFrom (ax : Nat) (laz : Lazy LS) : FinS (softFrom ax laz : CMS TM (Lazy LS)) := fun s a s' h => by
  simp only [Comp.softFrom] at h
  split at h
  · cases h; exact SameFin.refl _
  · split at h
    · cases h; exact SameFin.refl _
    · have h' : (Comp.softFromEnts ax laz.ents s).bind (fun p => some ((⟨laz.sure, p.1⟩ : Lazy LS), p.2)) =
          some (a, s') := h
      cases hm : Comp.softFromEnts ax laz.ents s with
      | none => rw [hm] at h'; cases h'
      | some p => rw [hm] at h'; cases h'; exact FinS.softFromEnts ax laz.ents s p.1 p.2 hm

theorem FinS.softLookA (sof : Option SoftPart) (lok : LS) : FinS (softLookA sof lok : CMS TM Unit) := by
  unfold Comp.softLookA
  repeat fins_step

/-- `+crash-need` at an immediate (the one way `+mede` calls it). -/
theorem FinS.crashNeedS_inl (o n : Nat) (ned : Need) (x : Nat) :
    FinS (crashNeedS o (Sum.inl n) ned x : CMS TM Unit) := by
  unfold Comp.crashNeedS
  repeat (first | exact FinS.liftS (FinC.of_nob NoB.re) | exact FinS.softHead _ | dsimp only | fins_step)

theorem FinS.medeLoopS (o blk : Nat) (soft : Bool) : ∀ (ned : Need) (som : Noun) (x : Nat),
    FinS (medeLoopS o blk soft som ned x : CMS TM Unit) := by
  intro ned
  induction ned with
  | none => intro som x; simp only [Comp.medeLoopS]; exact FinS.pure _
  | this r => intro som x; simp only [Comp.medeLoopS]; exact FinS.addOps _ _
  | lax g r h t _ _ => intro som x; simp only [Comp.medeLoopS]; exact FinS.addOps _ _
  | pair p q ihp ihq =>
    intro som x
    cases som with
    | atom n => simp only [Comp.medeLoopS]; exact FinS.crashNeedS_inl _ _ _ _
    | cell a b => simp only [Comp.medeLoopS]; exact FinS.bind (ihp _ _) fun _ => ihq _ _
  | both r h t ihh iht =>
    intro som x
    cases som with
    | atom n => simp only [Comp.medeLoopS]; exact FinS.crashNeedS_inl _ _ _ _
    | cell a b =>
      simp only [Comp.medeLoopS]
      exact FinS.bind (FinS.addOps _ _) fun _ => FinS.bind (ihh _ _) fun _ => iht _ _

/-- **The gate of `+mede` makes no block and keeps every terminator.** -/
theorem FinS.medeGateS (som : Noun) (o : Nat) (sur : Sure LS) : FinS (medeGateS som o sur : CMS TM Unit) := by
  unfold Comp.medeGateS
  repeat (first
    | exact FinS.softLookA _ _ | exact FinS.liftS (FinC.of_nob (NoB.sureRequireLook _))
    | exact FinS.medeLoopS _ _ _ _ _ _ | exact FinS.softEnd _ | fins_step | dsimp only)

theorem FinS.walkLazyS {f : Nat → Sure LS → CMS TM Unit} (hf : ∀ o s, FinS (f o s)) (o : Nat) (laz : Lazy LS) :
    FinS (walkLazyS f o laz : CMS TM Unit) :=
  FinS.bind (hf o laz.sure) fun _ => FinS.walkEntsS hf laz.ents

theorem liftS_inv {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α}
    (h : (Comp.liftS m : CMS TM α) s = some (a, s')) : ∃ g', m s.g = some (a, g') ∧ s' = { s with g := g' } := by
  have h' : (m s.g).map (fun p => (p.1, ({ s with g := p.2 } : GenSf TM))) = some (a, s') := h
  cases hmg : m s.g with
  | none => rw [hmg] at h'; cases h'
  | some p => rw [hmg] at h'; cases h'; exact ⟨p.2, rfl, rfl⟩

/-- **`+mede`**: a target behind it was a target in front of it or is the block that its new block hops to. -/
theorem medeLS_tgt {th : Jmp} {som : Noun} {laz : Lazy LS} {s s' : GenSf TM} {o : Nat}
    (h : (medeLS th som laz : CMS TM Nat) s = some (o, s')) :
    ∀ t, Tgt s'.g.blocks t → Tgt s.g.blocks t ∨ t = th.there := by
  unfold Comp.medeLS at h
  obtain ⟨o1, s1, he, h2⟩ := st_bind_inv h
  obtain ⟨g1, he', rfl⟩ := liftS_inv he
  obtain ⟨ss, s2, hg, h3⟩ := st_bind_inv h2
  have hg' : some (({ s with g := g1 } : GenSf TM), ({ s with g := g1 } : GenSf TM)) = some (ss, s2) := hg
  cases hg'
  have F : SameFin g1.blocks s'.g.blocks := by
    dsimp only at h3
    split at h3
    · have e : some (o1, ({ s with g := g1 } : GenSf TM)) = some (o, s') := h3
      cases e; exact SameFin.refl _
    · exact (FinS.bind (FinS.walkLazyS (fun o s => FinS.medeGateS som o s) o1 laz) fun _ => FinS.pure _) _ _ _ h3
  obtain ⟨-, -, hT⟩ := emit_tgt he'
  intro t ht
  rcases hT t (F.tgt ht) with h0 | ⟨-, h0 | h0⟩
  · exact Or.inl h0
  · exact Or.inr (by simpa [finTargets, jmpsOf] using h0)
  · exact absurd h0 (by simp [bomLabel])

/-! ## The leaves with the head clause -/

theorem emit_retH (b : Blob) (g : Gen TM) (hf : FinB g b) (ht : TermOK g) :
    Ret (emit b : CM TM Nat) g (fun o g' => (KeepsR g g' ∧ o = g.bo ∧ Blk g' o ∧ g'.re = g.re ∧
      g'.bo = g.bo + 1) ∧ ¬ Tgt g'.blocks g.bo) :=
  (emit_retT b g hf).of_law fun _ _ e => emit_head e ht hf

theorem bombL_thH (miss : Option Nat) (g : Gen TM) (hm : ∀ x, miss = some x → Blk g x) (ht : TermOK g) :
    Ret (bombL miss : CM TM (NextL LS)) g (fun r g' => (KeepsR g g' ∧ r.laz = ofSure Sure.bunt ∧
      ThNew g g' r.th) ∧ ¬ Tgt g'.blocks g.bo) := by
  refine Ret.bind (emit_retH _ g (FinB.bom hm) ht) fun o g2 h2 => ?_
  obtain ⟨⟨k2, ho, hb, -, hbo⟩, hh⟩ := h2
  subst ho
  exact Ret.pure ⟨⟨k2, rfl, rfl, hb, by omega⟩, hh⟩

theorem simpleNextL_retH (goal : CGoalL LS) (g : Gen TM) (hgb : GoalB g goal) (ht : TermOK g) :
    Ret (simpleNextL goal : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧
      ((∃ laz th, goal = CGoalL.next laz th ∧ nex = ⟨laz, th⟩ ∧ g' = g) ∨
        ∃ r, nex = ⟨ofSure (lazyReg r), jmp0 g.bo⟩ ∧ r < g'.re ∧ g.re ≤ r ∧ Blk g' g.bo ∧
          g'.bo = g.bo + 1 ∧ ¬ Tgt g'.blocks g.bo)) := by
  cases goal with
  | next laz th => exact Ret.pure ⟨KeepsR.refl g, Or.inl ⟨laz, th, rfl, rfl, rfl⟩⟩
  | done =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retH _ _ (FinB.leaf rfl rfl) ht) fun o g2 h2 => ?_
    obtain ⟨⟨k2, ho, hb, hre, hbo⟩, hh⟩ := h2
    have ho' : o = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + 1 := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans k2,
      Or.inr ⟨g.re, rfl, by omega, Nat.le_refl _, hb, hbo', hh⟩⟩
  | pick z o =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retH _ _ (GoalB.brn hgb) ht) fun o' g2 h2 => ?_
    obtain ⟨⟨k2, ho, hb, hre, hbo⟩, hh⟩ := h2
    have ho' : o' = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + 1 := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans k2,
      Or.inr ⟨g.re, rfl, by omega, Nat.le_refl _, hb, hbo', hh⟩⟩

/-- `+done-next` with the head clause: the new block is no target. -/
theorem doneNext_retH (ret : Rets) (g : Gen TM) (ht : TermOK g) :
    Ret (doneNext ret : CM TM (NextL LS)) g (fun nex g' => (KeepsR g g' ∧
      ∃ ned, nex = ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 g.bo⟩ ∧ NoPNN ned ∧ (flattenNeed ned).Nodup ∧
        (∀ r ∈ flattenNeed ned, g.re ≤ r ∧ r < g'.re) ∧ Blk g' g.bo ∧ g'.bo = g.bo + 1) ∧
      ¬ Tgt g'.blocks g.bo) := by
  cases ret with
  | one =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retH _ _ (FinB.leaf rfl rfl) ht) fun o g2 h2 => ?_
    obtain ⟨⟨k2, ho, hb, hre, hbo⟩, hh⟩ := h2
    have ho' : o = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + 1 := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    refine Ret.pure ⟨⟨(OnlyRe.step g).keepsR.trans k2, Need.this g.re, rfl, trivial, by simp [flattenNeed],
      fun r hr => ?_, hb, hbo'⟩, hh⟩
    have : r = g.re := by simpa [flattenNeed] using hr
    omega
  | pair p q =>
    have hN : Ret (retsNeed (Rets.pair p q) : CM TM Need) g (fun ned g1 =>
        ned = partsNeed (Rets.pair p q) g.re ∧ g1 = { g with re := g.re + (Rets.pair p q).size }) :=
      ⟨_, _, retsNeed_eq (Rets.pair p q) g, rfl, rfl⟩
    refine Ret.bind hN fun ned g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    have hne : flattenNeed (partsNeed (Rets.pair p q) g.re) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      rw [partsNeed_regs, List.length_range'] at hl
      have := rets_size_pos (Rets.pair p q)
      simp at hl
      omega
    show Ret (if flattenNeed (partsNeed (Rets.pair p q) g.re) = [] then _ else _) _ _
    rw [ite_eq_right hne]
    refine Ret.bind (emit_retH _ _ (FinB.leaf rfl rfl) ht) fun o g2 h2 => ?_
    obtain ⟨⟨k2, ho, hb, hre, hbo⟩, hh⟩ := h2
    have ho' : o = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + (Rets.pair p q).size := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    have k1 : KeepsR g { g with re := g.re + (Rets.pair p q).size } :=
      (show OnlyRe g { g with re := g.re + (Rets.pair p q).size } from ⟨_, Nat.le_add_right _ _, rfl⟩).keepsR
    refine Ret.pure ⟨⟨k1.trans k2, partsNeed (Rets.pair p q) g.re, rfl, partsNeed_norm _ _, ?_, fun r hr => ?_, hb,
      hbo'⟩, hh⟩
    · rw [partsNeed_regs]; exact List.nodup_range'
    · have := partsNeed_mem hr
      omega

/-- `+simple-next` of a function that returns in the shape `mine`, with the head clause: the goal's own need and
jump from the same state, or a need of new registers and a new block that is no target. -/
theorem simpleNextM_retH (mine : Rets) (goal : CGoalL LS) (g : Gen TM) (hgb : GoalB g goal) (ht : TermOK g) :
    Ret (simpleNextM mine goal : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧
      ((∃ laz th, goal = CGoalL.next laz th ∧ nex = ⟨laz, th⟩ ∧ g' = g) ∨
        ∃ ned, nex = ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 g.bo⟩ ∧ NoPNN ned ∧ (flattenNeed ned).Nodup ∧
          (∀ r ∈ flattenNeed ned, g.re ≤ r ∧ r < g'.re) ∧ Blk g' g.bo ∧ g'.bo = g.bo + 1 ∧
          ¬ Tgt g'.blocks g.bo)) := by
  have old : Ret (simpleNextL goal : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧
      ((∃ laz th, goal = CGoalL.next laz th ∧ nex = ⟨laz, th⟩ ∧ g' = g) ∨
        ∃ ned, nex = ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 g.bo⟩ ∧ NoPNN ned ∧ (flattenNeed ned).Nodup ∧
          (∀ r ∈ flattenNeed ned, g.re ≤ r ∧ r < g'.re) ∧ Blk g' g.bo ∧ g'.bo = g.bo + 1 ∧
          ¬ Tgt g'.blocks g.bo)) :=
    (simpleNextL_retH goal g hgb ht).mono fun nex g' h => ⟨h.1, h.2.imp id fun ⟨r, e, hr, hge, hb, hbo, hh⟩ =>
      ⟨Need.this r, e, trivial, by simp [flattenNeed], fun x hx => by
        have : x = r := by simpa [flattenNeed] using hx
        omega, hb, hbo, hh⟩⟩
  cases mine with
  | one => exact old
  | pair p q =>
    cases goal with
    | done =>
      exact (doneNext_retH (Rets.pair p q) g ht).mono fun nex g' h =>
        ⟨h.1.1, Or.inr (h.1.2.elim fun ned hn => ⟨ned, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
          hn.2.2.2.2.2, h.2⟩)⟩
    | next laz th => exact old
    | pick z o => exact old

/-- `[%1 k]` toward a goal with no need, with the head clause: one of the two jumps of the goal `%pick` with the
state as it was, or a new block that is no target. -/
theorem runLCX_n1_thH (env : CallEnv)
    (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
      Option (Bell × Option Noun × SiteK) → CGoalL LS → List Nat → CM TM (NextL LS))
    (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (region : List Nat)
    (k : Noun) (goal : CGoalL LS) (g : Gen TM) (hg : ∀ laz th, goal ≠ CGoalL.next laz th)
    (hm : hintMine env hint = Rets.one) (ht : TermOK g) :
    Ret (runLCX env call hint (Nomm.n1 k) goal region) g
      (fun r g' => (KeepsR g g' ∧ r.laz = ofSure Sure.bunt ∧
        (ThNew g g' r.th ∨ ∃ z o, goal = CGoalL.pick z o ∧ (r.th = z ∨ r.th = o))) ∧
        ((∃ z o, goal = CGoalL.pick z o ∧ (r.th = z ∨ r.th = o) ∧ g' = g) ∨
          (r.th.there = g.bo ∧ ¬ Tgt g'.blocks g.bo))) := by
  simp only [runLCX]
  cases goal with
  | done =>
    simp only [hm]
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retH _ _ (FinB.leaf rfl rfl) ht) fun o g2 h2 => ?_
    obtain ⟨⟨k2, ho, hb, -, hbo⟩, hh⟩ := h2
    have ho' : o = g.bo := ho
    subst ho'
    have hbo' : g2.bo = g.bo + 1 := hbo
    exact Ret.pure ⟨⟨(OnlyRe.step g).keepsR.trans k2, rfl, Or.inl ⟨rfl, hb, by omega⟩⟩, Or.inr ⟨rfl, hh⟩⟩
  | pick z o =>
    show Ret (if k = A 0 then _ else if k = A 1 then _ else _) g _
    split
    · exact Ret.pure ⟨⟨KeepsR.refl g, rfl, Or.inr ⟨z, o, rfl, Or.inl rfl⟩⟩, Or.inl ⟨z, o, rfl, Or.inl rfl, rfl⟩⟩
    · split
      · exact Ret.pure ⟨⟨KeepsR.refl g, rfl, Or.inr ⟨z, o, rfl, Or.inr rfl⟩⟩,
          Or.inl ⟨z, o, rfl, Or.inr rfl, rfl⟩⟩
      · exact (bombL_thH _ g (fun _ e => by cases e) ht).mono fun r g' h =>
          ⟨⟨h.1.1, h.1.2.1, Or.inl h.1.2.2⟩, Or.inr ⟨by rw [h.1.2.2.1]; rfl, h.2⟩⟩
  | next laz th => exact absurd rfl (hg laz th)

/-- **`[%0 ax]`** with (ENT), at every axis. -/
theorem runKeepsE_n0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mine : Rets) (lay : Nomm → Lay → Option Lay)
    (R : RunFn) (ax : Nat) : StepKeepsE env snd mine lay R (Nomm.n0 ax) := by
  intro _ goal region s hf h0 _
  have hgb : GoalB s.g goal := h0.goalB
  have ht : TermOK s.g := hf.term
  simp only [stepS]
  split
  · refine (Ret.liftS (bombL_thH _ s.g (by miss_blk goal hgb) ht)).mono fun r s' h => ?_
    obtain ⟨⟨⟨kR, hl, hth⟩, hh⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s' := ⟨kR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    exact ⟨RunPost.of_lift hf kl (by rw [hl]; exact GoalOK.bunt s') (by rw [hl]; rfl)
      (by rw [hl]; exact lazRegs_bunt) (hth.ok hf kl),
      EntG.new (by rw [hth.1]; exact Nat.le_refl _) (by rw [hth.1]; exact hh)⟩
  · refine Ret.bind (Ret.liftS (simpleNextM_retH mine goal s.g hgb ht)) fun nex s1 h => ?_
    obtain ⟨⟨k1, hc⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    have hf1 : Fresh s1 := hf.keepM kl.keepsM
    have facts : (∀ e ∈ nex.laz.ents, e ∈ goalEnts goal) ∧
        (∀ x ∈ lazRegs nex.laz, s.g.re ≤ x ∨ x ∈ goalRegs goal) ∧ GoalOK s1 nex.laz ∧ ThOK s1 nex.th ∧
        EntG s goal nex s1 := by
      rcases hc with ⟨laz, th, rfl, rfl, eg⟩ | ⟨ned, rfl, hp, hn, hr, hb, hbo, hh⟩
      · have es : s1 = s := by
          cases s1; cases s; simp only [GenSf.mk.injEq]; exact ⟨eg, hsoft, hsofp⟩
        rw [es]
        refine ⟨fun e he => he, fun x hx => Or.inr hx, h0.1, h0.2, Or.inr (by simp [goalTh]), fun hyp hT => ?_⟩
        rcases hyp with lo | hn
        · exact Nat.not_lt.2 lo (tgt_lt ht hT)
        · exact hn hT
      · refine ⟨fun e he => (by cases he), fun x hx => ?_, GoalOK.ned hp hn (fun r h => (hr r h).2),
          ThOK.fresh hf kl hb (by omega), EntG.new (Nat.le_refl _) hh⟩
        have hx' : x ∈ lazRegs (ofSure ⟨ned, HoonSet.empty⟩ : Lazy LS) := hx
        rw [lazRegs_ned] at hx'
        exact Or.inl (hr x hx').1
    obtain ⟨hsub, hreg1, hg1, ht1, ent1⟩ := facts
    split
    · exact Ret.pure ⟨⟨kl.keepsM.keepsF, hf1, hg1, fun l p hp => Or.inl (by rw [hsofp]; exact hp),
        fun e' he' _ => Or.inr ⟨e', hsub e' he', rfl⟩, fun e' he' => Or.inr ⟨e', hsub e' he', rfl, rfl⟩, hreg1,
        ht1⟩, ent1⟩
    · refine Ret.bind ((softFrom_fromL_keeps (ax := ax) (by omega) hf1 hg1).of_law
          fun _ _ e => FinS.softFrom ax _ _ _ _ e)
        fun laz' s2 ⟨⟨laz'', efr, kf, hf2, hg2, hlow, horig, horW, hregs⟩, F⟩ => ?_
      rw [efr]
      have ent2 : EntG s goal ⟨laz'', nex.th⟩ s2 := ⟨ent1.1, fun hyp hT => ent1.2 hyp (F.tgt hT)⟩
      refine Ret.pure ⟨⟨kl.keepsM.keepsF.trans kf, hf2, hg2, fun l p hp => ?_, fun e'' he'' hsome => ?_,
        fun e'' he'' => ?_, fun x hx => hreg1 x (by rw [← hregs]; exact hx), ht1.keepF kf⟩, ent2⟩
      rotate_left 2
      · rcases horW e'' he'' with lo | ⟨e, he, eq⟩
        · exact Or.inl (Nat.le_trans k1.keep.bo lo)
        · exact Or.inr ⟨e, hsub e he, eq⟩
      · have hl : l < s.g.bo := Nat.lt_of_not_le fun hle => by rw [(hf l hle).1] at hp; cases hp
        rcases hlow l (Nat.lt_of_lt_of_le hl k1.keep.bo) with h' | ⟨e, he, eo⟩
        · exact Or.inl (by rw [h', hsofp]; exact hp)
        · exact Or.inr ⟨e, hsub e he, eo⟩
      · exact Or.inl (Nat.le_trans k1.keep.bo (horig e'' he'' hsome))

/-- **`[%1 k]`** with (ENT). -/
theorem runKeepsE_n1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mine : Rets) (lay : Nomm → Lay → Option Lay)
    (R : RunFn) (k : Noun) : StepKeepsE env snd mine lay R (Nomm.n1 k) := by
  intro _ goal region s hf h0 _
  have ht : TermOK s.g := hf.term
  simp only [stepS]
  cases goal with
  | next laz th =>
    have h : GoalOK s laz := h0.1
    refine Ret.bind ((medeLS_sharp h.look h.regs (hf _ (Nat.le_refl _)).1 h.ents th k h0.2.hop).of_law
      fun _ _ e => medeLS_tgt e) fun o s' h' => ?_
    obtain ⟨⟨km, rfl, hsame, hb, hlt⟩, hT⟩ := h'
    refine Ret.pure ⟨⟨km.keepsF, hf.keepM km, GoalOK.bunt s', fun l p hp => ?_, fun e' he' _ => (by cases he'),
      fun e' he' => (by cases he'), fun x hx => (by rw [lazRegs_bunt] at hx; cases hx),
      ⟨rfl, hb, km.none (hf _ (Nat.le_refl _)).1, hlt⟩⟩, EntG.new (Nat.le_refl _) fun hx => ?_⟩
    · by_cases hl : ∃ e ∈ laz.ents, e.o = l
      · exact Or.inr hl
      · exact Or.inl (by rw [hsame l (fun e he eq => hl ⟨e, he, eq⟩)]; exact hp)
    · rcases hT _ hx with h1 | h1
      · exact Nat.lt_irrefl _ (tgt_lt ht h1)
      · have h2 : s.g.bo = th.there := h1
        have h3 := h0.2.old
        omega
  | done =>
    cases mine with
    | one =>
      refine (Ret.liftS (runLCX_n1_thH env _ _ region k CGoalL.done s.g (fun _ _ e => by cases e) rfl ht)).mono
        fun r s' h => ?_
      obtain ⟨⟨⟨kR, hl, hth⟩, hE⟩, hsoft, hsofp⟩ := h
      have kl : KeepsL s s' := ⟨kR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
      refine ⟨RunPost.of_lift hf kl (by rw [hl]; exact GoalOK.bunt s') (by rw [hl]; rfl)
        (by rw [hl]; exact lazRegs_bunt) ?_, ?_⟩
      · rcases hth with hn | ⟨z, o, eg, _⟩
        · exact hn.ok hf kl
        · cases eg
      · rcases hE with ⟨z, o, eg, _⟩ | ⟨e1, e2⟩
        · cases eg
        · exact EntG.new (by rw [e1]; exact Nat.le_refl _) (by rw [e1]; exact e2)
    | pair a b =>
      -- `+done-next`, then the constant against the need of the parts: the block of `+mede` is new and no target
      refine Ret.bind (Ret.liftS (doneNext_retT (Rets.pair a b) s.g)) fun nex s1 h => ?_
      obtain ⟨⟨k1, ned, rfl, hp, hn, hr, hb, hbo⟩, hsoft, hsofp⟩ := h
      have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
      have hf1 : Fresh s1 := hf.keepM kl.keepsM
      have hbo' : s1.g.bo = s.g.bo + 1 := hbo
      have hg1 : GoalOK s1 (ofSure ⟨ned, HoonSet.empty⟩) := GoalOK.ned hp hn (fun r h => (hr r h).2)
      have ht1 : ThOK s1 (jmp0 s.g.bo) := ThOK.fresh hf kl hb (by omega)
      refine Ret.bind ((medeLS_sharp hg1.look hg1.regs (hf1 _ (Nat.le_refl _)).1 hg1.ents (jmp0 s.g.bo) k
        ht1.hop).of_law fun _ _ e => medeLS_tgt e) fun o s' h' => ?_
      obtain ⟨⟨km, rfl, hsame, hb', hlt⟩, hT⟩ := h'
      refine Ret.pure ⟨⟨kl.keepsM.keepsF.trans km.keepsF, hf1.keepM km, GoalOK.bunt s', fun l p hp' => ?_,
        fun e' he' _ => (by cases he'), fun e' he' => (by cases he'),
        fun x hx => (by rw [lazRegs_bunt] at hx; cases hx),
        ⟨rfl, hb', km.none (hf1 _ (Nat.le_refl _)).1, hlt⟩⟩,
        EntG.new (by show s.g.bo ≤ s1.g.bo; omega) fun hx => ?_⟩
      · exact Or.inl (by rw [hsame l (fun e he _ => by cases he), hsofp]; exact hp')
      · rcases hT _ hx with h1 | h1
        · exact Nat.lt_irrefl _ (tgt_lt hf1.term h1)
        · have h2 : s1.g.bo = s.g.bo := h1
          omega
  | pick z o =>
    refine (Ret.liftS (runLCX_n1_thH env _ _ region k (CGoalL.pick z o) s.g
      (fun _ _ e => by cases e) rfl ht)).mono fun r s' h => ?_
    obtain ⟨⟨⟨kR, hl, hth⟩, hE⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s' := ⟨kR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    refine ⟨RunPost.of_lift hf kl (by rw [hl]; exact GoalOK.bunt s') (by rw [hl]; rfl)
      (by rw [hl]; exact lazRegs_bunt) ?_, ?_⟩
    · rcases hth with hn | ⟨z', o', eg, hzo⟩
      · exact hn.ok hf kl
      · cases eg
        rcases hzo with e | e
        · rw [e]; exact ThOK.keepF h0.1 kl.keepsM.keepsF
        · rw [e]; exact ThOK.keepF h0.2 kl.keepsM.keepsF
    · rcases hE with ⟨z', o', eg, hzo, egg⟩ | ⟨e1, e2⟩
      · cases eg
        have es : s'.g = s.g := egg
        refine ⟨Or.inr ?_, fun hyp hT => ?_⟩
        · rcases hzo with e | e <;> rw [e] <;> simp [goalTh]
        · rw [es] at hT
          rcases hyp with lo | hn
          · exact Nat.not_lt.2 lo (tgt_lt ht hT)
          · exact hn hT
      · exact EntG.new (by rw [e1]; exact Nat.le_refl _) (by rw [e1]; exact e2)

/-! ## The induction and the theorem -/

/-- **The induction with (ENT)**: under (SND), (SOF), (CALLED) and (N10-AXIS), every nomm has `RunKeepsE` at the
run of mono `|`.  A case that ends with `+copy` asks the statement without (ENT) of its sub-runs (`runKeeps_of`),
a case that ends with a sub-run asks (ENT) of that one. -/
theorem runKeepsE_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (hso : SofOK env snd) :
    ∀ nm : Nomm, Called env nm → Axis10 nm → RunKeepsE env env.mine (runLCS2 env snd) nm
  | Nomm.cons p q, c, x =>
      StepKeepsE.run (runKeepsE_cons (runKeeps_of hs hso p c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.n0 ax, _, _ => StepKeepsE.run (runKeepsE_n0 env snd _ _ _ ax)
  | Nomm.n1 k, _, _ => StepKeepsE.run (runKeepsE_n1 env snd _ _ _ k)
  | Nomm.n2 p q info, c, x =>
      StepKeepsE.run (runKeepsE_n2 hs hso c.1.1 c.1.2 (runKeeps_of hs hso p c.2.1 x.1)
        (runKeeps_of hs hso q c.2.2 x.2))
  | Nomm.n3 p, c, x => StepKeepsE.run (runKeepsE_n3 (runKeepsE_of hs hso p c x))
  | Nomm.n4 p, c, x => StepKeepsE.run (runKeepsE_n4 (runKeepsE_of hs hso p c x))
  | Nomm.n5 p q, c, x =>
      StepKeepsE.run (runKeepsE_n5 (runKeeps_of hs hso p c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.n6 p q r, c, x =>
      StepKeepsE.run (runKeepsE_n6 (lerfOK (layOfR_called q Lay.p x.2.1 c.2.1) (layOfR_called r Lay.p x.2.2 c.2.2))
        (runKeeps_of hs hso p c.1 x.1)
        (runKeeps_of hs hso q c.2.1 x.2.1) (runKeeps_of hs hso r c.2.2 x.2.2))
  | Nomm.n7 p q, c, x =>
      StepKeepsE.run (runKeepsE_n7 (runKeepsE_of hs hso p c.1 x.1) (runKeepsE_of hs hso q c.2 x.2))
  | Nomm.n10 a v q, c, x =>
      StepKeepsE.run (runKeepsE_n10 x.1 (runKeeps_of hs hso v c.1 x.2.1) (runKeeps_of hs hso q c.2 x.2.2))
  | Nomm.n11s tag q body, c, x => StepKeepsE.run (runKeepsE_n11s hs (runKeepsE_of hs hso q c x))
  | Nomm.n11d tag hh q body, c, x =>
      StepKeepsE.run (runKeepsE_n11d hs (runKeeps_of hs hso hh c.1 x.1) (runKeepsE_of hs hso q c.2 x.2))
  | Nomm.n12 p q, c, x =>
      StepKeepsE.run (runKeepsE_n12 (runKeeps_of hs hso p c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.mean p b q body k, c, x =>
      StepKeepsE.run (runKeepsE_mean hs c.1 (runKeeps_of hs hso p c.2.1 x.1) (runKeeps_of hs hso q c.2.2 x.2))

/-- **(ENTRY-RUN) is a theorem**: the block that the run of a function body toward `%done` hands back is no
target at the state behind the run. -/
theorem entryRun {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (hso : SofOK env snd)
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) : EntryRun env snd nm := by
  intro nex s1 hrun
  obtain ⟨r, s', e, -, E⟩ := runKeepsE_of hs hso nm hc hx hh CGoalL.done [] _ fresh_gen0 trivial
    (fun _ => doneFit_of_body hrun)
  have e' : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') := e
  rw [hrun] at e'
  cases e'
  have hle : (GenSf.ofGen (gen0 : Gen TM)).g.bo ≤ nex.th.there := by
    rcases E.1 with h | h
    · exact h
    · simp [goalTh] at h
  exact E.2 (Or.inl hle)

/-- **`TailHyp.straight` with no clause of the run**: `StraightPre` behind `+soft-done` from the statics and the
three returns. -/
theorem tailStraight_ofS {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm)
    {cape : Cape} {dat : Noun} {r : MemRes LS} {st s3 : GenSf TM} {g3 : Gen TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) hel fre = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3))
    (hs : softDone (softEmit mine) TreapMap.tap s3 = some g3) : StraightPre g3 r.o :=
  tailStraight_ofRun he hh hc hx (entryRun (sndOK_sndOf code) he hh hc hx) hm h3 hs

/-- **`TailHyp` is its clause `soft`**: the return of `+soft-done` (`softRet_of`, `SoftRetFold.lean`) under the statics. -/
theorem tailHyp_soft {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (cape : Cape) (dat : Noun)
    (hsoft : ∀ (r : MemRes LS) st s3, memberRes env (sndOf code) nm (Sock.mk cape dat) hel fre = some (r, st) →
      coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
      ∃ g3, softDone (softEmit env.mine) TreapMap.tap s3 = some g3) :
    TailHyp env (sndOf code) nm cape dat hel fre :=
  tailHyp_of he hh hc hx (entryRun (sndOK_sndOf code) he hh hc hx) cape dat hsoft

end Formalization.SkaModel.Total

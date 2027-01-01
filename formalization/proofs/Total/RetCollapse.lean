import proofs.Total.RetCons

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+collapse-lazy-atom` and the cases `%3`, `%4`, `%5`, `%7` at mono `|`

`+collapse-lazy-atom` meets a need with an atom in one register.  Its crash sites and what excludes each:

* `?>  ?=(~ args.th.nex)`: (TH), `ThOK.args`;
* `+add-ops` at the block of the jump, and in `+collapse-head`: (TH), `ThOK.blk`;
* the gate at the sure part reads `sofp.gen` at the block of the jump (or at the new `%bom` block): (TH),
  `ThOK.plain` (or `Fresh`);
* the gate at an entry: `+soft-look` ((SOFT-SANE)), `?>  ?=(~ lop)` (no `%lax` in the need of a soft entry),
  `+proxy` (`EntTag`), `+soft-ask` and `+crash-need` (`LoopOK`): all in `GoalOK`.

`collapseLazyAtomLS_keeps`: it returns; only the labels of the entries of the need stop naming a part; it answers
with a register and a block unless the need asks nothing.

The cases: `runKeeps_n7` (the need that `q` hands back is the goal of `p`: `RunPost.seq`), `runKeeps_n3`,
`runKeeps_n4` (a register for `p`: `run_reg`), `runKeeps_n5` (two registers: `cons_core` of the case `[p q]`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

variable {mine : Rets} {lay : Nomm → Lay → Option Lay}

/-! ## Steps in `CMS` -/

theorem reS_ret (s : GenSf TM) :
    Ret (Comp.liftS re : CMS TM Nat) s (fun r s' => r = s.g.re ∧ KeepsL s s' ∧ s'.g.re = s.g.re + 1 ∧
      s'.g.bo = s.g.bo) := by
  refine (Ret.liftS (re_retR s.g)).mono fun r s' h => ?_
  obtain ⟨⟨hr, hg⟩, hsoft, hsofp⟩ := h
  have kr : KeepsR s.g s'.g := by rw [hg]; exact (OnlyRe.step s.g).keepsR
  exact ⟨hr, ⟨kr, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩, (by rw [hg]), (by rw [hg])⟩

theorem emitS_ret (b : Blob) (s : GenSf TM) (hf : FinB s.g b) :
    Ret (Comp.liftS (emit b) : CMS TM Nat) s (fun o s' => o = s.g.bo ∧ KeepsL s s' ∧ Blk s'.g s.g.bo ∧
      s'.g.re = s.g.re ∧ s'.g.bo = s.g.bo + 1) := by
  refine (Ret.liftS (emit_retT b s.g hf)).mono fun o s' h => ?_
  obtain ⟨⟨k, ho, hb, hre, hbo⟩, hsoft, hsofp⟩ := h
  exact ⟨ho, ⟨k, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩, ho ▸ hb, hre, hbo⟩

/-- A step of `CM` lifted, with what it says of the result and of the new state. -/
theorem Ret.liftLG {α : Type} {m : CM TM α} {s : GenSf TM} {Q : α → Gen TM → Prop}
    (hm : Ret m s.g (fun a g' => KeepsR s.g g' ∧ Q a g')) :
    Ret (Comp.liftS m) s (fun a s' => KeepsL s s' ∧ Q a s'.g) :=
  (Ret.liftS hm).mono fun _ _ h => ⟨⟨h.1.1, h.2.2, SoftHeads.of_eq (by rw [h.2.1])⟩, h.1.2⟩

/-- `+forl` returns at a block: a join block with one parameter that hops to it, and the two blocks handed
back, which jump into the join with an argument. -/
theorem forl_retB (r o : Nat) (g : Gen TM) (hb : Blk g o) :
    Ret (forl r o : CM TM (Nat × Nat)) g (fun x g' => KeepsR g g' ∧ Blk g' x.1 ∧ Blk g' x.2) := by
  unfold forl
  refine Ret.bind (re_retRR g) fun r0 g1 k1 => ?_
  refine Ret.bind (re_retRR g1) fun r1 g2 k2 => ?_
  refine Ret.bind (emit_retC _ g2 (FinB.hop0 ((hb.keep k1.keep).keep k2.keep))) fun barg g3 h3 => ?_
  obtain ⟨k3, rfl, -, -, hbo3, hc3, -⟩ := h3
  have hA3 : g3.drop = true ∨ ∃ b', HoonMap.get g3.blocks g2.bo = some b' ∧
      (([some r0] : List (Option Nat)) ≠ [] → b'.par ≠ []) :=
    hc3.imp id fun h => ⟨_, h, fun _ => by simp⟩
  refine Ret.bind (emit_retC _ g3 (FinB.hopA hA3)) fun if0 g4 h4 => ?_
  obtain ⟨k4, rfl, hb4, -, -, -, hs4⟩ := h4
  have hA4 : g4.drop = true ∨ ∃ b', HoonMap.get g4.blocks g2.bo = some b' ∧
      (([some r1] : List (Option Nat)) ≠ [] → b'.par ≠ []) := by
    rcases hc3 with hd | h
    · exact Or.inl (k4.keep.drop.trans hd)
    · exact Or.inr ⟨_, by rw [hs4 _ (by omega)]; exact h, fun _ => by simp⟩
  refine Ret.bind (emit_retC _ g4 (FinB.hopA hA4)) fun if1 g5 h5 => ?_
  exact Ret.pure ⟨((k1.trans k2).trans k3).trans (k4.trans h5.1), hb4.keep h5.1.keep, h5.2.2.1⟩

/-- `+done-blocks` returns, and the two blocks handed back are there. -/
theorem doneBlocks_retB (g : Gen TM) :
    Ret (doneBlocks : CM TM (Nat × Nat)) g (fun x g' => KeepsR g g' ∧ Blk g' x.1 ∧ Blk g' x.2) := by
  unfold doneBlocks
  refine Ret.bind (re_retRR g) fun r0 g1 k1 => ?_
  refine Ret.bind (re_retRR g1) fun r1 g2 k2 => ?_
  refine Ret.bind (emit_retR _ g2 (FinB.leaf rfl rfl)) fun o0 g3 h3 => ?_
  refine Ret.bind (emit_retR _ g3 (FinB.leaf rfl rfl)) fun o1 g4 h4 => ?_
  exact Ret.pure ⟨((k1.trans k2).trans h3.1).trans h4.1, h3.2.2.1.keep h4.1.keep, h4.2.2.1⟩

/-! ## Transport -/

theorem Retire.ofL {s s' : GenSf TM} (k : KeepsL s s') (es : List (LazyEnt LS)) : Retire s s' es :=
  fun l p hp => Or.inl (by rw [k.sofp]; exact hp)

theorem Retire.thenL {s s1 s2 : GenSf TM} {es : List (LazyEnt LS)} (h : Retire s s1 es) (k : KeepsL s1 s2) :
    Retire s s2 es := fun l p hp => (h l p hp).imp (fun h' => by rw [k.sofp]; exact h') id

theorem Retire.of_same {s s' : GenSf TM} {es : List (LazyEnt LS)}
    (h : ∀ l, (∀ e ∈ es, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) : Retire s s' es :=
  fun l p hp => by
    by_cases hl : ∃ e ∈ es, e.o = l
    · exact Or.inr hl
    · exact Or.inl (by rw [h l (fun e he eq => hl ⟨e, he, eq⟩)]; exact hp)

theorem EntTag.keepM {s s' : GenSf TM} {e : LazyEnt LS} (h : EntTag s e) (k : KeepsM s s')
    (hdel : HoonMap.get s'.sofp e.o = none → HoonMap.get s.sofp e.o = none) : EntTag s' e :=
  And.intro (fun hn => (h.1 (hdel hn)).keep k.g.keep) (fun p hp => (h.2 p (k.sofp e.o p hp)).keep k.g.keep)

/-- **Two steps in a row**: what the second leaves toward the goal `goal'`, seen from before the first, which
retires only labels of the goal and makes `goal'` of it. -/
theorem RunPost.seq {s s1 s' : GenSf TM} {goal goal' : CGoalL LS} {r : NextL LS} (P : RunPost s1 goal' r s')
    (hf : Fresh s) (k : KeepsF s s1) (hret : Retire s s1 (goalEnts goal))
    (hor : Origin s s1 (goalEnts goal) (goalEnts goal'))
    (horW : OriginW s.g.bo (goalEnts goal) (goalEnts goal'))
    (hold : ∀ e ∈ goalEnts goal', e.o < s1.g.bo)
    (hr : ∀ x ∈ goalRegs goal', s.g.re ≤ x ∨ x ∈ goalRegs goal) : RunPost s goal r s' := by
  have b01 : s.g.bo ≤ s1.g.bo := k.g.keep.bo
  have r01 : s.g.re ≤ s1.g.re := k.g.re
  refine ⟨k.trans P.keeps, P.fresh, P.need, ?ret, ?org, ?orgW, ?regs, P.th⟩
  case ret =>
    intro l p hl
    have hlt : l < s.g.bo := Nat.lt_of_not_le fun hle => by rw [(hf l hle).1] at hl; cases hl
    rcases hret l p hl with h1 | hx
    · rcases P.retire l p h1 with h5 | ⟨e, he, eo⟩
      · exact Or.inl h5
      · rcases hor e he ⟨p, by rw [eo]; exact h1⟩ with lo | ⟨e0, he0, eo0⟩
        · exfalso; omega
        · exact Or.inr ⟨e0, he0, eo0.trans eo⟩
    · exact Or.inr hx
  case org =>
    intro e' he' hsome
    obtain ⟨p, hp⟩ := hsome
    rcases P.origin e' he' ⟨p, hp⟩ with lo | ⟨e, he, eo⟩
    · exact Or.inl (by omega)
    · have hp1 : HoonMap.get s1.sofp e.o = some p := P.keeps.sofp e.o (hold e he) p (by rw [eo]; exact hp)
      rcases hor e he ⟨p, hp1⟩ with lo | ⟨e0, he0, eo0⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e0, he0, eo0.trans eo⟩
  case orgW =>
    intro e' he'
    rcases P.originW e' he' with lo | ⟨e, he, eo, ew⟩
    · exact Or.inl (by omega)
    · rcases horW e he with lo | ⟨e0, he0, eo0, ew0⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e0, he0, eo0.trans eo, ew0.trans ew⟩
  case regs =>
    intro x hx
    rcases P.regOrigin x hx with lo | h
    · exact Or.inl (by omega)
    · exact hr x h

/-- **A sub-run toward a new register**, after a step that retires only labels of the goal. -/
theorem run_reg {env : CallEnv} {R : RunFn} {p : Nomm} (hp : RunKeepsR env mine R p)
    (hhp : Hinted env.cod p) (region : List Nat) {s s1 : GenSf TM} {goal : CGoalL LS}
    {r : Nat} {th : Jmp} (hf : Fresh s) (hf1 : Fresh s1) (k : KeepsF s s1) (hret : Retire s s1 (goalEnts goal))
    (hge : s.g.re ≤ r) (hlt : r < s1.g.re) (ht : ThOK s1 th) :
    Ret (R p (CGoalL.next (ofSure (lazyReg r)) th) region) s1 (RunPost s goal) :=
  (hp hhp _ region s1 hf1 (GoalPre.next (GoalOK.reg hlt) ht) (fun e => nomatch e)).mono fun x s' P =>
    P.seq hf k hret (fun e he => (by cases he)) (fun e he => (by cases he)) (fun e he => (by cases he))
      fun y hy => by
        have hy' : y ∈ lazRegs (ofSure (lazyReg r) : Lazy LS) := hy
        rw [lazRegs_reg] at hy'
        have : y = r := by simpa using hy'
        exact Or.inl (by omega)

/-- What the common part of the case `[p q]` leaves, toward two needs with no entry, seen from before a step
that retires only labels of the goal. -/
theorem ConsPost.toRun {s s1 s' : GenSf TM} {goal : CGoalL LS} {H tel : Lazy LS} {r : NextL LS}
    (C : ConsPost s1 H tel r s') (k : KeepsF s s1) (hret : Retire s s1 (goalEnts goal)) (hH : H.ents = [])
    (hT : tel.ents = []) (hr : ∀ x, x ∈ lazRegs H ∨ x ∈ lazRegs tel → s.g.re ≤ x) : RunPost s goal r s' := by
  have hnil : ∀ e, e ∈ H.ents ++ tel.ents → False := fun e he => by rw [hH, hT] at he; cases he
  have b01 : s.g.bo ≤ s1.g.bo := k.g.keep.bo
  have r01 : s.g.re ≤ s1.g.re := k.g.re
  refine ⟨k.trans C.keeps, C.fresh, C.need, fun l p hp => ?_, fun e' he' hs => ?_, fun e' he' => ?_,
    fun x hx => ?_, C.th⟩
  · rcases hret l p hp with h1 | hx
    · exact (C.retire l p h1).elim Or.inl fun ⟨e, he, _⟩ => (hnil e he).elim
    · exact Or.inr hx
  · exact (C.origin e' he' hs).elim (fun lo => Or.inl (Nat.le_trans b01 lo)) fun ⟨e, he, _⟩ => (hnil e he).elim
  · exact (C.originW e' he').elim (fun lo => Or.inl (Nat.le_trans b01 lo)) fun ⟨e, he, _⟩ => (hnil e he).elim
  · rcases C.regOrigin x hx with lo | h | h
    · exact Or.inl (Nat.le_trans r01 lo)
    · exact Or.inl (hr x (Or.inl h))
    · exact Or.inl (hr x (Or.inr h))

/-! ## The gate of `+collapse-lazy-atom` -/

/-- `+sure-require-look` lifted, with the registers of the need it hands back. -/
theorem sureRequireLook_retN {s : GenSf TM} {sur : Sure LS} (h0 : Look0 sur) (hok : NeedOK s.g.re sur.ned) :
    Ret (Comp.liftS (sureRequireLook sur) : CMS TM (Need × List Pole)) s
      (fun nl s' => KeepsL s s' ∧ NeedOK s'.g.re nl.1) := by
  refine (Ret.liftS (sureRequireLook_retR h0 hok)).mono fun nl s' h => ?_
  obtain ⟨⟨ho, nd, hx⟩, hsoft, hsofp⟩ := h
  exact ⟨⟨ho.keepsR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩, nd, fun x hx' =>
    (hx x hx').elim (fun h => Nat.lt_of_lt_of_le (hok.2 x h) ho.le) (fun h => h.2)⟩

/-- `+crash-need` with a register returns at a label with `LoopOK`, at an axis that is not 0. -/
theorem crashNeedS_inr_ret {s : GenSf TM} {o : Nat} (h : LoopOK s o) (p : Nat) (ned : Need) {x : Nat}
    (hx : x ≠ 0) : Ret (crashNeedS o (Sum.inr p) ned x : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  unfold crashNeedS
  refine Ret.bind (sofpGet_ret o s) fun sof s0 h0 => ?_
  obtain ⟨rfl, rfl⟩ := h0
  cases hs : HoonMap.get s.sofp o with
  | none => exact Ret.liftL ((addOps_retR (h.plain hs) _).mono fun _ _ hh => hh.1)
  | some sp =>
    obtain ⟨c, hc, hb, hp⟩ := h.soft sp hs
    exact softAsk_ret hs hc hx hp

/-- **The gate of `+collapse-lazy-atom` returns** at a label with `GateOK` that has a tag where the gate reads
the register by proxy.  Only the label `oLaz` can stop naming a part. -/
theorem collapseGateS_ret {s : GenSf TM} {r o oLaz : Nat} {sur : Sure LS} (h : GateOK s oLaz sur)
    (htP : HoonMap.get s.sofp oLaz = none → oLaz = o ∨ Tag s.g oLaz)
    (htS : ∀ sp, HoonMap.get s.sofp oLaz = some sp → Tag s.g sp.o) :
    Ret (collapseGateS r o oLaz sur : CMS TM Unit) s
      (fun _ s' => KeepsM s s' ∧ ∀ l, l ≠ oLaz → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
  unfold collapseGateS
  refine Ret.bind (sofpGet_ret oLaz s) fun sof s0 h0 => ?_
  obtain ⟨rfl, rfl⟩ := h0
  have finL : ∀ s', KeepsL s s' → KeepsM s s' ∧ ∀ l, l ≠ oLaz → HoonMap.get s'.sofp l = HoonMap.get s.sofp l :=
    fun s' k => ⟨k.keepsM, fun l _ => by rw [k.sofp]⟩
  cases hs : HoonMap.get s.sofp oLaz with
  | none =>
    refine Ret.bind (P := fun _ s' => s = s') ⟨(), s, rfl, rfl⟩ fun _ s0 e0 => ?_
    subst e0
    refine Ret.bind (sureRequireLook_retL h.look h.regs) fun nl s1 h1 => ?_
    obtain ⟨ned, lop⟩ := nl
    obtain ⟨k1, -⟩ := h1
    dsimp only
    by_cases hn : ned = Need.none
    · rw [ite_eq_left hn]; exact Ret.pure (finL s1 k1)
    · rw [ite_eq_right hn]
      have hb1 : Blk s1.g oLaz := (h.loop.plain hs).keep k1.g.keep
      refine Ret.bind (Ret.liftL (addOps_retRR hb1 lop)) fun _ s2 k2 => ?_
      have hb2 : Blk s2.g oLaz := hb1.keep k2.g.keep
      have k12 := k1.trans k2
      have src : RetR (if oLaz = o then pure r else proxy r oLaz : CM TM Nat) s2.g := by
        by_cases ho : oLaz = o
        · rw [ite_eq_left ho]; exact RetR.pure _ _
        · rw [ite_eq_right ho]
          have ht : Tag s2.g oLaz := (((htP hs).resolve_left ho).keep k1.g.keep).keep k2.g.keep
          exact (proxy_retR ht r).mono fun _ _ hh => hh.1
      have crash : ∀ n : Need, Ret (do
          let src ← Comp.liftS (if oLaz = o then pure r else proxy r oLaz : CM TM Nat)
          crashNeedS oLaz (Sum.inr src) n 1 : CMS TM Unit) s2
          (fun _ s' => KeepsM s s' ∧ ∀ l, l ≠ oLaz → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
        intro n
        refine Ret.bind (Ret.liftL src) fun x s3 k3 => ?_
        exact (crashNeedS_inr_ret (((h.loop.keep k1).keep k2).keep k3) x n Nat.one_ne_zero).mono
          fun _ s4 k4 => finL s4 (k12.trans (k3.trans k4))
      cases ned with
      | none => exact absurd rfl hn
      | this r' =>
        dsimp only
        by_cases hr : r = r'
        · rw [ite_eq_left hr]; exact Ret.pure (finL s2 k12)
        · rw [ite_eq_right hr]
          exact (Ret.liftL (RetR.bind src fun x g3 k3 => addOps_retRR (hb2.keep k3.keep) _)).mono
            fun _ s3 k3 => finL s3 (k12.trans k3)
      | lax g r' hh tt =>
        dsimp only
        by_cases hr : r = r'
        · rw [ite_eq_left hr]; exact Ret.pure (finL s2 k12)
        · rw [ite_eq_right hr]
          exact (Ret.liftL (RetR.bind src fun x g3 k3 => addOps_retRR (hb2.keep k3.keep) _)).mono
            fun _ s3 k3 => finL s3 (k12.trans k3)
      | pair a b => exact crash _
      | both x a b => exact crash _
  | some sp =>
    obtain ⟨hlook, hnl, hbsp⟩ := h.soft sp hs
    refine Ret.bind (P := fun _ s' => s = s')
      ⟨(), s, by unfold softLookA; simp only [hlook]; first | done | rfl, rfl⟩ fun _ s0 e0 => ?_
    subst e0
    refine Ret.bind (sureRequireLook_retL h.look h.regs) fun nl s1 h1 => ?_
    obtain ⟨ned, lop⟩ := nl
    obtain ⟨k1, hlop⟩ := h1
    have hlop' : lop = [] := hlop hnl
    subst hlop'
    dsimp only
    have fin : ∀ s3, KeepsL s s3 → Ret (softEnd oLaz : CMS TM Unit) s3
        (fun _ s' => KeepsM s s' ∧ ∀ l, l ≠ oLaz → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
      intro s3 k
      refine ⟨(), { s3 with sofp := HoonMap.del s3.sofp oLaz }, rfl, ⟨k.g, fun l p hp => ?_, k.soft⟩,
        fun l hl => ?_⟩
      · have hp' : HoonMap.get (HoonMap.del s3.sofp oLaz) l = some p := hp
        rw [HoonMap.get_del] at hp'
        split at hp'
        · cases hp'
        · rw [k.sofp] at hp'; exact hp'
      · show HoonMap.get (HoonMap.del s3.sofp oLaz) l = _
        rw [HoonMap.get_del, ite_eq_right hl, k.sofp]
    by_cases hn : ned = Need.none
    · rw [ite_eq_left hn]; exact fin s1 k1
    · rw [ite_eq_right hn]
      show Ret (ite _ crashS _) s1 _
      rw [ite_eq_right (by simp)]
      have ht1 : Tag s1.g sp.o := (htS sp hs).keep k1.g.keep
      refine Ret.bind (Ret.liftL ((proxy_retR ht1 r).mono fun _ _ hh => hh.1)) fun src s2 k2 => ?_
      have hs2 : HoonMap.get s2.sofp oLaz = some sp := by rw [k2.sofp, k1.sofp]; exact hs
      obtain ⟨c, hc, hb, hp⟩ := ((h.loop.keep k1).keep k2).soft sp hs2
      refine Ret.bind (softAsk_ret hs2 hc Nat.one_ne_zero hp) fun _ s3 k3 => ?_
      exact fin s3 ((k1.trans k2).trans k3)

/-- The walk of `+collapse-lazy-atom` over the entries: only the labels of the entries change in `sofp.gen`. -/
theorem walkEntsCollapse_sharp (r o : Nat) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM), EntsOK s es →
    (∀ e ∈ es, EntTag s e) →
    Ret (walkEntsS (collapseGateS r o) es : CMS TM Unit) s (fun _ s' => KeepsM s s' ∧
      ∀ l, (∀ e ∈ es, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
  intro es
  induction es with
  | nil => intro s _ _; exact Ret.pure ⟨KeepsM.refl s, fun _ _ => rfl⟩
  | cons e rest ih =>
    intro s h htag
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 h.2
    have te := htag e List.mem_cons_self
    refine Ret.bind (collapseGateS_ret (h.1 e List.mem_cons_self) (fun hn => Or.inr ((te.1 hn).1)) te.2)
      fun _ s1 h1 => ?_
    obtain ⟨k1, hsame⟩ := h1
    have hrest : EntsOK s rest := ⟨fun e2 he2 => h.1 e2 (List.mem_cons_of_mem _ he2), hp2⟩
    have hdel : ∀ e2 ∈ rest, HoonMap.get s1.sofp e2.o = none → HoonMap.get s.sofp e2.o = none :=
      fun e2 he2 hn => by
        by_cases heq : e2.o = e.o
        · rw [heq]; exact hp1 e2 he2 heq.symm
        · rw [hsame _ heq] at hn; exact hn
    have hrest1 : EntsOK s1 rest := hrest.keep k1 hdel
    have htag1 : ∀ e2 ∈ rest, EntTag s1 e2 := fun e2 he2 =>
      (htag e2 (List.mem_cons_of_mem _ he2)).keepM k1 (hdel e2 he2)
    exact (ih s1 hrest1 htag1).mono fun _ s2 ⟨k2, h2⟩ => ⟨k1.trans k2, fun l hl => by
      rw [h2 l (fun e2 he2 => hl e2 (List.mem_cons_of_mem _ he2)),
        hsame l (fun eq => hl e List.mem_cons_self eq.symm)]⟩

/-- `+collapse-head`: the register is below `re-gen`, the block is the old one or a new one. -/
theorem collapseHead_ret {ned : Need} {there : Nat} {g : Gen TM} (hok : NeedOK g.re ned) (hb : Blk g there) :
    Ret (collapseHead ned there : CM TM (Nat × Nat)) g (fun x g' => KeepsR g g' ∧ x.1 < g'.re ∧ Blk g' x.2 ∧
      (x.2 = there ∨ x.2 = g.bo)) := by
  unfold collapseHead
  cases ned with
  | this r => exact Ret.pure ⟨KeepsR.refl g, hok.2 r (by simp [flattenNeed]), hb, Or.inl rfl⟩
  | lax gg r h t =>
    refine Ret.bind (addOps_retR hb _) fun _ g1 h1 => ?_
    exact Ret.pure ⟨h1.1, (by rw [h1.2]; exact hok.2 r (by simp [flattenNeed])), hb.keep h1.1.keep, Or.inl rfl⟩
  | none =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    exact Ret.pure ⟨(OnlyRe.step g).keepsR, Nat.lt_succ_self _, hb, Or.inl rfl⟩
  | pair a b =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retR _ _ (FinB.leaf rfl rfl)) fun o g2 h2 => ?_
    obtain ⟨k2, ho, hbo, hre⟩ := h2
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans k2, (by rw [hre]; exact Nat.lt_succ_self _), hbo, Or.inr ho⟩
  | both r a b =>
    refine Ret.bind (emit_retR _ g (FinB.leaf rfl rfl)) fun o g2 h2 => ?_
    obtain ⟨k2, ho, hbo, hre⟩ := h2
    exact Ret.pure ⟨k2, (by rw [hre]; exact hok.2 r (by simp [flattenNeed])), hbo, Or.inr ho⟩

/-- **`+collapse-lazy-atom` keeps the clauses** (mono `|`): from a state with `Fresh`, at a need with `GoalOK`
and a jump with (TH), it returns; only the labels of the entries of the need stop naming a part; it answers with
a register and a block unless the need asks nothing. -/
theorem collapseLazyAtomLS_keeps {nex : NextL LS} {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz)
    (ht : ThOK s nex.th) :
    Ret (collapseLazyAtomLS nex : CMS TM (Option (Nat × Nat))) s (fun a s' => KeepsM s s' ∧
      (∀ l, (∀ e ∈ nex.laz.ents, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      (noneEquivalentL nex.laz = false → ∃ r o, a = some (r, o)) ∧
      ∀ r o, a = some (r, o) → Blk s'.g o) := by
  unfold collapseLazyAtomLS
  rw [ite_eq_right (fun h => h ht.args)]
  by_cases hne : noneEquivalentL nex.laz = true
  · rw [ite_eq_left hne]
    exact Ret.pure ⟨KeepsM.refl s, fun _ _ => rfl, fun h => (by rw [hne] at h; cases h), fun _ _ e => (by cases e)⟩
  · rw [ite_eq_right hne]
    refine Ret.bind (sureRequireLook_retN hg.look hg.regs) fun nl s1 h1 => ?_
    obtain ⟨nedSure, lop⟩ := nl
    obtain ⟨k1, hok1⟩ := h1
    have hok1' : NeedOK s1.g.re nedSure := hok1
    dsimp only
    have hbt1 : Blk s1.g nex.th.there := ht.blk.keep k1.g.keep
    refine Ret.bind (Ret.liftL (addOps_retRR hbt1 lop)) fun _ s2 k2 => ?_
    have hok2 : NeedOK s2.g.re nedSure := hok1'.le k2.g.re
    refine Ret.bind (Ret.liftS (collapseHead_ret hok2 (hbt1.keep k2.g.keep))) fun x s3 h3 => ?_
    obtain ⟨r, there⟩ := x
    obtain ⟨⟨k3R, hr3, hb3, hth⟩, hsoft3, hsofp3⟩ := h3
    have hr3' : r < s3.g.re := hr3
    have hb3' : Blk s3.g there := hb3
    have hth' : there = nex.th.there ∨ there = s2.g.bo := hth
    have k3 : KeepsL s2 s3 := ⟨k3R, hsofp3, SoftHeads.of_eq (by rw [hsoft3])⟩
    have k13 : KeepsL s s3 := (k1.trans k2).trans k3
    dsimp only
    refine Ret.bind (P := fun ss s' => s3 = ss ∧ s3 = s') ⟨s3, s3, rfl, rfl, rfl⟩ fun ss s4 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    split
    · exact Ret.pure ⟨k13.keepsM, fun l _ => (by rw [k13.sofp]), fun _ => ⟨r, there, rfl⟩,
        fun _ _ e => (by cases e; exact hb3')⟩
    · have hpl : HoonMap.get s3.sofp there = none := by
        rw [k13.sofp]
        rcases hth' with e | e
        · rw [e]; exact ht.plain
        · rw [e]; exact (hf _ (Nat.le_trans k1.g.keep.bo k2.g.keep.bo)).1
      have hgate : GateOK s3 there (⟨Need.this r, nex.laz.sure.lok⟩ : Sure LS) :=
        ⟨hg.look, ⟨(by simp [flattenNeed]), fun x hx => (by simp [flattenNeed] at hx; omega)⟩,
          ⟨fun _ => hb3', fun sp hs => (by rw [hpl] at hs; cases hs)⟩,
          fun sp hs => (by rw [hpl] at hs; cases hs)⟩
      refine Ret.bind (P := fun _ s5 => KeepsM s3 s5 ∧ ∀ l, (∀ e ∈ nex.laz.ents, e.o ≠ l) →
        HoonMap.get s5.sofp l = HoonMap.get s3.sofp l) ?_ fun _ s5 h5 =>
          Ret.pure ⟨k13.keepsM.trans h5.1, fun l hl => (by rw [h5.2 l hl, k13.sofp]), fun _ => ⟨r, there, rfl⟩,
            fun _ _ e => (by cases e; exact hb3'.keep h5.1.g.keep)⟩
      unfold walkLazyS
      refine Ret.bind (collapseGateS_ret hgate (fun _ => Or.inl rfl) (fun sp hs => by rw [hpl] at hs; cases hs))
        fun _ s4 h4 => ?_
      obtain ⟨k4, hsame4⟩ := h4
      have hsofp4 : ∀ l, HoonMap.get s4.sofp l = HoonMap.get s3.sofp l := fun l => by
        by_cases hl : l = there
        · rw [hl, k4.none hpl, hpl]
        · exact hsame4 l hl
      have kM : KeepsM s s4 := k13.keepsM.trans k4
      have hdel : ∀ e ∈ nex.laz.ents, HoonMap.get s4.sofp e.o = none → HoonMap.get s.sofp e.o = none :=
        fun e _ hn => by rw [hsofp4, k13.sofp] at hn; exact hn
      have he4 : EntsOK s4 nex.laz.ents := hg.ents.keep kM hdel
      have ht4 : ∀ e ∈ nex.laz.ents, EntTag s4 e := fun e he => (hg.tag e he).keepM kM (hdel e he)
      exact (walkEntsCollapse_sharp r there nex.laz.ents s4 he4 ht4).mono fun _ s5 ⟨k5, h5⟩ =>
        ⟨k4.trans k5, fun l hl => by rw [h5 l hl, hsofp4]⟩

/-! ## The cases -/

/-- **`[%7 p q]`**: the need that `q` hands back is the goal of `p`. -/
theorem runKeeps_n7 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env mine R p) (hq : RunKeepsR env mine R q) : StepKeeps env snd mine lay R (Nomm.n7 p q) := by
  intro hh goal region s hf h0 hd
  obtain ⟨-, hhp, hhq⟩ := hh
  simp only [stepS]
  refine Ret.bind (hq hhq goal region s hf h0 hd) fun nex s1 P1 => ?_
  refine (hp hhp nex.goal region s1 P1.fresh (GoalPre.next P1.need P1.th) (fun e => nomatch e)).mono fun r s2 P2 => ?_
  exact P2.seq hf P1.keeps P1.retire P1.origin P1.originW P1.need.old (fun x hx => P1.regOrigin x hx)

/-- **`[%3 p]`**. -/
theorem runKeeps_n3 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p : Nomm}
    (hp : RunKeepsR env mine R p) : StepKeeps env snd mine lay R (Nomm.n3 p) := by
  intro hh goal region s hf h0 hd
  have hhp : Hinted env.cod p := hh
  simp only [stepS]
  cases goal with
  | next laz th =>
    dsimp only
    by_cases hne : noneEquivalentL laz = true
    · rw [ite_eq_left hne]; exact hp hhp _ region s hf h0 (fun e => nomatch e)
    · rw [ite_eq_right hne]
      refine Ret.bind (collapseLazyAtomLS_keeps (nex := ⟨laz, th⟩) hf h0.1 h0.2) fun a s1 hc => ?_
      obtain ⟨km, hsame, hsome, hblk⟩ := hc
      obtain ⟨r, o, rfl⟩ := hsome (by simpa using hne)
      dsimp only
      refine Ret.bind (Ret.liftLG (forl_retB r o s1.g (hblk r o rfl))) fun x s2 hk2 => ?_
      obtain ⟨k2, hz2, ho2⟩ := hk2
      obtain ⟨z, o'⟩ := x
      dsimp only
      refine Ret.bind (reS_ret s2) fun r' s3 h => ?_
      obtain ⟨rfl, k3, hre3, hbo3⟩ := h
      refine Ret.bind (emitS_ret _ s3 (FinB.clq (hz2.keep k3.g.keep) rfl (ho2.keep k3.g.keep) rfl))
        fun oc s4 h4 => ?_
      obtain ⟨rfl, k4, hb4, hre4, hbo4⟩ := h4
      have kl : KeepsL s1 s4 := (k2.trans k3).trans k4
      have hre : s.g.re ≤ s2.g.re := Nat.le_trans km.g.re k2.g.re
      exact run_reg hp hhp region hf (hf.keepM (km.trans kl.keepsM)) (km.keepsF.trans kl.keepsM.keepsF)
        ((Retire.of_same hsame).thenL kl) hre (by omega)
        (ThOK.fresh (hf.keepM (km.trans (k2.trans k3).keepsM)) k4 hb4 (by omega))
  | pick z o =>
    refine Ret.bind (reS_ret s) fun r s0 h => ?_
    obtain ⟨rfl, k0, hre0, hbo0⟩ := h
    refine Ret.bind (emitS_ret _ s0 (GoalB.clq (h0.goalB.keep k0.g.keep))) fun oc s1 h1 => ?_
    obtain ⟨rfl, k1, hb1, hre1, hbo1⟩ := h1
    have kl : KeepsL s s1 := k0.trans k1
    exact run_reg hp hhp region hf (hf.keepM kl.keepsM) kl.keepsM.keepsF (Retire.ofL kl _) (Nat.le_refl _)
      (by omega) (ThOK.fresh (hf.keepM k0.keepsM) k1 hb1 (by omega))
  | done =>
    obtain rfl : mine = Rets.one := hd rfl
    refine Ret.bind (Ret.liftLG (doneBlocks_retB s.g)) fun x s' hk' => ?_
    obtain ⟨k', hd0, hd1⟩ := hk'
    obtain ⟨o0, o1⟩ := x
    dsimp only
    refine Ret.bind (reS_ret s') fun r s0 h => ?_
    obtain ⟨rfl, k0, hre0, hbo0⟩ := h
    refine Ret.bind (emitS_ret _ s0 (FinB.clq (hd0.keep k0.g.keep) rfl (hd1.keep k0.g.keep) rfl))
      fun oc s1 h1 => ?_
    obtain ⟨rfl, k1, hb1, hre1, hbo1⟩ := h1
    have kl : KeepsL s s1 := (k'.trans k0).trans k1
    exact run_reg hp hhp region hf (hf.keepM kl.keepsM) kl.keepsM.keepsF (Retire.ofL kl _) k'.g.re
      (by omega) (ThOK.fresh (hf.keepM (k'.trans k0).keepsM) k1 hb1 (by omega))

/-- **`[%4 p]`**. -/
theorem runKeeps_n4 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p : Nomm}
    (hp : RunKeepsR env mine R p) : StepKeeps env snd mine lay R (Nomm.n4 p) := by
  intro hh goal region s hf h0 hd
  have hhp : Hinted env.cod p := hh
  simp only [stepS]
  cases goal with
  | done =>
    obtain rfl : mine = Rets.one := hd rfl
    refine Ret.bind (reS_ret s) fun pro s0 h => ?_
    obtain ⟨rfl, k0, hre0, hbo0⟩ := h
    refine Ret.bind (reS_ret s0) fun arg s1 h => ?_
    obtain ⟨rfl, k1, hre1, hbo1⟩ := h
    refine Ret.bind (emitS_ret _ s1 (FinB.leaf rfl rfl)) fun o s2 h => ?_
    obtain ⟨rfl, k2, hb2, hre2, hbo2⟩ := h
    have kl : KeepsL s s2 := (k0.trans k1).trans k2
    exact run_reg hp hhp region hf (hf.keepM kl.keepsM) kl.keepsM.keepsF (Retire.ofL kl _) (by omega)
      (by omega) (ThOK.fresh (hf.keepM (k0.trans k1).keepsM) k2 hb2 (by omega))
  | pick z o =>
    refine Ret.bind (reS_ret s) fun pro s0 h => ?_
    obtain ⟨rfl, k0, hre0, hbo0⟩ := h
    refine Ret.bind (reS_ret s0) fun arg s1 h => ?_
    obtain ⟨rfl, k1, hre1, hbo1⟩ := h
    refine Ret.bind (emitS_ret _ s1 (GoalB.brn (h0.goalB.keep (k0.trans k1).g.keep))) fun o' s2 h => ?_
    obtain ⟨rfl, k2, hb2, hre2, hbo2⟩ := h
    have kl : KeepsL s s2 := (k0.trans k1).trans k2
    exact run_reg hp hhp region hf (hf.keepM kl.keepsM) kl.keepsM.keepsF (Retire.ofL kl _) (by omega)
      (by omega) (ThOK.fresh (hf.keepM (k0.trans k1).keepsM) k2 hb2 (by omega))
  | next laz th =>
    refine Ret.bind (collapseLazyAtomLS_keeps (nex := ⟨laz, th⟩) hf h0.1 h0.2) fun a s1 hc => ?_
    obtain ⟨km, hsame, -, hblk⟩ := hc
    refine Ret.bind (P := fun x s2 => KeepsL s1 s2 ∧ Blk s2.g x.2) ?_ fun x s2 hk2 => ?_
    · cases a with
      | some x => exact Ret.pure ⟨KeepsL.refl s1, hblk x.1 x.2 rfl⟩
      | none =>
        refine Ret.bind (reS_ret s1) fun r s2 h => ?_
        rw [ite_eq_left h0.2.args]
        exact Ret.pure ⟨h.2.1, ((h0.2.keepF km.keepsF).blk).keep h.2.1.g.keep⟩
    · obtain ⟨k2, hbx⟩ := hk2
      obtain ⟨pro, th'⟩ := x
      dsimp only
      refine Ret.bind (reS_ret s2) fun arg s3 h => ?_
      obtain ⟨rfl, k3, hre3, hbo3⟩ := h
      refine Ret.bind (emitS_ret _ s3 (FinB.hop0 (hbx.keep k3.g.keep))) fun o s4 h => ?_
      obtain ⟨rfl, k4, hb4, hre4, hbo4⟩ := h
      have kl : KeepsL s1 s4 := (k2.trans k3).trans k4
      have hre : s.g.re ≤ s2.g.re := Nat.le_trans km.g.re k2.g.re
      exact run_reg hp hhp region hf (hf.keepM (km.trans kl.keepsM)) (km.keepsF.trans kl.keepsM.keepsF)
        ((Retire.of_same hsame).thenL kl) hre (by omega)
        (ThOK.fresh (hf.keepM (km.trans (k2.trans k3).keepsM)) k4 hb4 (by omega))

/-- **`[%5 p q]`**: two registers, a block that compares them, then the two sub-runs as in the case `[p q]`. -/
theorem runKeepsE_n5 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env mine R p) (hq : RunKeepsR env mine R q) : StepKeepsE env snd mine lay R (Nomm.n5 p q) := by
  intro hh goal region s hf h0 hd
  obtain ⟨-, hhp, hhq⟩ := hh
  simp only [stepS]
  refine Ret.bind (reS_ret s) fun rp s0 h => ?_
  obtain ⟨rfl, k0, hre0, hbo0⟩ := h
  refine Ret.bind (reS_ret s0) fun rq s1 h => ?_
  obtain ⟨rfl, k1, hre1, hbo1⟩ := h
  have k01 : KeepsL s s1 := k0.trans k1
  have hf1 : Fresh s1 := hf.keepM k01.keepsM
  refine Ret.bind (P := fun o s3 => KeepsF s1 s3 ∧ Fresh s3 ∧ Retire s1 s3 (goalEnts goal) ∧
    ThOK s3 (jmp0 o)) ?_ fun o s3 h3 => ?_
  · cases goal with
    | pick z o =>
      refine (emitS_ret _ s1 (GoalB.eqq (h0.goalB.keep k01.g.keep))).mono fun o' s3 h => ?_
      obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
      exact ⟨k3.keepsM.keepsF, hf1.keepM k3.keepsM, Retire.ofL k3 _, ThOK.fresh hf1 k3 hb3 (by omega)⟩
    | done =>
      obtain rfl : mine = Rets.one := hd rfl
      refine Ret.bind (Ret.liftLG (doneBlocks_retB s1.g)) fun x s2 hk2 => ?_
      obtain ⟨k2, hd0, hd1⟩ := hk2
      obtain ⟨o0, o1⟩ := x
      dsimp only
      refine (emitS_ret _ s2 (FinB.eqq hd0 rfl hd1 rfl)).mono fun o' s3 h => ?_
      obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
      exact ⟨(k2.trans k3).keepsM.keepsF, hf1.keepM (k2.trans k3).keepsM, Retire.ofL (k2.trans k3) _,
        ThOK.fresh (hf1.keepM k2.keepsM) k3 hb3 (by omega)⟩
    | next laz th =>
      refine Ret.bind (collapseLazyAtomLS_keeps (nex := ⟨laz, th⟩) hf1 (h0.1.keepL k01)
        (h0.2.keepF k01.keepsM.keepsF)) fun a s2 hc => ?_
      obtain ⟨km, hsame, -, hblk⟩ := hc
      have hf2 : Fresh s2 := hf1.keepM km
      cases a with
      | none =>
        dsimp only
        rw [ite_eq_left h0.2.args]
        refine (emitS_ret _ s2 (FinB.hop0 ((h0.2.keepF (k01.keepsM.keepsF.trans km.keepsF)).blk))).mono
          fun o' s3 h => ?_
        obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
        exact ⟨km.keepsF.trans k3.keepsM.keepsF, hf2.keepM k3.keepsM, (Retire.of_same hsame).thenL k3,
          ThOK.fresh hf2 k3 hb3 (by omega)⟩
      | some x =>
        obtain ⟨r, o⟩ := x
        dsimp only
        refine Ret.bind (Ret.liftLG (forl_retB r o s2.g (hblk r o rfl))) fun y s2' hk2 => ?_
        obtain ⟨k2, hz2, ho2⟩ := hk2
        obtain ⟨z, o'⟩ := y
        dsimp only
        refine (emitS_ret _ s2' (FinB.eqq hz2 rfl ho2 rfl)).mono fun o'' s3 h => ?_
        obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
        exact ⟨km.keepsF.trans (k2.trans k3).keepsM.keepsF, hf2.keepM (k2.trans k3).keepsM,
          (Retire.of_same hsame).thenL (k2.trans k3), ThOK.fresh (hf2.keepM k2.keepsM) k3 hb3 (by omega)⟩
  · obtain ⟨kF, hf3, hret3, hto⟩ := h3
    have hre3 : s1.g.re ≤ s3.g.re := kF.g.re
    have hH : GoalOK s3 (ofSure (lazyReg s.g.re)) := GoalOK.reg (by omega)
    have hT : GoalOK s3 (ofSure (lazyReg s0.g.re)) := GoalOK.reg (by omega)
    have hsa : SoftApart s3 (ofSure (lazyReg s.g.re) : Lazy LS).ents (ofSure (lazyReg s0.g.re) : Lazy LS).ents :=
      fun e he => by cases he
    have hap : ApartT (ofSure (lazyReg s.g.re) : Lazy LS) (ofSure (lazyReg s0.g.re)) :=
      ⟨fun e he => (by cases he), fun x hx hx' => (by
        rw [lazRegs_reg] at hx hx'
        have a : x = s.g.re := by simpa using hx
        have b : x = s0.g.re := by simpa using hx'
        omega)⟩
    refine (cons_core hp hq hhp hhq region (jmp0 o) hf3 hH hT hto hsa hap).mono fun r s5 C => ?_
    refine ⟨C.toRun (k01.keepsM.keepsF.trans kF) (fun l p' hp' => hret3 l p' (by rw [k01.sofp]; exact hp'))
      rfl rfl fun x hx => ?_, (C.ent.mono (k01.keepsM.keepsF.trans kF).g.keep.bo).ent⟩
    rcases hx with hx | hx
    · rw [lazRegs_reg] at hx
      have a : x = s.g.re := by simpa using hx
      omega
    · rw [lazRegs_reg] at hx
      have a : x = s0.g.re := by simpa using hx
      omega

/-- **`[%5 p q]`**. -/
theorem runKeeps_n5 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsR env mine R p) (hq : RunKeepsR env mine R q) : StepKeeps env snd mine lay R (Nomm.n5 p q) :=
  (runKeepsE_n5 (snd := snd) hp hq).toR

/-! ## The cases that end with a sub-run, with (ENT) -/

/-- `emitS_ret` at a state with (TERM): the new label is no target behind the `+emit`. -/
theorem emitS_retH (b : Blob) (s : GenSf TM) (hf : FinB s.g b) (ht : TermOK s.g) :
    Ret (Comp.liftS (emit b) : CMS TM Nat) s (fun o s' => (o = s.g.bo ∧ KeepsL s s' ∧ Blk s'.g s.g.bo ∧
      s'.g.re = s.g.re ∧ s'.g.bo = s.g.bo + 1) ∧ ¬ Tgt s'.g.blocks s.g.bo) :=
  (emitS_ret b s hf).of_law fun _ _ e => emitS_head e ht hf

theorem goalTh_next {laz : Lazy LS} {th : Jmp} {t : Nat} (h : t ∈ goalTh (CGoalL.next laz th)) : t = th.there := by
  simpa [goalTh] using h

/-- `run_reg` with (ENT): the block the goal jumps to is new and no target in front of the sub-run. -/
theorem run_regE {env : CallEnv} {R : RunFn} {p : Nomm} (hp : RunKeepsE env mine R p)
    (hhp : Hinted env.cod p) (region : List Nat) {s s1 : GenSf TM} {goal : CGoalL LS}
    {r : Nat} {th : Jmp} (hf : Fresh s) (hf1 : Fresh s1) (k : KeepsF s s1) (hret : Retire s s1 (goalEnts goal))
    (hge : s.g.re ≤ r) (hlt : r < s1.g.re) (ht : ThOK s1 th) (hbo : s.g.bo ≤ th.there)
    (hhd : ¬ Tgt s1.g.blocks th.there) :
    Ret (R p (CGoalL.next (ofSure (lazyReg r)) th) region) s1
      (fun x s' => RunPost s goal x s' ∧ EntG s goal x s') :=
  (hp hhp _ region s1 hf1 (GoalPre.next (GoalOK.reg hlt) ht) (fun e => nomatch e)).mono fun x s' P =>
    ⟨P.1.seq hf k hret (fun e he => (by cases he)) (fun e he => (by cases he)) (fun e he => (by cases he))
      fun y hy => by
        have hy' : y ∈ lazRegs (ofSure (lazyReg r) : Lazy LS) := hy
        rw [lazRegs_reg] at hy'
        have : y = r := by simpa using hy'
        exact Or.inl (by omega),
     P.2.seq k.g.keep.bo (fun t ht' => by rw [goalTh_next ht']; exact Or.inl hbo)
      (fun t ht' _ => by rw [goalTh_next ht']; exact hhd)⟩

/-- **`[%7 p q]`** with (ENT): the block that `q` hands back is the block the goal of `p` jumps to. -/
theorem runKeepsE_n7 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p q : Nomm}
    (hp : RunKeepsE env mine R p) (hq : RunKeepsE env mine R q) : StepKeepsE env snd mine lay R (Nomm.n7 p q) := by
  intro hh goal region s hf h0 hd
  obtain ⟨-, hhp, hhq⟩ := hh
  simp only [stepS]
  refine Ret.bind (hq hhq goal region s hf h0 hd) fun nex s1 P1 => ?_
  refine (hp hhp nex.goal region s1 P1.1.fresh (GoalPre.next P1.1.need P1.1.th) (fun e => nomatch e)).mono fun r s2 P2 => ?_
  exact ⟨P2.1.seq hf P1.1.keeps P1.1.retire P1.1.origin P1.1.originW P1.1.need.old
      (fun x hx => P1.1.regOrigin x hx),
    P2.2.seq P1.1.keeps.g.keep.bo (fun t ht => by rw [goalTh_next ht]; exact P1.2.1)
      (fun t ht => by rw [goalTh_next ht]; exact P1.2.2)⟩

/-- **`[%3 p]`** with (ENT). -/
theorem runKeepsE_n3 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p : Nomm}
    (hp : RunKeepsE env mine R p) : StepKeepsE env snd mine lay R (Nomm.n3 p) := by
  intro hh goal region s hf h0 hd
  have hhp : Hinted env.cod p := hh
  simp only [stepS]
  cases goal with
  | next laz th =>
    dsimp only
    by_cases hne : noneEquivalentL laz = true
    · rw [ite_eq_left hne]; exact hp hhp _ region s hf h0 (fun e => nomatch e)
    · rw [ite_eq_right hne]
      refine Ret.bind (collapseLazyAtomLS_keeps (nex := ⟨laz, th⟩) hf h0.1 h0.2) fun a s1 hc => ?_
      obtain ⟨km, hsame, hsome, hblk⟩ := hc
      obtain ⟨r, o, rfl⟩ := hsome (by simpa using hne)
      dsimp only
      refine Ret.bind (Ret.liftLG (forl_retB r o s1.g (hblk r o rfl))) fun x s2 hk2 => ?_
      obtain ⟨k2, hz2, ho2⟩ := hk2
      obtain ⟨z, o'⟩ := x
      dsimp only
      refine Ret.bind (reS_ret s2) fun r' s3 h => ?_
      obtain ⟨rfl, k3, hre3, hbo3⟩ := h
      refine Ret.bind (emitS_retH _ s3 (FinB.clq (hz2.keep k3.g.keep) rfl (ho2.keep k3.g.keep) rfl)
        (hf.keepM (km.trans (k2.trans k3).keepsM)).term) fun oc s4 h4 => ?_
      obtain ⟨⟨rfl, k4, hb4, hre4, hbo4⟩, hd4⟩ := h4
      have kl : KeepsL s1 s4 := (k2.trans k3).trans k4
      have hre : s.g.re ≤ s2.g.re := Nat.le_trans km.g.re k2.g.re
      exact run_regE hp hhp region hf (hf.keepM (km.trans kl.keepsM)) (km.keepsF.trans kl.keepsM.keepsF)
        ((Retire.of_same hsame).thenL kl) hre (by omega)
        (ThOK.fresh (hf.keepM (km.trans (k2.trans k3).keepsM)) k4 hb4 (by omega))
        (km.keepsF.trans (k2.trans k3).keepsM.keepsF).g.keep.bo hd4
  | pick z o =>
    refine Ret.bind (reS_ret s) fun r s0 h => ?_
    obtain ⟨rfl, k0, hre0, hbo0⟩ := h
    refine Ret.bind (emitS_retH _ s0 (GoalB.clq (h0.goalB.keep k0.g.keep)) (hf.keepM k0.keepsM).term)
      fun oc s1 h1 => ?_
    obtain ⟨⟨rfl, k1, hb1, hre1, hbo1⟩, hd1'⟩ := h1
    have kl : KeepsL s s1 := k0.trans k1
    exact run_regE hp hhp region hf (hf.keepM kl.keepsM) kl.keepsM.keepsF (Retire.ofL kl _) (Nat.le_refl _)
      (by omega) (ThOK.fresh (hf.keepM k0.keepsM) k1 hb1 (by omega)) k0.g.keep.bo hd1' 
  | done =>
    obtain rfl : mine = Rets.one := hd rfl
    refine Ret.bind (Ret.liftLG (doneBlocks_retB s.g)) fun x s' hk' => ?_
    obtain ⟨k', hd0, hd1⟩ := hk'
    obtain ⟨o0, o1⟩ := x
    dsimp only
    refine Ret.bind (reS_ret s') fun r s0 h => ?_
    obtain ⟨rfl, k0, hre0, hbo0⟩ := h
    refine Ret.bind (emitS_retH _ s0 (FinB.clq (hd0.keep k0.g.keep) rfl (hd1.keep k0.g.keep) rfl)
      (hf.keepM (k'.trans k0).keepsM).term) fun oc s1 h1 => ?_
    obtain ⟨⟨rfl, k1, hb1, hre1, hbo1⟩, hd1'⟩ := h1
    have kl : KeepsL s s1 := (k'.trans k0).trans k1
    exact run_regE hp hhp region hf (hf.keepM kl.keepsM) kl.keepsM.keepsF (Retire.ofL kl _) k'.g.re
      (by omega) (ThOK.fresh (hf.keepM (k'.trans k0).keepsM) k1 hb1 (by omega)) (k'.trans k0).g.keep.bo hd1' 

/-- **`[%4 p]`** with (ENT). -/
theorem runKeepsE_n4 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} {p : Nomm}
    (hp : RunKeepsE env mine R p) : StepKeepsE env snd mine lay R (Nomm.n4 p) := by
  intro hh goal region s hf h0 hd
  have hhp : Hinted env.cod p := hh
  simp only [stepS]
  cases goal with
  | done =>
    obtain rfl : mine = Rets.one := hd rfl
    refine Ret.bind (reS_ret s) fun pro s0 h => ?_
    obtain ⟨rfl, k0, hre0, hbo0⟩ := h
    refine Ret.bind (reS_ret s0) fun arg s1 h => ?_
    obtain ⟨rfl, k1, hre1, hbo1⟩ := h
    refine Ret.bind (emitS_retH _ s1 (FinB.leaf rfl rfl) (hf.keepM (k0.trans k1).keepsM).term) fun o s2 h => ?_
    obtain ⟨⟨rfl, k2, hb2, hre2, hbo2⟩, hd2⟩ := h
    have kl : KeepsL s s2 := (k0.trans k1).trans k2
    exact run_regE hp hhp region hf (hf.keepM kl.keepsM) kl.keepsM.keepsF (Retire.ofL kl _) (by omega)
      (by omega) (ThOK.fresh (hf.keepM (k0.trans k1).keepsM) k2 hb2 (by omega)) (k0.trans k1).g.keep.bo hd2
  | pick z o =>
    refine Ret.bind (reS_ret s) fun pro s0 h => ?_
    obtain ⟨rfl, k0, hre0, hbo0⟩ := h
    refine Ret.bind (reS_ret s0) fun arg s1 h => ?_
    obtain ⟨rfl, k1, hre1, hbo1⟩ := h
    refine Ret.bind (emitS_retH _ s1 (GoalB.brn (h0.goalB.keep (k0.trans k1).g.keep))
      (hf.keepM (k0.trans k1).keepsM).term) fun o' s2 h => ?_
    obtain ⟨⟨rfl, k2, hb2, hre2, hbo2⟩, hd2⟩ := h
    have kl : KeepsL s s2 := (k0.trans k1).trans k2
    exact run_regE hp hhp region hf (hf.keepM kl.keepsM) kl.keepsM.keepsF (Retire.ofL kl _) (by omega)
      (by omega) (ThOK.fresh (hf.keepM (k0.trans k1).keepsM) k2 hb2 (by omega)) (k0.trans k1).g.keep.bo hd2
  | next laz th =>
    refine Ret.bind (collapseLazyAtomLS_keeps (nex := ⟨laz, th⟩) hf h0.1 h0.2) fun a s1 hc => ?_
    obtain ⟨km, hsame, -, hblk⟩ := hc
    refine Ret.bind (P := fun x s2 => KeepsL s1 s2 ∧ Blk s2.g x.2) ?_ fun x s2 hk2 => ?_
    · cases a with
      | some x => exact Ret.pure ⟨KeepsL.refl s1, hblk x.1 x.2 rfl⟩
      | none =>
        refine Ret.bind (reS_ret s1) fun r s2 h => ?_
        rw [ite_eq_left h0.2.args]
        exact Ret.pure ⟨h.2.1, ((h0.2.keepF km.keepsF).blk).keep h.2.1.g.keep⟩
    · obtain ⟨k2, hbx⟩ := hk2
      obtain ⟨pro, th'⟩ := x
      dsimp only
      refine Ret.bind (reS_ret s2) fun arg s3 h => ?_
      obtain ⟨rfl, k3, hre3, hbo3⟩ := h
      refine Ret.bind (emitS_retH _ s3 (FinB.hop0 (hbx.keep k3.g.keep))
        (hf.keepM (km.trans (k2.trans k3).keepsM)).term) fun o s4 h => ?_
      obtain ⟨⟨rfl, k4, hb4, hre4, hbo4⟩, hd4⟩ := h
      have kl : KeepsL s1 s4 := (k2.trans k3).trans k4
      have hre : s.g.re ≤ s2.g.re := Nat.le_trans km.g.re k2.g.re
      exact run_regE hp hhp region hf (hf.keepM (km.trans kl.keepsM)) (km.keepsF.trans kl.keepsM.keepsF)
        ((Retire.of_same hsame).thenL kl) hre (by omega)
        (ThOK.fresh (hf.keepM (km.trans (k2.trans k3).keepsM)) k4 hb4 (by omega))
        (km.keepsF.trans (k2.trans k3).keepsM.keepsF).g.keep.bo hd4

end Formalization.SkaModel.Total

import lemmas.Run.RunLeap

/-! # The law of `[%6 p q r]` from the laws of `p`, `q` and `r` (track RN1, 2026-12-13)

`Law run env code nm`: what the induction over `+run` carries for the nomm `nm` compiled by `run`: (RUN) toward
goals without a need (`RunLawG`) and toward goals with a need (`RunLawNG`), the static law (`StatLaw`), and that
the need handed back is tidy when the goal's need is (`TidyRun`).  All for final states with no soft call open.

**`law_six`**, **`law_six_H`**: `Law p → Law q → Law r → Law [%6 p q r]`, at `mono` `|` (`runLCS2`) and at `mono`
`&` (`runH`).  No other premise.

1. `withSoft_cases`, `bind_mk`; the need handed back by the last steps is tidy (`lazyShut_tidy`, `sixLast_tidy`,
   their `S` forms), the need of `+sect` (`sect_need`).
2. `TidyRun`, and the needs along the three paths that call the runs: `SixSteps.tidy` (a goal without a need),
   `SixNSteps.tidy` (the goal `%next` without lazy needs), `SixFSteps.tidy` (the path of `+fork`).
3. `StepLaw`: `SoftN`, `TidyN` and `LawS` of a step.  **`sixNextLCS_law`**, **`sixNextLC_law`**: the dispatcher
   between the four paths (Hoon lines 4186 to 4285; the models `sixNextLCS` and `sixNextLC`), by induction on the
   fuel: `leap_then` (the path of `+leap`, with the dispatcher of less fuel as the inner step), `six_next_kerf`
   (the path of `+kerf`, the same), `six_next_fork`, `six_next_simple`.
4. `Law`, `law_six`, `law_six_H`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Steps -/

/-- A test of `soft.gen` between two steps. -/
theorem withSoft_cases {α : Type} (c : (Nat → Bool) → Bool) {X Y : CMS TM α} {s : GenSf TM} {a : α × GenSf TM}
    (h : (Comp.withSoft fun sf => if c sf then X else Y) s = some a) :
    (c s.isSoft = true ∧ X s = some a) ∨ (c s.isSoft = false ∧ Y s = some a) := by
  have h' : (if c s.isSoft = true then X else Y) s = some a := h
  by_cases hc : c s.isSoft = true
  · rw [if_pos hc] at h'; exact Or.inl ⟨hc, h'⟩
  · rw [if_neg hc] at h'; exact Or.inr ⟨by simpa using hc, h'⟩

/-- Two steps that answer, as one. -/
theorem bind_mk {α β : Type} {x : CMS TM α} {f : α → CMS TM β} {s s' : GenSf TM} {a : α} {r : β × GenSf TM}
    (h1 : x s = some (a, s')) (h2 : f a s' = some r) : (x >>= f) s = some r := by
  simp only [bind, StateT.bind]
  rw [h1]; exact h2

theorem lazyShut_tidy {o : Nat} {laz laz' : Lazy LS} {g g' : Gen TM} (h : lazyShut o laz g = some (laz', g'))
    (T : Tidy laz) : Tidy laz' := by
  unfold lazyShut at h
  split at h
  · obtain ⟨rfl, _⟩ := pureC_some h; exact T
  · obtain ⟨x, g1, _, h⟩ := bindC_some h
    obtain ⟨rfl, _⟩ := pureC_some h
    exact tidy_ofSure (by simp [NoPNN])

theorem lazyShutS_tidy {o : Nat} {laz laz' : Lazy LS} {s s' : GenSf TM} (h : lazyShutS o laz s = some (laz', s'))
    (T : Tidy laz) : Tidy laz' := by
  unfold lazyShutS at h
  rcases withSoft_cases (fun sf => !(lazyBig (softLess sf laz))) h with ⟨_, h⟩ | ⟨_, h⟩
  · have h' : some (laz, s) = some (laz', s') := h
    cases h'; exact T
  · obtain ⟨x, s1, _, h⟩ := bind_some h
    have h' : some (ofSure (⟨Need.this x, HoonSet.empty⟩ : Sure LS), s1) = some (laz', s') := h
    cases h'
    exact tidy_ofSure (by simp [NoPNN])

/-- The last step of the case hands back a tidy need. -/
theorem sixLast_tidy {first : NextL LS} {lazy : Lazy LS} {g g' : Gen TM} {nex : NextL LS}
    (h : sixLast first lazy g = some (nex, g')) (T1 : Tidy first.laz) (T2 : Tidy lazy) : Tidy nex.laz := by
  unfold sixLast at h
  split at h
  · exact copyL_tidy h T1 T2
  · obtain ⟨o, g1, _, h⟩ := bindC_some h
    obtain ⟨lazy', g2, hs, h⟩ := bindC_some h
    exact copyL_tidy h T1 (lazyShut_tidy hs T2)

theorem sixLastS_tidy {first : NextL LS} {lazy : Lazy LS} {s s' : GenSf TM} {nex : NextL LS}
    (h : sixLastS first lazy s = some (nex, s')) (T1 : Tidy first.laz) (T2 : Tidy lazy) : Tidy nex.laz := by
  unfold sixLastS at h
  rcases withSoft_cases (fun sf => !(lazyBig (softLess sf lazy))) h with ⟨_, h⟩ | ⟨_, h⟩
  · exact copyL_tidy (liftS_soft h).2 T1 T2
  · obtain ⟨o, s1, _, h⟩ := bind_some h
    obtain ⟨lazy', s2, hs, h⟩ := bind_some h
    exact copyL_tidy (liftS_soft h).2 T1 (lazyShutS_tidy hs T2)

/-- The need that `+sect` hands back: one fork, the needs of the two branches. -/
theorem sect_need {nex0 nex1 : NextL LS} {o0e o1e rid : Nat} {region : List Nat} {cB cW : TM (Nat × List Nat)}
    {g g' : Gen TM} {res : Lazy LS × Nat × Nat}
    (h : sect nex0 nex1 o0e o1e (rid :: region) cB cW g = some (res, g')) :
    ∃ a b, res.1 = mk Sure.bunt [((a, nex0.laz), (b, nex1.laz))] [] := by
  simp only [sect] at h
  obtain ⟨o0b, g1, _, h⟩ := bindC_some h
  obtain ⟨o1b, g2, _, h⟩ := bindC_some h
  obtain ⟨u3, g3, _, h⟩ := bindC_some h
  obtain ⟨u4, g4, _, h⟩ := bindC_some h
  obtain ⟨gg, g5, _, h⟩ := bindC_some h
  have tail : ∀ {g6 : Gen TM}, (if nex0.th.args ≠ [] then fun _ => none else
      if nex1.th.args ≠ [] then fun _ => none else
      (pure (mk Sure.bunt [((o0b, nex0.laz), (o1b, nex1.laz))] [], o0b, o1b) : CM TM (Lazy LS × Nat × Nat))) g6 =
        some (res, g') → ∃ a b, res.1 = mk Sure.bunt [((a, nex0.laz), (b, nex1.laz))] [] := by
    intro g6 h
    by_cases ha0 : nex0.th.args ≠ []
    · rw [if_pos ha0] at h; cases h
    rw [if_neg ha0] at h
    by_cases ha1 : nex1.th.args ≠ []
    · rw [if_pos ha1] at h; cases h
    rw [if_neg ha1] at h
    obtain ⟨hr, _⟩ := pureC_some h
    exact ⟨o0b, o1b, by rw [← hr]⟩
  by_cases hd : gg.drop = true
  · rw [if_pos hd] at h; exact tail h
  · rw [if_neg hd] at h
    obtain ⟨u6, g6, _, h⟩ := bindC_some h
    exact tail h

/-! ## 2. Tidy needs along the paths -/

/-- The run hands back a tidy need when the needs of the goal are tidy. -/
def TidyRun (run : CGoalL LS → List Nat → CMS TM (NextL LS)) : Prop :=
  ∀ (goal : CGoalL LS) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run goal region sa = some (nex, sb) → (∀ l ∈ goalNeeds goal, Tidy l) → Tidy nex.laz

theorem SixSteps.tidy {cod : Bell → Option Bool} {rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)} {p : Nomm}
    {goal : CGoalL LS} {region : List Nat} {s0 : GenSf TM} {nex1 : NextL LS} {s1 : GenSf TM} {nex0 : NextL LS}
    {s2 s5 : GenSf TM} {yes nuh : Nat} {lazy : Lazy LS} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixSteps cod rp rq rr p goal region s0 nex1 s1 nex0 s2 s5 yes nuh lazy nexCond s6)
    (Tp : TidyRun rp) (Tq : TidyRun rq) (Tr : TidyRun rr) (hg : ∀ l ∈ goalNeeds goal, Tidy l) :
    Tidy nexCond.laz ∧ Tidy lazy :=
  ⟨Tp _ _ _ _ _ st.hc (fun l hl => by simp [goalNeeds] at hl),
    pastFork_tidy st.hl (tidy_sect yes nuh (Tq _ _ _ _ _ st.h0 hg) (Tr _ _ _ _ _ st.h1 hg))⟩

theorem SixNSteps.tidy {cod : Bell → Option Bool} {rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)} {p : Nomm}
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {s0 : GenSf TM} {o0 o1 : Nat} {sur0 sur1 : Sure LS} {rid : Nat}
    {sF : GenSf TM} {nex1 : NextL LS} {s2 : GenSf TM} {nex0 : NextL LS} {s3 : GenSf TM}
    {res : Lazy LS × Nat × Nat} {s5 : GenSf TM} {lazy : Lazy LS} {nexCond : NextL LS} {s6 : GenSf TM}
    (st : SixNSteps cod rp rq rr p laz th region s0 o0 o1 sur0 sur1 rid sF nex1 s2 nex0 s3 res s5 lazy nexCond s6)
    (Tp : TidyRun rp) (Tq : TidyRun rq) (Tr : TidyRun rr) (T : Tidy laz) : Tidy nexCond.laz ∧ Tidy lazy := by
  obtain ⟨hf, h1, h0, hsect, hl, hc⟩ := st
  obtain ⟨sa, sb, sc, e1, e2, e3, e4⟩ := hf
  obtain ⟨n0, n1, rfl, rfl, sh0, sh1, _⟩ := forkSure_bo (liftS_soft e3).2
  have T1 := Tr _ _ _ _ _ h1 (fun l hl => by
    rw [List.mem_singleton.1 hl]; exact tidy_ofSure (sh1.noPNN T.2.1))
  have T0 := Tq _ _ _ _ _ h0 (fun l hl => by
    rw [List.mem_singleton.1 hl]; exact tidy_ofSure (sh0.noPNN T.2.1))
  obtain ⟨a, b, hres⟩ := sect_need (liftS_soft hsect).2
  exact ⟨Tp _ _ _ _ _ hc (fun l hl => by simp [goalNeeds] at hl),
    pastFork_tidy hl (by rw [hres]; exact tidy_sect a b T0 T1)⟩

theorem SixFSteps.tidy {cod : Bell → Option Bool} {rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)} {p : Nomm}
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {s : GenSf TM} {g0 g1 : NextL LS} {gF : Gen TM}
    {nex1 : NextL LS} {sR : GenSf TM} {nex0 : NextL LS} {sQ : GenSf TM} {res : Lazy LS × Nat × Nat}
    {sS : GenSf TM} {lazy : Lazy LS} {o : Nat} {s5 : GenSf TM}
    (st : SixFSteps cod rq rr p laz th region s g0 g1 gF nex1 sR nex0 sQ res sS lazy o s5)
    (Tq : TidyRun rq) (Tr : TidyRun rr) (T : Tidy laz) : Tidy lazy := by
  obtain ⟨hf, h1, h0, hsect, hl, he⟩ := st
  obtain ⟨k0, k1, hn⟩ := forkL_tidy hf
  have hN := hn T.2
  have T1 := Tr _ _ _ _ _ h1 (fun l hl => by rw [List.mem_singleton.1 hl]; exact ⟨k1, hN.2⟩)
  have T0 := Tq _ _ _ _ _ h0 (fun l hl => by rw [List.mem_singleton.1 hl]; exact ⟨k0, hN.1⟩)
  obtain ⟨a, b, hres⟩ := sect_need (liftS_soft hsect).2
  exact pastFork_tidy hl (by rw [hres]; exact tidy_sect a b T0 T1)

/-! ## 3. The dispatcher -/

/-- What the case proves of a step toward goals with a need: it closes no soft call, keeps tidy needs, and has
(RUN) and the static law (`LawS`). -/
def StepLaw (X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (nm : Nomm) : Prop :=
  SoftN X ∧ TidyN X ∧ LawS X env code nm

theorem stepLaw_of {X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm}
    (h : ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
      X laz th region sa = some (nex, sb) →
      (softFree sb = true → softFree sa = true) ∧ (Tidy laz → Tidy nex.laz) ∧
      (softFree sb = true → StOK sa → GoalN sa laz th → StatPre sa (CGoalL.next laz th) region →
        (PostN sa sb laz th region nex ∧ RunEqN env code nm laz th sa sb nex) ∧
          Struct sa.g sb.g [laz] (· = th.there) region nex ∧ StatOK sb.g ∧ sa.g.bo ≤ nex.th.there)) :
    StepLaw X env code nm :=
  ⟨fun laz th region sa sb nex hx => (h laz th region sa sb nex hx).1,
    fun laz th region sa sb nex hx => (h laz th region sa sb nex hx).2.1,
    fun laz th region sa sb nex hx => (h laz th region sa sb nex hx).2.2⟩

set_option maxHeartbeats 800000 in
/-- **The case `[%6 p q r]` toward `[%next laz th]`, `mono` `|`** (the model `sixNextLCS`, Hoon lines 4186 to
4285), for every fuel: from (RUN), the static law and the tidy law of the three runs, the step closes no soft
call, keeps tidy needs, and has (RUN) and the static law.  By induction on the fuel: the paths of `+leap` and of
`+kerf` call the case again. -/
theorem sixNextLCS_law (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawG rp env code p)
    (hpn : RunLawNG rp env code p) (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r)
    (Sp : StatLaw rp) (Sq : StatLaw rq) (Sr : StatLaw rr) (Tp : TidyRun rp) (Tq : TidyRun rq)
    (Tr : TidyRun rr) :
    ∀ fuel, StepLaw (sixNextLCS env.cod snd rp rq rr p q r fuel) env code (Nomm.n6 p q r)
  | 0 => stepLaw_of fun laz th region sa sb nex h => by rw [sixNextLCS] at h; cases h
  | fuel + 1 => by
    have IH := sixNextLCS_law env snd code rp rq rr p q r hp hpn hq hr Sp Sq Sr Tp Tq Tr fuel
    refine stepLaw_of fun laz th region sa sb nex h => ?_
    rw [sixNextLCS] at h
    rcases withSoft_cases (fun sf => softIn sf laz) h with ⟨_, h⟩ | ⟨_, h⟩
    · -- the rule of `$soft-call`: `+kerf`, and the case again on the register
      have hk := h
      obtain ⟨⟨out, pro⟩, s1, hk1, h2⟩ := bind_some h
      exact ⟨fun hsf => ((twin_kerf ⟨laz, th⟩).toLift hk1 (IH.1 _ _ _ _ _ _ h2 hsf)).1,
        fun _ => IH.2.1 _ _ _ _ _ _ h2 (tidy_ofSure (by simp [NoPNN])),
        fun hsf hok hG hpre => six_next_kerf (IH.2.2.lawN IH.1) IH.2.2.statN laz th region
          (twin_kerf ⟨laz, th⟩) sa sb nex hk hsf hok hG hpre⟩
    rcases hl : leap laz q r with _ | _ | ⟨rest, bys⟩
    · simp only [hl] at h; cases h
    · simp only [hl] at h
      by_cases hne : (!(noneEquivalentL (mk Sure.bunt laz.fork laz.bond))) = true
      · rw [if_pos hne] at h
        rcases withSoft_cases (fun sf => (whole q && whole r) || thisOnly laz || lazyBig (softLess sf laz) ||
            softFork sf (unsoundQR snd q r) laz) h with ⟨_, h⟩ | ⟨_, h⟩
        · -- the path of `+kerf`
          have hk := h
          obtain ⟨⟨out, pro⟩, s1, hk1, h2⟩ := bind_some h
          exact ⟨fun hsf => ((twin_kerf ⟨laz, th⟩).toLift hk1 (IH.1 _ _ _ _ _ _ h2 hsf)).1,
            fun _ => IH.2.1 _ _ _ _ _ _ h2 (tidy_ofSure (by simp [NoPNN])),
            fun hsf hok hG hpre => six_next_kerf (IH.2.2.lawN IH.1) IH.2.2.statN laz th region
              (twin_kerf ⟨laz, th⟩) sa sb nex hk hsf hok hG hpre⟩
        · -- the path of `+fork`
          obtain ⟨g0, g1, gF, nex1, sR, nex0, sQ, res, sS, lazy, o, s5, lazy', s5', nexCond, s6, st, hshut, hc,
            hlast⟩ := sixF_steps env.cod rp rq rr p laz th region sa sb nex h
          refine ⟨fun hsf => ?_, fun T => ?_, fun hsf hok hG hpre =>
            six_next_fork env code rp rq rr p q r hpn hq hr Sp Sq Sr laz th region sa sb nex h hsf hok hG hpre⟩
          · have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf
            have hsf5' : softFree s5' = true := (hpn _ _ _ s5' s6 nexCond hc).1 hsf6
            exact (sixF_soft hpn hq hr st ((twin_lazyShut o lazy).toLift hshut hsf5').2 hc hlast
              hsf).2.2.2.2.2.2.2
          · exact copyL_tidy (liftS_soft hlast).2
              (Tp _ _ _ _ _ hc (fun l hl' => by
                rw [List.mem_singleton.1 hl']; exact tidy_ofSure (by simp [NoPNN])))
              (lazyShutS_tidy hshut (st.tidy Tq Tr T))
      · -- the goal has no lazy need that asks
        rw [if_neg hne] at h
        have hnone : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true := by simpa using hne
        obtain ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, res, s5, lazy, nexCond, s6, st, hb⟩ :=
          sixN_steps env.cod rp rq rr p laz th region sa sb nex h
        refine ⟨six_next_simple_soft env code rp rq rr p q r hp hq hr laz th region sa sb nex h, fun T => ?_,
          fun hsf hok hG hpre => six_next_simple env code rp rq rr p q r hp hq hr Sp Sq Sr laz th region hnone
            sa sb nex h hsf hok hG hpre⟩
        obtain ⟨Tc, Tl⟩ := st.tidy Tp Tq Tr T
        exact sixLastS_tidy hb Tc Tl
    · simp only [hl] at h
      exact leap_then IH.1 IH.2.1 IH.2.2 laz th region hl sa sb nex h

set_option maxHeartbeats 800000 in
/-- **The same at `mono` `&`** (the model `sixNextLC`, every step on the code alone). -/
theorem sixNextLC_law (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)) (p q r : Nomm)
    (hp : RunLawG (fun g rg => liftS (rp g rg)) env code p)
    (hpn : RunLawNG (fun g rg => liftS (rp g rg)) env code p)
    (hq : RunLawNG (fun g rg => liftS (rq g rg)) env code q)
    (hr : RunLawNG (fun g rg => liftS (rr g rg)) env code r) (Sp : StatLaw (fun g rg => liftS (rp g rg)))
    (Sq : StatLaw (fun g rg => liftS (rq g rg))) (Sr : StatLaw (fun g rg => liftS (rr g rg)))
    (Tp : TidyRun (fun g rg => liftS (rp g rg))) (Tq : TidyRun (fun g rg => liftS (rq g rg)))
    (Tr : TidyRun (fun g rg => liftS (rr g rg))) :
    ∀ fuel, StepLaw (fun laz th region => liftS (sixNextLC env.cod rp rq rr p q r fuel laz th region)) env code
      (Nomm.n6 p q r)
  | 0 => stepLaw_of fun laz th region sa sb nex h => by
    have h' : liftS (sixNextLC env.cod rp rq rr p q r 0 laz th region) sa = some (nex, sb) := h
    rw [sixNextLC] at h'; simp [liftS] at h'
  | fuel + 1 => by
    have IH := sixNextLC_law env code rp rq rr p q r hp hpn hq hr Sp Sq Sr Tp Tq Tr fuel
    refine stepLaw_of fun laz th region sa sb nex h => ?_
    have h : liftS (sixNextLC env.cod rp rq rr p q r (fuel + 1) laz th region) sa = some (nex, sb) := h
    rw [sixNextLC] at h
    split at h
    · simp [liftS] at h
    · rename_i rest bys hl
      rw [liftS_bind] at h
      exact leap_then IH.1 IH.2.1 IH.2.2 laz th region hl sa sb nex h
    · rename_i hl
      by_cases hne : (!(noneEquivalentL (mk Sure.bunt laz.fork laz.bond))) = true
      · rw [if_pos hne] at h
        by_cases hk0 : ((whole q && whole r) || thisOnly laz || lazyBig (softLess noSoft laz) ||
            softFork noSoft (fun _ => false) laz) = true
        · -- the path of `+kerf`
          rw [if_pos hk0, liftS_bind] at h
          obtain ⟨⟨out, pro⟩, s1, hk1, h2⟩ := bind_some h
          have hk : (do let (out, pro) ← liftS (kerf ⟨laz, th⟩)
                        liftS (sixNextLC env.cod rp rq rr p q r fuel (ofSure ⟨Need.this pro, HoonSet.empty⟩)
                          (jmp0 out) region) : CMS TM (NextL LS)) sa = some (nex, sb) := bind_mk hk1 h2
          exact ⟨fun hsf => ((Twin.lift (kerf ⟨laz, th⟩)).toLift hk1 (IH.1 _ _ _ _ _ _ h2 hsf)).1,
            fun _ => IH.2.1 _ _ _ _ _ _ h2 (tidy_ofSure (by simp [NoPNN])),
            fun hsf hok hG hpre => six_next_kerf (IH.2.2.lawN IH.1) IH.2.2.statN laz th region
              (Twin.lift (kerf ⟨laz, th⟩)) sa sb nex hk hsf hok hG hpre⟩
        · -- the path of `+fork`
          rw [if_neg hk0] at h
          obtain ⟨g0, g1, gF, nex1, sR, nex0, sQ, res, sS, lazy, o, s5, lazy', s5', nexCond, s6, st, hshut, hc,
            hlast⟩ := sixF_steps_H env.cod rp rq rr p laz th region sa sb nex h
          refine ⟨fun hsf => (sixF_soft hpn hq hr st hshut hc hlast hsf).2.2.2.2.2.2.2, fun T => ?_,
            fun hsf hok hG hpre =>
              six_next_fork_H env code rp rq rr p q r hpn hq hr Sp Sq Sr laz th region sa sb nex h hsf hok hG
                hpre⟩
          exact copyL_tidy (liftS_soft hlast).2
            (Tp _ _ _ _ _ hc (fun l hl' => by
              rw [List.mem_singleton.1 hl']; exact tidy_ofSure (by simp [NoPNN])))
            (lazyShut_tidy (liftS_soft hshut).2 (st.tidy Tq Tr T))
      · -- the goal has no lazy need that asks
        rw [if_neg hne] at h
        have hnone : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true := by simpa using hne
        obtain ⟨o0, o1, sur0, sur1, rid, sF, nex1, s2, nex0, s3, res, s5, lazy, nexCond, s6, st, hb⟩ :=
          sixN_steps_H env.cod rp rq rr p laz th region sa sb nex h
        refine ⟨six_next_simple_soft_H env code rp rq rr p q r hp hq hr laz th region sa sb nex h, fun T => ?_,
          fun hsf hok hG hpre => six_next_simple_H env code rp rq rr p q r hp hq hr Sp Sq Sr laz th region hnone
            sa sb nex h hsf hok hG hpre⟩
        obtain ⟨Tc, Tl⟩ := st.tidy Tp Tq Tr T
        exact sixLast_tidy (liftS_soft hb).2 Tc Tl

/-! ## 4. The law of a nomm, and the step of the induction at `[%6 p q r]` -/

/-- **What the induction over `+run` carries for the nomm `nm` compiled by `run`**, for final states with no
soft call open: (RUN) toward goals without a need and toward goals with a need (each with what the call hands
back, `Post` and `PostN`, and with "the call closes no soft call"), the static law, and the tidy law. -/
structure Law (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (nm : Nomm) : Prop where
  flat : RunLawG run env code nm
  next : RunLawNG run env code nm
  stat : StatLaw run
  tidy : TidyRun run

/-- The case `[%6 *]` of the model at `mono` `|` toward a goal with a need. -/
theorem runLCS2_six_next (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) :
    (runLCS2 env snd sup (Nomm.n6 p q r) (CGoalL.next laz th) region : CMS TM (NextL LS)) =
      sixNextLCS env.cod snd (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) p q r 3 laz
        th region := by
  simp only [runLCS2]

set_option maxHeartbeats 800000 in
/-- **The law of `[%6 p q r]` from the laws of `p`, `q` and `r`, `mono` `|`** (`runLCS2`). -/
theorem law_six (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (p q r : Nomm) (hp : Law (runLCS2 env snd sup p) env code p) (hq : Law (runLCS2 env snd sup q) env code q)
    (hr : Law (runLCS2 env snd sup r) env code r) :
    Law (runLCS2 env snd sup (Nomm.n6 p q r)) env code (Nomm.n6 p q r) := by
  have D := sixNextLCS_law env snd code _ _ _ p q r hp.flat hp.next hq.next hr.next hp.stat hq.stat hr.stat
    hp.tidy hq.tidy hr.tidy 3
  refine ⟨fun goal region sa sb nex h hflat => ⟨six_flat_soft env snd code sup p q r hp.flat hq.flat hr.flat
      goal region sa sb nex h hflat, fun hsf hok hg hpre =>
      (six_flat env snd code sup p q r hp.flat hq.flat hr.flat hp.stat hq.stat hr.stat goal region sa sb nex h
        hflat hsf hok (by cases goal <;> first | exact hg | cases hflat) hpre).1⟩,
    fun laz th region sa sb nex h => ?_, fun goal region sa sb nex h hsf hok hG hpre => ?_,
    fun goal region sa sb nex h hg => ?_⟩
  · rw [runLCS2_six_next] at h
    exact ⟨D.1 _ _ _ _ _ _ h, fun hsf hok hG hpre => (D.2.2 _ _ _ _ _ _ h hsf hok hG hpre).1⟩
  · by_cases hflat : Flat goal
    · exact (six_flat env snd code sup p q r hp.flat hq.flat hr.flat hp.stat hq.stat hr.stat goal region sa sb
        nex h hflat hsf hok hG hpre).2
    · cases goal with
      | next laz th =>
        rw [runLCS2_six_next] at h
        obtain ⟨_, S, hst, _⟩ := D.2.2 _ _ _ _ _ _ h hsf hok hG hpre
        exact ⟨S, hst⟩
      | done => exact (hflat trivial).elim
      | pick z o => exact (hflat trivial).elim
  · by_cases hflat : Flat goal
    · obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
        six_steps env snd sup p q r goal region sa sb nex h hflat
      obtain ⟨Tc, Tl⟩ := st.tidy hp.tidy hq.tidy hr.tidy hg
      exact sixLastS_tidy hb Tc Tl
    · cases goal with
      | next laz th =>
        rw [runLCS2_six_next] at h
        exact D.2.1 _ _ _ _ _ _ h (hg laz (List.mem_singleton.2 rfl))
      | done => exact (hflat trivial).elim
      | pick z o => exact (hflat trivial).elim

set_option maxHeartbeats 800000 in
/-- **The law of `[%6 p q r]` from the laws of `p`, `q` and `r`, `mono` `&`** (`runH`, the lifted `runLCHR`). -/
theorem law_six_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (p q r : Nomm) (hp : Law (runH env snd sup p) env code p) (hq : Law (runH env snd sup q) env code q)
    (hr : Law (runH env snd sup r) env code r) :
    Law (runH env snd sup (Nomm.n6 p q r)) env code (Nomm.n6 p q r) := by
  have D := sixNextLC_law env code (runLCHR env snd true sup p) (runLCHR env snd true sup q)
    (runLCHR env snd true sup r) p q r hp.flat hp.next hq.next hr.next hp.stat hq.stat hr.stat hp.tidy hq.tidy
    hr.tidy 3
  have hnext : ∀ {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS},
      runH env snd sup (Nomm.n6 p q r) (CGoalL.next laz th) region sa = some (nex, sb) →
      liftS (sixNextLC env.cod (runLCHR env snd true sup p) (runLCHR env snd true sup q)
        (runLCHR env snd true sup r) p q r 3 laz th region) sa = some (nex, sb) := fun h => by
    simpa only [runH, runLCHR, runLCHG, runLCX] using h
  refine ⟨fun goal region sa sb nex h hflat => ⟨six_flat_soft_H env snd code sup p q r hp.flat hq.flat hr.flat
      goal region sa sb nex h hflat, fun hsf hok hg hpre =>
      (six_flat_H env snd code sup p q r hp.flat hq.flat hr.flat hp.stat hq.stat hr.stat goal region sa sb nex h
        hflat hsf hok (by cases goal <;> first | exact hg | cases hflat) hpre).1⟩,
    fun laz th region sa sb nex h => ?_, fun goal region sa sb nex h hsf hok hG hpre => ?_,
    fun goal region sa sb nex h hg => ?_⟩
  · have h' := hnext h
    exact ⟨D.1 _ _ _ _ _ _ h', fun hsf hok hG hpre => (D.2.2 _ _ _ _ _ _ h' hsf hok hG hpre).1⟩
  · by_cases hflat : Flat goal
    · exact (six_flat_H env snd code sup p q r hp.flat hq.flat hr.flat hp.stat hq.stat hr.stat goal region sa sb
        nex h hflat hsf hok hG hpre).2
    · cases goal with
      | next laz th =>
        obtain ⟨_, S, hst, _⟩ := D.2.2 _ _ _ _ _ _ (hnext h) hsf hok hG hpre
        exact ⟨S, hst⟩
      | done => exact (hflat trivial).elim
      | pick z o => exact (hflat trivial).elim
  · by_cases hflat : Flat goal
    · obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, lazy, nexCond, s6, st, hb⟩ :=
        six_steps_H env snd sup p q r goal region sa sb nex h hflat
      obtain ⟨Tc, Tl⟩ := st.tidy hp.tidy hq.tidy hr.tidy hg
      exact sixLast_tidy (liftS_soft hb).2 Tc Tl
    · cases goal with
      | next laz th => exact D.2.1 _ _ _ _ _ _ (hnext h) (hg laz (List.mem_singleton.2 rfl))
      | done => exact (hflat trivial).elim
      | pick z o => exact (hflat trivial).elim

end Formalization.SkaModel.RunSpec

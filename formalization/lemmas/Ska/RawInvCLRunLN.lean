import lemmas.Ska.RawInvCLRunLD

/-!
# The frame and the labels of the n-ary runs with direct calls (`runLCM env false` on `PlainD`)

README Gaps 14 (b), track D (fork `kxf`).  The n-ary top run (`finishLFC`)
is `runLCM env false` (`finishLFC_eq_M`), whose `%2` is `callL` for every
`info` (`callLM_false`): a direct call goes through its `%cal` path (no memo
key, no ring, `sof` false: `+need-ord-alloc-regs`, the call block `[%jmp b
sub-v]` under `%done`, else `+simple-next`, `+kerf` and `[%cal b sub-v pro]
%hop out`; then `q` for nothing at the call block, `+past`, `p` for the
callee's need `sub-ned` at the continuation, `+copy`).

* The arms with no call: those of `frameRun_plain` (`RawInvCLFrameRun.lean`,
  `RawInvCLFrameCons.lean`), over any model of the run, at `lcModM env false`
  (`CompLCMod.lean`).
* `kxf_df_calBlock`, `kxf_frame_calPath`, `kxf_frame_callB`: the frame of
  the direct call with `mono` `|` (the drop path and the `%cal` path).
* **`frameRunF_plainD`**: every run of `runLCM env false` on `PlainD` has the
  frame, with no precondition.
* `kxf_htl_calPath`, `kxf_htl_callB`: **`labRunF_plainD`**, `LabUniq` and
  `Fresh` at run level (`labRunMb` of `RawInvCLRunLD.lean` at `mono` false).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The direct call with `mono` `|` -/

/-- **The call block** (`callBlockL`: a `%jmp`, or `callOp` after `+simple-next` and `+kerf`)
writes only fresh registers and the goal's. -/
theorem kxf_df_calBlock {Q : Nat → Prop} {b : Bell} {key : Option Noun} {v : List Nat} {goal : CGoalL S}
    {g g' : Comp.Gen Map} {cb : Nat} (hQ : ∀ y, g.re ≤ y → Q y) (hG : ∀ y, GRegL goal y → Q y)
    (h : callBlockL b key v goal g = some (cb, g')) : DF Q g g' := by
  have hk : ∀ {goal' : CGoalL S}, (∀ y, GRegL goal' y → Q y) → (do
      let nex ← simpleNextL goal'
      let (out, pro) ← kerf nex
      emit ⟨[], [callOp b key Option.none v pro], Termin.hop (jmp0 out)⟩ : CM Map Nat) g = some (cb, g') →
      DF Q g g' := fun {goal'} hG h => by
    obtain ⟨nex0, g1, h1, h⟩ := bind_some h
    obtain ⟨⟨out, pro⟩, g2, h2, h3⟩ := bind_some h
    obtain ⟨d1, gr1⟩ := frame_simpleNextL h1
    obtain ⟨d2, hpro⟩ := frame_kerf h2
    have r1 : g.re ≤ g1.re := d1.1
    have hL : ∀ y, LReg nex0.laz y → Q y := fun y hy => by
      rcases gr1 y (gregL_goal.mpr hy) with e | e
      · exact hG y e
      · exact hQ y e
    have hP : Q pro := by
      rcases hpro with e | e
      · exact hQ pro (by omega)
      · exact hL pro e
    obtain ⟨d3, -, -⟩ := df_emit (Q := Q) (kdl_bw1 (poleWr_callOp b key Option.none v pro) hP _) h3
    refine (d1.mono fun _ e => e.elim).trans ((d2.mono fun y hy => ?_).trans d3)
    rcases hy with e | e
    · exact hQ y (by omega)
    · exact hL y e
  rcases key with _ | k <;> cases goal
  all_goals first
    | exact (df_emit (blobWr_nil _ _) h).1
    | exact hk hG h

/-- **The path of a direct call** (`callPathL`, any memo key). -/
theorem kxf_frame_calPath (env : CallEnv) {p q : Nomm} {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : FrameRun rp) (hq : FrameRun rq) (b : Bell) (key : Option Noun) (bNed : NeedOrd) (goal : CGoalL S)
    (region : List Nat) {g0 g' : Comp.Gen Map} {nex : NextL S}
    (h : callPathL env rp rq p q b key bNed goal region g0 = some (nex, g')) : FrX goal g0 g' nex := by
  unfold callPathL at h
  obtain ⟨subNed, g1, h1, h⟩ := bind_some h
  obtain ⟨⟨k, e1⟩, le1, -, hN⟩ := needOrdAllocRegs_spec bNed g0 g1 subNed h1
  have d1 : DF (FG g0 goal) g0 g1 := df_gen (by rw [e1]) le1
  obtain ⟨cb, g2, h2, h⟩ := bind_some h
  have d2 : DF (FG g0 goal) g1 g2 := kxf_df_calBlock (fun y hy => Or.inl (by omega)) (fun y hy => Or.inr hy) h2
  have r2 : g1.re ≤ g2.re := d2.1
  obtain ⟨nq, g3, h3, h⟩ := bind_some h
  obtain ⟨nq', g4, h4, h⟩ := bind_some h
  obtain ⟨np, g5, h5, h6⟩ := bind_some h
  have h3' : kdlFol q rq (CGoalL.next (ofSure Sure.bunt) (jmp0 cb)) region g2 = some (nq, g3) := h3
  obtain ⟨dC, lC⟩ := frame_chain (G := FG g0 goal) (kdl_frame_fol q hq) hp (fun y hy => absurd hy lReg_bunt)
    (fun y hy => Or.inl (hN y (lReg_ofSure.mp hy)).1)
    (fun y hy => Or.inl (by omega)) h3' h4 h5 h6
  exact frX_of (d1.trans (d2.trans dC)) lC

/-- **The frame of a direct call with `mono` `|`**, for any sub-runs with
the frame. -/
theorem kxf_frame_callB (env : CallEnv) (sup : Option Nomm) {p q : Nomm}
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (hp : FrameRun rp) (hq : FrameRun rq) (b : Bell)
    (key : Option Noun) :
    FrameRun (fun goal region => (callL env rp rq p q (some (b, key)) sup goal region : CM Map (NextL S))) := by
  intro goal region g0 g' nex h
  by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
  · obtain ⟨laz, th, rfl, hd⟩ := hd
    simp only [callL, hd, if_true] at h
    obtain ⟨nq, g1, h1, h⟩ := bind_some h
    obtain ⟨nq', g2, h2, h⟩ := bind_some h
    obtain ⟨np, g3, h3, h4⟩ := bind_some h
    have h1' : kdlFol q rq (CGoalL.next (ofSure Sure.bunt) th) region g0 = some (nq, g1) := h1
    obtain ⟨dC, lC⟩ := frame_chain (G := FG g0 (CGoalL.next laz th)) (kdl_frame_fol q hq) hp
      (fun y hy => absurd hy lReg_bunt) (fun y hy => absurd hy lReg_bunt) (fun y hy => Or.inl hy) h1' h2 h3 h4
    exact frX_of dC lC
  · obtain ⟨bNed, -, h⟩ := callL_direct (fun laz th e => Bool.eq_false_iff.mpr fun h' => hd ⟨laz, th, e, h'⟩) h
    exact kxf_frame_calPath env hp hq b key bNed goal region h

/-! ## The induction -/

/-- **Every run of `runLCM env false` on `PlainD` has the frame**, with no
precondition. -/
theorem frameRunF_plainD (env : CallEnv) :
    ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), FrameRun (runLCM (S := S) (Map := Map) env false sup nm)
  | Nomm.n0 ax, _, sup => frameRun_n0 (lcModM env false) sup ax
  | Nomm.n1 k, _, sup => frameRun_n1 (lcModM env false) sup k
  | Nomm.n3 p, h, sup => frameRun_n3 (lcModM env false) sup (frameRunF_plainD env p h sup)
  | Nomm.n4 p, h, sup => frameRun_n4 (lcModM env false) sup (frameRunF_plainD env p h sup)
  | Nomm.n5 p q, h, sup =>
    frameRun_n5 (lcModM env false) sup (frameRunF_plainD env p h.1 sup) (frameRunF_plainD env q h.2 sup)
  | Nomm.cons p q, h, sup =>
    frameRun_cons (lcModM env false) sup (frameRunF_plainD env p h.1 sup) (frameRunF_plainD env q h.2 sup)
  | Nomm.n7 p q, h, sup =>
    frameRun_n7 (lcModM env false) sup (frameRunF_plainD env q h.2 (some p)) (frameRunF_plainD env p h.1 sup)
  | Nomm.n10 _ v q, h, sup =>
    frameRun_n10 (lcModM env false) sup (frameRunF_plainD env v h.1 sup) (frameRunF_plainD env q h.2 sup)
  | Nomm.n2 p q Option.none, h, sup => fun goal region g0 g1 nex e => by
    simp only [runLCM] at e
    rw [callLM_none] at e
    exact kdl_frame_callL env sup (frameRunF_plainD env p h.1 sup) (frameRunF_plainD env q h.2 sup) goal region
      g0 g1 nex e
  | Nomm.n2 p q (some (b, key)), h, sup => fun goal region g0 g1 nex e => by
    simp only [runLCM] at e
    rw [callLM_false] at e
    exact kxf_frame_callB env sup (frameRunF_plainD env p h.1 sup) (frameRunF_plainD env q h.2 sup) b key goal
      region g0 g1 nex e
  | Nomm.n6 _ _ _, h, _ => h.elim
  | Nomm.n11s _ _ _, h, _ => h.elim
  | Nomm.n11d _ _ _ _, h, _ => h.elim
  | Nomm.n12 _ _, h, _ => h.elim
  | Nomm.mean _ _ _ _ _, h, _ => h.elim

/-! ## Labels and `Fresh` -/

/-- **The call block with labels** (`callBlockL`, any memo key). -/
theorem kxf_htl_calBlock (b : Bell) (key : Option Noun) (v : List Nat) (goal : CGoalL S) :
    HT (GFL (Map := Map) goal) (callBlockL b key v goal : CM Map Nat) (fun cb g => Fresh g (jmp0 cb)) := by
  have hk : ∀ g' : CGoalL S, HT (GFL (Map := Map) g') (do
      let nex ← simpleNextL g'
      let (out, pro) ← kerf nex
      emit ⟨[], [callOp b key Option.none v pro], Termin.hop (jmp0 out)⟩ : CM Map Nat)
      (fun cb g => Fresh g (jmp0 cb)) := fun g' => by
    refine HT.bind' (ht_simpleNextL _) fun nex => HT.bind' (ht_kerf _) fun a => ?_
    rcases a with ⟨out, pro⟩
    exact HT.conseq (ht_emitJ rfl (js_hop fun g h => h) (stab_fresh _)) (fun _ h => h) (fun _ _ h => h.2)
  rcases key with _ | k <;> cases goal
  all_goals first
    | exact HT.conseq (ht_emitJ (P := fun _ => True) rfl (js_nil rfl) stab_true) (fun _ _ => trivial)
        (fun _ _ h => h.2)
    | exact hk _

/-- **The path of a direct call with labels** (`callPathL`, any memo key). -/
theorem kxf_htl_calPath (L : LabSteps S Map) (env : CallEnv) {p q : Nomm}
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : HRL (Map := Map) rp) (hq : HRL (Map := Map) rq) (b : Bell) (key : Option Noun) (bNed : NeedOrd)
    (goal : CGoalL S) (region : List Nat) :
    HT (fun g => GFL (Map := Map) goal g ∧ LG goal g) (callPathL env rp rq p q b key bNed goal region)
      (fun nex g => Fresh g nex.th ∧ LG nex.goal g) := by
  unfold callPathL
  refine HT.weak (P := GFL (Map := Map) goal) ?_ (fun _ h => h.1)
  refine HT.bind' (HT.quiet (kdl_qm_needOrd bNed) (stab_gfl goal)) fun subNed => ?_
  refine HT.bind' (R := fun (cb : Nat) (g : Comp.Gen Map) => Fresh g (jmp0 cb))
    (kxf_htl_calBlock b key _ goal) fun cb => ?_
  exact HT.weak (htl_bin L env.cod (rq := kdlFol q rq) p hp (kdl_hrl_fol q hq) (ofSure Sure.bunt)
    (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 cb) region) fun g h => ⟨h, ll_ofSure _ _, ll_ofSure _ _⟩

/-- **The direct call with `mono` `|` with labels.** -/
theorem kxf_htl_callB (L : LabSteps S Map) (env : CallEnv) (sup : Option Nomm) {p q : Nomm}
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (b : Bell) (key : Option Noun) (hp : HRL (Map := Map) rp) (hq : HRL (Map := Map) rq) (goal : CGoalL S)
    (region : List Nat) :
    HT (fun g => GFL (Map := Map) goal g ∧ LG goal g) (callL env rp rq p q (some (b, key)) sup goal region : CM Map (NextL S))
      (fun nex g => Fresh g nex.th ∧ LG nex.goal g) := by
  constructor
  intro g0 nex g' A hP h
  by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
  · obtain ⟨laz, th, rfl, hd⟩ := hd
    simp only [callL, hd, if_true] at h
    exact (htl_bin L env.cod (rq := kdlFol q rq) p hp (kdl_hrl_fol q hq) (ofSure Sure.bunt) (ofSure Sure.bunt) th
      region).run g0 nex g' A ⟨hP.1, ll_ofSure _ _, ll_ofSure _ _⟩ h
  · obtain ⟨bNed, -, h⟩ := callL_direct (fun laz th e => Bool.eq_false_iff.mpr fun h' => hd ⟨laz, th, e, h'⟩) h
    exact (kxf_htl_calPath L env hp hq b key bNed goal region).run g0 nex g' A hP h

/-- **`LabUniq` and `Fresh` at run level on `PlainD`** (`runLCM env false`,
direct calls included). -/
theorem labRunF_plainD (env : CallEnv) : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm),
    HRL (Map := Map) (runLCM (S := S) env false sup nm) :=
  labRunMb env false labSteps fun sup _ _ b key hp hq goal region => by
    unfold runLCM
    rw [callLM_false]
    exact kxf_htl_callB labSteps env sup b key hp hq goal region

end Raw
end SkaModel
end Formalization

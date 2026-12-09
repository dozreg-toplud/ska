import lemmas.Ska.RawInvCLFrameRun
import lemmas.Ska.RawInvCLLabAll
import lemmas.Ska.RawInvCLSABase
import lemmas.Ska.CompRunLCM
import lemmas.Ska.RawInvCLPlainD
import lemmas.Ska.CompTopOK

/-!
# The frame of a run with direct calls (`runLCM env true` on `PlainD`)

README Gaps 14 (b), track D (fork `kdl`).  The liveness induction `LRL`
asks, at the second run of `%5`, cons, `%10` and the calls, the frame of the
first run (`FrameRun`, `RawInvCLFrame.lean`).  Here it is for the runs with
the flag `mono` and DIRECT calls:

* The arms with no call: those of `frameRun_plain` (`RawInvCLFrameRun.lean`,
  `RawInvCLFrameCons.lean`), over any model of the run, at `lcModM env true`
  (`CompLCMod.lean`).
* `kdl_frame_callL`: the indirect call for any sub-runs with the frame.
* `kdl_df_monoTryLoop`, `kdl_frame_monoBlocks`: the blocks of
  `+mono-try-call` write only fresh registers (and `+kerf`'s `pro`).
* `kdl_frame_callDM`: the direct call (the drop path and the
  `monoBlocks` path).
* **`frameRunM_plainD`**: every run of `runLCM env true` on `PlainD` has the
  frame, with no precondition.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The calls -/

/-- **The frame of the indirect call**, for any sub-runs with the frame. -/
theorem kdl_frame_callL (env : CallEnv) (sup : Option Nomm) {p q : Nomm}
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (hp : FrameRun rp) (hq : FrameRun rq) :
    FrameRun (fun goal region => (callL env rp rq p q Option.none sup goal region : CM Map (NextL S))) := by
  intro goal region g0 g' nex h
  simp only [callL, callPathL, callBlockL, callOp] at h
  obtain ⟨nex0, g1, h1, h⟩ := bind_some h
  obtain ⟨⟨out, pro⟩, g2, h2, h⟩ := bind_some h
  obtain ⟨rSub, ga, ha, h⟩ := bind_some h
  rw [re_apply] at ha
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  obtain ⟨rFol, gb, hb, h⟩ := bind_some h
  rw [re_apply] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨o, g3, h3, h⟩ := bind_some h
  obtain ⟨nexF, g4, h4, h⟩ := bind_some h
  obtain ⟨nexF', g5, h5, h⟩ := bind_some h
  obtain ⟨nexS, g6, h6, h7⟩ := bind_some h
  obtain ⟨d1, gr1⟩ := frame_simpleNextL h1
  obtain ⟨d2, hpro⟩ := frame_kerf h2
  have r1 : g0.re ≤ g1.re := d1.1
  have r2 : g1.re ≤ g2.re := d2.1
  have hL : ∀ y, LReg nex0.laz y → FG g0 goal y := fun y hy => by
    rcases gr1 y (gregL_goal.mpr hy) with e | e
    · exact Or.inr e
    · exact Or.inl e
  have dR : DF (FG g0 goal) g2 { { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 } :=
    df_gen rfl (by show g2.re ≤ g2.re + 1 + 1; omega)
  have hQp : FG g0 goal pro := by
    rcases hpro with e | e
    · exact Or.inl (by omega)
    · exact hL pro e
  obtain ⟨d3, -, e3⟩ := df_emit (blobWr_one (Q := FG g0 goal) (p := Pole.nok g2.re (g2.re + 1) pro) (fun x hx => by
    simp only [poleWr, List.mem_cons, List.mem_nil_iff, or_false] at hx; rw [hx]; exact hQp) _) h3
  have e3' : g3.re = g2.re + 1 + 1 := e3
  obtain ⟨dC, lC⟩ := frame_chain (G := FG g0 goal) hq hp
    (fun y hy => Or.inl (by have := lReg_ofSure.mp hy; simp only [lazyReg, NMem] at this; omega))
    (fun y hy => Or.inl (by have := lReg_ofSure.mp hy; simp only [lazyReg, NMem] at this; omega))
    (fun y hy => Or.inl (by omega)) h4 h5 h6 h7
  refine ⟨(d1.mono fun _ h => h.elim).trans ((d2.mono fun y hy => ?_).trans (dR.trans (d3.trans dC))),
    fun y hy => ?_⟩
  · rcases hy with e | e
    · exact Or.inl (by omega)
    · exact hL y e
  · rcases lC y (gregL_goal.mp hy) with e | e
    · exact Or.inr e
    · exact Or.inl e

/-- **The blocks of `+mono-try-call` write only fresh registers and the
registers of the callee's need.** -/
theorem kdl_df_monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat) (g g' : Comp.Gen Map) (x : Nat),
    monoTryLoop fail ned r o g = some (x, g') → DF (fun y => g.re ≤ y ∨ NMem ned y) g g'
  | Need.none, r, o, g, g', x, h => by
    simp only [monoTryLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact DF.refl _ _
  | Need.this rn, r, o, g, g', x, h => by
    simp only [monoTryLoop] at h
    split at h
    · cases h
    · exact (df_emit (blobWr_one (fun y hy => by
        simp only [poleWr, List.mem_cons, List.mem_nil_iff, or_false] at hy
        exact Or.inr hy) _) h).1
  | Need.pair hn tn, r, o, g, g', x, h => by
    simp only [monoTryLoop] at h
    obtain ⟨rt, g1, h1, h⟩ := bind_some h
    obtain ⟨d1, e1, f1⟩ := df_re (Q := fun y => g.re ≤ y ∨ NMem (Need.pair hn tn) y) h1
    obtain ⟨rh, g2, h2, h⟩ := bind_some h
    obtain ⟨d2, e2, f2⟩ := df_re (Q := fun y => g.re ≤ y ∨ NMem (Need.pair hn tn) y) h2
    obtain ⟨ot, g3, h3, h⟩ := bind_some h
    have d3 := kdl_df_monoTryLoop fail tn rt o g2 g3 ot h3
    obtain ⟨oh, g4, h4, h⟩ := bind_some h
    have d4 := kdl_df_monoTryLoop fail hn rh ot g3 g4 oh h4
    obtain ⟨os, g5, h5, h⟩ := bind_some h
    have r3 : g2.re ≤ g3.re := d3.1
    obtain ⟨d5, -, -⟩ := df_emit (Q := fun y => g.re ≤ y ∨ NMem (Need.pair hn tn) y) (b :=
      ⟨[], [Pole.hed r rh, Pole.tal r rt], Termin.hop (jmp0 oh)⟩) (by
        refine ⟨fun x hx => absurd hx List.not_mem_nil, opsWr_cons ?_ (opsWr_cons ?_ (opsWr_nil _))⟩
        · intro y hy; simp only [poleWr, List.mem_cons, List.mem_nil_iff, or_false] at hy; subst hy; omega
        · intro y hy; simp only [poleWr, List.mem_cons, List.mem_nil_iff, or_false] at hy; subst hy; omega) h5
    obtain ⟨d6, -, -⟩ := df_emit (Q := fun y => g.re ≤ y ∨ NMem (Need.pair hn tn) y) (blobWr_nil _ _) h
    refine d1.trans (d2.trans ((d3.mono fun y hy => ?_).trans ((d4.mono fun y hy => ?_).trans (d5.trans d6))))
    · rcases hy with hy | hy
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr hy)
    · rcases hy with hy | hy
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl hy)
  | Need.both rn hn tn, r, o, g, g', x, h => by
    simp only [monoTryLoop] at h
    obtain ⟨rt, g1, h1, h⟩ := bind_some h
    obtain ⟨d1, e1, f1⟩ := df_re (Q := fun y => g.re ≤ y ∨ NMem (Need.both rn hn tn) y) h1
    obtain ⟨rh, g2, h2, h⟩ := bind_some h
    obtain ⟨d2, e2, f2⟩ := df_re (Q := fun y => g.re ≤ y ∨ NMem (Need.both rn hn tn) y) h2
    obtain ⟨ot, g3, h3, h⟩ := bind_some h
    have d3 := kdl_df_monoTryLoop fail tn rt o g2 g3 ot h3
    obtain ⟨oh, g4, h4, h⟩ := bind_some h
    have d4 := kdl_df_monoTryLoop fail hn rh ot g3 g4 oh h4
    have r3 : g2.re ≤ g3.re := d3.1
    split at h
    · cases h
    obtain ⟨os, g5, h5, h⟩ := bind_some h
    obtain ⟨d5, -, -⟩ := df_emit (Q := fun y => g.re ≤ y ∨ NMem (Need.both rn hn tn) y) (b :=
      ⟨[], [Pole.hed r rh, Pole.tal r rt, Pole.mov r rn], Termin.hop (jmp0 oh)⟩) (by
        refine ⟨fun x hx => absurd hx List.not_mem_nil, opsWr_cons ?_ (opsWr_cons ?_ (opsWr_cons ?_ (opsWr_nil _)))⟩
        · intro y hy; simp only [poleWr, List.mem_cons, List.mem_nil_iff, or_false] at hy; subst hy; omega
        · intro y hy; simp only [poleWr, List.mem_cons, List.mem_nil_iff, or_false] at hy; subst hy; omega
        · intro y hy; simp only [poleWr, List.mem_cons, List.mem_nil_iff, or_false] at hy; subst hy
          exact Or.inr (Or.inl rfl)) h5
    obtain ⟨d6, -, -⟩ := df_emit (Q := fun y => g.re ≤ y ∨ NMem (Need.both rn hn tn) y) (blobWr_nil _ _) h
    refine d1.trans (d2.trans ((d3.mono fun y hy => ?_).trans ((d4.mono fun y hy => ?_).trans (d5.trans d6))))
    · rcases hy with hy | hy
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr hy))
    · rcases hy with hy | hy
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl hy))

theorem kdl_bw1 {Q : Nat → Prop} {p : Pole} {x : Nat} (hp : poleWr p = [x]) (hx : Q x) (fin : Termin) :
    BlobWr Q ⟨[], [p], fin⟩ :=
  blobWr_one (fun y hy => by rw [hp] at hy; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy; subst hy; exact hx) _

/-- `callOp` writes its product only. -/
theorem poleWr_callOp (b : Bell) (key : Option Noun) (pes : Option Nat) (v : List Nat) (pro : Nat) :
    poleWr (callOp b key pes v pro) = [pro] := by
  rcases key with _ | (a | ⟨h, t⟩) <;> rcases pes with _ | s <;> rfl

/-- `callOp` defines its product. -/
theorem aliasDst_callOp (b : Bell) (key : Option Noun) (pes : Option Nat) (v : List Nat) (pro : Nat) :
    aliasDst (callOp b key pes v pro) = some pro := by
  rcases key with _ | (a | ⟨h, t⟩) <;> rcases pes with _ | s <;> rfl

/-- With `pes`, `callOp` holds `pes` and its product (`%csl`, `%csm`). -/
theorem poleRegs_callOp_some (b : Bell) (key : Option Noun) (s : Nat) (v : List Nat) (pro : Nat) :
    Comp.poleRegs (callOp b key (some s) v pro) = [s, pro] ∧ Opt.poleRegs (callOp b key (some s) v pro) = [s, pro] := by
  rcases key with _ | (a | ⟨h, t⟩) <;> exact ⟨rfl, rfl⟩

/-- Without `pes`, `callOp` holds its product and the callee's need's registers. -/
theorem poleRegs_callOp_none {b : Bell} {key : Option Noun} {v : List Nat} {pro : Nat} (hv : CellKeyArgs key v) :
    ∀ x ∈ Comp.poleRegs (callOp b key Option.none v pro), x = pro ∨ x ∈ v := by
  intro x hx
  rcases key with _ | (a | ⟨kh, kt⟩)
  · simpa [callOp, Comp.poleRegs] using hx
  · simpa [callOp, Comp.poleRegs] using hx
  · obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (hv kh kt rfl)
    simp only [callOp, Comp.poleRegs, List.headD_cons, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inr List.mem_cons_self
    · exact Or.inl rfl

/-- Without `pes`, what `callOp` reads before it writes is a register of the callee's need. -/
theorem opsRF_callOp_none {b : Bell} {key : Option Noun} {v : List Nat} {pro y : Nat} (hv : CellKeyArgs key v)
    (h : OpsRF [callOp b key Option.none v pro] y) : y ∈ v := by
  simp only [OpsRF, and_false, or_false, aliasReads, aliasDst_callOp] at h
  rcases key with _ | (a | ⟨kh, kt⟩)
  · simpa [callOp, Opt.poleRegs] using h
  · simpa [callOp, Opt.poleRegs] using h
  · obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (hv kh kt rfl)
    simp only [callOp, Opt.poleRegs, List.headD_cons] at h
    by_cases e : c = pro
    · subst e; simp at h; subst h; exact List.mem_cons_self
    · simp [List.erase_cons, e] at h; subst h; exact List.mem_cons_self

/-- With `pes` not its product, what `callOp` reads before it writes is `pes`. -/
theorem opsRF_callOp_some {b : Bell} {key : Option Noun} {v : List Nat} {s pro y : Nat} (hs : s ≠ pro)
    (h : OpsRF [callOp b key (some s) v pro] y) : y = s := by
  simp only [OpsRF, and_false, or_false, aliasReads, aliasDst_callOp, (poleRegs_callOp_some b key s v pro).2] at h
  simpa [List.erase_cons, hs] using h

/-- **The call blocks of a direct call write only fresh registers, the
callee's need's and `+kerf`'s `pro`**; `sub-pes` is fresh. -/
theorem kdl_frame_monoBlocks {Q : Nat → Prop} {b : Bell} {key : Option Noun} {subNed : Need} {goal : CGoalL S} {g g' : Comp.Gen Map}
    {x : Nat × Nat} (hQ : ∀ y, g.re ≤ y → Q y) (hN : ∀ y, NMem subNed y → Q y) (hG : ∀ y, GRegL goal y → Q y)
    (h : monoBlocks b key subNed goal g = some (x, g')) : DF Q g g' ∧ g.re ≤ x.1 := by
  have hT : ∀ {g1 g2 : Comp.Gen Map} {opt sub pes o : Nat}, g.re ≤ g1.re →
      monoTryCall subNed opt sub pes g1 = some (o, g2) → DF Q g1 g2 := fun {g1 g2 opt sub pes o} le e =>
    (kdl_df_monoTryLoop pes subNed sub opt g1 g2 o e).mono fun y hy => by
      rcases hy with hy | hy
      · exact hQ y (by omega)
      · exact hN y hy
  rcases key with _ | k <;> cases goal <;> simp only [monoBlocks] at h
  rotate_left
  · obtain ⟨sp, g1, h1, h⟩ := bind_some h
    obtain ⟨d1, e1, f1⟩ := df_re (Q := Q) h1
    obtain ⟨opt, g2, h2, h⟩ := bind_some h
    obtain ⟨d2, -, f2⟩ := df_emit (Q := Q) (blobWr_nil _ _) h2
    obtain ⟨pes, g3, h3, h⟩ := bind_some h
    obtain ⟨d3, -, f3⟩ := df_emit (Q := Q) (blobWr_nil _ _) h3
    obtain ⟨o, g4, h4, h⟩ := bind_some h
    have d4 := hT (by omega) h4
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨d1.trans (d2.trans (d3.trans d4)), by simp only; omega⟩
  all_goals
    obtain ⟨nx, g1, h1, h⟩ := bind_some h
    obtain ⟨d1, gr1⟩ := frame_simpleNextL h1
    obtain ⟨⟨out, pro⟩, g2, h2, h⟩ := bind_some h
    obtain ⟨d2, hpro⟩ := frame_kerf h2
    have r1 : g.re ≤ g1.re := d1.1
    have r2 : g1.re ≤ g2.re := d2.1
    have hL : ∀ y, LReg nx.laz y → Q y := fun y hy => by
      rcases gr1 y (gregL_goal.mpr hy) with e | e
      · exact hG y e
      · exact hQ y e
    have hP : Q pro := by
      rcases hpro with e | e
      · exact hQ pro (by omega)
      · exact hL pro e
    obtain ⟨mg, g3, h3, h⟩ := bind_some h
    obtain ⟨d3, e3, f3⟩ := df_re (Q := Q) h3
    obtain ⟨sp, g4, h4, h⟩ := bind_some h
    obtain ⟨d4, e4, f4⟩ := df_re (Q := Q) h4
    obtain ⟨om, g5, h5, h⟩ := bind_some h
    obtain ⟨d5, -, f5⟩ := df_emit (Q := Q) (b := ⟨[mg], [Pole.mov mg pro], Termin.hop (jmp0 out)⟩)
      ⟨fun y hy => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy; subst hy; exact hQ _ (by omega),
        opsWr_cons (fun y hy => by simp only [poleWr, List.mem_cons, List.mem_nil_iff, or_false] at hy; subst hy; exact hP)
          (opsWr_nil _)⟩ h5
    obtain ⟨po, g6, h6, h⟩ := bind_some h
    obtain ⟨d6, e6, f6⟩ := df_re (Q := Q) h6
    obtain ⟨pp, g7, h7, h⟩ := bind_some h
    obtain ⟨d7, e7, f7⟩ := df_re (Q := Q) h7
    obtain ⟨opt, g8, h8, h⟩ := bind_some h
    obtain ⟨d8, -, f8⟩ := df_emit (Q := Q) (kdl_bw1 (poleWr_callOp _ _ _ _ _) (hQ _ (by omega)) _) h8
    obtain ⟨pes, g9, h9, h⟩ := bind_some h
    obtain ⟨d9, -, f9⟩ := df_emit (Q := Q) (kdl_bw1 (poleWr_callOp _ _ _ _ _) (hQ _ (by omega)) _) h9
    obtain ⟨o, g10, h10, h⟩ := bind_some h
    have d10 := hT (by omega) h10
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(d1.mono fun _ e => e.elim).trans ((d2.mono fun y hy => ?_).trans (d3.trans (d4.trans (d5.trans
      (d6.trans (d7.trans (d8.trans (d9.trans d10)))))))), by simp only; omega⟩
    rcases hy with e | e
    · exact hQ y (by omega)
    · exact hL y e

/-- The first run of a direct call's chain: `q`, or nothing when its
formula is safe (`safeFolFol`). -/
def kdlFol (q : Nomm) (rq : CGoalL S → List Nat → CM Map (NextL S)) : CGoalL S → List Nat → CM Map (NextL S)
  | CGoalL.next l th, region => if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩ else rq (CGoalL.next l th) region
  | goal, region => rq goal region

theorem kdl_frame_fol (q : Nomm) {rq : CGoalL S → List Nat → CM Map (NextL S)} (hq : FrameRun rq) :
    FrameRun (kdlFol q rq) := by
  intro goal region g0 g1 nex h
  cases goal with
  | next l th =>
    simp only [kdlFol] at h
    split at h
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact frX_of (DF.refl _ _) fun y hy => absurd hy lReg_bunt
    · exact hq _ _ _ _ _ h
  | pick z o => exact hq _ _ _ _ _ h
  | done => exact hq _ _ _ _ _ h

/-- **The `monoBlocks` path of a direct call.** -/
theorem kdl_frame_dmPath (env : CallEnv) {p q : Nomm} {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : FrameRun rp) (hq : FrameRun rq) (b : Bell) (key : Option Noun) (bNed : NeedOrd) (goal : CGoalL S)
    (region : List Nat) {g0 g' : Comp.Gen Map} {nex : NextL S}
    (h : callPathDM env rp rq p q b key bNed goal region g0 = some (nex, g')) : FrX goal g0 g' nex := by
  unfold callPathDM at h
  obtain ⟨subNed, g1, h1, h⟩ := bind_some h
  obtain ⟨⟨k, e1⟩, le1, -, hN⟩ := needOrdAllocRegs_spec bNed g0 g1 subNed h1
  have d1 : DF (FG g0 goal) g0 g1 := df_gen (by rw [e1]) le1
  obtain ⟨⟨sp, cb⟩, g2, h2, h⟩ := bind_some h
  obtain ⟨d2, hsp⟩ := kdl_frame_monoBlocks (Q := FG g0 goal) (fun y hy => Or.inl (by omega))
    (fun y hy => Or.inl (hN y hy).1) (fun y hy => Or.inr hy) h2
  have r2 : g1.re ≤ g2.re := d2.1
  obtain ⟨nq, g3, h3, h⟩ := bind_some h
  obtain ⟨nq', g4, h4, h⟩ := bind_some h
  obtain ⟨np, g5, h5, h6⟩ := bind_some h
  have h3' : kdlFol q rq (CGoalL.next (ofSure Sure.bunt) (jmp0 cb)) region g2 = some (nq, g3) := h3
  obtain ⟨dC, lC⟩ := frame_chain (G := FG g0 goal) (kdl_frame_fol q hq) hp (fun y hy => absurd hy lReg_bunt)
    (fun y hy => Or.inl (by
      have := lReg_ofSure.mp hy; simp only [lazyReg, NMem] at this; simp only at hsp; omega))
    (fun y hy => Or.inl (by omega)) h3' h4 h5 h6
  exact frX_of (d1.trans (d2.trans dC)) lC

/-- **The frame of a direct call**, for any sub-runs with the frame. -/
theorem kdl_frame_callDM (env : CallEnv) {p q : Nomm} {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : FrameRun rp) (hq : FrameRun rq) (b : Bell) (key : Option Noun) :
    FrameRun (fun goal region => (callDM env rp rq p q b key goal region : CM Map (NextL S))) := by
  intro goal region g0 g' nex h
  by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
  · obtain ⟨laz, th, rfl, hd⟩ := hd
    simp only [callDM, hd, if_true] at h
    obtain ⟨nq, g1, h1, h⟩ := bind_some h
    obtain ⟨nq', g2, h2, h⟩ := bind_some h
    obtain ⟨np, g3, h3, h4⟩ := bind_some h
    have h1' : kdlFol q rq (CGoalL.next (ofSure Sure.bunt) th) region g0 = some (nq, g1) := h1
    obtain ⟨dC, lC⟩ := frame_chain (G := FG g0 (CGoalL.next laz th)) (kdl_frame_fol q hq) hp
      (fun y hy => absurd hy lReg_bunt) (fun y hy => absurd hy lReg_bunt) (fun y hy => Or.inl hy) h1' h2 h3 h4
    exact frX_of dC lC
  · obtain ⟨bNed, -, h⟩ := callDM_direct (fun laz th e => Bool.eq_false_iff.mpr fun h' => hd ⟨laz, th, e, h'⟩) h
    exact kdl_frame_dmPath env hp hq b key bNed goal region h

/-! ## The induction -/

/-- **Every run of `runLCM env true` on `PlainD` has the frame**, with no
precondition. -/
theorem frameRunM_plainD (env : CallEnv) :
    ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), FrameRun (runLCM (S := S) (Map := Map) env true sup nm)
  | Nomm.n0 ax, _, sup => frameRun_n0 (lcModM env true) sup ax
  | Nomm.n1 k, _, sup => frameRun_n1 (lcModM env true) sup k
  | Nomm.n3 p, h, sup => frameRun_n3 (lcModM env true) sup (frameRunM_plainD env p h sup)
  | Nomm.n4 p, h, sup => frameRun_n4 (lcModM env true) sup (frameRunM_plainD env p h sup)
  | Nomm.n5 p q, h, sup =>
    frameRun_n5 (lcModM env true) sup (frameRunM_plainD env p h.1 sup) (frameRunM_plainD env q h.2 sup)
  | Nomm.cons p q, h, sup =>
    frameRun_cons (lcModM env true) sup (frameRunM_plainD env p h.1 sup) (frameRunM_plainD env q h.2 sup)
  | Nomm.n7 p q, h, sup =>
    frameRun_n7 (lcModM env true) sup (frameRunM_plainD env q h.2 (some p)) (frameRunM_plainD env p h.1 sup)
  | Nomm.n10 _ v q, h, sup =>
    frameRun_n10 (lcModM env true) sup (frameRunM_plainD env v h.1 sup) (frameRunM_plainD env q h.2 sup)
  | Nomm.n2 p q Option.none, h, sup => fun goal region g0 g1 nex e => by
    simp only [runLCM] at e
    rw [callLM_none] at e
    exact kdl_frame_callL env sup (frameRunM_plainD env p h.1 sup) (frameRunM_plainD env q h.2 sup) goal region
      g0 g1 nex e
  | Nomm.n2 p q (some (b, key)), h, sup => fun goal region g0 g1 nex e => by
    simp only [runLCM, callLM] at e
    exact kdl_frame_callDM env (frameRunM_plainD env p h.1 sup) (frameRunM_plainD env q h.2 sup) b key goal
      region g0 g1 nex e
  | Nomm.n6 _ _ _, h, _ => h.elim
  | Nomm.n11s _ _ _, h, _ => h.elim
  | Nomm.n11d _ _ _ _, h, _ => h.elim
  | Nomm.n12 _ _, h, _ => h.elim
  | Nomm.mean _ _ _ _ _, h, _ => h.elim

/-! ## Labels and `Fresh` with direct calls -/

theorem kdl_qm_needOrd (bNed : NeedOrd) : QM (Map := Map) (needOrdAllocRegs bNed) :=
  Raw.Trip.ofRel fun g x g' h => by
    obtain ⟨⟨k, e⟩, -⟩ := needOrdAllocRegs_spec bNed g g' x h
    subst e; exact quiet_reg g k

theorem kdl_batc1 {g : Comp.Gen Map} {p : Pole} {x m : Nat} {y : Nat} (h : HasPar m [y] g) :
    BATC g.blocks ⟨[], [p], Termin.hop ⟨[some x], m⟩⟩ := by
  obtain ⟨b, hb, hp⟩ := h
  refine ⟨fun j hj => ?_, fun ht => by simp [Compiler.twoWay] at ht⟩
  simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
  subst hj
  exact ⟨b, hb, by rw [hp]; rfl⟩

/-- **`+mono-try-call`'s blocks keep `ATS`** and end at a `Fresh` block. -/
theorem kdl_ht_monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat),
    HT (Map := Map) (fun g => Fresh g (jmp0 o) ∧ Fresh g (jmp0 fail)) (monoTryLoop fail ned r o)
      (fun x g => Fresh g (jmp0 x) ∧ Fresh g (jmp0 fail))
  | Need.none, r, o => by
    simp only [monoTryLoop]; exact HT.pure' fun g h => h
  | Need.this rn, r, o => by
    simp only [monoTryLoop]
    refine HT.ite' _ HT.fail ?_
    exact HT.conseq (ht_emitJ rfl (js_hop fun g h => h.1) (stab_and (stab_fresh _) (stab_fresh _)))
      (fun _ h => h) (fun _ _ h => ⟨h.2, h.1.2⟩)
  | Need.pair hn tn, r, o => by
    simp only [monoTryLoop]
    refine HT.bind' (HT.quiet QM.re' (stab_and (stab_fresh _) (stab_fresh _))) fun rt => ?_
    refine HT.bind' (HT.quiet QM.re' (stab_and (stab_fresh _) (stab_fresh _))) fun rh => ?_
    refine HT.bind' (kdl_ht_monoTryLoop fail tn rt o) fun ot => ?_
    refine HT.bind' (kdl_ht_monoTryLoop fail hn rh ot) fun oh => ?_
    refine HT.bind' (ht_emitJ rfl (js_hop fun g h => h.1) (stab_and (stab_fresh _) (stab_fresh _))) fun os => ?_
    exact HT.conseq (ht_emitJ (P := fun g => Fresh g (jmp0 fail) ∧ Fresh g (jmp0 os)) rfl
      (js_two rfl fun g h => ⟨h.2, h.1⟩) (stab_and (stab_fresh _) (stab_fresh _)))
      (fun _ h => ⟨h.1.2, h.2⟩) (fun _ _ h => ⟨h.2, h.1.1⟩)
  | Need.both rn hn tn, r, o => by
    simp only [monoTryLoop]
    refine HT.bind' (HT.quiet QM.re' (stab_and (stab_fresh _) (stab_fresh _))) fun rt => ?_
    refine HT.bind' (HT.quiet QM.re' (stab_and (stab_fresh _) (stab_fresh _))) fun rh => ?_
    refine HT.bind' (kdl_ht_monoTryLoop fail tn rt o) fun ot => ?_
    refine HT.bind' (kdl_ht_monoTryLoop fail hn rh ot) fun oh => ?_
    refine HT.ite' _ HT.fail ?_
    refine HT.bind' (ht_emitJ rfl (js_hop fun g h => h.1) (stab_and (stab_fresh _) (stab_fresh _))) fun os => ?_
    exact HT.conseq (ht_emitJ (P := fun g => Fresh g (jmp0 fail) ∧ Fresh g (jmp0 os)) rfl
      (js_two rfl fun g h => ⟨h.2, h.1⟩) (stab_and (stab_fresh _) (stab_fresh _)))
      (fun _ h => ⟨h.1.2, h.2⟩) (fun _ _ h => ⟨h.2, h.1.1⟩)

/-- **The call blocks of a direct call keep `ATS`**: the result's call block
is `Fresh`. -/
theorem kdl_ht_monoBlocks (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL S) :
    HT (Map := Map) (GFL (Map := Map) goal) (monoBlocks b key subNed goal) (fun x g => Fresh g (jmp0 x.2)) := by
  rcases key with _ | k <;> cases goal <;> simp only [monoBlocks]
  rotate_left
  · refine HT.weak (P := fun _ => True) ?_ (fun _ _ => trivial)
    refine HT.bind' (HT.quiet QM.re' stab_true) fun sp => ?_
    refine HT.bind' (ht_emitJ rfl (js_nil rfl) stab_true) fun opt => ?_
    refine HT.bind' (ht_emitJ rfl (js_nil rfl) (stab_and stab_true (stab_fresh (jmp0 opt)))) fun pes => ?_
    refine HT.bind' (HT.conseq (kdl_ht_monoTryLoop pes subNed sp opt) (fun _ h => ⟨h.1.2, h.2⟩)
      (fun _ _ h => h)) fun o => ?_
    exact HT.pure' fun g h => h.1
  all_goals
    refine HT.bind' (ht_simpleNextL _) fun nex => HT.bind' (ht_kerf _) fun a => ?_
    rcases a with ⟨out, pro⟩
    refine HT.bind' (ht_qf QM.re' _) fun mg => HT.bind' (ht_qf QM.re' _) fun sp => ?_
    refine HT.bind' (HT.emit' (fun g h => batc_fresh (js_hop (P := fun g => Fresh g (jmp0 out)) (fun g h => h) g h))
      (stab_fresh _)) fun om => ?_
    refine HT.bind' (HT.weak (HT.quiet QM.re' (stab_hasPar om [mg])) fun _ h => h.2) fun po => ?_
    refine HT.bind' (HT.quiet QM.re' (stab_hasPar om [mg])) fun pp => ?_
    refine HT.bind' (HT.emit' (fun g h => kdl_batc1 h) (stab_hasPar om [mg])) fun opt => ?_
    refine HT.bind' (HT.emit' (fun g h => kdl_batc1 h.1) (stab_and (stab_hasPar om [mg]) (stab_hasPar opt [])))
      fun pes => ?_
    refine HT.bind' (HT.conseq (kdl_ht_monoTryLoop pes subNed sp opt)
      (fun _ h => ⟨fresh_of_hasPar h.1.2, fresh_of_hasPar h.2⟩) (fun _ _ h => h)) fun o => ?_
    exact HT.pure' fun g h => h.1

/-- `kdlFol` keeps `HRL`. -/
theorem kdl_hrl_fol (q : Nomm) {rq : CGoalL S → List Nat → CM Map (NextL S)} (hq : HRL (Map := Map) rq) :
    HRL (Map := Map) (kdlFol q rq) := by
  intro goal region
  cases goal with
  | next l th =>
    simp only [kdlFol]
    exact HT.ite' _ (HT.pure' fun g h => ⟨h.1, lg_ofSure _ _ _⟩) (hq _ _)
  | pick z o => exact hq _ _
  | done => exact hq _ _

/-- **The `monoBlocks` path with labels.** -/
theorem kdl_htl_dmPath (L : LabSteps S Map) (env : CallEnv) {p q : Nomm} {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : HRL (Map := Map) rp) (hq : HRL (Map := Map) rq) (b : Bell) (key : Option Noun) (bNed : NeedOrd)
    (goal : CGoalL S) (region : List Nat) :
    HT (fun g => GFL (Map := Map) goal g ∧ LG goal g) (callPathDM env rp rq p q b key bNed goal region)
      (fun nex g => Fresh g nex.th ∧ LG nex.goal g) := by
  unfold callPathDM
  refine HT.weak (P := GFL (Map := Map) goal) ?_ (fun _ h => h.1)
  refine HT.bind' (HT.quiet (kdl_qm_needOrd bNed) (stab_gfl goal)) fun subNed => ?_
  refine HT.bind' (kdl_ht_monoBlocks b key subNed goal) fun x => ?_
  exact HT.weak (htl_bin L env.cod (rq := kdlFol q rq) p hp (kdl_hrl_fol q hq) (ofSure Sure.bunt)
    (ofSure (lazyReg x.1)) (jmp0 x.2) region) fun g h => ⟨h, ll_ofSure _ _, ll_ofSure _ _⟩

/-- **The direct call with labels.** -/
theorem kdl_htl_callDM (L : LabSteps S Map) (env : CallEnv) {p q : Nomm} {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (b : Bell) (key : Option Noun) (hp : HRL (Map := Map) rp) (hq : HRL (Map := Map) rq) (goal : CGoalL S)
    (region : List Nat) :
    HT (fun g => GFL (Map := Map) goal g ∧ LG goal g) (callDM env rp rq p q b key goal region : CM Map (NextL S))
      (fun nex g => Fresh g nex.th ∧ LG nex.goal g) := by
  constructor
  intro g0 nex g' A hP h
  by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
  · obtain ⟨laz, th, rfl, hd⟩ := hd
    simp only [callDM, hd, if_true] at h
    exact (htl_bin L env.cod (rq := kdlFol q rq) p hp (kdl_hrl_fol q hq) (ofSure Sure.bunt) (ofSure Sure.bunt) th
      region).run g0 nex g' A ⟨hP.1, ll_ofSure _ _, ll_ofSure _ _⟩ h
  · obtain ⟨bNed, -, h⟩ := callDM_direct (fun laz th e => Bool.eq_false_iff.mpr fun h' => hd ⟨laz, th, e, h'⟩) h
    exact (kdl_htl_dmPath L env hp hq b key bNed goal region).run g0 nex g' A hP h

/-- **`LabUniq` and `Fresh` at run level on `PlainD`** for `runLCM env mono`, from those of
the direct call (`hdm`: `kdl_htl_callDM` for `mono` true, `kxf_htl_callB` for `mono` false). -/
theorem labRunMb (env : CallEnv) (mono : Bool) (L : LabSteps S Map)
    (hdm : ∀ (sup : Option Nomm) (p q : Nomm) (b : Bell) (key : Option Noun),
      HRL (Map := Map) (runLCM (S := S) env mono sup p) → HRL (Map := Map) (runLCM (S := S) env mono sup q) →
      HRL (Map := Map) (runLCM (S := S) env mono sup (Nomm.n2 p q (some (b, key))))) :
    ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), HRL (Map := Map) (runLCM (S := S) env mono sup nm)
  | Nomm.cons p q, h, sup, goal, region => by
    have ihp := labRunMb env mono L hdm p h.1 sup
    have ihq := labRunMb env mono L hdm q h.2 sup
    unfold runLCM
    refine HT.bind' (Q := fun (nex : NextL S) (g : Comp.Gen Map) => Fresh g nex.th ∧ LG nex.goal g)
      (R := fun (goal' : CGoalL S) (g : Comp.Gen Map) => GFL goal' g ∧ LG goal' g) ?_ fun goal' => ?_
    · cases goal with
      | done =>
        refine HT.weak (P := fun _ => True) ?_ (fun _ _ => trivial)
        exact HT.bind' (HT.quiet QM.re' stab_true) fun r =>
          HT.bind' (ht_emitJ rfl (js_nil rfl) stab_true) fun o => HT.pure' fun g h => ⟨h.2, lg_ofSure _ _ _⟩
      | next laz th => exact HT.pure' fun g h => h
      | pick z o => exact HT.pure' fun g h => h
    · cases goal' with
      | pick z o =>
        exact HT.bind' (HT.conseq (ht_emitJ rfl (js_nil rfl) stab_true) (fun _ _ => trivial) (fun _ _ h => h))
          fun o => HT.weak (htl_bin L env.cod p ihp ihq _ _ _ _) fun g h => ⟨h.2, ll_ofSure _ _, ll_ofSure _ _⟩
      | done => exact HT.fail
      | next laz th =>
        refine HT.bind' (HT.weak (htl_splitL L ⟨laz, th⟩) fun g h => h) fun a => ?_
        rcases a with ⟨hed, tel, o⟩
        refine HT.bind' (HT.weak (HT.frame (htl_pastL L env.cod ⟨hed, jmp0 o⟩ q region) (stab_ll tel))
          fun g h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) fun nexh => ?_
        exact HT.weak (htl_bin L env.cod p ihp ihq tel nexh.laz nexh.th region) fun g h => ⟨h.1.1, h.2, h.1.2⟩
  | Nomm.n0 ax, _, sup, goal, region => by
    unfold runLCM
    refine HT.ite' _ (htl_bombL _) (HT.bind' (htl_simpleNextL _) fun nex => HT.ite' _ (HT.pure' fun g h => h) ?_)
    cases hf : Lazy.fromL ax nex.laz with
    | none => exact HT.fail
    | some laz => exact HT.pure' fun g h => ⟨h.1, L.fromL (Q := fun n => n < g.bo) hf h.2.1 h.2.2⟩
  | Nomm.n1 k, _, sup, goal, region => by
    unfold runLCM
    cases goal with
    | done =>
      refine HT.weak (P := fun _ => True) ?_ (fun _ _ => trivial)
      exact HT.bind' (HT.quiet QM.re' stab_true) fun r =>
        HT.bind' (ht_emitJ rfl (js_nil rfl) stab_true) fun o => HT.pure' fun g h => ⟨h.2, lg_ofSure _ _ _⟩
    | pick z o =>
      exact HT.ite' _ (HT.pure' fun g h => ⟨h.1.1, lg_ofSure _ _ _⟩)
        (HT.ite' _ (HT.pure' fun g h => ⟨h.1.2, lg_ofSure _ _ _⟩) (htl_bombL _))
    | next laz th =>
      exact HT.bind' (HT.weak (ht_medeL _ _ _) fun _ h => h.1) fun o => HT.pure' fun g h => ⟨h, lg_ofSure _ _ _⟩
  | Nomm.n3 p, h, sup, goal, region => by
    have ih := labRunMb env mono L hdm p h sup
    unfold runLCM
    cases goal with
    | pick z o =>
      refine HT.weak (P := GFL (Map := Map) (CGoalL.pick (S := S) z o)) ?_ (fun _ h => h.1)
      exact HT.bind' (HT.quiet QM.re' (stab_gfl (CGoalL.pick (S := S) z o))) fun r =>
        htl_tail ih rfl (js_two rfl fun g h => h) (stab_gfl (CGoalL.pick (S := S) z o)) (fun _ => lazyReg r) _
    | done =>
      refine HT.bind' (HT.conseq ht_doneBlocks (fun _ _ => trivial) (fun _ _ h => h)) fun a => ?_
      rcases a with ⟨o0, o1⟩
      exact HT.bind' (HT.quiet QM.re' (stab_and (stab_fresh _) (stab_fresh _))) fun r =>
        htl_tail ih rfl (js_two rfl fun g h => h) (stab_and (stab_fresh _) (stab_fresh _)) (fun _ => lazyReg r) _
    | next laz th =>
      refine HT.ite' _ (ih _ _) (HT.bind' (HT.weak (ht_collapse ⟨laz, th⟩) fun _ h => h.1) fun a => ?_)
      rcases a with _ | ⟨r, o⟩
      · exact HT.fail
      · refine HT.bind' (HT.conseq (ht_forl r o) (fun _ h => h r o rfl) (fun _ _ h => h)) fun x => ?_
        rcases x with ⟨z, o'⟩
        exact HT.bind' (HT.quiet QM.re' (stab_and (stab_fresh _) (stab_fresh _))) fun r' =>
          htl_tail ih rfl (js_two rfl fun g h => h) (stab_and (stab_fresh _) (stab_fresh _)) (fun _ => lazyReg r') _
  | Nomm.n4 p, h, sup, goal, region => by
    have ih := labRunMb env mono L hdm p h sup
    unfold runLCM
    cases goal with
    | done =>
      refine HT.weak (P := fun _ => True) ?_ (fun _ _ => trivial)
      exact HT.bind' (HT.quiet QM.re' stab_true) fun _ => HT.bind' (HT.quiet QM.re' stab_true) fun arg =>
        htl_tail ih rfl (js_nil rfl) stab_true (fun _ => lazyReg arg) _
    | pick z o =>
      refine HT.weak (P := GFL (Map := Map) (CGoalL.pick (S := S) z o)) ?_ (fun _ h => h.1)
      exact HT.bind' (HT.quiet QM.re' (stab_gfl (CGoalL.pick (S := S) z o))) fun _ =>
        HT.bind' (HT.quiet QM.re' (stab_gfl (CGoalL.pick (S := S) z o))) fun arg =>
          htl_tail ih rfl (js_two rfl fun g h => h) (stab_gfl (CGoalL.pick (S := S) z o)) (fun _ => lazyReg arg) _
    | next laz th =>
      refine HT.bind' (HT.weak (HT.frame (ht_collapse ⟨laz, th⟩) (stab_fresh th)) fun _ h => ⟨h.1, h.1⟩)
        fun a => ?_
      refine HT.bind' (Q := fun (nex : NextL S) (g : Comp.Gen Map) => Fresh g nex.th ∧ LG nex.goal g)
        (R := fun (x : Nat × Nat) (g : Comp.Gen Map) => Fresh g (jmp0 x.2)) ?_ fun x => ?_
      · cases a with
        | some x => exact HT.pure' fun g h => h.1 x.1 x.2 rfl
        | none =>
          refine HT.bind' (HT.conseq (ht_qf QM.re' th) (fun _ h => h.2) (fun _ _ h => h)) fun r => ?_
          exact HT.ite' _ (HT.pure' fun g h => fresh_jmp0 h) HT.fail
      · rcases x with ⟨pro, th'⟩
        exact HT.bind' (ht_qf QM.re' _) fun arg =>
          htl_tail ih rfl (js_hop fun g h => h) (stab_fresh _) (fun _ => lazyReg arg) _
  | Nomm.n5 p q, h, sup, goal, region => by
    have ihp := labRunMb env mono L hdm p h.1 sup
    have ihq := labRunMb env mono L hdm q h.2 sup
    unfold runLCM
    refine HT.weak (P := GFL (Map := Map) goal) ?_ (fun _ h => h.1)
    refine HT.bind' (HT.quiet QM.re' (stab_gfl goal)) fun rp => HT.bind' (HT.quiet QM.re' (stab_gfl goal)) fun rq =>
      HT.bind' (R := fun (o : Nat) (g : Comp.Gen Map) => Fresh g (jmp0 o)) ?_ fun o =>
        HT.weak (htl_bin L env.cod p ihp ihq _ _ _ _) fun g h => ⟨h, ll_ofSure _ _, ll_ofSure _ _⟩
    cases goal with
    | pick z o =>
      exact HT.conseq (ht_emitJ rfl (js_two rfl fun g h => h) (stab_gfl (CGoalL.pick (S := S) z o))) (fun _ h => h)
        (fun _ _ h => h.2)
    | done =>
      refine HT.bind' (HT.conseq ht_doneBlocks (fun _ _ => trivial) (fun _ _ h => h)) fun a => ?_
      rcases a with ⟨o0, o1⟩
      exact HT.conseq (ht_emitJ rfl (js_two rfl fun g h => h) (stab_and (stab_fresh _) (stab_fresh _)))
        (fun _ h => h) (fun _ _ h => h.2)
    | next laz th =>
      refine HT.bind' (HT.weak (HT.frame (ht_collapse ⟨laz, th⟩) (stab_fresh th)) fun _ h => ⟨h, h⟩) fun a => ?_
      cases a with
      | none =>
        refine HT.ite' _ ?_ HT.fail
        exact HT.conseq (ht_emitJ rfl (js_hop fun g h => fresh_jmp0 h) (stab_fresh th)) (fun _ h => h.2)
          (fun _ _ h => h.2)
      | some x =>
        rcases x with ⟨r, o⟩
        refine HT.bind' (HT.conseq (ht_forl r o) (fun _ h => h.1 r o rfl) (fun _ _ h => h)) fun x => ?_
        rcases x with ⟨z, o'⟩
        exact HT.conseq (ht_emitJ rfl (js_two rfl fun g h => h) (stab_and (stab_fresh _) (stab_fresh _)))
          (fun _ h => h) (fun _ _ h => h.2)
  | Nomm.n7 p q, h, sup, goal, region => by
    unfold runLCM
    exact HT.bind' (labRunMb env mono L hdm q h.2 (some p) goal region) fun nex =>
      HT.weak (labRunMb env mono L hdm p h.1 sup nex.goal region) fun _ h => h
  | Nomm.n10 a v q, h, sup, goal, region => by
    have ihv := labRunMb env mono L hdm v h.1 sup
    have ihq := labRunMb env mono L hdm q h.2 sup
    unfold runLCM
    refine HT.bind' (htl_simpleNextL _) fun next => HT.bind' (HT.weak (htl_intoL L _ _) fun g h => h) fun x => ?_
    rcases x with ⟨don, rec, o⟩
    refine HT.bind' (HT.weak (HT.frame (htl_pastL L env.cod ⟨rec, jmp0 o⟩ v region) (stab_ll don))
      fun g h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩) fun nexR => ?_
    exact HT.weak (htl_bin L env.cod q ihq ihv don nexR.laz nexR.th region) fun g h => ⟨h.1.1, h.2, h.1.2⟩
  | Nomm.n2 p q Option.none, h, sup, goal, region => by
    unfold runLCM
    rw [callLM_none]
    exact htl_callL L env p q sup (labRunMb env mono L hdm p h.1 sup) (labRunMb env mono L hdm q h.2 sup) goal region
  | Nomm.n2 p q (some (b, key)), h, sup, goal, region => by
    exact hdm sup p q b key (labRunMb env mono L hdm p h.1 sup) (labRunMb env mono L hdm q h.2 sup) goal region

/-- **`LabUniq` and `Fresh` at run level on `PlainD`** (`runLCM env true`,
direct calls included). -/
theorem labRunM_plainD (env : CallEnv) : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm),
    HRL (Map := Map) (runLCM (S := S) env true sup nm) :=
  labRunMb env true labSteps fun _ _ _ b key hp hq goal region => by
    unfold runLCM
    exact kdl_htl_callDM labSteps env b key hp hq goal region

/-! ## The liveness with direct calls -/

/-- **`LRL` for `runLCM env true`.** -/
abbrev kdlLRLM (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv)
    (sup : Option Nomm) (nm : Nomm) : Prop :=
  LRLR S Map (runLCM env true) sup nm

theorem kdl_lrl_of_lr {env : CallEnv} {sup : Option Nomm} {nm : Nomm}
    (h : LiveRun (Map := Map) IL JL (runLCM (S := S) env true sup nm)) : kdlLRLM S Map env sup nm :=
  fun K goal region g0 g1 nex hI _ hr => h K goal region g0 g1 nex hI hr

/-- **`%0`, both halves** (the run of `runLC`). -/
theorem kdl_liveRun_n0 (env : CallEnv) (sup : Option Nomm) (ax : Nat) :
    LiveRun (Map := Map) IL JL (runLCM (S := S) env true sup (Nomm.n0 ax)) := by
  intro K goal region g0 g1 nex hI h
  rw [runLCM_true env (plainN_noDirect (Nomm.n0 ax) trivial) sup goal region] at h
  exact liveRun_n0 env sup ax K goal region g0 g1 nex hI h

/-- **`%1`, both halves** (the run of `runLC`). -/
theorem kdl_liveRun_n1 (env : CallEnv) (sup : Option Nomm) (k : Noun) :
    LiveRun (Map := Map) IL JL (runLCM (S := S) env true sup (Nomm.n1 k)) := by
  intro K goal region g0 g1 nex hI h
  rw [runLCM_true env (plainN_noDirect (Nomm.n1 k) trivial) sup goal region] at h
  exact liveRun_n1 env sup k K goal region g0 g1 nex hI h

/-! ## The arms

Those of `liveRun_plainOfL` (`RawInvCLRunL.lean`, `RawInvCLConsArm.lean`,
`RawInvCLTen.lean`) over any model of the run, at `lcModM env true` with
`frameRunM_plainD` and `labRunM_plainD`. -/

/-- **The tail of `%5`** from the goal "`rq` at `o`": `JL` of the result,
and a register live at its entry is not `rp` and is live for that goal. -/
theorem kdl_five_tailL (env : CallEnv) (sup : Option Nomm) {p q : Nomm} (hp : PlainD p) (hq : PlainD q)
    (ihp : kdlLRLM S Map env sup p) (ihq : kdlLRLM S Map env sup q) {K : Nat → Nat → Prop} {region : List Nat}
    {rp rq o : Nat} {g3 g4 g5 g6 g7 : Comp.Gen Map} {nq nq' np nex : NextL S}
    (hI : IL K (CGoalL.next (ofSure (lazyReg (S := S) rq)) (jmp0 o)) g3)
    (hrp : rp < g3.re) (hdp : ¬ Defd g3.blocks rp) (hkp : HoonMap.get g3.cond rp = Option.none) (hne : rp ≠ rq)
    (h1 : runLCM env true sup q (CGoalL.next (ofSure (lazyReg (S := S) rq)) (jmp0 o)) region g3 = some (nq, g4))
    (h2 : pastL env.cod nq p region g4 = some (nq', g5))
    (h3 : runLCM env true sup p (CGoalL.next (ofSure (lazyReg (S := S) rp)) nq'.th) region g5 = some (np, g6))
    (h4 : copyL np nq'.laz g6 = some (nex, g7)) :
    JL K nex g7 ∧ ∀ r, LiveK (unpM g7) (fun x y => K x y ∨ lazK nex.th.there nex.laz x y) nex.th.there r →
      r ≠ rp ∧ GLiveKL (unpM g3) K (CGoalL.next (ofSure (lazyReg (S := S) rq)) (jmp0 o)) r :=
  five_tailL (lcModM env true) (frameRunM_plainD env) (labRunM_plainD env) sup hp hq ihp ihq hI hrp hdp hkp hne
    h1 h2 h3 h4

/-- **The arms not closed yet, in the `LRL` form.** -/
structure kdlArmsLL (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv) :
    Prop where
  cons : ∀ sup p q, PlainD p → PlainD q → kdlLRLM S Map env sup p → kdlLRLM S Map env sup q →
    kdlLRLM S Map env sup (Nomm.cons p q)
  n10 : ∀ sup a v q, PlainD v → PlainD q → kdlLRLM S Map env sup v → kdlLRLM S Map env sup q →
    kdlLRLM S Map env sup (Nomm.n10 a v q)
  dm : ∀ sup p q b key, PlainD p → PlainD q → kdlLRLM S Map env sup p → kdlLRLM S Map env sup q →
    kdlLRLM S Map env sup (Nomm.n2 p q (some (b, key)))

/-- **The run-level liveness with calls on all of `PlainD`**, with the label
clause, from the arms not closed yet. -/
theorem kdl_liveRun_plainOfL (env : CallEnv) (A : kdlArmsLL S Map env) :
    ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), kdlLRLM S Map env sup nm
  | Nomm.n0 ax, _, sup => kdl_lrl_of_lr (kdl_liveRun_n0 env sup ax)
  | Nomm.n1 k, _, sup => kdl_lrl_of_lr (kdl_liveRun_n1 env sup k)
  | Nomm.n3 p, h, sup => liveRun_n3L (lcModM env true) sup collapseSpecL forlSpecL (kdl_liveRun_plainOfL env A p h sup)
  | Nomm.n4 p, h, sup => liveRun_n4L (lcModM env true) sup collapseSpecL (kdl_liveRun_plainOfL env A p h sup)
  | Nomm.n5 p q, h, sup =>
    liveRun_n5L (lcModM env true) (frameRunM_plainD env) (labRunM_plainD env) sup h.1 h.2 (kdl_liveRun_plainOfL env A p h.1 sup) (kdl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.cons p q, h, sup =>
    A.cons sup p q h.1 h.2 (kdl_liveRun_plainOfL env A p h.1 sup) (kdl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.n7 p q, h, sup =>
    liveRun_n7L (lcModM env true) (frameRunM_plainD env) (labRunM_plainD env) sup h.2 (kdl_liveRun_plainOfL env A q h.2 (some p)) (kdl_liveRun_plainOfL env A p h.1 sup)
  | Nomm.n10 a v q, h, sup =>
    A.n10 sup a v q h.1 h.2 (kdl_liveRun_plainOfL env A v h.1 sup) (kdl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.n2 p q Option.none, h, sup =>
    liveRun_n2L (lcModM env true) (frameRunM_plainD env) (labRunM_plainD env) sup h.1 h.2 (kdl_liveRun_plainOfL env A p h.1 sup) (kdl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.n2 p q (some (b, key)), h, sup =>
    A.dm sup p q b key h.1 h.2 (kdl_liveRun_plainOfL env A p h.1 sup) (kdl_liveRun_plainOfL env A q h.2 sup)
  | Nomm.n6 _ _ _, h, _ => h.elim
  | Nomm.n11s _ _ _, h, _ => h.elim
  | Nomm.n11d _ _ _ _, h, _ => h.elim
  | Nomm.n12 _ _, h, _ => h.elim
  | Nomm.mean _ _ _ _ _, h, _ => h.elim

/-- The cons and `%10` arms in the `kdlLRLM` form, from the specs of
`+split` and `+into`. -/
theorem kdl_armsLL_of (env : CallEnv) (hS : SplitSpecL S Map) (hI : IntoSpecL S Map) :
    (∀ sup p q, PlainD p → PlainD q → kdlLRLM S Map env sup p → kdlLRLM S Map env sup q →
      kdlLRLM S Map env sup (Nomm.cons p q)) ∧
    (∀ sup a v q, PlainD v → PlainD q → kdlLRLM S Map env sup v → kdlLRLM S Map env sup q →
      kdlLRLM S Map env sup (Nomm.n10 a v q)) :=
  ⟨fun sup _ _ hp hq ihp ihq => liveRun_consL (lcModM env true) (frameRunM_plainD env) (labRunM_plainD env) sup hp hq ihp ihq hS, armsL_n10L hI (lcModM env true) (frameRunM_plainD env) (labRunM_plainD env)⟩

/-- **The run-level liveness with direct calls on `PlainD`**, from the arm
of the direct call alone (`hDM`, the field `dm` of `kdlArmsLL`): every other
arm is proved (cons and `%10` from `splitSpecL`, `intoSpecL`). -/
theorem liveRunM_plainD_of (env : CallEnv)
    (hDM : ∀ sup p q b key, PlainD p → PlainD q → kdlLRLM S Map env sup p → kdlLRLM S Map env sup q →
      kdlLRLM S Map env sup (Nomm.n2 p q (some (b, key)))) :
    ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm), kdlLRLM S Map env sup nm :=
  kdl_liveRun_plainOfL env ⟨(kdl_armsLL_of env splitSpecL intoSpecL).1, (kdl_armsLL_of env splitSpecL intoSpecL).2, hDM⟩

end Raw
end SkaModel
end Formalization

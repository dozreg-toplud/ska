import lemmas.Total.RetBody
import lemmas.Total.LiftS

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The run of a function body at mono `&` (track TOT, run eleven, 2026-12-21)

At mono `&` the model of `$` of `+run` is `liftS (runLCHR env snd true ..)` (`runModel true`,
`lemmas/Run/LawRun.lean`): a run in `CM`, with the plain `+split`, `+into`, `+copy`, and no soft call, so
`sofp.gen` stays empty.

The case lemmas of this directory are stated of `stepS env snd R` (the text of one case of `runLCS2`) over a run
`R` with `RunKeepsR env R` at the sub-formulas.  Here:

* `runMS env snd`: the lifted mono run on the states where no label names a part (`NoPart`), and outside them (a
  state the mono run never reaches) a run that keeps the bundle from every state (`runLCS2` at `[%0 1]`), so
  that `RunKeepsR env (runMS env snd)` can hold at EVERY state and the case lemmas need no clause "no part" at
  their intermediate states.
* `monoStep_*`: at a state with no part, the lifted mono case IS `stepS env snd (runMS env snd)` at that case
  (the lift equations of `LiftS.lean` and of the soft-call track, chained by `liftP_bind`, which carries "no
  part"), for every case but the direct call (`+mono-try-call`) and `%mean`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

open Classical in
/-- **The run at mono `&`, on every state**: the lifted `runLCHR` where no label names a part; elsewhere the run
of `[%0 1]`, which keeps the bundle from every state (`runKeeps_n0`). -/
noncomputable def runMS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : RunFn :=
  fun sup nm goal region s =>
    if NoPart s then liftS (runLCHR env snd true sup nm goal region) s
    else runLCS2 env snd sup (Nomm.n0 1) goal region s

section

variable {env : CallEnv} {snd : Nomm → NeedOrd → Bool}

theorem runMS_at {sup : Option Nomm} {nm : Nomm} {goal : CGoalL LS} {region : List Nat} {s : GenSf TM}
    (hs : NoPart s) : runMS env snd sup nm goal region s = liftS (runLCHR env snd true sup nm goal region) s :=
  if_pos hs

/-- **`RunKeepsR` of the mono run, from the states with no part.** -/
theorem runMS_keeps {nm : Nomm}
    (h : Hinted env.cod nm → ∀ (sup : Option Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM),
      NoPart s → Fresh s → GoalPre s goal →
      Ret (liftS (runLCHR env snd true sup nm goal region)) s (RunPost s goal)) :
    RunKeepsR env (runMS env snd) nm := by
  intro hh sup goal region s hf h0
  by_cases hs : NoPart s
  · exact Ret.congrS (runMS_at hs) (h hh sup goal region s hs hf h0)
  · exact Ret.congrS (show runMS env snd sup nm goal region s = _ from if_neg hs)
      ((runKeeps_n0 env snd _ 1).run trivial sup goal region s hf h0)

/-- A lifted step, then a continuation that is lifted where there is no part. -/
theorem lb {α β : Type} {y : CM TM α} {f : α → CMS TM β} {g : α → CM TM β}
    (hf : ∀ a (s : GenSf TM), NoPart s → f a s = liftS (g a) s) (s : GenSf TM) (hs : NoPart s) :
    (liftS y >>= f) s = liftS (y >>= g) s :=
  liftP_bind (fun _ _ => rfl) hf s hs

/-- A sub-run, then a continuation that is lifted where there is no part. -/
theorem rb {β : Type} {sup : Option Nomm} {nm : Nomm} {goal : CGoalL LS} {region : List Nat}
    {f : NextL LS → CMS TM β} {g : NextL LS → CM TM β}
    (hf : ∀ a (s : GenSf TM), NoPart s → f a s = liftS (g a) s) (s : GenSf TM) (hs : NoPart s) :
    (runMS env snd sup nm goal region >>= f) s = liftS (runLCHR env snd true sup nm goal region >>= g) s :=
  liftP_bind (fun _ hs => runMS_at hs) hf s hs

/-- The end of most cases: a sub-run, then `+copy` of what it hands back with a need that waited. -/
theorem rcopy {sup : Option Nomm} {nm : Nomm} {goal : CGoalL LS} {region : List Nat} (w : Lazy LS)
    (s : GenSf TM) (hs : NoPart s) :
    (runMS env snd sup nm goal region >>= fun nex => copyLS nex w) s =
      liftS (runLCHR env snd true sup nm goal region >>= fun nex => copyL nex w) s :=
  rb (fun nex s hs => copyLS_lift nex w s hs) s hs

/-! ## The cases that are the text of `stepS` -/

theorem monoStep_cons (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.cons p q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.cons p q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine liftP_bind (fun s hs => ?_) (fun goal' s hs => ?_) s hs
  · cases goal with
    | done =>
      dsimp only
      refine lb (fun r s hs => ?_) s hs
      refine lb (fun o s hs => ?_) s hs
      rfl
    | next laz th => rfl
    | pick z o => rfl
  · cases goal' with
    | done => rfl
    | pick z o =>
      dsimp only
      refine lb (fun o s hs => ?_) s hs
      refine rb (fun nex2 s hs => ?_) s hs
      refine lb (fun nex2' s hs => ?_) s hs
      exact rcopy _ s hs
    | next laz th =>
      dsimp only
      refine liftP_bind (splitLS_lift _) (fun x s hs => ?_) s hs
      obtain ⟨hed, tel, o⟩ := x
      dsimp only
      refine lb (fun nexh s hs => ?_) s hs
      refine rb (fun nex2 s hs => ?_) s hs
      refine lb (fun nex2' s hs => ?_) s hs
      exact rcopy _ s hs

theorem monoStep_n0 (sup : Option Nomm) (ax : Nat) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n0 ax) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n0 ax) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  by_cases h0 : ax = 0
  · rw [if_pos h0, if_pos h0]
    cases goal <;> rfl
  · rw [if_neg h0, if_neg h0]
    refine lb (fun nex s hs => ?_) s hs
    by_cases h1 : ax = 1
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]
      rw [cms_bind_some _ (softFrom_lift ax nex.laz s hs)]
      cases fromL ax nex.laz <;> rfl

theorem monoStep_n1 (sup : Option Nomm) (k : Noun) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n1 k) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n1 k) goal region) s := by
  simp only [stepS]
  cases goal with
  | next laz th =>
    simp only [runLCHR, runLCHG, runLCX]
    exact liftP_bind (medeLS_lift th k laz) (fun o _ _ => by rfl) s hs
  | done => simp only [runLCHR, runLCHG, runLC, runLCG, runLCX]
  | pick z o => simp only [runLCHR, runLCHG, runLC, runLCG, runLCX]

theorem monoStep_n3 (sup : Option Nomm) (p : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n3 p) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n3 p) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  cases goal with
  | next laz th =>
    dsimp only
    by_cases hn : noneEquivalentL laz = true
    · rw [if_pos hn, if_pos hn]; exact runMS_at hs
    · rw [if_neg hn, if_neg hn]
      refine liftP_bind (collapseLS_lift _) (fun a s hs => ?_) s hs
      cases a with
      | none => rfl
      | some x =>
        obtain ⟨r, o⟩ := x
        dsimp only
        refine lb (fun y s hs => ?_) s hs
        obtain ⟨z, o'⟩ := y
        dsimp only
        refine lb (fun r' s hs => ?_) s hs
        refine lb (fun oc s hs => ?_) s hs
        exact runMS_at hs
  | pick z o =>
    dsimp only
    refine lb (fun r s hs => ?_) s hs
    refine lb (fun oc s hs => ?_) s hs
    exact runMS_at hs
  | done =>
    dsimp only
    refine lb (fun y s hs => ?_) s hs
    obtain ⟨o0, o1⟩ := y
    dsimp only
    refine lb (fun r s hs => ?_) s hs
    refine lb (fun oc s hs => ?_) s hs
    exact runMS_at hs

theorem monoStep_n4 (sup : Option Nomm) (p : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n4 p) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n4 p) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  cases goal with
  | done =>
    dsimp only
    refine lb (fun pro s hs => ?_) s hs
    refine lb (fun arg s hs => ?_) s hs
    refine lb (fun o s hs => ?_) s hs
    exact runMS_at hs
  | pick z o =>
    dsimp only
    refine lb (fun pro s hs => ?_) s hs
    refine lb (fun arg s hs => ?_) s hs
    refine lb (fun o s hs => ?_) s hs
    exact runMS_at hs
  | next laz th =>
    dsimp only
    refine liftP_bind (collapseLS_lift _) (fun a s hs => ?_) s hs
    refine liftP_bind (fun s hs => ?_) (fun x s hs => ?_) s hs
    · cases a with
      | some x => rfl
      | none =>
        dsimp only
        refine lb (fun r s hs => ?_) s hs
        by_cases ha : th.args = []
        · rw [if_pos ha, if_pos ha]; rfl
        · rw [if_neg ha, if_neg ha]; rfl
    · obtain ⟨pro, th'⟩ := x
      dsimp only
      refine lb (fun arg s hs => ?_) s hs
      refine lb (fun o s hs => ?_) s hs
      exact runMS_at hs

theorem monoStep_n5 (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n5 p q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n5 p q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine lb (fun rp s hs => ?_) s hs
  refine lb (fun rq s hs => ?_) s hs
  refine liftP_bind (fun s hs => ?_) (fun o s hs => ?_) s hs
  · cases goal with
    | pick z o => rfl
    | done =>
      dsimp only
      refine lb (fun y s hs => ?_) s hs
      rfl
    | next laz th =>
      dsimp only
      refine liftP_bind (collapseLS_lift _) (fun a s hs => ?_) s hs
      cases a with
      | none =>
        dsimp only
        by_cases ha : th.args = []
        · rw [if_pos ha, if_pos ha]
        · rw [if_neg ha, if_neg ha]; rfl
      | some x =>
        obtain ⟨r, o⟩ := x
        dsimp only
        refine lb (fun y s hs => ?_) s hs
        rfl
  · refine rb (fun nexq s hs => ?_) s hs
    refine lb (fun nexq' s hs => ?_) s hs
    exact rcopy _ s hs

theorem monoStep_n6 (sup : Option Nomm) (p q r : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n6 p q r) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n6 p q r) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  cases goal with
  | next laz th =>
    dsimp only
    exact sixNextLCS_lift (Rp := runMS env snd sup p) (Rq := runMS env snd sup q) (Rr := runMS env snd sup r)
      (rp := runLCHR env snd true sup p) (rq := runLCHR env snd true sup q) (rr := runLCHR env snd true sup r)
      (fun _ _ _ hs => runMS_at hs) (fun _ _ _ hs => runMS_at hs) (fun _ _ _ hs => runMS_at hs)
      q r laz th region s hs
  | done =>
    dsimp only
    refine rb (fun nex1 s hs => ?_) s hs
    refine rb (fun nex0 s hs => ?_) s hs
    refine lb (fun yes s hs => ?_) s hs
    refine lb (fun nuh s hs => ?_) s hs
    refine lb (fun _ s hs => ?_) s hs
    refine lb (fun _ s hs => ?_) s hs
    by_cases h0 : nex0.th.args ≠ []
    · rw [if_pos h0, if_pos h0]; rfl
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : nex1.th.args ≠ []
      · rw [if_pos h1, if_pos h1]; rfl
      · rw [if_neg h1, if_neg h1]
        exact rcopy _ s hs
  | pick z o =>
    dsimp only
    refine rb (fun nex1 s hs => ?_) s hs
    refine rb (fun nex0 s hs => ?_) s hs
    refine lb (fun yes s hs => ?_) s hs
    refine lb (fun nuh s hs => ?_) s hs
    refine lb (fun _ s hs => ?_) s hs
    refine lb (fun _ s hs => ?_) s hs
    by_cases h0 : nex0.th.args ≠ []
    · rw [if_pos h0, if_pos h0]; rfl
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : nex1.th.args ≠ []
      · rw [if_pos h1, if_pos h1]; rfl
      · rw [if_neg h1, if_neg h1]
        exact rcopy _ s hs

theorem monoStep_n7 (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n7 p q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n7 p q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine rb (fun nex s hs => ?_) s hs
  exact runMS_at hs

theorem monoStep_n10 (sup : Option Nomm) (a : Nat) (v q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n10 a v q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n10 a v q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine lb (fun next s hs => ?_) s hs
  refine liftP_bind (intoLS_lift _ _) (fun x s hs => ?_) s hs
  obtain ⟨don, rec, o⟩ := x
  dsimp only
  refine lb (fun nexR s hs => ?_) s hs
  refine rb (fun nexDon s hs => ?_) s hs
  refine lb (fun nexDon' s hs => ?_) s hs
  exact rcopy _ s hs

theorem monoStep_n11s (sup : Option Nomm) (tag : Nat) (q : Nomm) (body : Noun) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n11s tag q body) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n11s tag q body) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  by_cases ht : (!(hintStatic tag)) = true
  · rw [if_pos ht, if_pos ht]; exact runMS_at hs
  · rw [if_neg ht, if_neg ht]
    refine lb (fun nex s hs => ?_) s hs
    refine lb (fun nex' s hs => ?_) s hs
    refine lb (fun epil s hs => ?_) s hs
    refine rb (fun nexFol s hs => ?_) s hs
    refine lb (fun nexFol' s hs => ?_) s hs
    refine lb (fun prol s hs => ?_) s hs
    rfl

theorem monoStep_n11d (sup : Option Nomm) (tag : Nat) (h q : Nomm) (body : Noun) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n11d tag h q body) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n11d tag h q body) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  by_cases ht : (!(hintDynamic tag)) = true
  · rw [if_pos ht, if_pos ht]
    refine rb (fun nexFol s hs => ?_) s hs
    by_cases hsafe : safeNomm h = true
    · rw [if_pos hsafe, if_pos hsafe]; rfl
    · rw [if_neg hsafe, if_neg hsafe]
      refine lb (fun nexFol' s hs => ?_) s hs
      exact rcopy _ s hs
  · rw [if_neg ht, if_neg ht]
    refine lb (fun nex s hs => ?_) s hs
    refine lb (fun nex' s hs => ?_) s hs
    refine lb (fun toke s hs => ?_) s hs
    refine lb (fun epil s hs => ?_) s hs
    refine rb (fun nexFol1 s hs => ?_) s hs
    refine lb (fun nexFol2 s hs => ?_) s hs
    refine lb (fun prol s hs => ?_) s hs
    exact rcopy _ s hs

theorem monoStep_n12 (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n12 p q) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n12 p q) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX]
  refine lb (fun nex s hs => ?_) s hs
  refine liftP_bind (kerfS_lift _) (fun x s hs => ?_) s hs
  obtain ⟨out, pro⟩ := x
  dsimp only
  refine lb (fun rPath s hs => ?_) s hs
  refine lb (fun rRef s hs => ?_) s hs
  refine lb (fun oSpy s hs => ?_) s hs
  refine rb (fun nexPath s hs => ?_) s hs
  refine lb (fun nexPath' s hs => ?_) s hs
  exact rcopy _ s hs

/-- The indirect call `[%2 p q ~]`. -/
theorem monoStep_n2i (sup : Option Nomm) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM)
    (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n2 p q Option.none) goal region s =
      liftS (runLCHR env snd true sup (Nomm.n2 p q Option.none) goal region) s := by
  simp only [stepS, callLS, runLCHR, runLCHG, runLCX, callLMR, callLR]
  refine lb (fun nex s hs => ?_) s hs
  refine liftP_bind (kerfS_lift _) (fun x s hs => ?_) s hs
  obtain ⟨out, pro⟩ := x
  dsimp only
  refine lb (fun rSub s hs => ?_) s hs
  refine lb (fun rFol s hs => ?_) s hs
  refine lb (fun o s hs => ?_) s hs
  refine rb (fun nexFol s hs => ?_) s hs
  refine lb (fun nexFol' s hs => ?_) s hs
  exact rcopy _ s hs

/-! ## The direct call at mono `&` (`+mono-try-call`, Hoon `+run`, the case `%2` with a bell, `?:  mono`)

`callDMR` (`lemmas/Run/Model/Ska/CompRingCall.lean`): the need of the callee gets registers, `monoBlocksR` makes
the optimistic and the pessimistic call block and the blocks of `+mono-try-call`, which take the subject in
`sub-pes` apart into those registers (a failed cell test goes to the pessimistic block); the argument is then
compiled toward the ONE register `sub-pes`.  No soft call, so the end of the case is `call_tail` at the need
`[%this sub-pes]`. -/

theorem Ret.liftBind {α β : Type} {x : CM TM α} {f : α → CM TM β} {s : GenSf TM} {P : α → GenSf TM → Prop}
    {Q : β → GenSf TM → Prop} (hx : Ret (Comp.liftS x) s P) (hf : ∀ a s', P a s' → Ret (Comp.liftS (f a)) s' Q) :
    Ret (Comp.liftS (x >>= f)) s Q := by
  rw [liftS_bind]
  exact Ret.bind hx hf

theorem re_retB (g : Gen TM) :
    Ret (re : CM TM Nat) g (fun r g' => r = g.re ∧ KeepsR g g' ∧ g'.re = g.re + 1 ∧ g'.bo = g.bo) :=
  (re_retR g).mono fun r g' h => by
    obtain ⟨hr, hg⟩ := h
    exact ⟨hr, by rw [hg]; exact (OnlyRe.step g).keepsR, by rw [hg], by rw [hg]⟩

/-- `+re` with the blocks as they were. -/
theorem re_retE (g : Gen TM) :
    Ret (re : CM TM Nat) g (fun r g' => r = g.re ∧ KeepsR g g' ∧ g'.re = g.re + 1 ∧ g'.bo = g.bo ∧
      g'.blocks = g.blocks ∧ g'.drop = g.drop) :=
  (re_retR g).mono fun r g' h => by
    obtain ⟨hr, hg⟩ := h
    exact ⟨hr, by rw [hg]; exact (OnlyRe.step g).keepsR, by rw [hg], by rw [hg], by rw [hg], by rw [hg]⟩

/-- **The loop of `+mono-try-call` returns** on a need with no `%lax` whose registers are below the register
`r` that holds the noun (they were allocated before it): its two crash sites are `%lax-in-a-shape` and a move of
a register into itself. -/
theorem monoTryLoop_ret (fail : Nat) : ∀ (ned : Need) (r o : Nat) (g : Gen TM), noLax ned = true →
    (∀ x ∈ flattenNeed ned, x < r) → r < g.re → Blk g o → o < g.bo → Blk g fail →
    Ret (monoTryLoop fail ned r o : CM TM Nat) g (fun o' g' => KeepsR g g' ∧ Blk g' o' ∧ o' < g'.bo) := by
  intro ned
  induction ned with
  | none =>
    intro r o g _ _ _ hb ho _
    exact Ret.pure ⟨KeepsR.refl g, hb, ho⟩
  | this rn =>
    intro r o g _ hx hr hb ho _
    simp only [monoTryLoop]
    have hne : ¬ r = rn := fun e => by have := hx rn (by simp [flattenNeed]); omega
    rw [if_neg hne]
    refine (emit_retT _ g (FinB.hop0 hb)).mono fun o' g' h => ?_
    obtain ⟨k, ho', hb', -, hbo⟩ := h
    exact ⟨k, hb', by omega⟩
  | lax gg rr h t _ _ =>
    intro r o g hl
    simp [noLax] at hl
  | pair h t ihh iht =>
    intro r o g hl hx hr hb ho hfl
    simp only [noLax, Bool.and_eq_true] at hl
    simp only [monoTryLoop]
    refine Ret.bind (re_retB g) fun rt g1 h1 => ?_
    obtain ⟨hrt, k1, hre1, hbo1⟩ := h1
    refine Ret.bind (re_retB g1) fun rh g2 h2 => ?_
    obtain ⟨hrh, k2, hre2, hbo2⟩ := h2
    have k12 : KeepsR g g2 := k1.trans k2
    refine Ret.bind (iht rt o g2 hl.2
      (fun x hx' => by have := hx x (by simp [flattenNeed, hx']); omega) (by omega) (hb.keep k12.keep)
      (by omega) (hfl.keep k12.keep)) fun ot g3 h3 => ?_
    obtain ⟨k3, hb3, ho3⟩ := h3
    have r3 : g2.re ≤ g3.re := k3.re
    refine Ret.bind (ihh rh ot g3 hl.1
      (fun x hx' => by have := hx x (by simp [flattenNeed, hx']); omega) (by omega) hb3 ho3
      (hfl.keep (k12.trans k3).keep)) fun oh g4 h4 => ?_
    obtain ⟨k4, hb4, ho4⟩ := h4
    refine Ret.bind (emit_retT _ g4 (FinB.hop0 hb4)) fun os g5 h5 => ?_
    obtain ⟨k5, hos, hb5, hre5, hbo5⟩ := h5
    refine (emit_retT _ g5 (FinB.clq (z := jmp0 os) (o := jmp0 fail) hb5 rfl
      (hfl.keep (((k12.trans k3).trans k4).trans k5).keep) rfl)).mono fun o' g6 h6 => ?_
    obtain ⟨k6, ho6, hb6, -, hbo6⟩ := h6
    exact ⟨(((k12.trans k3).trans k4).trans k5).trans k6, hb6, by omega⟩
  | both rn h t ihh iht =>
    intro r o g hl hx hr hb ho hfl
    simp only [noLax, Bool.and_eq_true] at hl
    simp only [monoTryLoop]
    refine Ret.bind (re_retB g) fun rt g1 h1 => ?_
    obtain ⟨hrt, k1, hre1, hbo1⟩ := h1
    refine Ret.bind (re_retB g1) fun rh g2 h2 => ?_
    obtain ⟨hrh, k2, hre2, hbo2⟩ := h2
    have k12 : KeepsR g g2 := k1.trans k2
    refine Ret.bind (iht rt o g2 hl.2
      (fun x hx' => by have := hx x (by simp [flattenNeed, hx']); omega) (by omega) (hb.keep k12.keep)
      (by omega) (hfl.keep k12.keep)) fun ot g3 h3 => ?_
    obtain ⟨k3, hb3, ho3⟩ := h3
    have r3 : g2.re ≤ g3.re := k3.re
    refine Ret.bind (ihh rh ot g3 hl.1
      (fun x hx' => by have := hx x (by simp [flattenNeed, hx']); omega) (by omega) hb3 ho3
      (hfl.keep (k12.trans k3).keep)) fun oh g4 h4 => ?_
    obtain ⟨k4, hb4, ho4⟩ := h4
    have hne : ¬ r = rn := fun e => by have := hx rn (by simp [flattenNeed]); omega
    rw [if_neg hne]
    refine Ret.bind (emit_retT _ g4 (FinB.hop0 hb4)) fun os g5 h5 => ?_
    obtain ⟨k5, hos, hb5, hre5, hbo5⟩ := h5
    refine (emit_retT _ g5 (FinB.clq (z := jmp0 os) (o := jmp0 fail) hb5 rfl
      (hfl.keep (((k12.trans k3).trans k4).trans k5).keep) rfl)).mono fun o' g6 h6 => ?_
    obtain ⟨k6, ho6, hb6, -, hbo6⟩ := h6
    exact ⟨(((k12.trans k3).trans k4).trans k5).trans k6, hb6, by omega⟩

/-- What the call blocks at mono `&` leave: the register `sub-pes` is new, the call block is a block. -/
def MonoBlk (g : Gen TM) (x : Nat × Nat) (g' : Gen TM) : Prop :=
  KeepsR g g' ∧ g.re ≤ x.1 ∧ x.1 < g'.re ∧ Blk g' x.2 ∧ x.2 < g'.bo

/-- The tail call at mono `&`: the two blocks and `+mono-try-call`. -/
theorem monoJump_ret (b : Bell) (rin : Option Noun) {subNed : Need} (g : Gen TM) (hnl : noLax subNed = true)
    (hrg : ∀ x ∈ flattenNeed subNed, x < g.re) :
    Ret (do
        let subPes ← re
        let opt ← emit ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩
        let pes ← emit ⟨[], [], jumpOpR b rin (some subPes) (flattenNeed subNed)⟩
        let o ← monoTryCall subNed opt subPes pes
        pure (subPes, o) : CM TM (Nat × Nat)) g (MonoBlk g) := by
  refine Ret.bind (re_retB g) fun subPes g1 h1 => ?_
  obtain ⟨hsp, k1, hre1, hbo1⟩ := h1
  refine Ret.bind (emit_retT _ g1 (FinB.jumpOp _ _ _ _)) fun opt g2 h2 => ?_
  obtain ⟨k2, hopt, hb2, hre2, hbo2⟩ := h2
  refine Ret.bind (emit_retT _ g2 (FinB.jumpOp _ _ _ _)) fun pes g3 h3 => ?_
  obtain ⟨k3, -, hb3, hre3, hbo3⟩ := h3
  refine Ret.bind (monoTryLoop_ret pes subNed subPes opt g3 hnl (fun x hx => by have := hrg x hx; omega)
    (by omega) (hb2.keep k3.keep) (by omega) hb3) fun o g4 h4 => ?_
  obtain ⟨k4, hb4, ho4⟩ := h4
  have r4 : g3.re ≤ g4.re := k4.re
  exact Ret.pure ⟨((k1.trans k2).trans k3).trans k4, by show g.re ≤ subPes; omega,
    by show subPes < g4.re; omega, hb4, ho4⟩

/-- The call that returns at mono `&`, past `+kerf`: the merge block, the two call blocks, `+mono-try-call`. -/
theorem monoKerf_ret (b : Bell) (rin key : Option Noun) {subNed : Need} (out pro : Nat) (g : Gen TM)
    (hnl : noLax subNed = true) (hrg : ∀ x ∈ flattenNeed subNed, x < g.re) (hout : Blk g out) :
    Ret (do
        let merged ← re
        let subPes ← re
        let merge ← emit ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩
        let proOpt ← re
        let proPes ← re
        let opt ← emit ⟨[], [callOpR b rin key Option.none (flattenNeed subNed) proOpt],
          Termin.hop ⟨[some proOpt], merge⟩⟩
        let pes ← emit ⟨[], [callOpR b rin key (some subPes) (flattenNeed subNed) proPes],
          Termin.hop ⟨[some proPes], merge⟩⟩
        let o ← monoTryCall subNed opt subPes pes
        pure (subPes, o) : CM TM (Nat × Nat)) g (MonoBlk g) := by
  refine Ret.bind (re_retB g) fun merged g0 h0 => ?_
  obtain ⟨-, k0, hre0, hbo0⟩ := h0
  refine Ret.bind (re_retB g0) fun subPes g1 h1 => ?_
  obtain ⟨hsp, k1, hre1, hbo1⟩ := h1
  refine Ret.bind (emit_retC _ g1 (FinB.hop0 (hout.keep (k0.trans k1).keep))) fun merge g1a h => ?_
  obtain ⟨k1a, rfl, -, hre1a, hbo1a, hmb, -⟩ := h
  -- a jump with an argument into the merge block, which has a parameter
  have hm : ∀ (g' : Gen TM) (body : List Pole) (a : Nat), g'.drop = g1a.drop →
      HoonMap.get g'.blocks g1.bo = HoonMap.get g1a.blocks g1.bo →
      FinB g' ⟨[], body, Termin.hop ⟨[some a], g1.bo⟩⟩ := fun g' body a hd hbk =>
    FinB.hopA (hmb.elim (fun h => Or.inl (hd.trans h))
      (fun h => Or.inr ⟨_, hbk.trans h, fun _ => List.cons_ne_nil _ _⟩))
  refine Ret.bind (re_retE g1a) fun proOpt g1b h => ?_
  obtain ⟨-, k1b, hre1b, hbo1b, hbl1b, hdr1b⟩ := h
  refine Ret.bind (re_retE g1b) fun proPes g1c h => ?_
  obtain ⟨-, k1c, hre1c, hbo1c, hbl1c, hdr1c⟩ := h
  refine Ret.bind (emit_retC _ g1c (hm _ _ _ (by rw [hdr1c, hdr1b]) (by rw [hbl1c, hbl1b]))) fun opt g2 h2 => ?_
  obtain ⟨k2, hopt, hb2, hre2, hbo2, -, hsame2⟩ := h2
  refine Ret.bind (emit_retT _ g2 (hm _ _ _ (by rw [k2.keep.drop, hdr1c, hdr1b])
    (by rw [hsame2 _ (by omega), hbl1c, hbl1b]))) fun pes g3 h3 => ?_
  obtain ⟨k3, -, hb3, hre3, hbo3⟩ := h3
  refine Ret.bind (monoTryLoop_ret pes subNed subPes opt g3 hnl (fun x hx => by have := hrg x hx; omega)
    (by omega) (hb2.keep k3.keep) (by omega) hb3) fun o g4 h4 => ?_
  obtain ⟨k4, hb4, ho4⟩ := h4
  have r4 : g3.re ≤ g4.re := k4.re
  exact Ret.pure ⟨((((((k0.trans k1).trans k1a).trans k1b).trans k1c).trans k2).trans k3).trans k4,
    by show g.re ≤ subPes; omega, by show subPes < g4.re; omega, hb4, ho4⟩

/-- **The call blocks at mono `&` return**, from a state with no part. -/
theorem monoBlocksR_ret (b : Bell) (rin key : Option Noun) {subNed : Need} {goal : CGoalL LS} {sA : GenSf TM}
    (hsA : NoPart sA) (hfA : Fresh sA) (h0 : GoalPre sA goal) (hnl : noLax subNed = true)
    (hrg : ∀ x ∈ flattenNeed subNed, x < sA.g.re) :
    Ret (Comp.liftS (monoBlocksR b rin key subNed goal) : CMS TM (Nat × Nat)) sA (fun x s6 => KeepsM sA s6 ∧
      sA.g.re ≤ x.1 ∧ x.1 < s6.g.re ∧ Blk s6.g x.2 ∧ x.2 < s6.g.bo) := by
  have jump : Ret (Comp.liftS (monoBlocksR b rin Option.none subNed (CGoalL.done : CGoalL LS)) : CMS TM (Nat × Nat)) sA
      (fun x s6 => KeepsM sA s6 ∧ sA.g.re ≤ x.1 ∧ x.1 < s6.g.re ∧ Blk s6.g x.2 ∧ x.2 < s6.g.bo) := by
    refine (Ret.liftS (monoJump_ret b rin sA.g hnl hrg)).mono fun x s6 h => ?_
    obtain ⟨⟨k, h1, h2, h3, h4⟩, hsoft, hsofp⟩ := h
    exact ⟨(KeepsL.mk k hsofp (SoftHeads.of_eq (by rw [hsoft]))).keepsM, h1, h2, h3, h4⟩
  cases key <;> cases goal <;> first | exact jump | skip
  all_goals
    simp only [monoBlocksR]
    refine Ret.liftBind (simpleNextS_keeps hfA h0) fun nex s1 h1 => ?_
    obtain ⟨k1, hg1, ht1, he1, hr1⟩ := h1
    have hf1 : Fresh s1 := hfA.keepM k1.keepsM
    have hs1 : NoPart s1 := fun l => by rw [k1.sofp]; exact hsA l
    refine Ret.liftBind (Ret.congrS (kerfS_lift nex s1 hs1).symm (kerfS_keeps hf1 hg1 ht1)) fun x s2 h2 => ?_
    obtain ⟨out, pro⟩ := x
    obtain ⟨km, -, hbo⟩ := h2
    have r1 : sA.g.re ≤ s1.g.re := k1.g.re
    have r2 : s1.g.re ≤ s2.g.re := km.g.re
    refine (Ret.liftS (monoKerf_ret b rin _ out pro s2.g hnl
      (fun x hx => by have := hrg x hx; omega) hbo)).mono fun x s6 h => ?_
    obtain ⟨⟨k, h1, h2, h3, h4⟩, hsoft, hsofp⟩ := h
    exact ⟨(k1.keepsM.trans km).trans (KeepsL.mk k hsofp (SoftHeads.of_eq (by rw [hsoft]))).keepsM,
      by omega, h2, h3, h4⟩

/-- The end of a direct call (`call_tail`), lifted. -/
theorem callTail_lift (sup : Option Nomm) (p q : Nomm) (region : List Nat) (nexArg : NextL LS) (s : GenSf TM)
    (hs : NoPart s) :
    (do
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else runMS env snd sup q (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
        let nexFol ← Comp.liftS (pastL env.cod nexFol p region)
        let nexSub ← runMS env snd sup p (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz : CMS TM (NextL LS)) s =
      Comp.liftS (do
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else runLCHR env snd true sup q (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM TM (NextL LS))
        let nexFol ← pastL env.cod nexFol p region
        let nexSub ← runLCHR env snd true sup p (CGoalL.next nexArg.laz nexFol.th) region
        copyL nexSub nexFol.laz) s := by
  refine liftP_bind (fun s hs => ?_) (fun nexFol s hs => ?_) s hs
  · by_cases hsafe : safeFolFol q = true
    · rw [if_pos hsafe, if_pos hsafe]; rfl
    · rw [if_neg hsafe, if_neg hsafe]; exact runMS_at hs
  · refine lb (fun nexFol' s hs => ?_) s hs
    exact rcopy _ s hs

/-- **`[%2 p q [b key]]` at mono `&`**, where the need of the callee is defined and is a shape with `ShapeOK`
(the same static clause as at mono `|`). -/
theorem monoKeeps_n2d {p q : Nomm} {b : Bell} {key : Option Noun}
    (hb : ∃ n, memoNeed key (env.need b) = some n ∧ ShapeOK n)
    (hp : RunKeepsR env (runMS env snd) p) (hq : RunKeepsR env (runMS env snd) q) :
    RunKeepsR env (runMS env snd) (Nomm.n2 p q (some (b, key))) := by
  refine runMS_keeps fun hh sup goal region s hs hf h0 => ?_
  obtain ⟨-, hhp, hhq⟩ := hh
  obtain ⟨bNed, hbn, hsh⟩ := hb
  simp only [runLCHR, runLCHG, runLCX, callLMR, callDMR]
  by_cases hdrop : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
  · obtain ⟨laz, th, rfl, hd⟩ := hdrop
    simp only [hd, if_true]
    have A : ArgPost s s Need.none ⟨ofSure Sure.bunt, th⟩ :=
      ⟨KeepsF.refl s, hf, GoalOK.bunt s, h0.2, fun e he => (by cases he),
        fun x hx => (by rw [lazRegs_bunt] at hx; cases hx), fun _ _ h => h⟩
    exact Ret.congrS (callTail_lift sup p q region ⟨ofSure Sure.bunt, th⟩ s hs).symm
      ((call_tail hp hq hhp hhq sup region hf (KeepsF.refl s) (Retire.ofL (KeepsL.refl s) _) A
        (fun x hx => by cases hx)).mono fun _ _ P => P.1)
  · split
    · rename_i th heq
      exfalso
      cases goal with
      | next laz th' =>
        have hnd' : ¬ (env.pure b && noneEquivalentL laz) = true := fun h => hdrop ⟨laz, th', rfl, h⟩
        simp [hnd'] at heq
      | pick z o => simp at heq
      | done => simp at heq
    · rw [hbn]
      dsimp only
      refine Ret.liftBind (Ret.liftS (allocRegs_ret bNed s.g hsh)) fun subNed sA hA => ?_
      obtain ⟨⟨hor, hnd', hrg, hnp, hnl, hto⟩, hsoftA, hsofpA⟩ := hA
      have kA : KeepsL s sA := ⟨hor.keepsR, hsofpA, SoftHeads.of_eq hsoftA⟩
      have hfA : Fresh sA := hf.keepM kA.keepsM
      have hsA : NoPart sA := fun l => by rw [hsofpA]; exact hs l
      refine Ret.liftBind (monoBlocksR_ret b (env.ring b) key hsA hfA (h0.keepL kA) hnl
        (fun x hx => (hrg x hx).2)) fun x s6 h6 => ?_
      obtain ⟨subPes, cb⟩ := x
      obtain ⟨km, hlo, hhi, hblk, hcb⟩ := h6
      have hlo' : sA.g.re ≤ subPes := hlo
      have hhi' : subPes < s6.g.re := hhi
      have hs6 : NoPart s6 := fun l => km.none (hsA l)
      have hf6 : Fresh s6 := hfA.keepM km
      have rA : s.g.re ≤ sA.g.re := kA.g.re
      have A : ArgPost s6 s6 (Need.this subPes) ⟨ofSure ⟨Need.this subPes, HoonSet.empty⟩, jmp0 cb⟩ :=
        ArgPost.plain hf6 ⟨by simp [flattenNeed], fun x hx => by
          have : x = subPes := by simpa [flattenNeed] using hx
          omega⟩ trivial ⟨rfl, hblk, hs6 cb, hcb⟩
      dsimp only
      exact Ret.congrS (callTail_lift sup p q region ⟨ofSure (lazyReg subPes), jmp0 cb⟩ s6 hs6).symm
        ((call_tail (goal := goal) hp hq hhp hhq sup region hf (kA.keepsM.keepsF.trans km.keepsF)
          (fun l p' hp' => absurd hp' (by rw [hs l]; exact fun e => by cases e)) A
          (fun x hx => by
            have : x = subPes := by simpa [flattenNeed] using hx
            omega)).mono fun _ _ P => P.1)

/-! ## `%mean` at mono `&`

With a constant of `+mean-konst` the case is the text of `stepS` (the need of the arm is `[%none ~]`, which
`+sound` passes, so there is no soft call).  With no constant it is the dynamic hint with the tag `%mean` (Hoon
`+run`, the case `%mean`, `?:  mono`): the text of `stepS` at `[%11 [%mean p] q]`, so (CALLED) asks nothing of
the bell there. -/

theorem monoStep_meanK (hsnd : SndOK snd) (sup : Option Nomm) (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) {n : Noun} (hk : meanKonst env b = some n) (goal : CGoalL LS) (region : List Nat)
    (s : GenSf TM) (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.mean p b q body k) goal region s =
      liftS (runLCHR env snd true sup (Nomm.mean p b q body k) goal region) s := by
  simp only [stepS, runLCHR, runLCHG, runLCX, hk]
  refine lb (fun subNed s hs => ?_) s hs
  refine lb (fun nex s hs => ?_) s hs
  refine lb (fun nex' s hs => ?_) s hs
  refine lb (fun epil s hs => ?_) s hs
  refine rb (fun nexFol1 s hs => ?_) s hs
  refine lb (fun nexFol2 s hs => ?_) s hs
  refine lb (fun prol s hs => ?_) s hs
  have hsn : snd p NeedOrd.none = true := (hsnd p).1
  simp only [hsn, if_true, Bool.not_true, Bool.false_eq_true, if_false, pure_bind]
  exact rcopy _ s hs

theorem monoStep_meanD (sup : Option Nomm) (p q : Nomm) (b : Bell) (body : Noun)
    (k : Option Noun) (hk : meanKonst env b = Option.none) (goal : CGoalL LS) (region : List Nat)
    (s : GenSf TM) (hs : NoPart s) :
    stepS env snd (runMS env snd) sup (Nomm.n11d Tag.mean p q body) goal region s =
      liftS (runLCHR env snd true sup (Nomm.mean p b q body k) goal region) s := by
  have ht : (!(hintDynamic Tag.mean)) = false := by decide
  simp only [stepS, runLCHR, runLCHG, runLCX, hk, ht, Bool.false_eq_true, if_false, if_true]
  refine lb (fun nex s hs => ?_) s hs
  refine lb (fun nex' s hs => ?_) s hs
  refine lb (fun toke s hs => ?_) s hs
  refine lb (fun epil s hs => ?_) s hs
  refine rb (fun nexFol1 s hs => ?_) s hs
  refine lb (fun nexFol2 s hs => ?_) s hs
  refine lb (fun prol s hs => ?_) s hs
  exact rcopy _ s hs

/-- A case that is the text of `stepS`: from the case lemma at the mono run. -/
theorem RunKeepsR.ofStep {nm : Nomm}
    (e : ∀ (sup : Option Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM), NoPart s →
      stepS env snd (runMS env snd) sup nm goal region s = Comp.liftS (runLCHR env snd true sup nm goal region) s)
    (h : StepKeeps env snd (runMS env snd) nm) : RunKeepsR env (runMS env snd) nm :=
  runMS_keeps fun hh sup goal region s hs hf h0 =>
    Ret.congrS (e sup goal region s hs).symm (h hh sup goal region s hf h0)

/-- **`[%mean p b q]` at mono `&`**: no hypothesis on the bell. -/
theorem monoKeeps_mean (hsnd : SndOK snd) {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun}
    (hp : RunKeepsR env (runMS env snd) p) (hq : RunKeepsR env (runMS env snd) q) :
    RunKeepsR env (runMS env snd) (Nomm.mean p b q body k) := by
  cases hk : meanKonst env b with
  | some n =>
    exact RunKeepsR.ofStep (fun sup goal region s hs => monoStep_meanK hsnd sup p q b body k hk goal region s hs)
      (runKeeps_mean hsnd (fun h => by rw [hk] at h; cases h) hp hq)
  | none =>
    refine runMS_keeps fun hh sup goal region s hs hf h0 => ?_
    exact Ret.congrS (monoStep_meanD sup p q b body k hk goal region s hs).symm
      (runKeeps_n11d (tag := Tag.mean) (body := body) hsnd hp hq ⟨⟨true, rfl⟩, hh.1, hh.2⟩ sup goal region s hf h0)

/-! ## The induction at mono `&` -/

/-- (CALLED) at mono `&`: as `Called`, but `[%mean p b q]` asks nothing of the bell (with no constant the case
is a dynamic hint: it never reads `+callee-need`; row `totNeedDef` at mono `&`, section 10.1 of the report). -/
def CalledM (env : CallEnv) : Nomm → Prop
  | Nomm.cons p q => CalledM env p ∧ CalledM env q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info =>
      (∀ b key, info = some (b, key) → ∃ n, memoNeed key (env.need b) = some n ∧ ShapeOK n) ∧
        CalledM env p ∧ CalledM env q
  | Nomm.n3 p => CalledM env p
  | Nomm.n4 p => CalledM env p
  | Nomm.n5 p q => CalledM env p ∧ CalledM env q
  | Nomm.n6 p q r => CalledM env p ∧ CalledM env q ∧ CalledM env r
  | Nomm.n7 p q => CalledM env p ∧ CalledM env q
  | Nomm.n10 _ v q => CalledM env v ∧ CalledM env q
  | Nomm.n11s _ q _ => CalledM env q
  | Nomm.n11d _ h q _ => CalledM env h ∧ CalledM env q
  | Nomm.n12 p q => CalledM env p ∧ CalledM env q
  | Nomm.mean p _ q _ _ => CalledM env p ∧ CalledM env q

/-- (CALLED) of mono `|` gives (CALLED) of mono `&`. -/
theorem Called.toM : ∀ {nm : Nomm}, Called env nm → CalledM env nm
  | Nomm.cons _ _, c => ⟨Called.toM c.1, Called.toM c.2⟩
  | Nomm.n0 _, _ => trivial
  | Nomm.n1 _, _ => trivial
  | Nomm.n2 _ _ _, c => ⟨c.1, Called.toM c.2.1, Called.toM c.2.2⟩
  | Nomm.n3 p, c => Called.toM (nm := p) c
  | Nomm.n4 p, c => Called.toM (nm := p) c
  | Nomm.n5 _ _, c => ⟨Called.toM c.1, Called.toM c.2⟩
  | Nomm.n6 _ _ _, c => ⟨Called.toM c.1, Called.toM c.2.1, Called.toM c.2.2⟩
  | Nomm.n7 _ _, c => ⟨Called.toM c.1, Called.toM c.2⟩
  | Nomm.n10 _ _ _, c => ⟨Called.toM c.1, Called.toM c.2⟩
  | Nomm.n11s _ q _, c => Called.toM (nm := q) c
  | Nomm.n11d _ _ _ _, c => ⟨Called.toM c.1, Called.toM c.2⟩
  | Nomm.n12 _ _, c => ⟨Called.toM c.1, Called.toM c.2⟩
  | Nomm.mean _ _ _ _ _, c => ⟨Called.toM c.2.1, Called.toM c.2.2⟩

/-- **The induction at mono `&`**: under (SND), (CALLED) in the form `CalledM` and (N10-AXIS), the mono run has
`RunKeepsR` at every nomm. -/
theorem runKeepsM_of (hsnd : SndOK snd) :
    ∀ nm : Nomm, CalledM env nm → Axis10 nm → RunKeepsR env (runMS env snd) nm
  | Nomm.cons p q, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_cons sup p q goal region s hs)
        (runKeeps_cons (runKeepsM_of hsnd p c.1 x.1) (runKeepsM_of hsnd q c.2 x.2))
  | Nomm.n0 ax, _, _ =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n0 sup ax goal region s hs) (runKeeps_n0 env snd _ ax)
  | Nomm.n1 k, _, _ =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n1 sup k goal region s hs) (runKeeps_n1 env snd _ k)
  | Nomm.n2 p q Option.none, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n2i sup p q goal region s hs)
        (runKeeps_n2i (runKeepsM_of hsnd p c.2.1 x.1) (runKeepsM_of hsnd q c.2.2 x.2))
  | Nomm.n2 p q (some (b, key)), c, x =>
      monoKeeps_n2d (c.1 b key rfl) (runKeepsM_of hsnd p c.2.1 x.1) (runKeepsM_of hsnd q c.2.2 x.2)
  | Nomm.n3 p, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n3 sup p goal region s hs)
        (runKeeps_n3 (runKeepsM_of hsnd p c x))
  | Nomm.n4 p, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n4 sup p goal region s hs)
        (runKeeps_n4 (runKeepsM_of hsnd p c x))
  | Nomm.n5 p q, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n5 sup p q goal region s hs)
        (runKeeps_n5 (runKeepsM_of hsnd p c.1 x.1) (runKeepsM_of hsnd q c.2 x.2))
  | Nomm.n6 p q r, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n6 sup p q r goal region s hs)
        (runKeeps_n6 (lerfOK x.2.1 x.2.2) (runKeepsM_of hsnd p c.1 x.1) (runKeepsM_of hsnd q c.2.1 x.2.1)
          (runKeepsM_of hsnd r c.2.2 x.2.2))
  | Nomm.n7 p q, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n7 sup p q goal region s hs)
        (runKeeps_n7 (runKeepsM_of hsnd p c.1 x.1) (runKeepsM_of hsnd q c.2 x.2))
  | Nomm.n10 a v q, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n10 sup a v q goal region s hs)
        (runKeeps_n10 x.1 (runKeepsM_of hsnd v c.1 x.2.1) (runKeepsM_of hsnd q c.2 x.2.2))
  | Nomm.n11s tag q body, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n11s sup tag q body goal region s hs)
        (runKeeps_n11s hsnd (runKeepsM_of hsnd q c x))
  | Nomm.n11d tag hh q body, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n11d sup tag hh q body goal region s hs)
        (runKeeps_n11d hsnd (runKeepsM_of hsnd hh c.1 x.1) (runKeepsM_of hsnd q c.2 x.2))
  | Nomm.n12 p q, c, x =>
      RunKeepsR.ofStep (fun sup goal region s hs => monoStep_n12 sup p q goal region s hs)
        (runKeeps_n12 (runKeepsM_of hsnd p c.1 x.1) (runKeepsM_of hsnd q c.2 x.2))
  | Nomm.mean p b q body k, c, x =>
      monoKeeps_mean hsnd (runKeepsM_of hsnd p c.1 x.1) (runKeepsM_of hsnd q c.2 x.2)

/-! ## The run of a function body at mono `&` returns -/

theorem noPart_gen0 : NoPart (GenSf.ofGen (gen0 : Gen TM)) := fun l => HoonMap.get_empty l

/-- **The run of a function body at mono `&` returns** (`+compile-unary`: `runModel true` on `[%done ~]` from
the empty state), and hands back the bundle (`RunPost`).  The statics are those of mono `|`, with (CALLED) in
the form `CalledM`; there is no (SOF): at mono `&` the test of a soft call is never read. -/
theorem runBodyM_ret (hsnd : SndOK snd) {nm : Nomm} (hh : Hinted env.cod nm) (hc : CalledM env nm)
    (hx : Axis10 nm) :
    ∃ r s', runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done r s' :=
  Ret.congrS (runMS_at (env := env) (snd := snd) noPart_gen0).symm
    (runKeepsM_of hsnd nm hc hx hh Option.none CGoalL.done [] _ fresh_gen0 trivial)

/-- The same at the instance of `+sound`: (SND) is gone. -/
theorem runBodyM_ret_inst {code : Bell → Option Nomm} {nm : Nomm} (hh : Hinted env.cod nm)
    (hc : CalledM env nm) (hx : Axis10 nm) :
    ∃ r s', runModel true env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (r, s') ∧
      RunPost (GenSf.ofGen gen0) CGoalL.done r s' :=
  runBodyM_ret (sndOK_sndOf code) hh hc hx

end

end Formalization.SkaModel.Total

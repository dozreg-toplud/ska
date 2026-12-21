import lemmas.Total.RetInd
import lemmas.Total.LiftS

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

end

end Formalization.SkaModel.Total

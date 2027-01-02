import proofs.Total.DemBridge

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The model's walks are monotone in the needs they are given ((L1) of the bridge)

For the links of the cache-threading arms in the final-cache form (`+callee-need`, `+callee-compiled`, the
`+callee-need` sites of `+run` and `+run-shape`): the Nock walks with a cache that grows (a callee outside the SCC is
compiled on demand, Hoon 5403), the model walks with ONE environment, read off the final cache.  The step of that
induction: a sub-walk that returns under the needs of a cache returns the same under the needs of every larger cache.

* `SLe f g`: the order of two computations in a state monad over `Option`: where `f` returns, `g` returns the same.
* `runShape_le` (THEOREM): `+run-shape` (`runShape`), at every nomm, goal and state.  The two environments
  differ in `need` and `sure` alone; the needs grow (`NeedLe`), the sure needs agree where the smaller environment
  has a need (`SureAt`).  Nothing is asked where the smaller one has no need: a dropped pure call reads nothing; a
  call with a cell key takes `this` without `+callee-need` (Hoon 5266) and reads the sure need for `+need-soft`
  alone, which is `|` at `this` whatever the sure need (`needSoft`); every other read of an absent need crashes.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## The order -/

/-- **Where `f` returns, `g` returns the same.** -/
def SLe {σ α : Type} (f g : StateT σ Option α) : Prop := ∀ s r, f s = some r → g s = some r

theorem SLe.refl {σ α : Type} (f : StateT σ Option α) : SLe f f := fun _ _ h => h

theorem stBind_eq {σ α β : Type} (x : StateT σ Option α) (k : α → StateT σ Option β) (s : σ) :
    (x >>= k) s = (x s).bind fun p => k p.1 p.2 := by
  show (x s >>= fun p => match p with | (a, s) => k a s) = _
  cases x s <;> rfl

theorem SLe.ite {σ α : Type} (c : Prop) [Decidable c] {a a' b b' : StateT σ Option α} (h1 : SLe a a')
    (h2 : SLe b b') : SLe (if c then a else b) (if c then a' else b') := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; exact h1
  · rw [ite_eq_right h, ite_eq_right h]; exact h2

theorem SLe.bind {σ α β : Type} {f f' : StateT σ Option α} {g g' : α → StateT σ Option β} (h1 : SLe f f')
    (h2 : ∀ a, SLe (g a) (g' a)) : SLe (f >>= g) (f' >>= g') := by
  intro s r h
  rw [stBind_eq] at h ⊢
  obtain ⟨p, hp, hr⟩ := Option.bind_eq_some_iff.mp h
  rw [h1 s p hp]
  exact h2 p.1 p.2 r hr

/-- The needs grow. -/
def NeedLe (n n' : Bell → Option NeedOrd) : Prop := ∀ b nd, n b = some nd → n' b = some nd

/-- The sure needs agree where there is a need. -/
def SureAt (n : Bell → Option NeedOrd) (s s' : Bell → NeedOrd) : Prop := ∀ b nd, n b = some nd → s' b = s b

/-- A crash is below everything. -/
theorem SLe.none {σ α : Type} (g : StateT σ Option α) : SLe (fun _ => Option.none) g := fun _ _ h => by cases h

/-- One step of a proof of `SLe` of two computations of the same shape. -/
macro "sle_step" : tactic => `(tactic| first
  | with_reducible apply_assumption -exfalso
  | with_reducible refine SLe.bind ?_ (fun _ => ?_)
  | with_reducible refine SLe.ite _ ?_ ?_
  | with_reducible exact SLe.none _
  | with_reducible exact SLe.refl _
  | split)

/-! ## `+run-shape` -/

section Shape

variable {S : Type} [HoonSet S]

/-- **The order of two environments of `+run-shape`**: they differ in `need` and `sure` alone (the shapes `rets` and `mine` are equal); the needs grow, the
sure needs agree where the smaller environment has a need and the bell is no jet (at a jet the sure need is not
read: `b-sur` is `[%none ~]`, Hoon 4688). -/
structure ShapeLe (env env' : ShapeEnv) : Prop where
  need : NeedLe env.need env'.need
  sure : ∀ b nd, env.need b = some nd → env.jet b = false → env'.sure b = env.sure b
  jet : env'.jet = env.jet
  pure : env'.pure = env.pure
  cod : env'.cod = env.cod
  konst : env'.konst = env.konst
  rets : env'.rets = env.rets
  mine : env'.mine = env.mine

/-- The order is kept where both functions return their product in the shape `r`. -/
theorem ShapeLe.withMine {env env' : ShapeEnv} (h : ShapeLe env env') (r : Rets) :
    ShapeLe (env.withMine r) (env'.withMine r) :=
  ⟨h.need, h.sure, h.jet, h.pure, h.cod, h.konst, h.rets, rfl⟩

theorem lazePast_shapeLe {env env' : ShapeEnv} (h : ShapeLe env env') (l : Laze S) (nom : Nomm) :
    lazePast env' l nom = lazePast env l nom := by
  unfold lazePast; rw [h.pure]

theorem soundS_shapeLe {env env' : ShapeEnv} (h : ShapeLe env env') (nom : Nomm) (ned : NeedOrd) :
    soundS env' nom ned = soundS env nom ned := by
  unfold soundS; rw [h.cod]

theorem lazePastIf_shapeLe {env env' : ShapeEnv} (h : ShapeLe env env') (l : Laze S) (nom : Nomm) :
    lazePastIf env' l nom = lazePastIf env l nom := by
  unfold lazePastIf; rw [soundS_shapeLe h]

theorem meanKonstS_shapeLe {env env' : ShapeEnv} (h : ShapeLe env env') (b : Bell) :
    Comp.meanKonstS env' b = Comp.meanKonstS env b := by
  unfold Comp.meanKonstS; rw [h.konst]

theorem softTest_shapeLe {env env' : ShapeEnv} (h : ShapeLe env env') (p q : Nomm) (b : Bell) (k : Option Noun)
    (a : Sock) (ned sur : NeedOrd) :
    softTest env' p q b k a ned sur = softTest env p q b k a ned sur := by
  unfold softTest; rw [h.pure]

theorem consNext_le {env env' : ShapeEnv} (h : ShapeLe env env') {rp rp' rq rq' : GoalS S → SM S (Laze S)}
    (hrp : ∀ g, SLe (rp g) (rp' g)) (hrq : ∀ g, SLe (rq g) (rq' g)) (p q : Nomm) (laz : Laze S) :
    SLe (consNext env rp rq p q laz) (consNext env' rp' rq' p q laz) := by
  unfold consNext
  simp only [lazePast_shapeLe h]
  repeat' sle_step

theorem sixBranch_le {rp rp' rq rq' rr rr' : GoalS S → SM S (Laze S)}
    (hrp : ∀ g, SLe (rp g) (rp' g)) (hrq : ∀ g, SLe (rq g) (rq' g)) (hrr : ∀ g, SLe (rr g) (rr' g))
    (gb : GoalS S) : SLe (sixBranch rp rq rr gb) (sixBranch rp' rq' rr' gb) := by
  unfold sixBranch
  repeat' sle_step

theorem sixShape_le {rp rp' rq rq' rr rr' : GoalS S → SM S (Laze S)}
    (hrp : ∀ g, SLe (rp g) (rp' g)) (hrq : ∀ g, SLe (rq g) (rq' g)) (hrr : ∀ g, SLe (rr g) (rr' g))
    (q r : Nomm) (laz : Laze S) (lay : Nomm → Lay → Option Lay) :
    SLe (sixShape rp rq rr q r laz lay) (sixShape rp' rq' rr' q r laz lay) := by
  have hb := fun g => sixBranch_le hrp hrq hrr g
  unfold sixShape
  repeat' sle_step

/-- A read that crashes on nothing, under a larger table. -/
theorem shLiftS_le {α : Type} {o o' : Option α} (h : ∀ a, o = some a → o' = some a) :
    SLe (shLiftS (S := S) o) (shLiftS o') := by
  intro st r hr
  cases o with
  | none => cases hr
  | some a => rw [h a rfl]; exact hr

/-- The read of the need of a callee, with what is known of the need behind it. -/
theorem needBind_le {α : Type} {n n' : Bell → Option NeedOrd} (hn : NeedLe n n') (b : Bell)
    {F F' : NeedOrd → SM S α} (h : ∀ nd, n b = some nd → SLe (F nd) (F' nd)) :
    SLe (shLiftS (n b) >>= F) (shLiftS (n' b) >>= F') := by
  intro st r hr
  cases e : n b with
  | none => rw [e, stBind_eq] at hr; cases hr
  | some nd =>
    rw [hn b nd e]
    rw [e] at hr
    exact h nd e st r hr

/-- `+need-soft` at the need `this` does not read the sure need. -/
theorem softTest_this (env : ShapeEnv) (p q : Nomm) (b : Bell) (k : Option Noun) (a : Sock) (sur sur' : NeedOrd) :
    softTest env p q b k a NeedOrd.this sur' = softTest env p q b k a NeedOrd.this sur := by
  cases a <;> rfl

/-- **(MONO-SHAPE): `+run-shape` is monotone in the needs.**  Where it returns under an environment, it returns
the same under every environment above it (`ShapeLe`: needs that grow, sure needs that agree where the smaller
environment has a need, the rest equal). -/
theorem runShape_le {env env' : ShapeEnv} (h : ShapeLe env env') :
    ∀ (nm : Nomm) (goal : GoalS S),
      SLe (runShape (S := S) env nm goal) (runShape env' nm goal) := by
  have hnb : ∀ b, SLe (shLiftS (S := S) (env.need b)) (shLiftS (env'.need b)) := fun b => shLiftS_le (h.need b)
  have hcn := @consNext_le S _ env env' h
  have h6b := @sixBranch_le S _
  have h6s := @sixShape_le S _
  have e1 := @lazePast_shapeLe S _ env env' h
  have e2 := @lazePastIf_shapeLe S _ env env' h
  have e3 := soundS_shapeLe h
  have e4 := meanKonstS_shapeLe h
  have e5 := softTest_shapeLe h
  intro nm
  induction nm with
  | n2 p q info ihp ihq =>
    intro goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    cases info with
    | none =>
      dsimp only
      simp only [e1]
      repeat' sle_step
    | some bk =>
      obtain ⟨b, k, a⟩ := bk
      dsimp only
      simp only [e1, e5, h.pure, h.jet]
      refine SLe.bind (SLe.refl _) (fun pu => ?_)
      refine SLe.bind ?_ (fun lf => ?_)
      · repeat' sle_step
      refine SLe.bind (SLe.refl _) (fun lf => ?_)
      refine SLe.bind ?_ (fun ls => SLe.refl _)
      refine SLe.ite _ (ihp _) ?_
      have hsj : ∀ nd, env.need b = some nd → (if env.jet b = true then NeedOrd.none else env'.sure b) =
          (if env.jet b = true then NeedOrd.none else env.sure b) := fun nd hnd => by
        cases hj : env.jet b with
        | true => rfl
        | false => simp only [Bool.false_eq_true, ite_false]; exact h.sure b nd hnd hj
      cases k with
      | none =>
        dsimp only
        refine needBind_le h.need b (fun nd hnd => ?_)
        rw [hsj nd hnd]
        repeat' sle_step
      | some k =>
        cases k with
        | atom _ =>
          dsimp only
          refine needBind_le h.need b (fun nd hnd => ?_)
          rw [hsj nd hnd]
          repeat' sle_step
        | cell x y =>
          dsimp only
          simp only [pure_bind]
          rw [softTest_this env p q b _ a (if env.jet b = true then NeedOrd.none else env.sure b)
            (if env.jet b = true then NeedOrd.none else env'.sure b)]
          repeat' sle_step
  | mean p b q x k ihp ihq =>
    intro goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [e1, e2, e3, e4, h.rets, h.mine]
    repeat' sle_step
  | _ =>
    intro goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    try simp only [e1, e2, e3, e4, h.rets, h.mine]
    repeat' sle_step

end Shape

/-! ## `+run` at `mono` `|` -/

section Run

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The order of two environments of `+run` at mono `&`**: the needs grow, the rest that the walk reads is equal. -/
structure CallLeM (env env' : CallEnv) : Prop where
  need : NeedLe env.need env'.need
  pure : env'.pure = env.pure
  ring : env'.ring = env.ring
  cod : env'.cod = env.cod
  konst : env'.konst = env.konst
  rets : env'.rets = env.rets
  mine : env'.mine = env.mine

/-- **The order of two environments of `+run`** (mono `|`): the needs grow; the sure needs and the test `sof` agree
where the smaller environment has a need; `sof` is false at the need `this` in both (a call with a cell key takes
`this` without `+callee-need`, Hoon 4675); the rest is equal. -/
structure CallLe (env env' : CallEnv) : Prop extends CallLeM env env' where
  sure : SureAt env.need env.sure env'.sure
  sof : ∀ a p q b nd nd', env.need b = some nd' → env'.sof a p q b nd = env.sof a p q b nd
  sofThis : ∀ a p q b, env.sof a p q b NeedOrd.this = false
  sofThis' : ∀ a p q b, env'.sof a p q b NeedOrd.this = false

/-- The order is kept where both functions return their product in the shape `r`. -/
theorem CallLeM.withMine {env env' : CallEnv} (h : CallLeM env env') (r : Rets) :
    CallLeM (env.withMine r) (env'.withMine r) := ⟨h.need, h.pure, h.ring, h.cod, h.konst, h.rets, rfl⟩

theorem CallLe.withMine {env env' : CallEnv} (h : CallLe env env') (r : Rets) :
    CallLe (env.withMine r) (env'.withMine r) := ⟨h.toCallLeM.withMine r, h.sure, h.sof, h.sofThis, h.sofThis'⟩

theorem sixNextSimpleCS_le {rp rp' rq rq' rr rr' : CGoalL S → List Nat → CMS Map (NextL S)}
    (hrp : ∀ g r, SLe (rp g r) (rp' g r)) (hrq : ∀ g r, SLe (rq g r) (rq' g r)) (hrr : ∀ g r, SLe (rr g r) (rr' g r))
    (laz : Lazy S) (th : Jmp) (region : List Nat) :
    SLe (sixNextSimpleCS rp rq rr laz th region) (sixNextSimpleCS rp' rq' rr' laz th region) := by
  unfold sixNextSimpleCS
  repeat' sle_step

theorem sixNextLCS_le {rp rp' rq rq' rr rr' : CGoalL S → List Nat → CMS Map (NextL S)}
    (hrp : ∀ g r, SLe (rp g r) (rp' g r)) (hrq : ∀ g r, SLe (rq g r) (rq' g r)) (hrr : ∀ g r, SLe (rr g r) (rr' g r))
    (q r : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat)
    (lay : Nomm → Lay → Option Lay) :
    SLe (sixNextLCS rp rq rr q r laz th region lay) (sixNextLCS rp' rq' rr' q r laz th region lay) := by
  have hs := fun laz th region => sixNextSimpleCS_le hrp hrq hrr laz th region
  unfold sixNextLCS
  repeat' sle_step

/-- **The case `%2` at mono `|`** is monotone in the environment and in the runs of the parts. -/
theorem callLS_le {env env' : CallEnv} (h : CallLe env env') {rp rp' rq rq' : CGoalL S → List Nat → CMS Map (NextL S)}
    (hrp : ∀ g r, SLe (rp g r) (rp' g r)) (hrq : ∀ g r, SLe (rq g r) (rq' g r)) (p q : Nomm)
    (info : Option (Bell × Option Noun × SiteK)) (goal : CGoalL S) (region : List Nat) :
    SLe (callLS env rp rq p q info goal region) (callLS env' rp' rq' p q info goal region) := by
  unfold callLS
  cases info with
  | none =>
    dsimp only
    simp only [h.cod, h.mine]
    repeat' sle_step
  | some bk =>
    obtain ⟨b, key, a⟩ := bk
    dsimp only
    simp only [h.pure, h.cod, h.ring, h.mine, calleeRets, h.rets]
    cases key with
    | none =>
      cases hn : env.need b with
      | none =>
        dsimp only
        repeat' sle_step
      | some nd =>
        rw [h.need b nd hn]
        dsimp only
        simp only [h.sof _ _ _ b _ nd hn, h.sure b nd hn]
        repeat' sle_step
    | some k =>
      cases k with
      | atom a =>
        dsimp only [memoNeed]
        cases hn : env.need b with
        | none =>
          dsimp only
          repeat' sle_step
        | some nd =>
          have hkb : ∀ (sf : Bool) (k : Noun) (subNed : Need) (goal : CGoalL S),
              keyBlockS (Map := Map) env' sf b k subNed goal = keyBlockS env sf b k subNed goal := fun sf k subNed goal => by
            unfold keyBlockS
            rw [h.ring, h.sure b nd hn, h.mine]
          rw [h.need b nd hn]
          dsimp only
          simp only [h.sof _ _ _ b _ nd hn, hkb]
          repeat' sle_step
      | cell x y =>
        have hkb : ∀ (k : Noun) (subNed : Need) (goal : CGoalL S),
            keyBlockS (Map := Map) env' false b k subNed goal = keyBlockS env false b k subNed goal := fun k subNed goal => by
          unfold keyBlockS
          simp only [h.ring, h.mine, Bool.false_eq_true, ite_false]
        dsimp only [memoNeed]
        simp only [h.sofThis, h.sofThis', hkb]
        repeat' sle_step

theorem meanKonst_callLeM {env env' : CallEnv} (h : CallLeM env env') (b : Bell) :
    meanKonst env' b = meanKonst env b := by
  unfold meanKonst; rw [h.konst]

/-- The run of a constant reads nothing of the environment. -/
theorem runLC_n1 (env env' : CallEnv) (k : Noun) (g : CGoalL S) (region : List Nat) :
    runLC (Map := Map) env' (Nomm.n1 k) g region = runLC env (Nomm.n1 k) g region := by
  unfold runLC runLCG
  conv => lhs; rw [runLCX.eq_def]
  conv => rhs; rw [runLCX.eq_def]
  rfl

/-- **(MONO-RUN): `+run` at mono `|` is monotone in the needs.**  Where the walk returns under an environment, it
returns the same (value and state) under every environment above it (`CallLe`). -/
theorem runLCS2_le {env env' : CallEnv} (h : CallLe env env') (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (goal : CGoalL S) (region : List Nat),
      SLe (runLCS2 (Map := Map) env snd nm goal region) (runLCS2 env' snd nm goal region) := by
  have hcall := @callLS_le S _ Map _ _ env env' h
  have h6 := @sixNextLCS_le S _ Map _ _
  have e1 := meanKonst_callLeM h.toCallLeM
  have e2 := @runLC_n1 S _ Map _ _ env env'
  intro nm
  induction nm with
  | mean p b q x k ihp ihq =>
    intro goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [h.cod, e1, h.rets, h.mine]
    cases hk : meanKonst env b with
    | some n =>
      dsimp only
      repeat' sle_step
    | none =>
      dsimp only
      cases hn : env.need b with
      | none =>
        dsimp only
        exact SLe.none _
      | some nd =>
        rw [h.need b nd hn]
        dsimp only
        repeat' sle_step
  | n6 p q r ihp ihq ihr =>
    -- by the cases of the goal: after a `split` of the catch-all branch `apply_assumption` would loop on its
    -- hypothesis (through `exfalso`)
    intro goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    cases goal with
    | next laz th =>
      dsimp only
      rw [h.rets]
      exact h6 (ihp) (ihq) (ihr) q r laz th region _
    | pick z o =>
      dsimp only
      repeat' sle_step
    | done =>
      dsimp only
      repeat' sle_step
  | _ =>
    intro goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    try simp only [h.cod, e2, h.rets, h.mine]
    repeat' sle_step

end Run

/-! ## `+run` at `mono` `&` -/

section RunM

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

theorem sixNextSimpleC_le {rp rp' rq rq' rr rr' : CGoalL S → List Nat → CM Map (NextL S)}
    (hrp : ∀ g r, SLe (rp g r) (rp' g r)) (hrq : ∀ g r, SLe (rq g r) (rq' g r)) (hrr : ∀ g r, SLe (rr g r) (rr' g r))
    (laz : Lazy S) (th : Jmp) (region : List Nat) :
    SLe (sixNextSimpleC rp rq rr laz th region) (sixNextSimpleC rp' rq' rr' laz th region) := by
  unfold sixNextSimpleC
  repeat' sle_step

theorem sixNextLC_le {rp rp' rq rq' rr rr' : CGoalL S → List Nat → CM Map (NextL S)}
    (hrp : ∀ g r, SLe (rp g r) (rp' g r)) (hrq : ∀ g r, SLe (rq g r) (rq' g r)) (hrr : ∀ g r, SLe (rr g r) (rr' g r))
    (q r : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat)
    (lay : Nomm → Lay → Option Lay) :
    SLe (sixNextLC rp rq rr q r laz th region lay) (sixNextLC rp' rq' rr' q r laz th region lay) := by
  have hs := fun laz th region => sixNextSimpleC_le hrp hrq hrr laz th region
  unfold sixNextLC
  repeat' sle_step

/-- **The direct call at mono `&`** is monotone in the needs and in the runs of the parts. -/
theorem callDMR_le {env env' : CallEnv} (h : CallLeM env env') {rp rp' rq rq' : CGoalL S → List Nat → CM Map (NextL S)}
    (hrp : ∀ g r, SLe (rp g r) (rp' g r)) (hrq : ∀ g r, SLe (rq g r) (rq' g r)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL S) (region : List Nat) :
    SLe (callDMR env rp rq p q b key goal region) (callDMR env' rp' rq' p q b key goal region) := by
  have hm : ∀ nd, env.need b = some nd → memoNeed key (env'.need b) = memoNeed key (env.need b) := fun nd hn => by
    rw [h.need b nd hn, hn]
  have hr : ∀ k, calleeRets env' b k = calleeRets env b k := fun k => by unfold calleeRets; rw [h.rets]
  have hrm : retsMine true env' = retsMine true env := rfl
  unfold callDMR
  dsimp only
  simp only [h.pure, h.cod, h.ring, hr, hrm]
  cases key with
  | none =>
    dsimp only [memoNeed]
    cases hn : env.need b with
    | none =>
      dsimp only
      repeat' sle_step
    | some nd =>
      rw [h.need b nd hn]
      dsimp only
      repeat' sle_step
  | some k =>
    cases k with
    | atom a =>
      dsimp only [memoNeed]
      cases hn : env.need b with
      | none =>
        dsimp only
        repeat' sle_step
      | some nd =>
        rw [h.need b nd hn]
        dsimp only
        repeat' sle_step
    | cell x y =>
      dsimp only [memoNeed]
      repeat' sle_step

/-- **The case `%2` at mono `&`** (`callLMR env true`) is monotone in the needs and in the runs of the parts. -/
theorem callLMR_le {env env' : CallEnv} (h : CallLeM env env') {rp rp' rq rq' : CGoalL S → List Nat → CM Map (NextL S)}
    (hrp : ∀ g r, SLe (rp g r) (rp' g r)) (hrq : ∀ g r, SLe (rq g r) (rq' g r)) (p q : Nomm)
    (info : Option (Bell × Option Noun × SiteK)) (goal : CGoalL S) (region : List Nat) :
    SLe (callLMR env true rp rq p q info goal region) (callLMR env' true rp' rq' p q info goal region) := by
  unfold callLMR
  cases info with
  | none =>
    dsimp only
    unfold callLR
    dsimp only
    simp only [h.cod, show retsMine true env' = retsMine true env from rfl]
    repeat' sle_step
  | some bk =>
    obtain ⟨b, key, a⟩ := bk
    dsimp only
    exact callDMR_le h hrp hrq p q b key goal region

/-- **The walk `runLCX` is monotone in its call law**, for two environments with the same `cod`, `konst`, `rets` and `mine`
(which is all that the walk reads of the environment outside the case `%2`). -/
theorem runLCX_le {env env' : CallEnv} (hcod : env'.cod = env.cod) (hkon : env'.konst = env.konst)
    (hrets : env'.rets = env.rets) (hmine : env'.mine = env.mine)
    {call call' : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →
      Option (Bell × Option Noun × SiteK) → CGoalL S → List Nat → CM Map (NextL S)}
    (hcall : ∀ {rp rp' rq rq' : CGoalL S → List Nat → CM Map (NextL S)}, (∀ g r, SLe (rp g r) (rp' g r)) →
      (∀ g r, SLe (rq g r) (rq' g r)) → ∀ (p q : Nomm) (info : Option (Bell × Option Noun × SiteK))
        (goal : CGoalL S) (region : List Nat),
        SLe (call rp rq p q info goal region) (call' rp' rq' p q info goal region)) :
    ∀ (nm : Nomm) (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (goal : CGoalL S)
      (region : List Nat),
      SLe (runLCX (Map := Map) env call hint nm goal region) (runLCX env' call' hint nm goal region) := by
  have h6 := @sixNextLC_le S _ Map _ _
  have e1 : ∀ b, meanKonst env' b = meanKonst env b := fun b => by unfold meanKonst; rw [hkon]
  have e3 : ∀ hint, hintMine env' hint = hintMine env hint := fun hint => by unfold hintMine; rw [hmine]
  have e4 : ∀ hint, hintLay env' hint = hintLay env hint := fun hint => by unfold hintLay; rw [hrets]
  intro nm
  induction nm with
  | n6 p q r ihp ihq ihr =>
    intro hint goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    rcases hint with _ | ⟨snd, mono⟩ <;> cases goal <;> dsimp only <;> (try rw [e4]) <;> repeat' sle_step
  | _ =>
    intro hint goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    rcases hint with _ | ⟨snd, mono⟩ <;> dsimp only <;> (try simp only [hcod, e1, e3]) <;> repeat' sle_step

/-- **(MONO-RUN-M): `+run` at mono `&` is monotone in the needs.**  The walk of `runModel true`
(`runLCHR env snd true`) returns the same under every environment above (`CallLeM`: the needs grow). -/
theorem runLCHR_le {env env' : CallEnv} (h : CallLeM env env') (snd : Nomm → NeedOrd → Bool) (nm : Nomm)
    (goal : CGoalL S) (region : List Nat) :
    SLe (runLCHR (Map := Map) env snd true nm goal region) (runLCHR env' snd true nm goal region) :=
  runLCX_le h.cod h.konst h.rets h.mine (callLMR_le h) nm (some (snd, true)) goal region

/-- `liftS` keeps the order. -/
theorem liftS_le {α : Type} {m m' : CM Map α} (h : SLe m m') : SLe (liftS m) (liftS m') := by
  intro s r hr
  unfold liftS at hr ⊢
  cases e : m s.g with
  | none => rw [e] at hr; cases hr
  | some p => rw [h s.g p e]; rw [e] at hr; exact hr

end RunM

/-- (MONO-RUN-M) for the walk of the statements at mono `&`. -/
theorem runModel_true_le {env env' : CallEnv} (h : CallLeM env env') (snd : Nomm → NeedOrd → Bool)
    (nm : Nomm) (goal : CGoalL LS) (region : List Nat) :
    SLe (runModel true env snd nm goal region) (runModel true env' snd nm goal region) := by
  unfold runModel
  simp only [↓reduceIte]
  exact liftS_le (runLCHR_le h snd nm goal region)

/-- **(MONO-RUN) for the walk of the statements** (`runModel`, both modes): where the walk returns under an
environment, it returns the same value and state under every environment above it. -/
theorem runModel_le {env env' : CallEnv} (h : CallLe env env') (mono : Bool) (snd : Nomm → NeedOrd → Bool)
    (nm : Nomm) (goal : CGoalL LS) (region : List Nat) :
    SLe (runModel mono env snd nm goal region) (runModel mono env' snd nm goal region) := by
  unfold runModel
  cases mono with
  | true =>
    simp only [↓reduceIte]
    exact liftS_le (runLCHR_le h.toCallLeM snd nm goal region)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact runLCS2_le h snd nm goal region

end Formalization.SkaModel.Total

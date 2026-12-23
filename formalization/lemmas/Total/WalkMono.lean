import lemmas.Total.DemBridge

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The model's walks are monotone in the needs they are given (track TOT, runs twenty-six and twenty-seven; (L1) of the bridge)

Asked by track PIL for its links of the cache-threading arms in the final-cache form (`+callee-need`,
`+callee-compiled`, the `+callee-need` sites of `+run` and `+run-shape`): the Nock walks with a cache that grows
(a callee outside the SCC is compiled on demand, Hoon 4589), the model walks with ONE environment, read off the
final cache.  The step of that induction: a sub-walk that returns under the needs of a cache returns the same
under the needs of every larger cache.

* `SLe f g`: the order of two computations in a state monad over `Option`: where `f` returns, `g` returns the same.
* `runShape_le` (THEOREM): `+run-shape` (`runShape`), at every nomm, `sup`, goal and state.  The two environments
  differ in `need` and `sure` alone; the needs grow (`NeedLe`), the sure needs agree where the smaller environment
  has a need (`SureAt`).  Nothing is asked where the smaller one has no need: a dropped pure call reads nothing; a
  call with a cell key takes `this` without `+callee-need` (Hoon 4452) and reads the sure need for `+need-soft`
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
  · rw [if_pos h, if_pos h]; exact h1
  · rw [if_neg h, if_neg h]; exact h2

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

/-- One step of a proof of `SLe` of two computations of the same shape. -/
macro "sle_step" : tactic => `(tactic| first
  | with_reducible exact SLe.refl _
  | with_reducible apply_assumption
  | with_reducible refine SLe.bind ?_ (fun _ => ?_)
  | with_reducible refine SLe.ite _ ?_ ?_
  | split)

/-! ## `+run-shape` -/

section Shape

variable {S : Type} [HoonSet S]

/-- **The order of two environments of `+run-shape`**: they differ in `need` and `sure` alone; the needs grow, the
sure needs agree where the smaller environment has a need. -/
structure ShapeLe (env env' : ShapeEnv) : Prop where
  need : NeedLe env.need env'.need
  sure : SureAt env.need env.sure env'.sure
  jet : env'.jet = env.jet
  pure : env'.pure = env.pure
  cod : env'.cod = env.cod
  konst : env'.konst = env.konst

theorem ShapeLe.refl (env : ShapeEnv) : ShapeLe env env :=
  ⟨fun _ _ h => h, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem ShapeLe.mk' {n n' : Bell → Option NeedOrd} {s s' : Bell → NeedOrd} (j : Bell → Bool)
    (pu : Bell → Option Bool) (cd : Bell → Option Nomm) (kn : Bell → Option Bool) (hn : NeedLe n n')
    (hs : SureAt n s s') : ShapeLe ⟨n, s, j, pu, cd, kn⟩ ⟨n', s', j, pu, cd, kn⟩ :=
  ⟨hn, hs, rfl, rfl, rfl, rfl⟩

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
    (ned sur : NeedOrd) (sup : Option Nomm) :
    softTest env' p q b k ned sur sup = softTest env p q b k ned sur sup := by
  unfold softTest; rw [soundS_shapeLe h, h.pure]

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
    (q r : Nomm) (laz : Laze S) : SLe (sixShape rp rq rr q r laz) (sixShape rp' rq' rr' q r laz) := by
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
theorem softTest_this (env : ShapeEnv) (p q : Nomm) (b : Bell) (k : Option Noun) (sur sur' : NeedOrd)
    (sup : Option Nomm) :
    softTest env p q b k NeedOrd.this sur' sup = softTest env p q b k NeedOrd.this sur sup := rfl

/-- **(MONO-SHAPE): `+run-shape` is monotone in the needs.**  Where it returns under an environment, it returns
the same under every environment above it (`ShapeLe`: needs that grow, sure needs that agree where the smaller
environment has a need, the rest equal). -/
theorem runShape_le {env env' : ShapeEnv} (h : ShapeLe env env') :
    ∀ (nm : Nomm) (sup : Option Nomm) (goal : GoalS S),
      SLe (runShape (S := S) env sup nm goal) (runShape env' sup nm goal) := by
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
    intro sup goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    cases info with
    | none =>
      dsimp only
      simp only [e1]
      repeat' sle_step
    | some bk =>
      obtain ⟨b, k⟩ := bk
      dsimp only
      simp only [e1, e5, h.pure, h.jet]
      refine SLe.bind (SLe.refl _) (fun pu => ?_)
      refine SLe.bind ?_ (fun lf => ?_)
      · repeat' sle_step
      refine SLe.bind (SLe.refl _) (fun lf => ?_)
      refine SLe.bind ?_ (fun ls => SLe.refl _)
      refine SLe.ite _ (ihp _ _) ?_
      cases k with
      | none =>
        dsimp only
        refine needBind_le h.need b (fun nd hnd => ?_)
        rw [h.sure b nd hnd]
        repeat' sle_step
      | some k =>
        cases k with
        | atom a =>
          dsimp only
          refine needBind_le h.need b (fun nd hnd => ?_)
          rw [h.sure b nd hnd]
          repeat' sle_step
        | cell x y =>
          dsimp only
          simp only [pure_bind]
          rw [softTest_this env p q b _ (if env.jet b = true then NeedOrd.none else env.sure b)
            (if env.jet b = true then NeedOrd.none else env'.sure b)]
          repeat' sle_step
  | mean p b q x k ihp ihq =>
    intro sup goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [e1, e2, e3, e4]
    repeat' sle_step
  | _ =>
    intro sup goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    try simp only [e1, e2, e3, e4]
    repeat' sle_step

/-- (MONO-SHAPE) at two environments written out. -/
theorem runShape_le' {n n' : Bell → Option NeedOrd} {s s' : Bell → NeedOrd} (j : Bell → Bool)
    (pu : Bell → Option Bool) (cd : Bell → Option Nomm) (kn : Bell → Option Bool) (hn : NeedLe n n')
    (hs : SureAt n s s') (nm : Nomm) (sup : Option Nomm) (goal : GoalS S) :
    SLe (runShape (S := S) ⟨n, s, j, pu, cd, kn⟩ sup nm goal) (runShape ⟨n', s', j, pu, cd, kn⟩ sup nm goal) :=
  runShape_le (ShapeLe.mk' j pu cd kn hn hs) nm sup goal

end Shape

#print axioms runShape_le

end Formalization.SkaModel.Total

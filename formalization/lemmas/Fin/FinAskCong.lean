import lemmas.Fin.FinEnvCong
import lemmas.Fin.FinShapeRunCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The walks read the need and the sure need only at the bells they ask (track FIN, run eighteen)

For (SCC-CONG-A) (`FinSccCong.lean`; asked by the totality track, `lemmas/Total/NeedKeeps.lean`).  The plan of
the driver follows the asks (`Total.needB`): the callees of the direct calls, and of the `%mean`s where
`+mean-konst` gives no constant.  A `%mean` WITH a constant reads nothing of the environment at its bell beside
the constant: `+run-shape` and `+run` take the need `[%none ~]` there.  So:

* `runShape_congA`: two environments of `+run-shape` that differ in `need`, `sure` and `jet` alone, and there only
  at bells that the nomm does not ask (`needB` at the environment's own `konst`), give the same walk;
  `sweepRes_congA`, `memberSweep_congA`: the compile of a member in a sweep;
* `runLCS2_congA`: the same for the model of `+run` at `mono` `|`, for `need`, `sure` and the test `sof` (which
  reads the sure need of the callee); `konR env` is "whether `+mean-konst` gives a constant" as `needB` takes it;
  `memberRes_congA`, `memberDone_congA`: the compile of a member at `%done`.

The proofs are those of `runShape_cong` (`FinShapeCong.lean`) and `runLCS2_cong` (`FinShapeRunCong.lean`), which
ask the agreement at every called bell (`callsOf`); new are the case `%mean` with a constant and the fields
`sure`, `sof` at the direct call.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Total
open Formalization.Compiler (TreapMap)

/-! ## `+run-shape` -/

section Shape

variable {S : Type} [HoonSet S]
variable (n n' : Bell → Option NeedOrd) (s s' : Bell → NeedOrd) (j j' : Bell → Bool)
variable (pu : Bell → Option Bool) (cd : Bell → Option Nomm) (kn : Bell → Option Bool)

/-- A value in the monad of `+run-shape` is `pure`. -/
theorem shLiftS_some {α : Type} (a : α) : (shLiftS (some a) : SM S α) = pure a := rfl

/-- **`+run-shape` reads `need`, `sure`, `jet` only at the bells it asks.** -/
theorem runShape_congA : ∀ (nm : Nomm) (sup : Option Nomm), (∀ b ∈ needB kn nm, Same n n' s s' j j' b) →
    runShape (S := S) ⟨n, s, j, pu, cd, kn⟩ sup nm = runShape ⟨n', s', j', pu, cd, kn⟩ sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    cases goal <;> (conv => lhs; rw [runShape]) <;> (conv => rhs; rw [runShape]) <;> simp only [hp, hq] <;> rfl
  | n0 ax =>
    intro sup h
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
  | n1 k =>
    intro sup h
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
  | n2 p q info ihp ihq =>
    intro sup h
    funext goal
    cases info with
    | none =>
      have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
      have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq]
      rfl
    | some bk =>
      obtain ⟨b, k⟩ := bk
      have hp := fun sup => ihp sup fun c hc =>
        h c (by simp only [needB]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc))
      have hq := fun sup => ihq sup fun c hc =>
        h c (by simp only [needB]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      obtain ⟨hn, hs, hj⟩ := h b (by simp only [needB]; exact List.mem_cons_self)
      conv => lhs; rw [runShape.eq_def]
      conv => rhs; rw [runShape.eq_def]
      dsimp only
      simp only [hp, hq, hn, hs, hj]
      rfl
  | n3 p ihp =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact hb)
    funext goal
    cases goal with
    | next l =>
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp]
    | done =>
      rw [runShape, runShape]
      all_goals first | (intro l e; cases e) | (simp only [hp])
    | pick =>
      rw [runShape, runShape]
      all_goals first | (intro l e; cases e) | (simp only [hp])
  | n4 p ihp =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp]
  | n5 p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
    rfl
  | n6 p q r ihp ihq ihr =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb =>
      h b (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_left _ hb))
    have hr := fun sup => ihr sup fun b hb =>
      h b (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_right _ hb))
    funext goal
    cases goal with
    | next l =>
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq, hr]
    | done =>
      rw [runShape, runShape]
      all_goals first | (intro l e; cases e) | (simp only [hp, hq, hr])
    | pick =>
      rw [runShape, runShape]
      all_goals first | (intro l e; cases e) | (simp only [hp, hq, hr])
  | n7 p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro sup h
    have hv := fun sup => ihv sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hv, hq]
    rfl
  | n11s tag q body ihq =>
    intro sup h
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hq]
    rfl
  | n11d tag hh q body ihh ihq =>
    intro sup h
    have hh' := fun sup => ihh sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hh', hq]
    rfl
  | n12 p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
    rfl
  | mean p b q body k ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun c hc =>
      h c (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_left _ hc))
    have hq := fun sup => ihq sup fun c hc =>
      h c (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_right _ hc))
    funext goal
    by_cases hk : kn b = some true
    · conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq, Comp.meanKonstS, hk, shLiftS_some, pure_bind, if_true]
      rfl
    · obtain ⟨hn, -, -⟩ := h b (by
        have hk' : (kn b == some true) = false := by
          cases hkb : kn b with
          | none => rfl
          | some v => cases v with
            | true => exact absurd hkb hk
            | false => rfl
        simp only [needB, hk', Bool.false_eq_true, if_false]
        exact List.mem_append_left _ List.mem_cons_self)
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq, hn]
      rfl

end Shape

/-- The compile of a member in a sweep reads `need`, `sure`, `jet` only at the bells its nomm asks. -/
theorem sweepRes_congA {n n' : Bell → Option NeedOrd} {s s' : Bell → NeedOrd} {j j' : Bell → Bool}
    {pu : Bell → Option Bool} {cd : Bell → Option Nomm} {kn : Bell → Option Bool} {nm : Nomm}
    (h : ∀ b ∈ needB kn nm, Same n n' s s' j j' b) (must : Bool) (less : Sock) :
    sweepRes ⟨n, s, j, pu, cd, kn⟩ must nm less = sweepRes ⟨n', s', j', pu, cd, kn⟩ must nm less := by
  unfold sweepRes
  rw [runShape_congA n n' s s' j j' pu cd kn nm Option.none h]

/-- **`member` in a sweep reads `need`, `sure`, `jet` only at the bells its nomm asks.** -/
theorem memberSweep_congA {n n' : Bell → Option NeedOrd} {s s' : Bell → NeedOrd} {j j' : Bell → Bool}
    {pu : Bell → Option Bool} {cd : Bell → Option Nomm} {kn : Bell → Option Bool} {nm : Nomm}
    (h : ∀ b ∈ needB kn nm, Same n n' s s' j j' b) (b : Bell) (must keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) :
    memberSweep ⟨n, s, j, pu, cd, kn⟩ b nm must keep was prev topB =
      memberSweep ⟨n', s', j', pu, cd, kn⟩ b nm must keep was prev topB := by
  unfold memberSweep
  rw [sweepRes_congA h must b.less]

/-! ## `+run` at `mono` `|` -/

/-- An environment with its `need`, `sure` and `sof` replaced. -/
def withNSF (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
    (f : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : CallEnv := { env with need := n, sure := s, sof := f }

/-- "Whether `+mean-konst` gives a constant", of a call environment, as `needB` takes it. -/
def konR (env : CallEnv) (b : Bell) : Option Bool := some (env.konst b).isSome

section Run

variable (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
variable (f : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)

@[simp] theorem withNSF_need : (withNSF env n s f).need = n := rfl
@[simp] theorem withNSF_sure : (withNSF env n s f).sure = s := rfl
@[simp] theorem withNSF_sof : (withNSF env n s f).sof = f := rfl
@[simp] theorem withNSF_pure : (withNSF env n s f).pure = env.pure := rfl
@[simp] theorem withNSF_ring : (withNSF env n s f).ring = env.ring := rfl
@[simp] theorem withNSF_cod : (withNSF env n s f).cod = env.cod := rfl
@[simp] theorem withNSF_konst : (withNSF env n s f).konst = env.konst := rfl

/-- `+mean-konst` reads none of the three. -/
theorem meanKonst_withNSF (b : Bell) : meanKonst (withNSF env n s f) b = meanKonst env b := rfl

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `callLS` reads `need`, `sure`, `sof` at the callee only. -/
theorem callLS_congA (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun))
    (h : ∀ b k, info = some (b, k) → n b = env.need b ∧ s b = env.sure b ∧
      ∀ m p' q' nd, f m p' q' b nd = env.sof m p' q' b nd) :
    callLS (withNSF env n s f) rp rq p q info = callLS env rp rq p q info := by
  funext sup goal region
  cases info with
  | none => rfl
  | some bk =>
    obtain ⟨b, k⟩ := bk
    obtain ⟨hn, hs, hf⟩ := h b k rfl
    have hkb : ∀ (sf : Bool) (k : Noun) (subNed : Need) (goal : CGoalL S),
        keyBlockS (Map := Map) (withNSF env n s f) sf b k subNed goal = keyBlockS env sf b k subNed goal :=
      fun sf k subNed goal =>
        keyBlockS_agree (env := env) (env' := withNSF env n s f) b rfl hs sf k subNed goal
    unfold callLS
    simp only [withNSF_need, withNSF_sure, withNSF_pure, withNSF_ring, withNSF_cod, withNSF_sof, hn, hs, hf, hkb]
    rfl

/-- **The model of `+run` at `mono` `|` reads `need`, `sure`, `sof` only at the bells it asks.** -/
theorem runLCS2_congA (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm),
      (∀ b ∈ needB (konR env) nm, n b = env.need b ∧ s b = env.sure b ∧
        ∀ m p' q' nd, f m p' q' b nd = env.sof m p' q' b nd) →
      runLCS2 (S := S) (Map := Map) (withNSF env n s f) snd sup nm = runLCS2 env snd sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, withNSF_cod]
  | n0 ax =>
    intro sup h
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
  | n1 k =>
    intro sup h
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    cases goal <;> rfl
  | n2 p q info ihp ihq =>
    intro sup h
    funext goal region
    have hp : runLCS2 (S := S) (Map := Map) (withNSF env n s f) snd sup p = runLCS2 env snd sup p :=
      ihp sup fun b hb => h b (by
        cases info with
        | none => simp only [needB]; exact List.mem_append_left _ hb
        | some bk => obtain ⟨c, k⟩ := bk; simp only [needB]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb))
    have hq : runLCS2 (S := S) (Map := Map) (withNSF env n s f) snd sup q = runLCS2 env snd sup q :=
      ihq sup fun b hb => h b (by
        cases info with
        | none => simp only [needB]; exact List.mem_append_right _ hb
        | some bk => obtain ⟨c, k⟩ := bk; simp only [needB]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hb))
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    rw [hp, hq, callLS_congA env n s f _ _ p q info (fun b k e => h b (by subst e; simp only [needB]; exact List.mem_cons_self))]
  | n3 p ihp =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp]
  | n4 p ihp =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp]
  | n5 p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, withNSF_cod]
  | n6 p q r ihp ihq ihr =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb =>
      h b (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_left _ hb))
    have hr := fun sup => ihr sup fun b hb =>
      h b (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_right _ hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hr]
  | n7 p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro sup h
    have hv := fun sup => ihv sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hv, hq, withNSF_cod]
  | n11s tag q body ihq =>
    intro sup h
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hq]
  | n11d tag hh q body ihh ihq =>
    intro sup h
    have hh' := fun sup => ihh sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hh', hq, withNSF_cod]
  | n12 p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, withNSF_cod]
  | mean p b q body k ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun c hc =>
      h c (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_left _ hc))
    have hq := fun sup => ihq sup fun c hc =>
      h c (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_right _ hc))
    funext goal region
    cases hk : meanKonst env b with
    | some v =>
      conv => lhs; rw [runLCS2.eq_def]
      conv => rhs; rw [runLCS2.eq_def]
      dsimp only
      simp only [hp, hq, meanKonst_withNSF, hk]
    | none =>
      have hn : n b = env.need b := (h b (by
        have hk0 : env.konst b = Option.none := hk
        simp only [needB, konR, hk0]
        exact List.mem_append_left _ List.mem_cons_self)).1
      conv => lhs; rw [runLCS2.eq_def]
      conv => rhs; rw [runLCS2.eq_def]
      dsimp only
      simp only [hp, hq, hn, withNSF_need, meanKonst_withNSF]

end Run

/-- The same for `runModel` at `mono` `|`. -/
theorem runModel_congA (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
    (f : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (h : ∀ b ∈ needB (konR env) nm, n b = env.need b ∧ s b = env.sure b ∧
      ∀ m p' q' nd, f m p' q' b nd = env.sof m p' q' b nd) :
    runModel false (withNSF env n s f) snd sup nm = runModel false env snd sup nm := by
  funext goal region
  unfold runModel
  simp only [Bool.false_eq_true, if_false]
  rw [runLCS2_congA env n s f snd nm sup h]

/-- The run of `member` at `%done`. -/
theorem memberRes_congA (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
    (f : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (less : Sock)
    (h : ∀ b ∈ needB (konR env) nm, n b = env.need b ∧ s b = env.sure b ∧
      ∀ m p' q' nd, f m p' q' b nd = env.sof m p' q' b nd) :
    memberRes (withNSF env n s f) snd nm less = memberRes env snd nm less := by
  unfold memberRes
  rw [runModel_congA env n s f snd Option.none nm h]

/-- **`member` at `%done` reads `need`, `sure`, `sof` only at the bells its nomm asks.** -/
theorem memberDone_congA (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
    (f : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm)
    (keep : Bool) (was prev : Option NeedOrd) (topB : NeedOrd)
    (h : ∀ c ∈ needB (konR env) nm, n c = env.need c ∧ s c = env.sure c ∧
      ∀ m p' q' nd, f m p' q' c nd = env.sof m p' q' c nd) :
    memberDone (withNSF env n s f) snd b nm keep was prev topB = memberDone env snd b nm keep was prev topB := by
  unfold memberDone
  rw [memberRes_congA env n s f snd nm b.less h]
  rfl

/-- `needB` reads its table at the bells of the `%mean`s only, and there only "is it a constant". -/
theorem needB_congr {kon kon' : Bell → Option Bool} :
    ∀ nm : Nomm, (∀ b ∈ callB nm, (kon' b == some true) = (kon b == some true)) → needB kon' nm = needB kon nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    simp only [needB]
    rw [ihp fun b hb => h b (by simp only [callB]; exact List.mem_append_left _ hb),
      ihq fun b hb => h b (by simp only [callB]; exact List.mem_append_right _ hb)]
  | n0 ax => intro _; rfl
  | n1 k => intro _; rfl
  | n2 p q info ihp ihq =>
    intro h
    cases info with
    | none =>
      simp only [needB]
      rw [ihp fun b hb => h b (by simp only [callB]; exact List.mem_append_left _ hb),
        ihq fun b hb => h b (by simp only [callB]; exact List.mem_append_right _ hb)]
    | some bk =>
      obtain ⟨c, k⟩ := bk
      simp only [needB]
      rw [ihp fun b hb => h b (by simp only [callB]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)),
        ihq fun b hb => h b (by simp only [callB]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hb))]
  | n3 p ihp => intro h; simp only [needB]; exact ihp fun b hb => h b (by simp only [callB]; exact hb)
  | n4 p ihp => intro h; simp only [needB]; exact ihp fun b hb => h b (by simp only [callB]; exact hb)
  | n5 p q ihp ihq =>
    intro h
    simp only [needB]
    rw [ihp fun b hb => h b (by simp only [callB]; exact List.mem_append_left _ hb),
      ihq fun b hb => h b (by simp only [callB]; exact List.mem_append_right _ hb)]
  | n6 p q r ihp ihq ihr =>
    intro h
    simp only [needB]
    rw [ihp fun b hb => h b (by simp only [callB]; exact List.mem_append_left _ hb),
      ihq fun b hb => h b (by simp only [callB]; exact List.mem_append_right _ (List.mem_append_left _ hb)),
      ihr fun b hb => h b (by simp only [callB]; exact List.mem_append_right _ (List.mem_append_right _ hb))]
  | n7 p q ihp ihq =>
    intro h
    simp only [needB]
    rw [ihp fun b hb => h b (by simp only [callB]; exact List.mem_append_left _ hb),
      ihq fun b hb => h b (by simp only [callB]; exact List.mem_append_right _ hb)]
  | n10 ax v q ihv ihq =>
    intro h
    simp only [needB]
    rw [ihv fun b hb => h b (by simp only [callB]; exact List.mem_append_left _ hb),
      ihq fun b hb => h b (by simp only [callB]; exact List.mem_append_right _ hb)]
  | n11s tag q o ihq => intro h; simp only [needB]; exact ihq fun b hb => h b (by simp only [callB]; exact hb)
  | n11d tag hh q o ihh ihq =>
    intro h
    simp only [needB]
    rw [ihh fun b hb => h b (by simp only [callB]; exact List.mem_append_left _ hb),
      ihq fun b hb => h b (by simp only [callB]; exact List.mem_append_right _ hb)]
  | n12 p q ihp ihq =>
    intro h
    simp only [needB]
    rw [ihp fun b hb => h b (by simp only [callB]; exact List.mem_append_left _ hb),
      ihq fun b hb => h b (by simp only [callB]; exact List.mem_append_right _ hb)]
  | mean p c q body k ihp ihq =>
    intro h
    simp only [needB]
    rw [ihp fun b hb => h b (by simp only [callB]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)),
      ihq fun b hb => h b (by simp only [callB]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hb)),
      h c (by simp only [callB]; exact List.mem_cons_self)]

/-- The bells a nomm asks are bells it calls. -/
theorem needB_sub_callB (kon : Bell → Option Bool) : ∀ (nm : Nomm) (x : Bell), x ∈ needB kon nm → x ∈ callB nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro x hx
    simp only [needB, List.mem_append] at hx
    simp only [callB, List.mem_append]
    exact hx.imp (ihp x) (ihq x)
  | n0 ax => intro x hx; simp [needB] at hx
  | n1 k => intro x hx; simp [needB] at hx
  | n2 p q info ihp ihq =>
    intro x hx
    cases info with
    | none =>
      simp only [needB, List.mem_append] at hx
      simp only [callB, List.mem_append]
      exact hx.imp (ihp x) (ihq x)
    | some bk =>
      obtain ⟨c, k⟩ := bk
      simp only [needB, List.mem_cons, List.mem_append] at hx
      simp only [callB, List.mem_cons, List.mem_append]
      exact hx.imp id (Or.imp (ihp x) (ihq x))
  | n3 p ihp => intro x hx; simp only [needB] at hx; simp only [callB]; exact ihp x hx
  | n4 p ihp => intro x hx; simp only [needB] at hx; simp only [callB]; exact ihp x hx
  | n5 p q ihp ihq =>
    intro x hx
    simp only [needB, List.mem_append] at hx
    simp only [callB, List.mem_append]
    exact hx.imp (ihp x) (ihq x)
  | n6 p q r ihp ihq ihr =>
    intro x hx
    simp only [needB, List.mem_append] at hx
    simp only [callB, List.mem_append]
    exact hx.imp (ihp x) (Or.imp (ihq x) (ihr x))
  | n7 p q ihp ihq =>
    intro x hx
    simp only [needB, List.mem_append] at hx
    simp only [callB, List.mem_append]
    exact hx.imp (ihp x) (ihq x)
  | n10 ax v q ihv ihq =>
    intro x hx
    simp only [needB, List.mem_append] at hx
    simp only [callB, List.mem_append]
    exact hx.imp (ihv x) (ihq x)
  | n11s tag q o ihq => intro x hx; simp only [needB] at hx; simp only [callB]; exact ihq x hx
  | n11d tag hh q o ihh ihq =>
    intro x hx
    simp only [needB, List.mem_append] at hx
    simp only [callB, List.mem_append]
    exact hx.imp (ihh x) (ihq x)
  | n12 p q ihp ihq =>
    intro x hx
    simp only [needB, List.mem_append] at hx
    simp only [callB, List.mem_append]
    exact hx.imp (ihp x) (ihq x)
  | mean p c q body k ihp ihq =>
    intro x hx
    simp only [needB, List.mem_append] at hx
    simp only [callB, List.mem_cons, List.mem_append]
    rcases hx with hx | hx | hx
    · by_cases hk : (kon c == some true) = true
      · rw [if_pos hk] at hx; cases hx
      · rw [if_neg hk] at hx
        exact Or.inl (List.mem_singleton.mp hx)
    · exact Or.inr (Or.inl (ihp x hx))
    · exact Or.inr (Or.inr (ihq x hx))

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms runShape_congA
#print axioms memberSweep_congA
#print axioms runLCS2_congA
#print axioms memberDone_congA
#print axioms needB_congr
#print axioms needB_sub_callB
end Axioms

import proofs.Sound.Compile.FinEnvCong
import proofs.Sound.Compile.FinShapeRunCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The walks read the need and the sure need only at the bells they ask

For (SCC-CONG-A) (`FinSccCong.lean`; used by `proofs/Total/NeedKeeps.lean`).  The plan of the driver follows the asks
(`Total.needB`): the callees of the direct calls, and of the `%mean`s where `+mean-konst` gives no constant.  A
`%mean` WITH a constant reads nothing of the environment at its bell beside the constant: `+run-shape` and `+run` take
the need `[%none ~]` there.  So:

* `runShape_congA`: two environments of `+run-shape` that differ in `need`, `sure` and `jet` alone (one `rets`, one
  `mine`), and there only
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
variable (rt : Bell → Option Rets) (mi : Rets)

/-- **`+run-shape` reads `need`, `sure`, `jet` only at the bells it asks.** -/
theorem runShape_congA : ∀ (nm : Nomm), (∀ b ∈ needB kn nm, Same n n' s s' j j' b) →
    runShape (S := S) ⟨n, s, j, pu, cd, kn, rt, mi⟩ nm = runShape ⟨n', s', j', pu, cd, kn, rt, mi⟩ nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    cases goal <;> (conv => lhs; rw [runShape]) <;> (conv => rhs; rw [runShape]) <;> simp only [hp, hq] <;> rfl
  | n0 ax =>
    intro h
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
  | n1 k =>
    intro h
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
  | n2 p q info ihp ihq =>
    intro h
    funext goal
    cases info with
    | none =>
      have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
      have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq]
      rfl
    | some bk =>
      obtain ⟨b, k, ka⟩ := bk
      have hp := ihp fun c hc =>
        h c (by simp only [needB]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc))
      have hq := ihq fun c hc =>
        h c (by simp only [needB]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      obtain ⟨hn, hs, hj⟩ := h b (by simp only [needB]; exact List.mem_cons_self)
      conv => lhs; rw [runShape.eq_def]
      conv => rhs; rw [runShape.eq_def]
      dsimp only
      simp only [hp, hq, hn, hs, hj]
      rfl
  | n3 p ihp =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact hb)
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
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp]
  | n5 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
    rfl
  | n6 p q r ihp ihq ihr =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb =>
      h b (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_left _ hb))
    have hr := ihr fun b hb =>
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
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro h
    have hv := ihv fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hv, hq]
    rfl
  | n11s tag q body ihq =>
    intro h
    have hq := ihq fun b hb => h b (by simp only [needB]; exact hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hq]
    rfl
  | n11d tag hh q body ihh ihq =>
    intro h
    have hh' := ihh fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hh', hq]
    rfl
  | n12 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
    rfl
  | mean p b q body k ihp ihq =>
    intro h
    have hp := ihp fun c hc =>
      h c (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_left _ hc))
    have hq := ihq fun c hc =>
      h c (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_right _ hc))
    funext goal
    by_cases hk : kn b = some true
    · conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq, Comp.meanKonstS, hk]
      rfl
    · obtain ⟨hn, -, -⟩ := h b (by
        have hk' : (kn b == some true) = false := by
          cases hkb : kn b with
          | none => rfl
          | some v => cases v with
            | true => exact absurd hkb hk
            | false => rfl
        simp only [needB, hk', Bool.false_eq_true, ite_false]
        exact List.mem_append_left _ List.mem_cons_self)
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq, hn]
      rfl

end Shape

/-- The compile of a member in a sweep reads `need`, `sure`, `jet` only at the bells its nomm asks. -/
theorem sweepRes_congA {n n' : Bell → Option NeedOrd} {s s' : Bell → NeedOrd} {j j' : Bell → Bool}
    {pu : Bell → Option Bool} {cd : Bell → Option Nomm} {kn : Bell → Option Bool} {rt : Bell → Option Rets}
    {mi : Rets} {nm : Nomm} (h : ∀ b ∈ needB kn nm, Same n n' s s' j j' b) (must : Bool) (less : Sock) :
    sweepRes ⟨n, s, j, pu, cd, kn, rt, mi⟩ must nm less hel fre =
      sweepRes ⟨n', s', j', pu, cd, kn, rt, mi⟩ must nm less hel fre := by
  unfold sweepRes
  rw [runShape_congA n n' s s' j j' pu cd kn rt mi nm h]

/-- **`member` in a sweep reads `need`, `sure`, `jet` only at the bells its nomm asks.** -/
theorem memberSweep_congA {n n' : Bell → Option NeedOrd} {s s' : Bell → NeedOrd} {j j' : Bell → Bool}
    {pu : Bell → Option Bool} {cd : Bell → Option Nomm} {kn : Bell → Option Bool} {rt : Bell → Option Rets}
    {mi : Rets} {nm : Nomm} (h : ∀ b ∈ needB kn nm, Same n n' s s' j j' b) (b : Bell) (must keep : Bool)
    (was prev : Option NeedOrd) (topB : NeedOrd) :
    memberSweep ⟨n, s, j, pu, cd, kn, rt, mi⟩ b nm hel fre must keep was prev topB =
      memberSweep ⟨n', s', j', pu, cd, kn, rt, mi⟩ b nm hel fre must keep was prev topB := by
  unfold memberSweep
  rw [sweepRes_congA h must b.less]

/-! ## `+run` at `mono` `|` -/

/-- An environment with its `need`, `sure` and `sof` replaced. -/
def withNSF (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
    (f : Sock → Nomm → Nomm → Bell → NeedOrd → Bool) : CallEnv := { env with need := n, sure := s, sof := f }

/-- "Whether `+mean-konst` gives a constant", of a call environment, as `needB` takes it. -/
def konR (env : CallEnv) (b : Bell) : Option Bool := some (env.konst b).isSome

section Run

variable (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
variable (f : Sock → Nomm → Nomm → Bell → NeedOrd → Bool)

@[simp] theorem withNSF_need : (withNSF env n s f).need = n := rfl
@[simp] theorem withNSF_sure : (withNSF env n s f).sure = s := rfl
@[simp] theorem withNSF_sof : (withNSF env n s f).sof = f := rfl
@[simp] theorem withNSF_pure : (withNSF env n s f).pure = env.pure := rfl
@[simp] theorem withNSF_ring : (withNSF env n s f).ring = env.ring := rfl
@[simp] theorem withNSF_cod : (withNSF env n s f).cod = env.cod := rfl
@[simp] theorem withNSF_mine : (withNSF env n s f).mine = env.mine := rfl
@[simp] theorem withNSF_rets : (withNSF env n s f).rets = env.rets := rfl

/-- `+mean-konst` reads none of the three. -/
theorem meanKonst_withNSF (b : Bell) : meanKonst (withNSF env n s f) b = meanKonst env b := rfl

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

omit [HoonMapKeys Map] in
/-- `callLS` reads `need`, `sure`, `sof` at the callee only. -/
theorem callLS_congA (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun × SiteK))
    (h : ∀ b k ka, info = some (b, k, ka) → n b = env.need b ∧ s b = env.sure b ∧
      ∀ m p' q' nd, f m p' q' b nd = env.sof m p' q' b nd) :
    callLS (withNSF env n s f) rp rq p q info = callLS env rp rq p q info := by
  funext goal region
  cases info with
  | none => rfl
  | some bk =>
    obtain ⟨b, k, ka⟩ := bk
    obtain ⟨hn, hs, hf⟩ := h b k ka rfl
    have hkb : ∀ (sf : Bool) (k : Noun) (subNed : Need) (goal : CGoalL S),
        keyBlockS (Map := Map) (withNSF env n s f) sf b k subNed goal = keyBlockS env sf b k subNed goal :=
      fun sf k subNed goal =>
        keyBlockS_agree (env := env) (env' := withNSF env n s f) b rfl hs rfl sf k subNed goal
    unfold callLS
    simp only [withNSF_need, withNSF_sure, withNSF_pure, withNSF_ring, withNSF_cod, withNSF_sof, hn, hs, hf, hkb]
    rfl

/-- **The model of `+run` at `mono` `|` reads `need`, `sure`, `sof` only at the bells it asks.** -/
theorem runLCS2_congA (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm),
      (∀ b ∈ needB (konR env) nm, n b = env.need b ∧ s b = env.sure b ∧
        ∀ m p' q' nd, f m p' q' b nd = env.sof m p' q' b nd) →
      runLCS2 (S := S) (Map := Map) (withNSF env n s f) snd nm = runLCS2 env snd nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, withNSF_cod, withNSF_mine]
  | n0 ax =>
    intro h
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    simp only [withNSF_mine]
  | n1 k =>
    intro h
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    cases goal <;> rfl
  | n2 p q info ihp ihq =>
    intro h
    funext goal region
    have hp : runLCS2 (S := S) (Map := Map) (withNSF env n s f) snd p = runLCS2 env snd p :=
      ihp fun b hb => h b (by
        cases info with
        | none => simp only [needB]; exact List.mem_append_left _ hb
        | some bk => obtain ⟨c, k, ka⟩ := bk; simp only [needB]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb))
    have hq : runLCS2 (S := S) (Map := Map) (withNSF env n s f) snd q = runLCS2 env snd q :=
      ihq fun b hb => h b (by
        cases info with
        | none => simp only [needB]; exact List.mem_append_right _ hb
        | some bk => obtain ⟨c, k, ka⟩ := bk; simp only [needB]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hb))
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    rw [hp, hq, callLS_congA env n s f _ _ p q info (fun b k ka e => h b (by subst e; simp only [needB]; exact List.mem_cons_self))]
  | n3 p ihp =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, withNSF_mine]
  | n4 p ihp =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, withNSF_mine]
  | n5 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, withNSF_cod, withNSF_mine]
  | n6 p q r ihp ihq ihr =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb =>
      h b (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_left _ hb))
    have hr := ihr fun b hb =>
      h b (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_right _ hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hr, withNSF_rets]
  | n7 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro h
    have hv := ihv fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hv, hq, withNSF_cod, withNSF_mine]
  | n11s tag q body ihq =>
    intro h
    have hq := ihq fun b hb => h b (by simp only [needB]; exact hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hq, withNSF_mine]
  | n11d tag hh q body ihh ihq =>
    intro h
    have hh' := ihh fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hh', hq, withNSF_cod, withNSF_mine]
  | n12 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [needB]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [needB]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, withNSF_cod, withNSF_mine]
  | mean p b q body k ihp ihq =>
    intro h
    have hp := ihp fun c hc =>
      h c (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_left _ hc))
    have hq := ihq fun c hc =>
      h c (by simp only [needB]; exact List.mem_append_right _ (List.mem_append_right _ hc))
    funext goal region
    cases hk : meanKonst env b with
    | some v =>
      conv => lhs; rw [runLCS2.eq_def]
      conv => rhs; rw [runLCS2.eq_def]
      dsimp only
      simp only [hp, hq, meanKonst_withNSF, hk, withNSF_mine]
    | none =>
      have hn : n b = env.need b := (h b (by
        have hk0 : env.konst b = Option.none := hk
        simp only [needB, konR, hk0]
        exact List.mem_append_left _ List.mem_cons_self)).1
      conv => lhs; rw [runLCS2.eq_def]
      conv => rhs; rw [runLCS2.eq_def]
      dsimp only
      simp only [hp, hq, hn, withNSF_need, meanKonst_withNSF, withNSF_mine]

end Run

/-- The same for `runModel` at `mono` `|`. -/
theorem runModel_congA (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
    (f : Sock → Nomm → Nomm → Bell → NeedOrd → Bool) (snd : Nomm → NeedOrd → Bool) (nm : Nomm)
    (h : ∀ b ∈ needB (konR env) nm, n b = env.need b ∧ s b = env.sure b ∧
      ∀ m p' q' nd, f m p' q' b nd = env.sof m p' q' b nd) :
    runModel false (withNSF env n s f) snd nm = runModel false env snd nm := by
  funext goal region
  unfold runModel
  simp only [Bool.false_eq_true, ite_false]
  rw [runLCS2_congA env n s f snd nm h]

/-- The run of `member` at `%done`. -/
theorem memberRes_congA (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
    (f : Sock → Nomm → Nomm → Bell → NeedOrd → Bool) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (less : Sock)
    (h : ∀ b ∈ needB (konR env) nm, n b = env.need b ∧ s b = env.sure b ∧
      ∀ m p' q' nd, f m p' q' b nd = env.sof m p' q' b nd) :
    memberRes (withNSF env n s f) snd nm less hel fre = memberRes env snd nm less hel fre := by
  unfold memberRes
  rw [runModel_congA env n s f snd nm h]

/-- **`member` at `%done` reads `need`, `sure`, `sof` only at the bells its nomm asks.** -/
theorem memberDone_congA (env : CallEnv) (n : Bell → Option NeedOrd) (s : Bell → NeedOrd)
    (f : Sock → Nomm → Nomm → Bell → NeedOrd → Bool) (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm)
    (keep : Bool) (was prev : Option NeedOrd) (topB : NeedOrd)
    (h : ∀ c ∈ needB (konR env) nm, n c = env.need c ∧ s c = env.sure c ∧
      ∀ m p' q' nd, f m p' q' c nd = env.sof m p' q' c nd) :
    memberDone (withNSF env n s f) snd b nm hel fre keep was prev topB = memberDone env snd b nm hel fre keep was prev topB := by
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
      obtain ⟨c, k, ka⟩ := bk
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
      obtain ⟨c, k, ka⟩ := bk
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
      · rw [ite_eq_left hk] at hx; cases hx
      · rw [ite_eq_right hk] at hx
        exact Or.inl (List.mem_singleton.mp hx)
    · exact Or.inr (Or.inl (ihp x hx))
    · exact Or.inr (Or.inr (ihq x hx))

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
end Axioms

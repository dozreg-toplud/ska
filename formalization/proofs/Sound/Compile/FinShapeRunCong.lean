import proofs.Sound.Compile.FinShapeFix

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (ENV-CONG) of the `+run` model

The model of `+run` at `mono` `|` (`runLCS2`, so `runModel false`) reads the field `need` of its environment at two
places only: the direct call (`callLS`, the bell of a `%2` with a known callee) and the `%mean` branch (the bell of
the trap).  So two environments that differ in `need` alone, and there only at bells that the nomm does not call
(`callsOf`, which is `callB` of `proofs/Total`: `callsOf_eq`), give the same walk:

* `runLCS2_cong`, `runModel_cong`: the walk;
* `memberRes_cong`, `memberDone_cong`: the compile of a member at `%done` (`+collapse-shape`, the bake,
  `+coerce-lazy`, `+soft-done`, `+to-straight` do not read the environment; `finish` reads `ring` only).

`withNeed env n` is `env` with `need` replaced by `n`.  This is the one new law of the repair of (NEED-TAB): the final
compile of a lone function runs in an environment whose `need` at the member itself is `[%none ~]` (`+callee-need`
with an empty `map-local` and `top`), and never reads that entry.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- An environment with its `need` replaced. -/
def withNeed (env : CallEnv) (n : Bell → Option NeedOrd) : CallEnv := { env with need := n }

@[simp] theorem withNeed_need (env : CallEnv) (n : Bell → Option NeedOrd) : (withNeed env n).need = n := rfl
@[simp] theorem withNeed_sure (env : CallEnv) (n : Bell → Option NeedOrd) : (withNeed env n).sure = env.sure := rfl
@[simp] theorem withNeed_pure (env : CallEnv) (n : Bell → Option NeedOrd) : (withNeed env n).pure = env.pure := rfl
@[simp] theorem withNeed_ring (env : CallEnv) (n : Bell → Option NeedOrd) : (withNeed env n).ring = env.ring := rfl
@[simp] theorem withNeed_cod (env : CallEnv) (n : Bell → Option NeedOrd) : (withNeed env n).cod = env.cod := rfl
@[simp] theorem withNeed_sof (env : CallEnv) (n : Bell → Option NeedOrd) : (withNeed env n).sof = env.sof := rfl
@[simp] theorem withNeed_mine (env : CallEnv) (n : Bell → Option NeedOrd) : (withNeed env n).mine = env.mine := rfl
@[simp] theorem withNeed_rets (env : CallEnv) (n : Bell → Option NeedOrd) : (withNeed env n).rets = env.rets := rfl

section Cong

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `callLS` reads `need` at the callee only. -/
theorem callLS_cong (env : CallEnv) (n : Bell → Option NeedOrd)
    (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm) (info : Option (Bell × Option Noun × SiteK))
    (h : ∀ b k a, info = some (b, k, a) → n b = env.need b) :
    callLS (withNeed env n) rp rq p q info = callLS env rp rq p q info := by
  funext goal region
  cases info with
  | none => rfl
  | some bk =>
    obtain ⟨b, k, ka⟩ := bk
    have hb := h b k ka rfl
    unfold callLS
    simp only [withNeed_need, withNeed_sure, withNeed_pure, withNeed_ring, withNeed_cod, withNeed_sof, hb]
    rfl

/-- `+mean-konst` does not read `need`. -/
theorem meanKonst_withNeed (env : CallEnv) (n : Bell → Option NeedOrd) (b : Bell) :
    meanKonst (withNeed env n) b = meanKonst env b := rfl

/-- **(ENV-CONG) of the `+run` model** at `mono` `|`. -/
theorem runLCS2_cong (env : CallEnv) (n : Bell → Option NeedOrd) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm), (∀ b ∈ callsOf nm, n b = env.need b) →
      runLCS2 (S := S) (Map := Map) (withNeed env n) snd nm = runLCS2 env snd nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, withNeed_cod, withNeed_mine]
  | n0 ax =>
    intro h
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    simp only [withNeed_mine]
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
    have hp : runLCS2 (S := S) (Map := Map) (withNeed env n) snd p = runLCS2 env snd p :=
      ihp fun b hb => h b (by
        cases info with
        | none => simp only [callsOf]; exact List.mem_append_left _ hb
        | some bk => obtain ⟨c, k, ka⟩ := bk; simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb))
    have hq : runLCS2 (S := S) (Map := Map) (withNeed env n) snd q = runLCS2 env snd q :=
      ihq fun b hb => h b (by
        cases info with
        | none => simp only [callsOf]; exact List.mem_append_right _ hb
        | some bk => obtain ⟨c, k, ka⟩ := bk; simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hb))
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    rw [hp, hq, callLS_cong env n _ _ p q info (fun b k a e => h b (by subst e; simp only [callsOf]; exact List.mem_cons_self))]
  | n3 p ihp =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, withNeed_mine]
  | n4 p ihp =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, withNeed_mine]
  | n5 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, withNeed_cod, withNeed_mine]
  | n6 p q r ihp ihq ihr =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb =>
      h b (by simp only [callsOf]; exact List.mem_append_right _ (List.mem_append_left _ hb))
    have hr := ihr fun b hb =>
      h b (by simp only [callsOf]; exact List.mem_append_right _ (List.mem_append_right _ hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hr, withNeed_rets]
  | n7 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro h
    have hv := ihv fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hv, hq, withNeed_cod, withNeed_mine]
  | n11s tag q body ihq =>
    intro h
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hq, withNeed_mine]
  | n11d tag hh q body ihh ihq =>
    intro h
    have hh' := ihh fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hh', hq, withNeed_cod, withNeed_mine]
  | n12 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, withNeed_cod, withNeed_mine]
  | mean p b q body k ihp ihq =>
    intro h
    have hp := ihp fun c hc =>
      h c (by simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc))
    have hq := ihq fun c hc =>
      h c (by simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc))
    have hn : n b = env.need b := h b (by simp only [callsOf]; exact List.mem_cons_self)
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hn, withNeed_need, meanKonst_withNeed, withNeed_mine]

end Cong

/-- (ENV-CONG) of `runModel` at `mono` `|`. -/
theorem runModel_cong (env : CallEnv) (n : Bell → Option NeedOrd) (snd : Nomm → NeedOrd → Bool)
    (nm : Nomm) (h : ∀ b ∈ callsOf nm, n b = env.need b) :
    runModel false (withNeed env n) snd nm = runModel false env snd nm := by
  funext goal region
  unfold runModel
  simp only [Bool.false_eq_true, ite_false]
  rw [runLCS2_cong env n snd nm h]

/-- **(ENV-CONG) of the run of `member` at `%done`.** -/
theorem memberRes_cong (env : CallEnv) (n : Bell → Option NeedOrd) (snd : Nomm → NeedOrd → Bool) (nm : Nomm)
    (less : Sock) (h : ∀ b ∈ callsOf nm, n b = env.need b) :
    memberRes (withNeed env n) snd nm less hel fre = memberRes env snd nm less hel fre := by
  unfold memberRes
  rw [runModel_cong env n snd nm h]

/-- **(ENV-CONG) of `member` at `%done`.** -/
theorem memberDone_cong (env : CallEnv) (n : Bell → Option NeedOrd) (snd : Nomm → NeedOrd → Bool) (b : Bell)
    (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd) (topB : NeedOrd)
    (h : ∀ c ∈ callsOf nm, n c = env.need c) :
    memberDone (withNeed env n) snd b nm hel fre keep was prev topB = memberDone env snd b nm hel fre keep was prev topB := by
  unfold memberDone
  rw [memberRes_cong env n snd nm b.less h]
  rfl

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
end Axioms

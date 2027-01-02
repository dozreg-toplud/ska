import proofs.Total.DrvStatic
import proofs.Sound.Compile.FinMono

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (ENV-CONG): the congruence of the compile at the called bells

The three compiles of the model's driver read their environment only at the bells that the nomm calls
(`Total.callB`: the callees of the direct calls `[%2 p q [b key a]]`, keyed or not, and of the `[%mean p b q]`),
and `member` at `%done` at the bell of the function too (`finish` reads its ring).  So two environments that read
alike there give the same output:

* `memberDone_agree` (mono `|`, `%done`), `memberSweep_agree` (the sweeps `%may` and `%must`).

`CallAgree` and `ShapeAgree`, what the two environments agree on, are stated here, in the namespace `Drv`.

WHERE EACH FIELD IS READ (the model, read whole for this file; the proofs below are the check):

* `need`, `sure`, `pure`, `ring`: at the callee `b` of a direct call (`callLS`, `keyBlockS`; at mono `&`
  `callDMR`, which reads no `sure`), `pure` and `need` at the bell of a `%mean`; `ring` at the bell of the
  function in `finPes` (the product of `+coerce-soft`).
* `cod`: through `+hinted` alone (`pastL`), on a subnomm; `+hinted` reads it at the callees of the direct calls.
* `sof a p q b nd`: at a direct call with no drop; `a` is the sock of the call's info `[b key a]`, a part of the
  nomm and not of the environment.
* `snd`: `pastIfL snd nex q` at the hints and `snd p b-ned` at the `%mean`, on subnomms.
* `+run-shape`: `need`, `sure`, `jet`, `pure` at the callee and at the bell of a `%mean`; `pure` through `+hinted`
  (`lazePast`, `softTest`); the code table through `soundS` alone (`lazePastIf`, the `%mean`), which is
  `soundFar cod 3`.

No field is read outside these places.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Total (callB infoB)
open Formalization.Compiler (TreapMap)

variable {mine : Formalization.SkaModel.Rets}

/-- **Two call environments, with their `snd`, read alike at the bells `bs`.**  (The text of `Total.CallAgree`.) -/
structure CallAgree (bs : List Bell) (env env' : CallEnv) (snd snd' : Nomm → NeedOrd → Bool) : Prop where
  need : ∀ b ∈ bs, env'.need b = env.need b
  sure : ∀ b ∈ bs, env'.sure b = env.sure b
  pure : ∀ b ∈ bs, env'.pure b = env.pure b
  ring : ∀ b ∈ bs, env'.ring b = env.ring b
  cod : ∀ b ∈ bs, env'.cod b = env.cod b
  sof : ∀ (a : Sock) (p q : Nomm) (b : Bell) (nd : NeedOrd), b ∈ bs → (∀ x ∈ callB p, x ∈ bs) →
    (∀ x ∈ callB q, x ∈ bs) → env'.sof a p q b nd = env.sof a p q b nd
  snd : ∀ (m : Nomm) (nd : NeedOrd), (∀ x ∈ callB m, x ∈ bs) → snd' m nd = snd m nd
  /-- `+mean-konst` at the bell. -/
  konst : ∀ b ∈ bs, env'.konst b = env.konst b
  /-- `mine.gen`: the shape of the function, read at every `%done`. -/
  mine : env'.mine = env.mine

/-- **Two environments of `+run-shape` read alike at the bells `bs`.**  (The text of `Total.ShapeAgree`.) -/
structure ShapeAgree (bs : List Bell) (senv senv' : ShapeEnv) : Prop where
  need : ∀ b ∈ bs, senv'.need b = senv.need b
  sure : ∀ b ∈ bs, senv'.sure b = senv.sure b
  jet : ∀ b ∈ bs, senv'.jet b = senv.jet b
  pure : ∀ b ∈ bs, senv'.pure b = senv.pure b
  cod : ∀ (m : Nomm) (nd : NeedOrd), (∀ x ∈ callB m, x ∈ bs) → soundFar senv'.cod 3 m nd = soundFar senv.cod 3 m nd
  /-- `?^ (mean-konst b)` at the bell. -/
  konst : ∀ b ∈ bs, senv'.konst b = senv.konst b
  /-- `mine.gen`. -/
  mine : senv'.mine = senv.mine

/-- **`+hinted` reads the table at the callees of the direct calls only.** -/
theorem hinted_agree {cod cod' : Bell → Option Bool} :
    ∀ (nm : Nomm), (∀ b ∈ callB nm, cod' b = cod b) → hinted cod' nm = hinted cod nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    simp only [hinted]
    rw [ihp (fun b hb => h b (by simp [callB, hb])), ihq (fun b hb => h b (by simp [callB, hb]))]
  | n0 ax => intro _; rfl
  | n1 k => intro _; rfl
  | n2 p q info ihp ihq =>
    intro h
    cases info with
    | none => rfl
    | some bk =>
      obtain ⟨b, k, a⟩ := bk
      simp only [hinted]
      rw [ihp (fun c hc => h c (by simp [callB, hc])), ihq (fun c hc => h c (by simp [callB, hc])),
        h b (by simp [callB])]
  | n3 p ihp =>
    intro h
    simp only [hinted]
    exact ihp (fun b hb => h b (by simp [callB, hb]))
  | n4 p ihp =>
    intro h
    simp only [hinted]
    exact ihp (fun b hb => h b (by simp [callB, hb]))
  | n5 p q ihp ihq =>
    intro h
    simp only [hinted]
    rw [ihp (fun b hb => h b (by simp [callB, hb])), ihq (fun b hb => h b (by simp [callB, hb]))]
  | n6 p q r ihp ihq ihr =>
    intro h
    simp only [hinted]
    rw [ihp (fun b hb => h b (by simp [callB, hb])), ihq (fun b hb => h b (by simp [callB, hb])),
      ihr (fun b hb => h b (by simp [callB, hb]))]
  | n7 p q ihp ihq =>
    intro h
    simp only [hinted]
    rw [ihp (fun b hb => h b (by simp [callB, hb])), ihq (fun b hb => h b (by simp [callB, hb]))]
  | n10 a v q ihv ihq =>
    intro h
    simp only [hinted]
    rw [ihv (fun b hb => h b (by simp [callB, hb])), ihq (fun b hb => h b (by simp [callB, hb]))]
  | n11s tag q body ihq =>
    intro h
    simp only [hinted]
    rw [ihq (fun b hb => h b (by simp [callB, hb]))]
  | n11d tag hh q body ihh ihq =>
    intro h
    simp only [hinted]
    rw [ihh (fun b hb => h b (by simp [callB, hb])), ihq (fun b hb => h b (by simp [callB, hb]))]
  | n12 p q ihp ihq => intro _; rfl
  | mean p b q body k ihp ihq => intro _; rfl

/-! ## The call environment: `+run` at mono `|` -/

section Run

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

omit [HoonMapKeys Map] in
/-- `+past` reads the table through `+hinted`. -/
theorem pastL_agree {cod cod' : Bell → Option Bool} (nom : Nomm) (h : hinted cod' nom = hinted cod nom)
    (nex : NextL S) (region : List Nat) :
    pastL (Map := Map) cod' nex nom region = pastL cod nex nom region := by
  unfold pastL
  rw [h]

omit [HoonMapKeys Map] in
/-- `+past-if` reads `+sound` at its nomm. -/
theorem pastIfL_agree {snd snd' : Nomm → NeedOrd → Bool} (nom : Nomm) (h : ∀ nd, snd' nom nd = snd nom nd)
    (nex : NextL S) (region : List Nat) :
    pastIfL (Map := Map) snd' nex nom region = pastIfL snd nex nom region := by
  unfold pastIfL
  rw [h]

/-- The callees of the direct calls of the two operands of a `%2` are callees of the `%2`. -/
theorem infoB_n2_left {p q : Nomm} {info} {x : Bell} (hx : x ∈ infoB p) : x ∈ infoB (Nomm.n2 p q info) := by
  cases info with
  | none => simp [infoB, hx]
  | some bk => obtain ⟨c, k⟩ := bk; simp [infoB, hx]

theorem infoB_n2_right {p q : Nomm} {info} {x : Bell} (hx : x ∈ infoB q) : x ∈ infoB (Nomm.n2 p q info) := by
  cases info with
  | none => simp [infoB, hx]
  | some bk => obtain ⟨c, k⟩ := bk; simp [infoB, hx]

/-- **`+lay-of`** reads the table of shapes at the callees of the direct calls. -/
theorem layOfR_agree {rets rets' : Bell → Option Rets} : ∀ (nm : Nomm) (sub : Lay),
    (∀ b ∈ infoB nm, rets' b = rets b) → layOfR rets' nm sub = layOfR rets nm sub
  | Nomm.cons p q, sub, h => by
    have hp := fun s => layOfR_agree p s (fun x hx => h x (by simp [infoB, hx]))
    have hq := fun s => layOfR_agree q s (fun x hx => h x (by simp [infoB, hx]))
    simp only [layOfR, hp, hq]
  | Nomm.n0 _, _, _ => by simp only [layOfR]
  | Nomm.n1 _, _, _ => by simp only [layOfR]
  | Nomm.n3 _, _, _ => by simp only [layOfR]
  | Nomm.n4 _, _, _ => by simp only [layOfR]
  | Nomm.n5 _ _, _, _ => by simp only [layOfR]
  | Nomm.n12 _ _, _, _ => by simp only [layOfR]
  | Nomm.n6 p q r, sub, h => by
    have hq := fun s => layOfR_agree q s (fun x hx => h x (by simp [infoB, hx]))
    have hr := fun s => layOfR_agree r s (fun x hx => h x (by simp [infoB, hx]))
    simp only [layOfR, hq, hr]
  | Nomm.n7 p q, sub, h => by
    have hp := fun s => layOfR_agree p s (fun x hx => h x (by simp [infoB, hx]))
    have hq := fun s => layOfR_agree q s (fun x hx => h x (by simp [infoB, hx]))
    simp only [layOfR, hp, hq]
  | Nomm.n10 a v q, sub, h => by
    have hv := fun s => layOfR_agree v s (fun x hx => h x (by simp [infoB, hx]))
    have hq := fun s => layOfR_agree q s (fun x hx => h x (by simp [infoB, hx]))
    simp only [layOfR, hv, hq]
  | Nomm.n11s _ q _, sub, h => by
    simp only [layOfR]
    exact layOfR_agree q sub (fun x hx => h x (by simp [infoB, hx]))
  | Nomm.n11d _ hh q _, sub, h => by
    simp only [layOfR]
    exact layOfR_agree q sub (fun x hx => h x (by simp [infoB, hx]))
  | Nomm.mean p b q _ _, sub, h => by
    simp only [layOfR]
    exact layOfR_agree q sub (fun x hx => h x (by simp [infoB, hx]))
  | Nomm.n2 _ _ Option.none, _, _ => by simp only [layOfR]
  | Nomm.n2 _ _ (some (_, some _, _)), _, _ => by simp only [layOfR]
  | Nomm.n2 _ _ (some (b, Option.none, _)), _, h => by
    simp only [layOfR, h b (by simp [infoB])]

/-- `+mean-konst` reads the environment at the bell. -/
theorem meanKonst_agree {env env' : CallEnv} (b : Bell) (h : env'.konst b = env.konst b) :
    meanKonst env' b = meanKonst env b := h

omit [HoonMapKeys Map] in
/-- The block of a memo-keyed call reads `ring` and `sure` at the callee. -/
theorem keyBlockS_agree {env env' : CallEnv} (b : Bell) (hr : env'.ring b = env.ring b)
    (hs : env'.sure b = env.sure b) (hm : env'.mine = env.mine) (sf : Bool) (k : Noun) (subNed : Need)
    (goal : CGoalL S) :
    keyBlockS (Map := Map) env' sf b k subNed goal = keyBlockS env sf b k subNed goal := by
  unfold keyBlockS
  rw [hr, hs, hm]

omit [HoonMapKeys Map] in
/-- **The case `%2` at mono `|`** reads the environment at the callee, `sof` on the sock of the info, `p`, `q`, and
the table of `+hinted` at `p`. -/
theorem callLS_agree {env env' : CallEnv} (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun × SiteK))
    (hcod : hinted env'.cod p = hinted env.cod p) (hm : env'.mine = env.mine)
    (h : ∀ b k a, info = some (b, k, a) → env'.need b = env.need b ∧ env'.sure b = env.sure b ∧
      env'.pure b = env.pure b ∧ env'.ring b = env.ring b ∧ env'.rets b = env.rets b ∧
      ∀ nd, env'.sof a p q b nd = env.sof a p q b nd) :
    callLS env' rp rq p q info = callLS env rp rq p q info := by
  funext goal region
  have hpl := pastL_agree (S := S) (Map := Map) p hcod
  cases info with
  | none =>
    unfold callLS
    simp only [hpl, hm]
  | some bk =>
    obtain ⟨b, k, a⟩ := bk
    obtain ⟨hn, hs, hpu, hr, hrt, hsof⟩ := h b k a rfl
    have hkb := keyBlockS_agree (S := S) (Map := Map) b hr hs hm
    unfold callLS
    simp only [hn, hs, hpu, hr, hsof, hpl, hkb, hm, calleeRets, hrt]

omit [HoonMapKeys Map] in
/-- `+lerf` reads `+lay-of` at the two branches. -/
theorem lerfS_lay {lay lay' : Nomm → Lay → Option Lay} (nex : NextL S) (q r : Nomm)
    (hq : lay' q Lay.p = lay q Lay.p) (hr : lay' r Lay.p = lay r Lay.p) :
    lerfS (Map := Map) nex q r lay' = lerfS nex q r lay := by
  unfold lerfS
  rw [hq, hr]

/-- The case `%6` toward `%next` reads `+lay-of` at the two branches. -/
theorem sixNextLCS_lay {lay lay' : Nomm → Lay → Option Lay} (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S))
    (q r : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat)
    (hq : lay' q Lay.p = lay q Lay.p) (hr : lay' r Lay.p = lay r Lay.p) :
    sixNextLCS (Map := Map) rp rq rr q r laz th region lay' = sixNextLCS rp rq rr q r laz th region lay := by
  unfold sixNextLCS
  rw [lerfS_lay _ q r hq hr]

/-- **(ENV-CONG) of the `+run` model at mono `|`**, every field. -/
theorem runLCS2_agree {bs : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (H : CallAgree bs env env' snd snd') :
    ∀ (nm : Nomm), (∀ x ∈ callB nm, x ∈ bs) → (∀ x ∈ infoB nm, env'.rets x = env.rets x) →
      runLCS2 (S := S) (Map := Map) env' snd' nm = runLCS2 env snd nm := by
  have hm : env'.mine = env.mine := H.mine
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hcp := pastL_agree (S := S) (Map := Map) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    have hcq := pastL_agree (S := S) (Map := Map) q (hinted_agree q fun b hb => H.cod b (hq' b hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hcp, hcq, hm]
  | n0 ax =>
    intro h hrt
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    simp only [hm]
  | n1 k =>
    intro h hrt
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    simp only [hm]
    cases goal <;> rfl
  | n2 p q info ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k, a⟩ := bk; simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k, a⟩ := bk; simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (infoB_n2_left hx))
    have hq := ihq hq' (fun x hx => hrt x (infoB_n2_right hx))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    rw [hp, hq, callLS_agree _ _ p q info (hinted_agree p fun b hb => H.cod b (hp' b hb)) hm (fun b k a e => by
      subst e
      have hb : b ∈ bs := h b (by simp [callB])
      exact ⟨H.need b hb, H.sure b hb, H.pure b hb, H.ring b hb, hrt b (by simp [infoB]),
        fun nd => H.sof a p q b nd hb hp' hq'⟩)]
  | n3 p ihp =>
    intro h hrt
    have hp := ihp (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hm]
  | n4 p ihp =>
    intro h hrt
    have hp := ihp (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hm]
  | n5 p q ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hcp := pastL_agree (S := S) (Map := Map) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hcp, hm]
  | n6 p q r ihp ihq ihr =>
    intro h hrt
    have hp := ihp (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    have hr := ihr (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    have hlq := layOfR_agree q Lay.p (fun x hx => hrt x (by simp [infoB, hx]))
    have hlr := layOfR_agree r Lay.p (fun x hx => hrt x (by simp [infoB, hx]))
    have hsix := fun (rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)) laz th region =>
      sixNextLCS_lay (S := S) (Map := Map) rp rq rr q r laz th region hlq hlr
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hr, hsix]
  | n7 p q ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro h hrt
    have hv' : ∀ x ∈ callB v, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hv := ihv hv' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hcv := pastL_agree (S := S) (Map := Map) v (hinted_agree v fun b hb => H.cod b (hv' b hb))
    have hcq := pastL_agree (S := S) (Map := Map) q (hinted_agree q fun b hb => H.cod b (hq' b hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hv, hq, hcv, hcq, hm]
  | n11s tag q body ihq =>
    intro h hrt
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hpi := pastIfL_agree (S := S) (Map := Map) q (fun nd => H.snd q nd hq')
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hq, hpi, hm]
  | n11d tag hh q body ihh ihq =>
    intro h hrt
    have hh' : ∀ x ∈ callB hh, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hhh := ihh hh' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hch := pastL_agree (S := S) (Map := Map) hh (hinted_agree hh fun b hb => H.cod b (hh' b hb))
    have hpi := pastIfL_agree (S := S) (Map := Map) q (fun nd => H.snd q nd hq')
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hhh, hq, hch, hpi, hm]
  | n12 p q ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hcp := pastL_agree (S := S) (Map := Map) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hcp, hm]
  | mean p b q body k ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hb : b ∈ bs := h b (by simp [callB])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hk := meanKonst_agree b (H.konst b hb)
    have hn := H.need b hb
    have hsn : ∀ nd, snd' p nd = snd p nd := fun nd => H.snd p nd hp'
    have hpi := pastIfL_agree (S := S) (Map := Map) q (fun nd => H.snd q nd hq')
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hk, hn, hsn, hpi, hm]

/-- `finPes` reads the ring of the bell of its pessimized need. -/
theorem finPes_agree {ring ring' : Bell → Option Ring} (b : Bell) (h : ring' b = ring b) (pes : Option NeedOrd)
    (ned : Need) (o : Nat) (g : Comp.Gen Map) :
    finPes ring' mine (pes.map fun np => (b, np)) ned o g = finPes ring mine (pes.map fun np => (b, np)) ned o g := by
  cases pes with
  | none => rfl
  | some np => simp only [Option.map, finPes, h]

/-- **`finish` of `member`** reads the ring of the function. -/
theorem finishS_agree {ring ring' : Bell → Option Ring} (b : Bell) (h : ring' b = ring b)
    (tapS : Map SoftCall → List (Nat × SoftCall)) (cape : Cape) (r : MemRes S) (pes : Option NeedOrd)
    (st : GenSf Map) :
    finishS ring' mine tapS b cape r pes st = finishS ring mine tapS b cape r pes st := by
  unfold finishS
  simp only [finPes_agree b h]

end Run

/-- (ENV-CONG) of `runModel` at mono `|`. -/
theorem runModel_agree {bs : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (H : CallAgree bs env env' snd snd') (nm : Nomm) (h : ∀ x ∈ callB nm, x ∈ bs)
    (hrt : ∀ x ∈ infoB nm, env'.rets x = env.rets x) :
    runModel false env' snd' nm = runModel false env snd nm := by
  funext goal region
  unfold runModel
  simp only [Bool.false_eq_true, ite_false]
  rw [runLCS2_agree H nm h hrt]

/-- (ENV-CONG) of the run of `member` at `%done`. -/
theorem memberRes_agree {bs : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (H : CallAgree bs env env' snd snd') (nm : Nomm) (less : Sock) (h : ∀ x ∈ callB nm, x ∈ bs)
    (hrt : ∀ x ∈ infoB nm, env'.rets x = env.rets x) :
    memberRes env' snd' nm less hel fre = memberRes env snd nm less hel fre := by
  unfold memberRes
  rw [runModel_agree H nm h hrt]

/-- **(ENV-CONG) of `member` at `%done`** (mono `|`). -/
theorem memberDone_agree (env env' : CallEnv) (snd snd' : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm)
    (keep : Bool) (was prev : Option NeedOrd) (topB : NeedOrd) (H : CallAgree (b :: callB nm) env env' snd snd')
    (hrt : ∀ x ∈ infoB nm, env'.rets x = env.rets x) :
    memberDone env' snd' b nm hel fre keep was prev topB = memberDone env snd b nm hel fre keep was prev topB := by
  have hr := finishS_agree (S := LS) (Map := TM) (mine := env.mine) b (H.ring b List.mem_cons_self) TreapMap.tap
  unfold memberDone
  rw [memberRes_agree H nm b.less (fun x hx => List.mem_cons_of_mem _ hx) hrt]
  simp only [H.mine, hr]

/-! ## The call environment: `+run` at mono `&` -/

section Mono

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

end Mono

/-! ## The environment of `+run-shape`: the sweeps -/

section Shape

variable {S : Type} [HoonSet S]

/-- `+laze-past` reads `pure` through `+hinted`. -/
theorem lazePast_agree {senv senv' : ShapeEnv} (nom : Nomm) (h : hinted senv'.pure nom = hinted senv.pure nom)
    (laz : Laze S) : lazePast senv' laz nom = lazePast senv laz nom := by
  unfold lazePast
  rw [h]

/-- `+laze-past-if` reads the code table through `+sound` at its nomm. -/
theorem lazePastIf_agree {senv senv' : ShapeEnv} (nom : Nomm)
    (h : ∀ nd, soundFar senv'.cod 3 nom nd = soundFar senv.cod 3 nom nd) (laz : Laze S) :
    lazePastIf senv' laz nom = lazePastIf senv laz nom := by
  unfold lazePastIf soundS
  rw [h]

/-- The test of the soft branch reads `+cell-sound` at the sock of the call's info, which is no part of the
environment, and `pure` through `+hinted` at `p` and `q`. -/
theorem softTest_agree {senv senv' : ShapeEnv} (p q : Nomm)
    (hp : hinted senv'.pure p = hinted senv.pure p) (hq : hinted senv'.pure q = hinted senv.pure q)
    (b : Bell) (k : Option Noun) (a : Sock) (ned sur : NeedOrd) :
    softTest senv' p q b k a ned sur = softTest senv p q b k a ned sur := by
  unfold softTest
  rw [hp, hq]

/-- `?^ (mean-konst b)` reads the environment at the bell. -/
theorem meanKonstS_agree {senv senv' : ShapeEnv} (b : Bell) (h : senv'.konst b = senv.konst b) :
    Comp.meanKonstS senv' b = Comp.meanKonstS senv b := h

/-- The case `[^ *]` under `[%next laz]` reads the environment in `+laze-past` at `p` and `q`. -/
theorem consNext_agree {senv senv' : ShapeEnv} (rp rq : GoalS S → SM S (Laze S)) (p q : Nomm)
    (hp : ∀ laz : Laze S, lazePast senv' laz p = lazePast senv laz p)
    (hq : ∀ laz : Laze S, lazePast senv' laz q = lazePast senv laz q) (laz : Laze S) :
    consNext senv' rp rq p q laz = consNext senv rp rq p q laz := by
  unfold consNext
  simp only [hp, hq]

/-- The case `%6` toward `%next` of `+run-shape` reads `+lay-of` at the two branches. -/
theorem sixShape_lay {lay lay' : Nomm → Lay → Option Lay} (rp rq rr : GoalS S → SM S (Laze S)) (q r : Nomm)
    (laz : Laze S) (hq : lay' q Lay.p = lay q Lay.p) (hr : lay' r Lay.p = lay r Lay.p) :
    sixShape rp rq rr q r laz lay' = sixShape rp rq rr q r laz lay := by
  unfold sixShape lazeLerf
  rw [hq, hr]

/-- **(ENV-CONG) of `+run-shape`**, every field. -/
theorem runShape_agree {bs : List Bell} {senv senv' : ShapeEnv} (H : ShapeAgree bs senv senv') :
    ∀ (nm : Nomm), (∀ x ∈ callB nm, x ∈ bs) → (∀ x ∈ infoB nm, senv'.rets x = senv.rets x) →
      runShape (S := S) senv' nm = runShape senv nm := by
  have hm : senv'.mine = senv.mine := H.mine
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hlp := lazePast_agree (S := S) p (hinted_agree p fun b hb => H.pure b (hp' b hb))
    have hlq := lazePast_agree (S := S) q (hinted_agree q fun b hb => H.pure b (hq' b hb))
    have hcn := consNext_agree (S := S) (runShape senv p) (runShape senv q) p q hlp hlq
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hlp, hcn, hm]
  | n0 ax =>
    intro h hrt
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    simp only [hm]
  | n1 k =>
    intro h hrt
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
  | n2 p q info ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k, a⟩ := bk; simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k, a⟩ := bk; simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (infoB_n2_left hx))
    have hq := ihq hq' (fun x hx => hrt x (infoB_n2_right hx))
    have hhp := hinted_agree p fun b hb => H.pure b (hp' b hb)
    have hhq := hinted_agree q fun b hb => H.pure b (hq' b hb)
    have hlp := lazePast_agree (S := S) p hhp
    funext goal
    cases info with
    | none =>
      conv => lhs; rw [runShape.eq_def]
      conv => rhs; rw [runShape.eq_def]
      dsimp only
      simp only [hp, hq, hlp]
    | some bk =>
      obtain ⟨b, k, a⟩ := bk
      have hb : b ∈ bs := h b (by simp [callB])
      have hpu := H.pure b hb
      have hn := H.need b hb
      have hsu := H.sure b hb
      have hj := H.jet b hb
      have hst := softTest_agree p q hhp hhq b
      conv => lhs; rw [runShape.eq_def]
      conv => rhs; rw [runShape.eq_def]
      dsimp only
      simp only [hp, hq, hlp, hpu, hn, hsu, hj, hst]
  | n3 p ihp =>
    intro h hrt
    have hp := ihp (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp]
  | n4 p ihp =>
    intro h hrt
    have hp := ihp (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp]
  | n5 p q ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    have hlp := lazePast_agree (S := S) p (hinted_agree p fun b hb => H.pure b (hp' b hb))
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hlp]
  | n6 p q r ihp ihq ihr =>
    intro h hrt
    have hp := ihp (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    have hr := ihr (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    have hlq := layOfR_agree q Lay.p (fun x hx => hrt x (by simp [infoB, hx]))
    have hlr := layOfR_agree r Lay.p (fun x hx => hrt x (by simp [infoB, hx]))
    have hsix := fun (rp rq rr : GoalS S → SM S (Laze S)) laz => sixShape_lay (S := S) rp rq rr q r laz hlq hlr
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hr, hsix]
  | n7 p q ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro h hrt
    have hv' : ∀ x ∈ callB v, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hv := ihv hv' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hlv := lazePast_agree (S := S) v (hinted_agree v fun b hb => H.pure b (hv' b hb))
    have hlq := lazePast_agree (S := S) q (hinted_agree q fun b hb => H.pure b (hq' b hb))
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hv, hq, hlv, hlq, hm]
  | n11s tag q body ihq =>
    intro h hrt
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hpi := lazePastIf_agree (S := S) q (fun nd => H.cod q nd hq')
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hq, hpi, hm]
  | n11d tag hh q body ihh ihq =>
    intro h hrt
    have hh' : ∀ x ∈ callB hh, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hhh := ihh hh' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hlh := lazePast_agree (S := S) hh (hinted_agree hh fun b hb => H.pure b (hh' b hb))
    have hpi := lazePastIf_agree (S := S) q (fun nd => H.cod q nd hq')
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hhh, hq, hlh, hpi, hm]
  | n12 p q ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq (fun x hx => h x (by simp [callB, hx])) (fun x hx => hrt x (by simp [infoB, hx]))
    have hlp := lazePast_agree (S := S) p (hinted_agree p fun b hb => H.pure b (hp' b hb))
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hlp]
  | mean p b q body k ihp ihq =>
    intro h hrt
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hb : b ∈ bs := h b (by simp [callB])
    have hp := ihp hp' (fun x hx => hrt x (by simp [infoB, hx]))
    have hq := ihq hq' (fun x hx => hrt x (by simp [infoB, hx]))
    have hk := meanKonstS_agree b (H.konst b hb)
    have hn := H.need b hb
    have hsd : ∀ nd, soundS senv' p nd = soundS senv p nd := fun nd => H.cod p nd hp'
    have hpi := lazePastIf_agree (S := S) q (fun nd => H.cod q nd hq')
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hk, hn, hsd, hpi, hm]

end Shape

/-- (ENV-CONG) of the run of `member` in a sweep. -/
theorem sweepRes_agree {bs : List Bell} {senv senv' : ShapeEnv} (H : ShapeAgree bs senv senv') (must : Bool)
    (nm : Nomm) (less : Sock) (h : ∀ x ∈ callB nm, x ∈ bs) (hrt : ∀ x ∈ infoB nm, senv'.rets x = senv.rets x) :
    sweepRes senv' must nm less hel fre = sweepRes senv must nm less hel fre := by
  unfold sweepRes
  rw [runShape_agree H nm h hrt]

/-- **(ENV-CONG) of `member` in a sweep** (`%may`, `%must`). -/
theorem memberSweep_agree (senv senv' : ShapeEnv) (b : Bell) (nm : Nomm) (must keep : Bool)
    (was prev : Option NeedOrd) (topB : NeedOrd) (H : ShapeAgree (callB nm) senv senv')
    (hrt : ∀ x ∈ infoB nm, senv'.rets x = senv.rets x) :
    memberSweep senv' b nm hel fre must keep was prev topB = memberSweep senv b nm hel fre must keep was prev topB := by
  unfold memberSweep
  rw [sweepRes_agree H must nm b.less (fun _ hx => hx) hrt]

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
end Axioms

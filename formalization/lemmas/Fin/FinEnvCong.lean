import lemmas.Total.DrvStatic
import lemmas.Fin.FinMono

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (ENV-CONG): the congruence of the compile at the called bells (track FIN, run fourteen, task 3)

The three compiles of the model's driver read their environment only at the bells that the nomm calls
(`Total.callB`: the callees of the direct calls `[%2 p q [b key]]`, keyed or not, and of the `[%mean p b q]`),
and `member` at `%done` at the bell of the function too (`finish` reads its ring).  So two environments that read
alike there give the same output:

* `memberDone_agree` (mono `|`, `%done`), `memberSweep_agree` (the sweeps `%may` and `%must`), `unaryDone_agree`
  (mono `&`); together **`envCong : EnvCong`**.

THE STATEMENT is the totality track's: `Total.EnvCong` of `lemmas/Total/EnvCong.lean` (branch
`dozreg/formalization-ska-tot2`, commit `ebda3388`), a named premise there.  That file is not in this tree, so
`CallAgree`, `ShapeAgree` and `EnvCong` are stated here again with the same text, in the namespace `Drv`; after the
merge `Total.EnvCong` follows from `envCong` by rebuilding the two structures field by field.

WHERE EACH FIELD IS READ (the model, read whole for this file; the proofs below are the check):

* `need`, `sure`, `pure`, `ring`: at the callee `b` of a direct call (`callLS`, `keyBlockS`; at mono `&`
  `callDMR`, which reads no `sure`), `pure` and `need` at the bell of a `%mean`; `ring` at the bell of the
  function in `finPes` (the product of `+coerce-soft`).
* `cod`: through `+hinted` alone (`pastL`), on a subnomm; `+hinted` reads it at the callees of the direct calls.
* `sof (made p sup) p q b nd`: at a direct call with no drop; `sup` is the `p` of an enclosing `[%7 p q]`, so the
  induction carries `SupIn bs sup` (the `sup` calls only bells of the set); at the top `sup` is `~`.
* `snd`: `pastIfL snd nex q` at the hints and `snd p b-ned` at the `%mean`, on subnomms.
* `+run-shape`: `need`, `sure`, `jet`, `pure` at the callee and at the bell of a `%mean`; `pure` through `+hinted`
  (`lazePast`, `softTest`); the code table through `soundS` alone (`lazePastIf`, `softTest` at `made p sup`, the
  `%mean`), which is `soundFar cod 3`.

No field is read outside these places.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Total (callB)
open Formalization.Compiler (TreapMap)

/-- **Two call environments, with their `snd`, read alike at the bells `bs`.**  (The text of `Total.CallAgree`.) -/
structure CallAgree (bs : List Bell) (env env' : CallEnv) (snd snd' : Nomm → NeedOrd → Bool) : Prop where
  need : ∀ b ∈ bs, env'.need b = env.need b
  sure : ∀ b ∈ bs, env'.sure b = env.sure b
  pure : ∀ b ∈ bs, env'.pure b = env.pure b
  ring : ∀ b ∈ bs, env'.ring b = env.ring b
  cod : ∀ b ∈ bs, env'.cod b = env.cod b
  sof : ∀ (m p q : Nomm) (b : Bell) (nd : NeedOrd), b ∈ bs → (∀ x ∈ callB m, x ∈ bs) → (∀ x ∈ callB p, x ∈ bs) →
    (∀ x ∈ callB q, x ∈ bs) → env'.sof m p q b nd = env.sof m p q b nd
  snd : ∀ (m : Nomm) (nd : NeedOrd), (∀ x ∈ callB m, x ∈ bs) → snd' m nd = snd m nd
  /-- `+mean-konst` at the bell (round of 2026-12-22, track RN1). -/
  konst : ∀ b ∈ bs, env'.konst b = env.konst b

/-- **Two environments of `+run-shape` read alike at the bells `bs`.**  (The text of `Total.ShapeAgree`.) -/
structure ShapeAgree (bs : List Bell) (senv senv' : ShapeEnv) : Prop where
  need : ∀ b ∈ bs, senv'.need b = senv.need b
  sure : ∀ b ∈ bs, senv'.sure b = senv.sure b
  jet : ∀ b ∈ bs, senv'.jet b = senv.jet b
  pure : ∀ b ∈ bs, senv'.pure b = senv.pure b
  cod : ∀ (m : Nomm) (nd : NeedOrd), (∀ x ∈ callB m, x ∈ bs) → soundFar senv'.cod 3 m nd = soundFar senv.cod 3 m nd
  /-- `?^ (mean-konst b)` at the bell (round of 2026-12-22, track RN1). -/
  konst : ∀ b ∈ bs, senv'.konst b = senv.konst b

/-- **(ENV-CONG), the congruence of the compile at the called bells.**  (The text of `Total.EnvCong`.)  Proved
below: `envCong`. -/
def EnvCong : Prop :=
  (∀ (env env' : CallEnv) (snd snd' : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (keep : Bool)
      (was prev : Option NeedOrd) (topB : NeedOrd),
      CallAgree (b :: callB nm) env env' snd snd' →
      memberDone env' snd' b nm keep was prev topB = memberDone env snd b nm keep was prev topB) ∧
  (∀ (senv senv' : ShapeEnv) (b : Bell) (nm : Nomm) (must keep : Bool) (was prev : Option NeedOrd) (topB : NeedOrd),
      ShapeAgree (callB nm) senv senv' →
      memberSweep senv' b nm must keep was prev topB = memberSweep senv b nm must keep was prev topB) ∧
  (∀ (env env' : CallEnv) (snd snd' : Nomm → NeedOrd → Bool) (nm : Nomm),
      CallAgree (callB nm) env env' snd snd' → unaryDone env' snd' nm = unaryDone env snd nm)

/-- The agreement at a set of bells is the agreement at every smaller one. -/
theorem CallAgree.mono {bs bs' : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (h : CallAgree bs env env' snd snd') (hs : ∀ b ∈ bs', b ∈ bs) : CallAgree bs' env env' snd snd' :=
  ⟨fun b hb => h.need b (hs b hb), fun b hb => h.sure b (hs b hb), fun b hb => h.pure b (hs b hb),
    fun b hb => h.ring b (hs b hb), fun b hb => h.cod b (hs b hb),
    fun m p q b nd hb hm hp hq => h.sof m p q b nd (hs b hb) (fun x hx => hs x (hm x hx)) (fun x hx => hs x (hp x hx))
      (fun x hx => hs x (hq x hx)),
    fun m nd hm => h.snd m nd (fun x hx => hs x (hm x hx)), fun b hb => h.konst b (hs b hb)⟩

/-- The `sup` of a run (the `p` of an enclosing `[%7 p q]`) calls only bells of `bs`. -/
def SupIn (bs : List Bell) (sup : Option Nomm) : Prop := ∀ s, sup = some s → ∀ x ∈ callB s, x ∈ bs

theorem supIn_none (bs : List Bell) : SupIn bs Option.none := fun _ e => by cases e

theorem supIn_some {bs : List Bell} {p : Nomm} (h : ∀ x ∈ callB p, x ∈ bs) : SupIn bs (some p) :=
  fun s e x hx => by cases e; exact h x hx

/-- `+made` of a nomm and a `sup` that call only bells of `bs`. -/
theorem made_in {bs : List Bell} {p : Nomm} {sup : Option Nomm} (hp : ∀ x ∈ callB p, x ∈ bs) (hs : SupIn bs sup) :
    ∀ x ∈ callB (made p sup), x ∈ bs := by
  unfold made
  split
  · rename_i s
    exact hs s rfl
  · exact hp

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
      obtain ⟨b, k⟩ := bk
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

/-- `+mean-konst` reads the environment at the bell. -/
theorem meanKonst_agree {env env' : CallEnv} (b : Bell) (h : env'.konst b = env.konst b) :
    meanKonst env' b = meanKonst env b := h

omit [HoonMapKeys Map] in
/-- The block of a memo-keyed call reads `ring` and `sure` at the callee. -/
theorem keyBlockS_agree {env env' : CallEnv} (b : Bell) (hr : env'.ring b = env.ring b)
    (hs : env'.sure b = env.sure b) (sf : Bool) (k : Noun) (subNed : Need) (goal : CGoalL S) :
    keyBlockS (Map := Map) env' sf b k subNed goal = keyBlockS env sf b k subNed goal := by
  unfold keyBlockS
  rw [hr, hs]

omit [HoonMapKeys Map] in
/-- **The case `%2` at mono `|`** reads the environment at the callee, `sof` on `made p sup`, `p`, `q`, and the
table of `+hinted` at `p`. -/
theorem callLS_agree {env env' : CallEnv} (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm)
    (hcod : hinted env'.cod p = hinted env.cod p)
    (h : ∀ b k, info = some (b, k) → env'.need b = env.need b ∧ env'.sure b = env.sure b ∧
      env'.pure b = env.pure b ∧ env'.ring b = env.ring b ∧
      ∀ nd, env'.sof (made p sup) p q b nd = env.sof (made p sup) p q b nd) :
    callLS env' rp rq p q info sup = callLS env rp rq p q info sup := by
  funext goal region
  have hpl := pastL_agree (S := S) (Map := Map) p hcod
  cases info with
  | none =>
    unfold callLS
    simp only [hpl]
  | some bk =>
    obtain ⟨b, k⟩ := bk
    obtain ⟨hn, hs, hpu, hr, hsof⟩ := h b k rfl
    have hkb := keyBlockS_agree (S := S) (Map := Map) b hr hs
    unfold callLS
    simp only [hn, hs, hpu, hr, hsof, hpl, hkb]

/-- **(ENV-CONG) of the `+run` model at mono `|`**, every field. -/
theorem runLCS2_agree {bs : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (H : CallAgree bs env env' snd snd') :
    ∀ (nm : Nomm) (sup : Option Nomm), (∀ x ∈ callB nm, x ∈ bs) → SupIn bs sup →
      runLCS2 (S := S) (Map := Map) env' snd' sup nm = runLCS2 env snd sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq sup hq' hs
    have hcp := pastL_agree (S := S) (Map := Map) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    have hcq := pastL_agree (S := S) (Map := Map) q (hinted_agree q fun b hb => H.cod b (hq' b hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hcp, hcq]
  | n0 ax =>
    intro sup h hs
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
  | n1 k =>
    intro sup h hs
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    cases goal <;> rfl
  | n2 p q info ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k⟩ := bk; simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k⟩ := bk; simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq sup hq' hs
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    rw [hp, hq, callLS_agree _ _ p q info sup (hinted_agree p fun b hb => H.cod b (hp' b hb)) (fun b k e => by
      subst e
      have hb : b ∈ bs := h b (by simp [callB])
      exact ⟨H.need b hb, H.sure b hb, H.pure b hb, H.ring b hb,
        fun nd => H.sof _ p q b nd hb (made_in hp' hs) hp' hq'⟩)]
  | n3 p ihp =>
    intro sup h hs
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx])) hs
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp]
  | n4 p ihp =>
    intro sup h hs
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx])) hs
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp]
  | n5 p q ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq sup hq' hs
    have hcp := pastL_agree (S := S) (Map := Map) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hcp]
  | n6 p q r ihp ihq ihr =>
    intro sup h hs
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx])) hs
    have hq := ihq sup (fun x hx => h x (by simp [callB, hx])) hs
    have hr := ihr sup (fun x hx => h x (by simp [callB, hx])) hs
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hr]
  | n7 p q ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq (some p) (fun x hx => h x (by simp [callB, hx])) (supIn_some hp')
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro sup h hs
    have hv' : ∀ x ∈ callB v, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hv := ihv sup hv' hs
    have hq := ihq sup hq' hs
    have hcv := pastL_agree (S := S) (Map := Map) v (hinted_agree v fun b hb => H.cod b (hv' b hb))
    have hcq := pastL_agree (S := S) (Map := Map) q (hinted_agree q fun b hb => H.cod b (hq' b hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hv, hq, hcv, hcq]
  | n11s tag q body ihq =>
    intro sup h hs
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq := ihq sup hq' hs
    have hpi := pastIfL_agree (S := S) (Map := Map) q (fun nd => H.snd q nd hq')
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hq, hpi]
  | n11d tag hh q body ihh ihq =>
    intro sup h hs
    have hh' : ∀ x ∈ callB hh, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hhh := ihh sup hh' hs
    have hq := ihq sup hq' hs
    have hch := pastL_agree (S := S) (Map := Map) hh (hinted_agree hh fun b hb => H.cod b (hh' b hb))
    have hpi := pastIfL_agree (S := S) (Map := Map) q (fun nd => H.snd q nd hq')
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hhh, hq, hch, hpi]
  | n12 p q ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq sup hq' hs
    have hcp := pastL_agree (S := S) (Map := Map) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hcp]
  | mean p b q body k ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hb : b ∈ bs := h b (by simp [callB])
    have hp := ihp sup hp' hs
    have hq := ihq sup hq' hs
    have hk := meanKonst_agree b (H.konst b hb)
    have hn := H.need b hb
    have hsn : ∀ nd, snd' p nd = snd p nd := fun nd => H.snd p nd hp'
    have hpi := pastIfL_agree (S := S) (Map := Map) q (fun nd => H.snd q nd hq')
    funext goal region
    conv => lhs; rw [runLCS2.eq_def]
    conv => rhs; rw [runLCS2.eq_def]
    dsimp only
    simp only [hp, hq, hk, hn, hsn, hpi]

/-- `finPes` reads the ring of the bell of its pessimized need. -/
theorem finPes_agree {ring ring' : Bell → Option Noun} (b : Bell) (h : ring' b = ring b) (pes : Option NeedOrd)
    (ned : Need) (o : Nat) (g : Gen Map) :
    finPes ring' (pes.map fun np => (b, np)) ned o g = finPes ring (pes.map fun np => (b, np)) ned o g := by
  cases pes with
  | none => rfl
  | some np => simp only [Option.map, finPes, h]

/-- **`finish` of `member`** reads the ring of the function. -/
theorem finishS_agree {ring ring' : Bell → Option Noun} (b : Bell) (h : ring' b = ring b)
    (tapS : Map SoftCall → List (Nat × SoftCall)) (cape : Cape) (r : MemRes S) (pes : Option NeedOrd)
    (st : GenSf Map) :
    finishS ring' tapS b cape r pes st = finishS ring tapS b cape r pes st := by
  unfold finishS
  simp only [finPes_agree b h]

end Run

/-- (ENV-CONG) of `runModel` at mono `|`. -/
theorem runModel_agree {bs : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (H : CallAgree bs env env' snd snd') (sup : Option Nomm) (nm : Nomm) (h : ∀ x ∈ callB nm, x ∈ bs)
    (hs : SupIn bs sup) :
    runModel false env' snd' sup nm = runModel false env snd sup nm := by
  funext goal region
  unfold runModel
  simp only [Bool.false_eq_true, if_false]
  rw [runLCS2_agree H nm sup h hs]

/-- (ENV-CONG) of the run of `member` at `%done`. -/
theorem memberRes_agree {bs : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (H : CallAgree bs env env' snd snd') (nm : Nomm) (less : Sock) (h : ∀ x ∈ callB nm, x ∈ bs) :
    memberRes env' snd' nm less = memberRes env snd nm less := by
  unfold memberRes
  rw [runModel_agree H Option.none nm h (supIn_none bs)]

/-- **(ENV-CONG) of `member` at `%done`** (mono `|`): the first clause of `EnvCong`. -/
theorem memberDone_agree (env env' : CallEnv) (snd snd' : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm)
    (keep : Bool) (was prev : Option NeedOrd) (topB : NeedOrd) (H : CallAgree (b :: callB nm) env env' snd snd') :
    memberDone env' snd' b nm keep was prev topB = memberDone env snd b nm keep was prev topB := by
  have hr := finishS_agree (S := LS) (Map := TM) b (H.ring b List.mem_cons_self) TreapMap.tap
  unfold memberDone
  rw [memberRes_agree H nm b.less (fun x hx => List.mem_cons_of_mem _ hx)]
  simp only [hr]

/-! ## The call environment: `+run` at mono `&` -/

section Mono

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

omit [HoonMapKeys Map] in
/-- **The case `%2` at mono `&`** reads `need`, `pure`, `ring` at the callee and the table of `+hinted` at `p`. -/
theorem callLMR_agree {env env' : CallEnv} (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm)
    (hcod : hinted env'.cod p = hinted env.cod p)
    (h : ∀ b k, info = some (b, k) → env'.need b = env.need b ∧ env'.pure b = env.pure b ∧
      env'.ring b = env.ring b) :
    callLMR env' true rp rq p q info sup = callLMR env true rp rq p q info sup := by
  funext goal region
  have hpl := pastL_agree (S := S) (Map := Map) p hcod
  cases info with
  | none =>
    simp only [callLMR, callLR, hpl]
  | some bk =>
    obtain ⟨b, k⟩ := bk
    obtain ⟨hn, hpu, hr⟩ := h b k rfl
    simp only [callLMR, callDMR, hn, hpu, hr, hpl]

/-- **(ENV-CONG) of the `+run` model at mono `&`.** -/
theorem runLCX_agree {bs : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (H : CallAgree bs env env' snd snd') :
    ∀ (nm : Nomm) (sup : Option Nomm), (∀ x ∈ callB nm, x ∈ bs) →
      runLCX (S := S) (Map := Map) env' (callLMR env' true) (some (snd', true)) sup nm =
        runLCX env (callLMR env true) (some (snd, true)) sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp'
    have hq := ihq sup hq'
    have hcp := pastL_agree (S := S) (Map := Map) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    have hcq := pastL_agree (S := S) (Map := Map) q (hinted_agree q fun b hb => H.cod b (hq' b hb))
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hp, hq, hcp, hcq]
  | n0 ax =>
    intro sup h
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
  | n1 k =>
    intro sup h
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
  | n2 p q info ihp ihq =>
    intro sup h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k⟩ := bk; simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k⟩ := bk; simp [callB, hx])
    have hp := ihp sup hp'
    have hq := ihq sup hq'
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    rw [hp, hq, callLMR_agree _ _ p q info sup (hinted_agree p fun b hb => H.cod b (hp' b hb)) (fun b k e => by
      subst e
      have hb : b ∈ bs := h b (by simp [callB])
      exact ⟨H.need b hb, H.pure b hb, H.ring b hb⟩)]
  | n3 p ihp =>
    intro sup h
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx]))
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hp]
  | n4 p ihp =>
    intro sup h
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx]))
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hp]
  | n5 p q ihp ihq =>
    intro sup h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp'
    have hq := ihq sup hq'
    have hcp := pastL_agree (S := S) (Map := Map) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hp, hq, hcp]
  | n6 p q r ihp ihq ihr =>
    intro sup h
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx]))
    have hq := ihq sup (fun x hx => h x (by simp [callB, hx]))
    have hr := ihr sup (fun x hx => h x (by simp [callB, hx]))
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hp, hq, hr]
  | n7 p q ihp ihq =>
    intro sup h
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx]))
    have hq := ihq (some p) (fun x hx => h x (by simp [callB, hx]))
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro sup h
    have hv' : ∀ x ∈ callB v, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hv := ihv sup hv'
    have hq := ihq sup hq'
    have hcv := pastL_agree (S := S) (Map := Map) v (hinted_agree v fun b hb => H.cod b (hv' b hb))
    have hcq := pastL_agree (S := S) (Map := Map) q (hinted_agree q fun b hb => H.cod b (hq' b hb))
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hv, hq, hcv, hcq]
  | n11s tag q body ihq =>
    intro sup h
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq := ihq sup hq'
    have hpi := pastIfL_agree (S := S) (Map := Map) q (fun nd => H.snd q nd hq')
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hq, hpi]
  | n11d tag hh q body ihh ihq =>
    intro sup h
    have hh' : ∀ x ∈ callB hh, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hhh := ihh sup hh'
    have hq := ihq sup hq'
    have hch := pastL_agree (S := S) (Map := Map) hh (hinted_agree hh fun b hb => H.cod b (hh' b hb))
    have hpi := pastIfL_agree (S := S) (Map := Map) q (fun nd => H.snd q nd hq')
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hhh, hq, hch, hpi]
  | n12 p q ihp ihq =>
    intro sup h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp'
    have hq := ihq sup hq'
    have hcp := pastL_agree (S := S) (Map := Map) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hp, hq, hcp]
  | mean p b q body k ihp ihq =>
    intro sup h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hb : b ∈ bs := h b (by simp [callB])
    have hp := ihp sup hp'
    have hq := ihq sup hq'
    have hk := meanKonst_agree b (H.konst b hb)
    have hsn : ∀ nd, snd' p nd = snd p nd := fun nd => H.snd p nd hp'
    have hpi := pastIfL_agree (S := S) (Map := Map) q (fun nd => H.snd q nd hq')
    funext goal region
    conv => lhs; rw [runLCX.eq_def]
    conv => rhs; rw [runLCX.eq_def]
    dsimp only
    simp only [hp, hq, hk, hsn, hpi]

end Mono

/-- (ENV-CONG) of `runModel` at mono `&`. -/
theorem runModel_agree_mono {bs : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (H : CallAgree bs env env' snd snd') (sup : Option Nomm) (nm : Nomm) (h : ∀ x ∈ callB nm, x ∈ bs) :
    runModel true env' snd' sup nm = runModel true env snd sup nm := by
  funext goal region
  unfold runModel
  simp only [if_true]
  show liftS (runLCX env' (callLMR env' true) (some (snd', true)) sup nm goal region) =
    liftS (runLCX env (callLMR env true) (some (snd, true)) sup nm goal region)
  rw [runLCX_agree H nm sup h]

/-- **(ENV-CONG) of the compile by subject** (mono `&`): the third clause of `EnvCong`. -/
theorem unaryDone_agree (env env' : CallEnv) (snd snd' : Nomm → NeedOrd → Bool) (nm : Nomm)
    (H : CallAgree (callB nm) env env' snd snd') : unaryDone env' snd' nm = unaryDone env snd nm := by
  unfold unaryDone
  rw [runModel_agree_mono H Option.none nm (fun _ hx => hx)]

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

/-- The test of the soft branch reads `+sound` at `made p sup` and `pure` through `+hinted` at `p` and `q`. -/
theorem softTest_agree {senv senv' : ShapeEnv} (p q : Nomm) (sup : Option Nomm)
    (hm : ∀ nd, soundFar senv'.cod 3 (made p sup) nd = soundFar senv.cod 3 (made p sup) nd)
    (hp : hinted senv'.pure p = hinted senv.pure p) (hq : hinted senv'.pure q = hinted senv.pure q)
    (b : Bell) (k : Option Noun) (ned sur : NeedOrd) :
    softTest senv' p q b k ned sur sup = softTest senv p q b k ned sur sup := by
  unfold softTest soundS
  rw [hm, hp, hq]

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

/-- **(ENV-CONG) of `+run-shape`**, every field. -/
theorem runShape_agree {bs : List Bell} {senv senv' : ShapeEnv} (H : ShapeAgree bs senv senv') :
    ∀ (nm : Nomm) (sup : Option Nomm), (∀ x ∈ callB nm, x ∈ bs) → SupIn bs sup →
      runShape (S := S) senv' sup nm = runShape senv sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq sup hq' hs
    have hlp := lazePast_agree (S := S) p (hinted_agree p fun b hb => H.pure b (hp' b hb))
    have hlq := lazePast_agree (S := S) q (hinted_agree q fun b hb => H.pure b (hq' b hb))
    have hcn := consNext_agree (S := S) (runShape senv sup p) (runShape senv sup q) p q hlp hlq
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hlp, hcn]
  | n0 ax =>
    intro sup h hs
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
  | n1 k =>
    intro sup h hs
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
  | n2 p q info ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k⟩ := bk; simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k⟩ := bk; simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq sup hq' hs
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
      obtain ⟨b, k⟩ := bk
      have hb : b ∈ bs := h b (by simp [callB])
      have hpu := H.pure b hb
      have hn := H.need b hb
      have hsu := H.sure b hb
      have hj := H.jet b hb
      have hst := softTest_agree p q sup (fun nd => H.cod _ nd (made_in hp' hs)) hhp hhq b
      conv => lhs; rw [runShape.eq_def]
      conv => rhs; rw [runShape.eq_def]
      dsimp only
      simp only [hp, hq, hlp, hpu, hn, hsu, hj, hst]
  | n3 p ihp =>
    intro sup h hs
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx])) hs
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp]
  | n4 p ihp =>
    intro sup h hs
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx])) hs
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp]
  | n5 p q ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq sup (fun x hx => h x (by simp [callB, hx])) hs
    have hlp := lazePast_agree (S := S) p (hinted_agree p fun b hb => H.pure b (hp' b hb))
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hlp]
  | n6 p q r ihp ihq ihr =>
    intro sup h hs
    have hp := ihp sup (fun x hx => h x (by simp [callB, hx])) hs
    have hq := ihq sup (fun x hx => h x (by simp [callB, hx])) hs
    have hr := ihr sup (fun x hx => h x (by simp [callB, hx])) hs
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hr]
  | n7 p q ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq (some p) (fun x hx => h x (by simp [callB, hx])) (supIn_some hp')
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro sup h hs
    have hv' : ∀ x ∈ callB v, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hv := ihv sup hv' hs
    have hq := ihq sup hq' hs
    have hlv := lazePast_agree (S := S) v (hinted_agree v fun b hb => H.pure b (hv' b hb))
    have hlq := lazePast_agree (S := S) q (hinted_agree q fun b hb => H.pure b (hq' b hb))
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hv, hq, hlv, hlq]
  | n11s tag q body ihq =>
    intro sup h hs
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq := ihq sup hq' hs
    have hpi := lazePastIf_agree (S := S) q (fun nd => H.cod q nd hq')
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hq, hpi]
  | n11d tag hh q body ihh ihq =>
    intro sup h hs
    have hh' : ∀ x ∈ callB hh, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hhh := ihh sup hh' hs
    have hq := ihq sup hq' hs
    have hlh := lazePast_agree (S := S) hh (hinted_agree hh fun b hb => H.pure b (hh' b hb))
    have hpi := lazePastIf_agree (S := S) q (fun nd => H.cod q nd hq')
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hhh, hq, hlh, hpi]
  | n12 p q ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := ihp sup hp' hs
    have hq := ihq sup (fun x hx => h x (by simp [callB, hx])) hs
    have hlp := lazePast_agree (S := S) p (hinted_agree p fun b hb => H.pure b (hp' b hb))
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hlp]
  | mean p b q body k ihp ihq =>
    intro sup h hs
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hb : b ∈ bs := h b (by simp [callB])
    have hp := ihp sup hp' hs
    have hq := ihq sup hq' hs
    have hk := meanKonstS_agree b (H.konst b hb)
    have hn := H.need b hb
    have hsd : ∀ nd, soundS senv' p nd = soundS senv p nd := fun nd => H.cod p nd hp'
    have hpi := lazePastIf_agree (S := S) q (fun nd => H.cod q nd hq')
    funext goal
    conv => lhs; rw [runShape.eq_def]
    conv => rhs; rw [runShape.eq_def]
    dsimp only
    simp only [hp, hq, hk, hn, hsd, hpi]

end Shape

/-- (ENV-CONG) of the run of `member` in a sweep. -/
theorem sweepRes_agree {bs : List Bell} {senv senv' : ShapeEnv} (H : ShapeAgree bs senv senv') (must : Bool)
    (nm : Nomm) (less : Sock) (h : ∀ x ∈ callB nm, x ∈ bs) :
    sweepRes senv' must nm less = sweepRes senv must nm less := by
  unfold sweepRes
  rw [runShape_agree H nm Option.none h (supIn_none bs)]

/-- **(ENV-CONG) of `member` in a sweep** (`%may`, `%must`): the second clause of `EnvCong`. -/
theorem memberSweep_agree (senv senv' : ShapeEnv) (b : Bell) (nm : Nomm) (must keep : Bool)
    (was prev : Option NeedOrd) (topB : NeedOrd) (H : ShapeAgree (callB nm) senv senv') :
    memberSweep senv' b nm must keep was prev topB = memberSweep senv b nm must keep was prev topB := by
  unfold memberSweep
  rw [sweepRes_agree H must nm b.less (fun _ hx => hx)]

/-- **(ENV-CONG)**: the three compiles of the model's driver give the same output under two environments that
read alike at the bells that the nomm calls. -/
theorem envCong : EnvCong :=
  ⟨memberDone_agree, memberSweep_agree, unaryDone_agree⟩

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms hinted_agree
#print axioms runLCS2_agree
#print axioms memberDone_agree
#print axioms runLCX_agree
#print axioms unaryDone_agree
#print axioms runShape_agree
#print axioms memberSweep_agree
#print axioms envCong
end Axioms

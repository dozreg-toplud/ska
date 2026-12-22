import lemmas.Total.DrvStatic
import lemmas.Fin.FinMono
import lemmas.Fin.FinEnvCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The congruence of the compile at the called bells (track TOT, run twenty-three, task 4)

The ghost route of ruling R2 needs: a bell compiled twice, under two environments, gives the same output.  The
model's plan compiles every bell that a nomm calls before the caller, so the two environments of the two compiles
read alike at every bell that the nomm calls.  What is then needed is a CONGRUENCE of the compile in its
environment at those bells.  It is stated here as a `def`, **`EnvCong`**.  It replaces (ENV-MONO) of the brief
(withdrawn by the coordinator).  Its PROOF is track FIN's: `Drv.envCong : Drv.EnvCong` in
`lemmas/Fin/FinEnvCong.lean` (run fourteen of that track; `Drv.CallAgree`, `Drv.ShapeAgree`, `Drv.EnvCong` are
copies of the text below).  The theorem **`envCong : EnvCong`** at the end of this file carries it over; no
hypothesis is left beyond the agreement.

* THE BELLS: `callB nm` (`DrvStatic.lean`: the callees of the direct calls `[%2 p q [b key]]` and of the
  `[%mean p b q]` of the nomm; the same list as FIN's `Drv.callsOf`), and for `member` at `%done` the bell `b`
  of the function itself too (`finishS` is handed `env.ring` and `b`).
* THE FIELDS, of a `CallEnv` (`CallAgree`): `need`, `sure`, `pure`, `ring`, `cod` at the bells; `sof` at a
  bell of the set and three nomms that call only bells of the set (`sof (made p sup) p q b b-ned`: `+hinted`
  reads `cod` at the bells that `p` and `q` call, `+sound` reads the code table from the bells of the first);
  and the `snd` argument of the run (`sndOf` of the code table) at a nomm that calls only bells of the set.
* THE FIELDS, of a `ShapeEnv` (`ShapeAgree`, the sweeps `%may` and `%must`): `need`, `sure`, `jet`, `pure` at the
  bells; the code table `cod` is read through `+sound-far` alone (`soundS`), so it is asked at depth 3 from a
  nomm that calls only bells of the set.
* THE THREE COMPILES: `memberDone` (mono `|`, `%done`), `memberSweep` (`%may`, `%must`), `unaryDone` (mono `&`).

Rows (executed, run twenty-three, task 1, `T/t23/ghost/`; 20 streams): `env-cong` done 2268, sweep 1986, unary
1388 facts, 0 false: each compile under the cache cut down to the bells that the nomm calls and the members of
the SCC gives what it gives under the compile's cache.  The rows hold the code table fixed; `pure`, `ring`, `cod`,
`snd` of the statement are not varied by them.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **Two call environments, with their `snd`, read alike at the bells `bs`.** -/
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

/-- **Two environments of `+run-shape` read alike at the bells `bs`.** -/
structure ShapeAgree (bs : List Bell) (senv senv' : ShapeEnv) : Prop where
  need : ∀ b ∈ bs, senv'.need b = senv.need b
  sure : ∀ b ∈ bs, senv'.sure b = senv.sure b
  jet : ∀ b ∈ bs, senv'.jet b = senv.jet b
  pure : ∀ b ∈ bs, senv'.pure b = senv.pure b
  cod : ∀ (m : Nomm) (nd : NeedOrd), (∀ x ∈ callB m, x ∈ bs) → soundFar senv'.cod 3 m nd = soundFar senv.cod 3 m nd
  /-- `?^ (mean-konst b)` at the bell (round of 2026-12-22, track RN1). -/
  konst : ∀ b ∈ bs, senv'.konst b = senv.konst b

/-- **(ENV-CONG), the congruence of the compile at the called bells.**  Proved below (`envCong`) from track FIN's
`Drv.envCong`.  The three compiles of the model's driver give the same
output under two environments that read alike at the bells that the nomm calls: `member` at `%done` (and at the
bell of the function), `member` in a sweep, and the compile by subject. -/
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

/-- The agreement is reflexive. -/
theorem CallAgree.refl (bs : List Bell) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : CallAgree bs env env snd snd :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The agreement at a set of bells is the agreement at every smaller one. -/
theorem CallAgree.mono {bs bs' : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (h : CallAgree bs env env' snd snd') (hs : ∀ b ∈ bs', b ∈ bs) : CallAgree bs' env env' snd snd' :=
  ⟨fun b hb => h.need b (hs b hb), fun b hb => h.sure b (hs b hb), fun b hb => h.pure b (hs b hb),
    fun b hb => h.ring b (hs b hb), fun b hb => h.cod b (hs b hb),
    fun m p q b nd hb hm hp hq => h.sof m p q b nd (hs b hb) (fun x hx => hs x (hm x hx)) (fun x hx => hs x (hp x hx))
      (fun x hx => hs x (hq x hx)),
    fun m nd hm => h.snd m nd (fun x hx => hs x (hm x hx)), fun b hb => h.konst b (hs b hb)⟩

/-- The agreement of this file is track FIN's. -/
theorem CallAgree.toDrv {bs : List Bell} {env env' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    (h : CallAgree bs env env' snd snd') : Drv.CallAgree bs env env' snd snd' :=
  ⟨h.need, h.sure, h.pure, h.ring, h.cod, h.sof, h.snd, h.konst⟩

/-- The agreement of the sweeps of this file is track FIN's. -/
theorem ShapeAgree.toDrv {bs : List Bell} {senv senv' : ShapeEnv} (h : ShapeAgree bs senv senv') :
    Drv.ShapeAgree bs senv senv' :=
  ⟨h.need, h.sure, h.jet, h.pure, h.cod, h.konst⟩

/-- **(ENV-CONG) is a theorem**: the congruence of the three compiles at the called bells, from track FIN's
`Drv.envCong` (`lemmas/Fin/FinEnvCong.lean`). -/
theorem envCong : EnvCong :=
  ⟨fun env env' snd snd' b nm keep was prev topB h => Drv.envCong.1 env env' snd snd' b nm keep was prev topB h.toDrv,
    fun senv senv' b nm must keep was prev topB h => Drv.envCong.2.1 senv senv' b nm must keep was prev topB h.toDrv,
    fun env env' snd snd' nm h => Drv.envCong.2.2 env env' snd snd' nm h.toDrv⟩

end Formalization.SkaModel.Total

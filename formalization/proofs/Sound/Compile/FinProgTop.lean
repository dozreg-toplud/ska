import proofs.Sound.Compile.FinProg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What an entry of the table of compiled code is: `NaryOK` and `MonoOK`

(PROG) is about a table whose every entry is the model's compile: `memberDone` by arguments, `unaryDone` by subject.

* `MonoOK need rts code nm str`: an environment `env` and a soundness table `snd` with the needs of `env` among the
  needs of the table, `EnvOK env snd code` (the premises of (RUN) about the environment: (PURE), `SoundAt`, (SURE)),
  `unaryDone env snd nm = some str` (the model's compile by subject), and the shapes of `env` among the shapes of
  the table `rts`.
* `NaryOK need rts code b nm str`: `env`, `snd` as above; `SureRead env code` (how `env.sure` is built);
  `Cls env snd code false sf nm` (the closure of the cases of (RUN) at `mono` `|`);
  `memberDone env snd b nm keep was prev topB = some out` with `out.str = str` (the model's compile by arguments); and
  at the states of that compile: (CAPE-NORM) `capeNorm S.cape` (the cape of a bell holds no `[| |]`), and at a
  pessimized shape that the environment knows the need of the bell itself (`env.need b = some str.need`: the fall
  calls the bell by subject); the shapes of `env` among the shapes of the table `rts`; and `RetsAt code b env.mine`:
  the shape `mine` of the member is true of the products of the bell (the code gives its product in the parts of
  that shape).
* `finMonoAt_of_mono`: (FIN) of an entry by subject, from `fin_mono` (`FinMono.lean`).

The environment is one per entry, not one per table: the Hoon compiles SCC by SCC and each compile sees the needs that
are there then.  `OracleAt` at the needs of the table gives it at fewer needs (`OracleAt.need_le`), so a law at the
needs of an entry's environment is a law at the needs of the table.  The same holds of the shapes: `OracleRetsAt`
at the shapes of the table gives it at fewer (`OracleRetsAt.rets_le`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. More needs ask more of the oracle -/

/-- `OracleAt` at a table of needs gives `OracleAt` at a table that has fewer of them. -/
theorem OracleAt.need_le {O : Oracle σ} {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd}
    {n k : Nat} (h : OracleAt (gul := gul) O code need n k) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    OracleAt (gul := gul) O code need' n k where
  args := fun st b nm x vals t r m hm hb hx hv hr => h.args st b nm x vals t r m hm hb hx (by
    cases hn : need' b with
    | none => simp [hn] at hv
    | some nd => rw [hn] at hv; rw [hle b nd hn]; exact hv) hr
  subj := h.subj
  soft := fun st b nm nd x y t r m hm hb hn => h.soft st b nm nd x y t r m hm hb (hle b nd hn)
  nok := h.nok
  trace := h.trace

/-- `OracleRetsAt` at a table of shapes gives `OracleRetsAt` at a table that has fewer of them. -/
theorem OracleRetsAt.rets_le {O : Oracle σ} {rets rets' : Bell → Option Rets} (h : OracleRetsAt O gul rets)
    (hle : ∀ b r, rets' b = some r → rets b = some r) : OracleRetsAt O gul rets' :=
  fun st b vals t v st' ret hc hr => h st b vals t v st' ret hc (hle b ret hr)

theorem FinMonoAt.need_le {need need' : Bell → Option NeedOrd} {rets : Bell → Option Rets} {code : Bell → Option Nomm}
    {nm : Nomm} {str : Straight TM} (h : FinMonoAt (gul := gul) need' rets code nm str)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : FinMonoAt (gul := gul) need rets code nm str :=
  ⟨h.1, fun O st trace subj fuel hO => h.2 O st trace subj fuel (hO.need_le hle)⟩

theorem FinMonoAt.rets_le {need : Bell → Option NeedOrd} {rets rets' : Bell → Option Rets} {code : Bell → Option Nomm}
    {nm : Nomm} {str : Straight TM} (h : FinMonoAt (gul := gul) need rets' code nm str)
    (hle : ∀ b r, rets' b = some r → rets b = some r) : FinMonoAt (gul := gul) need rets code nm str :=
  ⟨h.1, fun O st trace subj fuel hO hR => h.2 O st trace subj fuel hO (hR.rets_le hle)⟩

/-! ## 2. An entry that is the model's compile -/

/-- **An entry by subject is the model's compile**: `unaryDone` in an environment whose needs are among the needs
of the table and that satisfies the premises of (RUN) about the environment, and whose shapes are among the shapes
of the table `rts`. -/
def MonoOK (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK (gul := gul) env snd code ∧
    unaryDone env snd nm = some str ∧
    (∀ a r, env.rets a = some r → rts a = some r)

/-- **An entry by arguments is the model's compile, with what the tops still take of it**: `memberDone` in such
an environment, the closure of the cases of (RUN), and at the states of the compile (CAPE-NORM),
and at a pessimized shape the need of the bell itself in the environment; the shapes of the environment are among
the shapes of the table `rts`, and the shape `mine` of the member is true of the products of the bell. -/
def NaryOK (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (hel fre : Cape) (out : MemOut TM),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK (gul := gul) env snd code ∧ SureRead (gul := gul) env code ∧
    Cls (gul := gul) env snd code false sf nm ∧
    memberDone env snd b nm hel fre keep was prev topB = some out ∧ out.str = str ∧
    (∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → env.need b = some str.need)) ∧
    (∀ a r, env.rets a = some r → rts a = some r) ∧
    RetsAt (libS := libS) code b env.mine gul

/-- **(FIN) at `mono` `&` of an entry that is the model's compile**: `fin_mono` at the needs of the table. -/
theorem finMonoAt_of_mono {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {nm : Nomm} {str : Straight TM} (hc : CodeOK libT code) (h : MonoOK (gul := gul) need rts code nm str) :
    FinMonoAt (gul := gul) need rts code nm str := by
  obtain ⟨env, snd, hle, hen, hu, hrl⟩ := h
  exact FinMonoAt.rets_le (gul := gul) (FinMonoAt.need_le (gul := gul) (fin_mono env snd code nm hc hen hu) hle) hrl

/-! ## 3. The table -/

section Top

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

end Top

end Formalization.SkaModel.RunSpec

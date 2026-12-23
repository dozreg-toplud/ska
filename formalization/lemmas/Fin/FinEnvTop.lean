import lemmas.Fin.FinEnvSure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Task 5: `MonoOK` / `NaryOK` of the entries that the driver model builds (track FIN, run eight, 2026-12-20)

What (ENV) gives for the table, with what is left printed premise by premise.

* `compileUnary_ev`: the code by subject that `compileUnary` returns is `unaryDone` in the environment of the
  compile it logged.
* `monoOK_of_unary`: so it is `MonoOK`, from (ENV) at that compile (`EnvOK`) and (NEED-TAB): the needs of that
  environment are needs of the table.
* `naryOK_of_ev`: an entry by arguments that is `memberDone` of the nomm of the CODE TABLE in the environment
  of a logged compile is `NaryOK`, from (ENV) at that compile (`EnvOK`, `SureRead`), (NEED-TAB), and the
  premises that are not this track's: `Cls`, (CAPE-NORM), and the need of the bell itself
  at a pessimized shape.  The driver compiles `T.inl b`: the theorem applies where that is the nomm of the code
  table ((INLINE), report section 51).

NOT PROVED HERE (report, section 52): that every straight of `nary.cache` comes from such a compile (the fold
of `final`), (ENV) itself for `pure`, `SureRead`, `nolax`, `surNoLax`, `bell`, and (NEED-TAB), which is
(NEED-FIX) for the members of a recursive SCC. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- **The code by subject of the driver is `unaryDone` in the environment of a logged compile.** -/
theorem compileUnary_ev {T : Tab} {fuel : Nat} {scc order : List Bell} {func : Bell} {c c' : Cache}
    {log log' : List Ev} {s : Straight TM} (h : compileUnary T fuel scc order func c log = some (s, c', log')) :
    ∃ e nm, e ∈ log' ∧ e.kind = Kind.unary ∧ e.b = func ∧ T.code func = some nm ∧
      unaryDone (e.env T) (sndOf T.code) nm = some s := by
  unfold compileUnary at h
  cases h1 : compileScc T fuel scc order c log with
  | none => rw [h1] at h; cases h
  | some r =>
    rw [h1] at h
    cases h2 : T.code func with
    | none => rw [h2] at h; cases h
    | some nm =>
      rw [h2] at h
      simp only [Option.bind_some] at h
      cases h3 : unaryDone (envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1) (sndOf T.code) nm with
      | none => rw [h3] at h; cases h
      | some s' =>
        rw [h3] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, nm, List.mem_cons_self, rfl, rfl, rfl, h3⟩

/-- **`MonoOK` of the code by subject that the driver builds**, from (ENV) and (NEED-TAB) at its compile. -/
theorem monoOK_of_unary {T : Tab} {fuel : Nat} {scc order : List Bell} {func : Bell} {c c' : Cache}
    {log log' : List Ev} {s : Straight TM} (h : compileUnary T fuel scc order func c log = some (s, c', log'))
    {need : Bell → Option NeedOrd}
    (hen : ∀ e ∈ log', EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code)
    (hle : ∀ e ∈ log', e.kind = Kind.unary → ∀ a nd, (e.env T).need a = some nd → need a = some nd) :
    ∃ nm, T.code func = some nm ∧ MonoOK (gul := gul) need T.code nm s := by
  obtain ⟨e, nm, he, hk, -, hc, hu⟩ := compileUnary_ev h
  exact ⟨nm, hc, e.env T, sndOf T.code, hle e he hk, hen e he, hu⟩

/-- **`NaryOK` of an entry that is `memberDone` in the environment of a compile of the driver**: (ENV) and
(NEED-TAB) at that compile, and the premises of the tops that are not about the environment. -/
theorem naryOK_of_ev {T : Tab} (e : Ev) {need : Bell → Option NeedOrd} {b : Bell} {nm : Nomm} {out : MemOut TM}
    {sf : Bool} {was prev : Option NeedOrd} {topB : NeedOrd}
    (hm : memberDone (e.env T) (sndOf T.code) b nm e.keep was prev topB = some out)
    (hle : ∀ a nd, (e.env T).need a = some nd → need a = some nd)
    (hen : EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code) (hsr : SureRead (gul := gul) (e.env T) T.code)
    (hcl : Cls (gul := gul) (e.env T) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ (pes : Option NeedOrd) (S : MemberSteps (e.env T) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → (e.env T).need b = some out.str.need)) :
    NaryOK (gul := gul) need T.code b nm out.str :=
  ⟨e.env T, sndOf T.code, sf, e.keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, rfl, hrest⟩

end Drv
end Formalization.SkaModel.RunSpec

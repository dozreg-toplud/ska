import proofs.Total.BridgeInst
import proofs.Total.SccArm
import proofs.Link.Compile.Closing

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The plan's cache of the compile by subject (the model only)

The model of `+compile-unary` (`Total.demandRun` on the plan by subject `planU`) compiles the plan, then the class of
`func` (`Drv.compileScc` inside `Drv.compileUnary`), then walks the code nomm (`unaryDone`).  The closing induction of
the Nock's side (`proofs/Link/Compile/Closing.lean`) needs ONE cache `U` above every cache of the Nock's run, with the
context `DemInPlanCtx` at every root the run enters: the class of `func` (Hoon 3515) and every bell that the walk asks
(`asksU`, Hoon 4091).

* **`unaryCtx`**: from the model's run, the cache `U := r.2.1` behind the class of `func`: `DemInPlanCtx` at `func`, the
  cover at every bell of `asksU` (and of `asksOf`), `CacheLe [] c0 U`, the code nomm of `func`, and the walk
  `unaryDone` at `U` with the needs of the class's straights.  It is the front of the proof of `bridgeU`
  (`proofs/Total/BridgeBySubject.lean`: `hCf`, `hcovK`, `hle0` there), restated so that the Nock's side can use it.
* **`demInPlanCtx_ask`**: `DemInPlanCtx` at a root `k` from `DemInPlanCtx` at `func` and the cover at `k`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

/-- **The plan's cache of the compile by subject.** -/
theorem unaryCtx {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {N n : Nat} {func : Bell}
    {c0 cm : Drv.Cache} {sm : Straight TM} {log : List Drv.Ev} (hS : ClsS S) (hr : AskRank T S rk)
    (hN : rk func ≤ N) (hw : WholeS S c0) (hd : SureDom c0)
    (hm : demandRun T n (planU T S N func) (asksU T S func ++ asksOf T (S func)) (S func).1 (S func).2 func c0 =
      some (sm, cm, log)) :
    ∃ (Cp : Drv.Cache) (lgp : List Drv.Ev) (r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev) (nm : Nomm),
      Drv.compileScc T n (S func).1 (S func).2 Cp lgp = some r ∧ T.code func = some nm ∧
      unaryDone (Drv.envOf T (S func).1 (r.1.map fun e => (e.1, e.2.need)) [] r.2.1) (sndOf T.code) nm = some sm ∧
      DemInPlanCtx T S rk c0 r.2.1 func ∧
      (∀ k ∈ asksU T S func ++ asksOf T (S func), ∀ x, AskReach T S k x → ∀ a ∈ (S x).1,
        (Drv.get r.2.1.nary a).isSome = true) ∧
      CacheLe [] c0 r.2.1 ∧ (∀ b ∈ (S func).1, Drv.get r.1 b = Drv.get r.2.1.nary b) ∧
      ∃ W, cm = pruneC c0 r.2.1 W := by
  unfold demandRun at hm
  obtain ⟨q, hq, hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨um, hum, e⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨⟨Cp, lgp⟩, E⟩ := q
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  have hum' := hum
  unfold Drv.compileUnary at hum'
  obtain ⟨r, hr0, h5⟩ := Option.bind_eq_some_iff.mp hum'
  obtain ⟨nm, hnm, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨s5, hs5, e5⟩ := Option.map_eq_some_iff.mp h5
  have hPl : Drv.compileAll T n (planU T S N func) c0 [] = some (Cp, lgp) := by
    have := compileAllD_fst T n (planU T S N func) c0 []
    rw [hq] at this
    exact this.symm
  have hl : ∀ so ∈ planU T S N func, ∃ k, so = S k := fun so hso => by
    obtain ⟨k0, -, hso⟩ := List.mem_flatMap.mp hso
    obtain ⟨k, -, e⟩ := plan_mem (Q := fun _ => True) (fun _ _ _ _ => trivial) N k0 trivial so hso
    exact ⟨k, e⟩
  obtain ⟨hIp, hle0p⟩ := planInv_all hS (planU T S N func) hl c0 [] (Cp, lgp) (planInv_start hw hd) hPl
  obtain ⟨hIU, hlepU⟩ := planInv_step hS hIp hr0
  have hle0 : CacheLe [] c0 r.2.1 := hle0p.trans hlepU
  have hallP := compileAll_all _ _ _ _ hPl
  have hallU := compileScc_all hr0
  have hrank : ∀ k ∈ asksU T S func ++ asksOf T (S func), rk k < rk func := fun k hk => by
    rcases List.mem_append.mp hk with hk | hk
    · exact hr.downU func k hk
    · exact hr.down func k hk
  have hcovK : ∀ k ∈ asksU T S func ++ asksOf T (S func), ∀ x, AskReach T S k x → ∀ a ∈ (S x).1,
      (Drv.get r.2.1.nary a).isSome = true := fun k hk x hx a ha =>
    hallU.2 a (hallP.1 (S x) (List.mem_flatMap.mpr ⟨k, hk, plan_cov hr N k (by have := hrank k hk; omega) x hx⟩)
      a ha)
  have hCf : DemInPlanCtx T S rk c0 r.2.1 func := ⟨hS, hr, hIU, fun x hx a ha => by
    cases hx with
    | refl => exact hallU.1 a ha
    | step hk hx' => exact hcovK _ (List.mem_append_right _ hk) x hx' a ha⟩
  refine ⟨Cp, lgp, r, nm, hr0, hnm, ?_, hCf, hcovK, hle0, compileScc_tbl (hIp.whole func) hr0, ?_⟩
  · rw [hs5, ← e5]
  · rw [← e5]
    exact ⟨_, rfl⟩

/-- **`DemInPlanCtx` at another root**, where the plan's cache has the class of every bell that the root reaches. -/
theorem demInPlanCtx_ask {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {c0 U : Drv.Cache}
    {func k : Bell} (hC : DemInPlanCtx T S rk c0 U func)
    (hcov : ∀ x, AskReach T S k x → ∀ a ∈ (S x).1, (Drv.get U.nary a).isSome = true) : DemInPlanCtx T S rk c0 U k :=
  ⟨hC.cls, hC.rank, hC.inv, hcov⟩

end Formalization.Link

import lemmas.Compiler.CompRunStTen

/-!
# `%7` of `+run` stated once, against any model in `CM` (track M19)

**`linkT_seven`**: the case `%7` of `+run`, threaded (`LinkM MT`, which is `CompRunAtXT`), against ANY two
models `R0`, `R1` in `CM` (`R1`: the model with `sup` set to `p`, the Hoon's `$(nomm q.nomm, sup `p.nomm)`)
whose case is `q` against `R1`, then `p` against `R0` at the goal `q` returned (`hR`, the model's equation of
the case).  `comp_run_n7CR` (`runLCM env true`), `comp_run_n7CRN` (`runLCM env false`), `comp_run_n7CRH`
(`runLCHR env snd mo`), `comp_run_n7T`, `comp_run_n7TN`, `comp_run_n7TG`, `comp_run_n7TNG` are its instances.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-- **The case `%7` of `+run` against any two models in `CM`, threaded**: `q` against `R1` at the rest `x`,
giving `x1`, then `p` against `R0` at `x1` with the goal `q` returned. -/
theorem linkT_seven {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (hYk : YOkM MT X Y)
    (R0 R1 : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p q : Nomm) (goal : CGoalL CSet)
    (region : List Nat) (g : Gen (TreapMap mugF))
    (hR : R0 (Nomm.n7 p q) goal region g = (R1 q goal region >>= fun nex => R0 p nex.goal region) g)
    {Xq : GenRest → Noun → Noun → Prop}
    (hq : LinkM MT R1 ctx Xq Y q goal region g)
    (hXq : ∀ x mono sup, X x mono sup → Xq x mono (C (A 0) p.toNoun))
    (hp : ∀ nex g1, R1 q goal region g = some (nex, g1) → LinkM MT R0 ctx X Y p nex.goal region g1) :
    LinkM MT R0 ctx X Y (Nomm.n7 p q) goal region g := by
  intro x mono sup hx hX
  obtain ⟨x1, hy1, h1⟩ := hq x mono (C (A 0) p.toNoun) hx (hXq x mono sup hX)
  simp only [crSubj, compCore, id_eq] at h1
  simp only [Nomm.toNoun]
  rw [cr_disp_n7]
  cases e : R1 q goal region g with
  | none =>
    rw [e] at h1
    refine ⟨x1, hy1, ?_⟩
    simp only [compCore]
    generalize comp.door = Dr at h1 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, h1, hR, e, bind, StateT.bind]
  | some r =>
    obtain ⟨nex, g1⟩ := r
    rw [e] at h1
    obtain ⟨x2, hy2, h2⟩ := hp nex g1 e x1 mono sup (hYk.keep g hx hy1) (hYk.pres hX hy1)
    refine ⟨x2, hYk.trans hy1 hy2, ?_⟩
    simp only [crSubj, compCore, id_eq] at h2 h1
    simp only [compCore]
    generalize comp.door = Dr at h1 h2 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, h1, h2, hR, e, bind, StateT.bind]

end Compiler
end Formalization

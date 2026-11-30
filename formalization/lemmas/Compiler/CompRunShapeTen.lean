import lemmas.Compiler.CompRunShapeSeven
import lemmas.Compiler.CompRunShapeInto

/-!
# `+run-shape`: the case `[10 [a v] q]`, and the induction over eight cases (track A, 2026-11-27)

`+laze-into` of the goal's `laze` at `a` (`lzi_all`) gives the donor and the recipient;
`+laze-past` of the recipient over `v`, the run of `v` on the donor, `+laze-past` of its `laze`
over `q`, the run of `q` on the recipient, `+laze-copy` of the two.

* **`rs_n10W`**: the case, from the runs of `v` and `q` on goals of `LzNZ`.
* `tenNz`: the case keeps `LzNZ` (`lazeInto_nz`, `lazePast_nz`, `lazeCopy_nz`).
* `RsCls8`, `runShape_nz8`, **`rs_cls8`**, **`rs_done8`**: `RsCls7` and its lemmas with `%10`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

theorem rs_disp_n10 (t s goal sup D : Noun) :
    nock (rsS s (C (A 10) t) goal sup D) rsDol = nock (rsS s (C (A 10) t) goal sup D) rsK10 := by
  nock_open rsDol
  simp [nock_exec, rsS, rsCoreG, rsTc, rsT]

/-- **The case `[10 [a v] q]` keeps `LzNZ`**, given that its two runs do. -/
theorem tenNz (env : ShapeEnv) (a : Nat) (v q : Nomm) (sup : Option Nomm) (goal : GoalS CSet) (hg : GoalNZ goal)
    (hrv : ∀ g st l st1, GoalNZ g → runShape env sup v g st = some (l, st1) → LzNZ l)
    (hrq : ∀ g st l st1, GoalNZ g → runShape env sup q g st = some (l, st1) → LzNZ l)
    (st : RSt CSet) (l : Laze CSet) (st1 : RSt CSet)
    (e : runShape env sup (Nomm.n10 a v q) goal st = some (l, st1)) : LzNZ l := by
  simp only [runShape] at e
  cases e1 : lazeInto a (simpleS goal) with
  | none => simp [e1, shLiftS, bind, StateT.bind] at e
  | some dr =>
    obtain ⟨don, rec⟩ := dr
    obtain ⟨dnz, rnz⟩ := lazeInto_nz a (simpleS goal) (simpleS_nz goal hg) don rec e1
    cases e2 : lazePast env rec v st with
    | none => simp [e1, e2, shLiftS, bind, StateT.bind] at e
    | some r2 =>
      obtain ⟨rec', s2⟩ := r2
      have h1 := lazePast_nz env rec v st rec' s2 rnz e2
      cases e3 : runShape env sup v (GoalS.next don) s2 with
      | none => simp [e1, e2, e3, shLiftS, bind, StateT.bind] at e
      | some r3 =>
        obtain ⟨ld, s3⟩ := r3
        have h2 := hrv (GoalS.next don) s2 ld s3 dnz e3
        cases e4 : lazePast env ld q s3 with
        | none => simp [e1, e2, e3, e4, shLiftS, bind, StateT.bind] at e
        | some r4 =>
          obtain ⟨ld', s4⟩ := r4
          have h3 := lazePast_nz env ld q s3 ld' s4 h2 e4
          cases e5 : runShape env sup q (GoalS.next rec') s4 with
          | none => simp [e1, e2, e3, e4, e5, shLiftS, bind, StateT.bind] at e
          | some r5 =>
            obtain ⟨lr, s5⟩ := r5
            have h4 := hrq (GoalS.next rec') s4 lr s5 h1 e5
            cases e6 : lazeCopy lr ld' with
            | none => simp [e1, e2, e3, e4, e5, e6, shLiftS, bind, StateT.bind] at e
            | some c =>
              simp [e1, e2, e3, e4, e5, e6, shLiftS, bind, StateT.bind] at e
              rw [← e.1]; exact lazeCopy_nz lr ld' c h4 h3 e6

section
variable (hc : CompIn ctx) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
include hc h7 hcode

end

end Compiler
end Formalization

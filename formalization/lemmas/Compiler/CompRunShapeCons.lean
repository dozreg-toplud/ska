import lemmas.Compiler.CompRunShapeThree
import lemmas.Compiler.CompRunShapePast
import lemmas.Compiler.CompRunShapeCopy
import lemmas.Compiler.CompRunShapeSplit

/-!
# `+run-shape`: the cons case and `[5 p q]` (track A, 2026-11-27)

Both cases end in `+laze-copy` (`lc_all`) after `+laze-past` (`lzp_gate`); the cons case under
`%next` starts with `+laze-split` (`lsp_all`).  `+laze-past` reads the code table, so these
cases carry `slot? 7 ctx = some compK`, `slot? 52 ctx = some cod` and `CallCode cod (shapeCE
env)` of the nomm (`CallCode` of a cons or a `%5` is that of both halves).

* `lazePast_nz`: `+laze-past` keeps `LzNZ`.
* **`rs_n5W`**: `[5 p q]` from the runs of `q` and `p` under `[%next this]`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-- **`+laze-past` keeps `LzNZ`.** -/
theorem lazePast_nz (env : ShapeEnv) (laz : Laze CSet) (nom : Nomm) (st : RSt CSet) (r : Laze CSet)
    (st1 : RSt CSet) (hl : LzNZ laz) (e : lazePast env laz nom st = some (r, st1)) : LzNZ r := by
  unfold lazePast at e
  split at e
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1]; exact hl
  · simp only [bind, StateT.bind, shLiftS] at e
    cases e1 : hinted env.pure nom with
    | none => rw [e1] at e; cases e
    | some b =>
      rw [e1] at e
      cases b
      · simp only [Option.map_some, Option.bind_some, Bool.not_false, if_true, pure, StateT.pure,
          Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1]; exact hl
      · obtain ⟨s, f, bd⟩ := laz
        obtain ⟨hs, hf, hb⟩ := hl
        simp [Option.map_some, Option.bind_some, Bool.not_true, idS, pure, StateT.pure, StateT.bind,
          Laze.sure, Laze.fork, Laze.bond] at e
        rw [← e.1]
        exact ⟨fun y hy => absurd hy (HoonSet.mem_empty y), trivial, ⟨hs, hf, trivial⟩, hb⟩

theorem rs_disp_n5 (t s goal sup D : Noun) :
    nock (rsS s (C (A 5) t) goal sup D) rsDol = nock (rsS s (C (A 5) t) goal sup D) rsK5 := by
  nock_open rsDol
  simp [nock_exec, rsS, rsCoreG, rsTc, rsT]

theorem rs_nomm_cell (nm : Nomm) : ∃ a b, nm.toNoun = C a b := by
  cases nm <;> exact ⟨_, _, rfl⟩

theorem rs_disp_c (p : Nomm) (Q s goal sup D : Noun) :
    nock (rsS s (C p.toNoun Q) goal sup D) rsDol = nock (rsS s (C p.toNoun Q) goal sup D) rsKc := by
  obtain ⟨a, b, hp⟩ := rs_nomm_cell p
  rw [hp]
  nock_open rsDol
  simp [nock_exec, rsS, rsCoreG, rsTc, rsT]

section
variable (hc : CompIn ctx) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
include hc h7 hcode


end

end Compiler
end Formalization

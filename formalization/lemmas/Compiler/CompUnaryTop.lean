import lemmas.Compiler.CompUnaryEnd
import lemmas.Compiler.TreapList
import lemmas.Ska.CompWhole
import lemmas.Ska.CompCond

/-!
# `+compile-unary` from the entry to `+to-straight`

`+to-straight` (door arm `6892`, `comp_ts_at`, about 49 kB of Nock in its
gate `tsBat`) is not linked.  `TsAt` states its link on the branch the
fragment takes (`cond` empty, so `proxies` is `|`; the input `this+sub` is
the run `[sub]`, so `run` is `&`): on `[%next [[this+sub ~] ~ ~] ~ o]` it
returns the noun of `toStraightF` (`Straight.toNoun`: `[need nargs
blocks]`, the Hoon's `straight`).  `cond` is empty after `+kerf`
(`cu_cond_empty`, from `kc_run` and `cu_kern_cond`).  `cu_finish`: given
`TsAt`, the three calls of the trap's end (`+run`,
`+kerf`, `+to-straight`), each fed the product of the one before, return
the noun of `finishLU`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-- The arm `+to-straight`, read from the pill. -/
noncomputable def tsArm : Noun := (slot? 6892 comp.door).getD (A 0)

/-- The battery of its gate. -/
noncomputable def tsBat : Noun := (slot? 109 tsArm).getD (A 0)

/-- The bunt of its sample `next-resolved`. -/
def tsBunt : Noun :=
  C (A 0x7478656e) (C (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))

theorem comp_ts_at : slot? 6892 comp.door = some tsArm := by kernel_rfl

theorem ts_arm_eq : tsArm = C (A 7) (C (C (A 8) (C (C (A 1) tsBunt) (C (C (A 1) tsBat) (C (A 0) (A 1)))))
    (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x74686769617274732d6f742d706d6f63)
      (C (C (A 0) (A 0x7ffff)) (A 0))))) (C (A 0) (A 1))))) := by kernel_rfl

/-- The arm `to-straight` builds its gate. -/
theorem comp_ts_arm (d : Noun) : nock d tsArm = some (C tsBat (C tsBunt d)) := by
  rw [ts_arm_eq]; simp only [nock_exec]

/-- The sample `[%next [[this+sub ~] ~ ~] ~ o]` of `+to-straight` in the
trap, from the nouns `O` and `SUB` that `+kerf` returns. -/
def tsSample (O SUB : Noun) : Noun :=
  C (A 0x7478656e) (C (C (C (C (A 0x73696874) SUB) (A 0)) (C (A 0) (A 0))) (C (A 0) O))

end Compiler
end Formalization

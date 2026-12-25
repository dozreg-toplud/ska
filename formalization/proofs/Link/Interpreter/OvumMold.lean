import proofs.Link.Interpreter.Validate
import proofs.generated.Pill.Cuts

/-!
# The mold `ovum`

`+validate-ovum` slams the mold `ovum` (the arm `s4/ovum` of `vcore`; its battery
`ovumBat` is the cut declared in `proofs/generated/tools/pillarms/cuts.tsv`) on a `%full`, a `%jets` or a
`%fast`.  The mold is a `$%`: a switch on the head of its sample,
whose branch for `%jets` is large because of `jets-comp-info`.  Only the
branches for `%full` and `%fast` are followed here: on a `%full` the mold
returns only when the tail is a cell (`mold_full`), on a `%fast` only when
the tail is a flag and a noun (`mold_fast`).  Together they are `OvumMold` of
`proofs/Top/Assembly.lean`.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon

/-- The arm `ovum`: the gate with the bunt `[%fast %.y ~]` as its sample. -/
def ovumArm : Noun :=
  C (A 8) (C (C (A 1) (C (A Tag.fast) (C (A 0) (A 0)))) (C (C (A 1) ovumBat) (C (A 0) (A 1))))

theorem vcore_ovumArm : slot? 685 vcore = some ovumArm := by kernel_rfl

theorem slamAt_mold (sam : Noun) :
    slamAt vcore 685 sam = nock (C ovumBat (C sam vcore)) ovumBat := by
  simp only [slamAt, vcore_ovumArm, Option.bind_some]
  unfold ovumArm
  simp [nock_exec]

/-- On a `%full`, the mold returns only when the tail is a cell. -/
theorem mold_full (tl w : Noun) (h : slamAt vcore 685 (C (A Tag.full) tl) = some w) :
    ∃ s f, tl = C s f := by
  rw [slamAt_mold] at h
  rcases tl with a | ⟨s, f⟩
  · exfalso
    conv at h => lhs; arg 2; unfold ovumBat
    simp [nock_exec, Tag.full] at h
  · exact ⟨s, f, rfl⟩

/-- On a `%fast`, the mold returns only when the tail is a flag and a noun. -/
theorem mold_fast (tl w : Noun) (h : slamAt vcore 685 (C (A Tag.fast) tl) = some w) :
    ∃ r p, tl = C (flag r) p := by
  rw [slamAt_mold] at h
  rcases tl with a | ⟨x, p⟩
  · exfalso
    conv at h => lhs; arg 2; unfold ovumBat
    simp [nock_exec, Tag.fast] at h
  · rcases x with a | ⟨x₁, x₂⟩
    · rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | ha
      · exact ⟨true, p, rfl⟩
      · exact ⟨false, p, rfl⟩
      · exfalso
        have h1 : ¬ (1 = a) := by omega
        have h0 : ¬ (0 = a) := by omega
        conv at h => lhs; arg 2; unfold ovumBat
        simp [nock_exec, Tag.fast, h0, h1] at h
    · exfalso
      conv at h => lhs; arg 2; unfold ovumBat
      simp [nock_exec, Tag.fast] at h

end Compiler
end Formalization

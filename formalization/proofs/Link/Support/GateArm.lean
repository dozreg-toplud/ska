import proofs.generated.ArmParts.WorkerAxes
import proofs.Link.Support.StdLib

namespace Formalization.Link
open Nock

/-- An arm that makes a gate under a `%fast` hint with a constant clue: `[body bunt core]`. -/
theorem gateArm_nock (U B CL d : Noun) :
    nock d (C (A 7) (C (C (A 8) (C (C (A 1) U) (C (C (A 1) B) (C (A 0) (A 1)))))
      (C (A 11) (C (C (A 0x74736166) (C (A 1) CL)) (C (A 0) (A 1)))))) = some (C B (C U d)) := by
  simp [nock_exec]

noncomputable section ArmParts

/-- The bunt of the sample in an arm `7 [8 [1 bunt] [1 body] 0 1] 11 [%fast 1 clue] 0 1`. -/
def fastBunt (a : Noun) : Noun := (slot? WorkerAxis.fastBunt a).getD (A 0)
/-- The body of the gate in such an arm. -/
def fastBody (a : Noun) : Noun := (slot? WorkerAxis.fastBody a).getD (A 0)
/-- The bunt of the sample in an arm `8 [1 bunt] [1 body] 0 1`. -/
def plainBunt (a : Noun) : Noun := (slot? WorkerAxis.plainBunt a).getD (A 0)
/-- The body of the gate in such an arm. -/
def plainBody (a : Noun) : Noun := (slot? WorkerAxis.plainBody a).getD (A 0)

end ArmParts

/-- An arm that builds a gate under a `%fast` hint with a constant clue. -/
def FastArm (a : Noun) : Prop :=
  a = C (A 7) (C (C (A 8) (C (C (A 1) (fastBunt a)) (C (C (A 1) (fastBody a)) (C (A 0) (A 1)))))
    (C (A 11) (C (C (A 0x74736166) (C (A 1) ((slot? WorkerAxis.fastClue a).getD (A 0)))) (C (A 0) (A 1)))))

/-- An arm that builds a gate (or a door), with no hint. -/
def PlainArm (a : Noun) : Prop :=
  a = C (A 8) (C (C (A 1) (plainBunt a)) (C (C (A 1) (plainBody a)) (C (A 0) (A 1))))

theorem fastArm_nock {a : Noun} (h : FastArm a) (d : Noun) : nock d a = some (C (fastBody a) (C (fastBunt a) d)) := by
  have e := gateArm_nock (fastBunt a) (fastBody a) ((slot? WorkerAxis.fastClue a).getD (A 0)) d
  unfold FastArm at h
  rw [← h] at e
  exact e

theorem plainArm_nock {a : Noun} (h : PlainArm a) (d : Noun) :
    nock d a = some (C (plainBody a) (C (plainBunt a) d)) := by
  have e : nock d (C (A 8) (C (C (A 1) (plainBunt a)) (C (C (A 1) (plainBody a)) (C (A 0) (A 1))))) =
      some (C (plainBody a) (C (plainBunt a) d)) := by
    generalize plainBunt a = u
    generalize plainBody a = v
    simp [nock_exec]
  unfold PlainArm at h
  rw [← h] at e
  exact e

end Formalization.Link

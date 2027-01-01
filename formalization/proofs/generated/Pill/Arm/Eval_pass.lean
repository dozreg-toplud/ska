module

public import core.Nock

/-
A part of the pill as Lean definitions: the files of `Nouns/` hold its large nouns, the files of `Arm/` its named
arms (proofs/generated/tools/pill.md, section 3).  Written by the script proofs/generated/tools/pill2lean.py from
pill/steel.pill; do not edit.
-/

/-! The nouns are public and their bodies are not exposed: a file sees the
Nock of an arm only through `import all`, which the arm's own theorem file
does, so a change to the Nock rechecks that file and nothing above it. -/

set_option maxRecDepth 100000

namespace Formalization
namespace Pill

open Nock

public abbrev eval_pass.axis : Nat := 12204

public def eval_pass.mem : Noun := C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 61)))
public def eval_pass.chk : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x2fbde) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 250)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) eval_pass.mem) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))
public def eval_pass.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 58)))) (C (C (A 0) (A 59)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 56)))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 123))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 244)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 241)) (C (C (A 0) (A 244)) (C (A 0) (A 123))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 58) (C (A 0) (A 117))) (C (A 10) (C (C (A 28) (C (A 0) (A 57))) (C (A 0) (A 1)))))))))) (C (A 0) (A 0)))))))
public def eval_pass.battery : Noun := C (A 6) (C (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) eval_pass.chk) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 1) eval_pass.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 0))))
public def eval_pass.arm : Noun := C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (C (A 1) eval_pass.battery) (C (A 0) (A 1))))

end Pill
end Formalization

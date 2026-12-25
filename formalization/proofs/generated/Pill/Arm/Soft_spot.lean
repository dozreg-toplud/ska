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

public abbrev soft_spot.axis : Nat := 86

public def soft_spot.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (C (A 0) (A 0))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 28)) (C (A 0) (A 5))))))))) (C (A 1) (A 0)))))))
public def soft_spot.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 0) (A 28)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 24))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 25))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 27))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 8) (C (C (A 1) soft_spot.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 5)) (C (A 0) (A 14))))))))) (C (A 1) (A 0)))))))))))
public def soft_spot.arm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) soft_spot.battery) (C (A 0) (A 1))))

end Pill
end Formalization

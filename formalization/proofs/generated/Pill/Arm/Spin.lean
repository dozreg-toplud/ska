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

public abbrev spin.axis : Nat := 100122619

public def spin.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (C (A 8) (C (C (A 9) (C (A 0x2fbd7f) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 0) (A 122))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 248)) (C (A 0) (A 250)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 250) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 249))) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2)) (C (A 0) (A 14)))) (C (A 0) (A 3))))))))))))))))))
public def spin.battery : Noun := C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) spin.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))
public def spin.arm : Noun := C (A 7) (C (C (A 8) (C (C (C (A 7) (C (C (A 7) (C (C (A 9) (C (A 1407) (C (A 0) (A 3)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (A 0) (A 1))))))) (C (C (A 1) spin.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6e697073) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

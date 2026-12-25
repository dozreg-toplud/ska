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

public abbrev cut.axis : Nat := 668

public def cut.battery : Noun := C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 12)) (C (A 0) (A 53))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 21438) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 12)) (C (A 0) (A 52))))) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))
public def cut.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (C (A 1) (A 1)) (A 0)))) (C (C (A 1) cut.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x747563) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

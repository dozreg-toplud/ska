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

public abbrev soft.axis : Nat := 350

public def soft.h9d5312e12a2d : Noun := C (A 0) (A 2)
public def soft.gate.battery : Noun := C (A 8) (C (C (A 9) (C (A 2811) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 8) (C (C (A 0) (A 62)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) soft.h9d5312e12a2d))))))) (C (A 0) (A 1)))))) soft.h9d5312e12a2d)))))
public def soft.battery : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) soft.gate.battery) (C (A 0) (A 1))))
public def soft.arm : Noun := C (A 8) (C (C (A 1) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) (C (C (A 1) soft.battery) (C (A 0) (A 1))))

end Pill
end Formalization

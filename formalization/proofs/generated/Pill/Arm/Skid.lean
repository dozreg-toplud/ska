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

public abbrev skid.axis : Nat := 12515326

public def skid.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 28) (C (A 0) (A 57))) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 8) (C (C (A 0) (A 61)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 248))) (C (A 0) (A 2)))))))) (C (C (C (C (A 0) (A 120)) (C (A 0) (A 4))) (C (A 0) (A 5))) (C (C (A 0) (A 4)) (C (C (A 0) (A 120)) (C (A 0) (A 5)))))))))))
public def skid.battery : Noun := C (A 8) (C (C (A 1) skid.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))
public def skid.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (C (C (A 1) skid.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x64696b73) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

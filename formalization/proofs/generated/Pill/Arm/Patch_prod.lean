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

public abbrev patch_prod.axis : Nat := 22
public abbrev patch_prod.lib.axis : Nat := 7

public def patch_prod.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 25))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 342) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 0) (A 57)))) (C (A 0) (A 2)))))))) (C (A 0) (A 25))) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 686) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 56))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 31)))) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 57))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 63)))) (C (A 9) (C (A 47) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 120))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 63)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 121))) (C (A 0) (A 2)))))))))) (C (A 0) (A 3)))))) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 127)))) (C (A 9) (C (A 687) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 12)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 127)))) (C (A 9) (C (A 86) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 0) (A 13)))) (C (A 0) (A 2)))))))))))))))))))))))
public def patch_prod.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (A 0)) (C (A 1) (A 0)))) (C (C (A 1) patch_prod.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x646f72702d6863746170) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

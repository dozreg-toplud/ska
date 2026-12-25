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

public abbrev mug.axis : Nat := 12217

public def mug.buc : Noun := C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 14))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 9) (C (A 5) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0xcafebabe)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 32767)))) (C (A 0) (A 30))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 166) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 5)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 4) (C (A 10) (C (C (A 14) (C (A 0) (A 28))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 4) (C (A 10) (C (C (A 14) (C (A 0) (A 29))) (C (A 0) (A 1))))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 5) (C (A 0) (A 3)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0xdeadbeef)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 65534)))) (C (A 0) (A 6))))) (C (A 0) (A 2))))))))))))
public def mug.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 8)) (C (A 0) (A 6)))) (C (C (A 0) (A 250)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 12216) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 252)) (C (C (A 0) (A 30)) (C (A 0) (A 507))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 188) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 21438) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0) (A 31))))) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0) (A 31))))) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 124) (C (A 4) (C (A 0) (A 508)))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 30)))) (C (A 0) (A 7)))))))) (C (A 0) (A 2)))))))))))
public def mug.mum.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10710) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) mug.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))
public def mug.mum.arm : Noun := C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (C (A 1) mug.mum.battery) (C (A 0) (A 1))))
public def mug.battery : Noun := C (A 8) (C (C (A 1) (C mug.buc mug.mum.arm)) (C (A 9) (C (A 4) (C (A 0) (A 1)))))
public def mug.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) mug.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x67756d) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

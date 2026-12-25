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

public abbrev dis.axis : Nat := 1518

public def dis.loop : Noun := C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 61)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 0) (A 13)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (C (A 8) (C (C (A 9) (C (A 21438) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 124)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 21438) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 125)))) (C (A 0) (A 2)))))))))) (C (A 10) (C (C (A 6) (C (C (A 4) (C (A 0) (A 12))) (C (A 8) (C (C (A 9) (C (A 36) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 663) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0)) (C (A 0) (A 12))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 124)))) (C (A 0) (A 2)))))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 125)))) (C (A 0) (A 2)))))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1))))))))))
public def dis.battery : Noun := C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) dis.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))
public def dis.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) dis.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x736964) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

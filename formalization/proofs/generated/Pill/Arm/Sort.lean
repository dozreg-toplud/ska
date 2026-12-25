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

public abbrev sort.axis : Nat := 6257662

public def sort.cmp : Noun := C (A 8) (C (C (A 0) (A 125)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 504)))) (C (A 0) (A 2)))))))
public def sort.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 0xbef7fe) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 56)) (C (C (A 1) sort.cmp) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 0xbef7f4) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 28) (C (A 0) (A 4))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 120)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 28) (C (A 0) (A 5))) (C (A 0) (A 3))))))))))) (C (A 0) (A 2))))))))))))
public def sort.battery : Noun := C (A 7) (C (C (A 10) (C (C (A 12) (C (A 0) (A 12))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) sort.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))
public def sort.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (C (A 0) (A 15)) (C (C (A 0) (A 0)) (C (C (A 0) (A 0)) (A 0)))))) (C (C (A 1) sort.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x74726f73) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

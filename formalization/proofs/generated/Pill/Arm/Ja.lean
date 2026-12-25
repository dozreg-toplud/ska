module

public import core.Nock
public import proofs.generated.Pill.Arm.Ju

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

public abbrev ja.axis : Nat := 761
public abbrev ja.add.axis : Nat := 4
public abbrev ja.get.axis : Nat := 10

public def ja.add.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 63)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 29)) (C (A 0) (A 2))))))) (C (A 0) (A 2)))))))))
public def ja.add.arm : Noun := C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) ja.add.battery) (C (A 0) (A 1))))
public def ja.h2f8564d9a255 : Noun := C (A 1) (A 0)
public def ja.h5e9525cb11dc : Noun := C (A 0) (A 6)
public def ja.h6dc3efe67260 : Noun := C (A 0) (A 1)
public def ja.hb6eb91054c1b : Noun := C (A 9) (C (A 2) ja.h6dc3efe67260)
public def ja.battery : Noun := C ja.add.arm (C ju.get.arm (C (A 7) (C (C (A 7) (C (C (A 8) (C ja.h2f8564d9a255 (C (C (A 1) (C (A 6) (C (C (A 5) (C ja.h2f8564d9a255 (C (A 0) (A 30)))) (C ja.h5e9525cb11dc (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 123))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C ja.h2f8564d9a255 (C (A 0) (A 249)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 250))) (C (A 0) (A 3)))))) (C (C (A 7) (C (C (A 0) (A 124)) (C (C (A 0) (A 2)) ja.h5e9525cb11dc))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 249) (C (A 0) (A 499))) ja.h6dc3efe67260))))))))) ja.hb6eb91054c1b))) ja.h6dc3efe67260)))))))))) ja.h6dc3efe67260))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x70697a) (C (C (A 0) (A 7)) (A 0))))) ja.h6dc3efe67260)))) ja.hb6eb91054c1b)))
public def ja.arm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) ja.battery) (C (A 0) (A 1))))

end Pill
end Formalization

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

public abbrev ju.axis : Nat := 760
public abbrev ju.del.axis : Nat := 10
public abbrev ju.gas.axis : Nat := 22
public abbrev ju.get.axis : Nat := 46
public abbrev ju.has.axis : Nat := 47
public abbrev ju.put.axis : Nat := 4

public def ju.put.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 63)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 63)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))))
public def ju.put.arm : Noun := C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) ju.put.battery) (C (A 0) (A 1))))
public def ju.del.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 63)))) (C (A 9) (C (A 94) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))))))))
public def ju.del.arm : Noun := C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) ju.del.battery) (C (A 0) (A 1))))
public def ju.gas.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 0) (A 62)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 120)) (C (A 0) (A 121)))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 14) (C (A 0) (A 29))) (C (A 0) (A 1))))))))))
public def ju.gas.battery : Noun := C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) ju.gas.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))
public def ju.gas.arm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) ju.gas.battery) (C (A 0) (A 1))))
public def ju.get.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 31)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 0) (A 5))))))
public def ju.get.arm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) ju.get.battery) (C (A 0) (A 1))))
public def ju.has.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 31)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))
public def ju.has.arm : Noun := C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) ju.has.battery) (C (A 0) (A 1))))
public def ju.battery : Noun := C ju.put.arm (C ju.del.arm (C ju.gas.arm (C ju.get.arm ju.has.arm)))
public def ju.arm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) ju.battery) (C (A 0) (A 1))))

end Pill
end Formalization

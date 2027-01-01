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

public abbrev mi.axis : Nat := 340
public abbrev mi.git.axis : Nat := 11
public abbrev mi.gut.axis : Nat := 10
public abbrev mi.put.axis : Nat := 4

public def mi.put.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 117)))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 990)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 58)) (C (A 0) (A 59))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 245)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))))
public def mi.put.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (C (A 0) (A 0)) (C (C (A 1) (A 0)) (C (A 1) (C (A 1) (C (C (A 0x64696f76) (A 0)) (A 0)))))))))) (C (C (A 1) mi.put.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x696d2d747570) (C (C (A 0) (A 8191)) (A 0))))) (C (A 0) (A 1)))))
public def mi.gut.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 65535)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2)))))))
public def mi.gut.arm : Noun := C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (C (A 1) mi.gut.battery) (C (A 0) (A 1))))
public def mi.git.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 255)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 926)) (C (A 0) (A 251)))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 255)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 255)))) (C (A 9) (C (A 341) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 3710)) (C (A 0) (A 251)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 255)))) (C (A 9) (C (A 341) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 3710)) (C (A 0) (A 228)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 51)) (C (C (A 0) (A 252)) (C (A 0) (A 253))))))) (C (A 0) (A 251)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (C (A 0) (A 114)) (C (A 10) (C (C (A 126) (C (C (A 0) (A 4)) (C (A 0) (A 5)))) (C (A 0) (A 115)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))))))))
public def mi.git.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 65535)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 10) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 58)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 1) mi.git.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))
public def mi.git.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (C (A 0) (A 0)) (C (A 1) (A 0))))) (C (C (A 1) mi.git.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x696d2d746967) (C (C (A 0) (A 8191)) (A 0))))) (C (A 0) (A 1)))))
public def mi.battery : Noun := C mi.put.arm (C mi.gut.arm mi.git.arm)
public def mi.arm : Noun := C (C (A 1) mi.battery) (C (A 0) (A 1))

end Pill
end Formalization

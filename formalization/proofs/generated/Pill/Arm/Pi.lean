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

public abbrev pi.compose.axis : Nat := 23
public abbrev pi.cons.axis : Nat := 86
public abbrev pi.edit.axis : Nat := 4
public abbrev pi.hed.axis : Nat := 20
public abbrev pi.lib.axis : Nat := 42
public abbrev pi.prune.axis : Nat := 42
public abbrev pi.slot.axis : Nat := 87
public abbrev pi.tel.axis : Nat := 22

public def pi.compose.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 28))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 9) (C (A 87) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 61)) (C (A 0) (A 60)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 28) (C (A 0) (A 56))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 28) (C (A 0) (A 57))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2)))))))))))))))
public def pi.compose.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) pi.compose.loop) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))
public def pi.compose.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) pi.compose.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x65736f706d6f63) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def pi.cons.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (C (A 0) (A 12)) (C (A 0) (A 13)))))
public def pi.cons.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) pi.cons.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x736e6f63) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def pi.edit.loop0 : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 0) (A 251)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 56)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 251) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 507)) (C (A 0) (A 121)))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 14) (C (A 0) (A 29))) (C (A 0) (A 1)))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 56))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 251) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (A 0) (A 507)))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 14) (C (A 0) (A 29))) (C (A 0) (A 1)))))))))))))))
public def pi.edit.loop1 : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 122)))) (C (C (A 8) (C (C (A 1) pi.edit.loop0) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 250))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 122) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 250))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 60) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (C (C (A 1) (A 2)) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) (C (A 0) (A 1)))))))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 122) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 250))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 60) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (C (C (A 1) (A 3)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2))))))))) (C (A 0) (A 6)))) (C (A 0) (A 1)))))))))))))))))))))
public def pi.edit.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 0) (A 26)) (C (A 1) (A 1)))) (C (C (A 0) (A 27)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) pi.edit.loop1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))))
public def pi.edit.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (C (A 1) pi.edit.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x74696465) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def pi.hed.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))) (C (A 0) (A 12)))))))
public def pi.hed.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) pi.hed.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x646568) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def pi.prune.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 1) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 1)) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 15)))) (C (A 9) (C (A 46) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 0) (A 28)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (C (A 0) (A 0))) (C (A 0) (A 13))))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (A 0) (A 4)))) (C (A 0) (A 3)))))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (A 0) (A 13)))) (C (A 0) (A 7)))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 127)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))))))))))))))))))
public def pi.prune.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 1))) (C (C (A 1) pi.prune.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x656e757270) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def pi.slot.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 0) (A 13)) (C (A 1) (A 1)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 29)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 25)) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))))))))))))))))))
public def pi.slot.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) pi.slot.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x746f6c73) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def pi.tel.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))) (C (A 0) (A 2)))))))) (C (A 0) (A 13)))))))
public def pi.tel.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) pi.tel.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6c6574) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

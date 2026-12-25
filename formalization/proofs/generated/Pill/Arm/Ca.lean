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

public abbrev ca.all.axis : Nat := 22
public abbrev ca.app.axis : Nat := 341
public abbrev ca.con.axis : Nat := 4
public abbrev ca.dif.axis : Nat := 87
public abbrev ca.hed.axis : Nat := 20
public abbrev ca.int.axis : Nat := 340
public abbrev ca.lack.axis : Nat := 171
public abbrev ca.lib.axis : Nat := 20
public abbrev ca.lib.layer1.axis : Nat := 4095
public abbrev ca.lib.layer2.axis : Nat := 2047
public abbrev ca.lot.axis : Nat := 95
public abbrev ca.pat.axis : Nat := 46
public abbrev ca.tel.axis : Nat := 94
public abbrev ca.uni.axis : Nat := 84
public abbrev ca.yea.axis : Nat := 86

public def ca.all.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 6)) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 1)))))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))))
public def ca.all.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (A 1)) (C (C (A 1) ca.all.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6c6c61) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def ca.app.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 15)))) (C (A 9) (C (A 687) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 15)))) (C (A 9) (C (A 686) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 25)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 15)))) (C (A 9) (C (A 47) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2)))))))))))))))))))))
public def ca.app.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 1) (C (A 1) (A 0)))) (C (C (A 1) ca.app.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x707061) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def ca.con.battery : Noun := C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 1)) (C (A 0) (A 6))))))
public def ca.con.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 1) (A 1))) (C (C (A 1) ca.con.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6e6f63) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def ca.hed.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 6)) (C (A 0) (A 12))))
public def ca.hed.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (A 1)) (C (C (A 1) ca.hed.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x646568) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def ca.int.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A 0x73736f74) (C (A 3) (C (A 0) (A 12)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 1) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 0x73736f74) (C (A 3) (C (A 0) (A 13)))) (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) (C (A 0) (A 26)))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 25)) (C (A 0) (A 27)))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2))))))))))))))))))))))))))
public def ca.int.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 1) (A 1))) (C (C (A 1) ca.int.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x746e69) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def ca.lack.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (A 0) (A 12)) (C (A 0) (A 12))) (C (A 0) (A 12))))) (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4)) (C (A 0) (A 58)))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 5)) (C (A 0) (A 59)))) (C (A 0) (A 3)))))))))) (C (A 0) (A 2)))))))))))))))))))))
public def ca.lack.arm : Noun := C (A 8) (C (C (A 1) (C (A 1) (A 1))) (C (C (A 1) ca.lack.battery) (C (A 0) (A 1))))
public def ca.lot.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 25)) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))))))))))))))))))
public def ca.lot.arm : Noun := C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) ca.lot.battery) (C (A 0) (A 1))))
public def ca.pat.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 29)))) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 29) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))) (C (A 1) (A 1))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 29) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2))))))))) (C (A 0) (A 1))))))))))))))))))
public def ca.pat.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) ca.pat.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))
public def ca.pat.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) ca.pat.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x746170) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def ca.tel.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 6)) (C (A 0) (A 13))))
public def ca.tel.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (A 1)) (C (C (A 1) ca.tel.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6c6574) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def ca.uni.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A 0x73736f74) (C (A 3) (C (A 0) (A 12)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 0x73736f74) (C (A 3) (C (A 0) (A 13)))) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) (C (A 0) (A 26)))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 25)) (C (A 0) (A 27)))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2))))))))))))))))))))))))))))
public def ca.uni.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (A 1) (A 1))) (C (C (A 1) ca.uni.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x696e75) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))
public def ca.yea.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (C (A 0) (A 6)) (C (A 1) (A 0))) (C (A 11) (C (C (A 0x73736f74) (C (A 3) (C (A 0) (A 30)))) (C (A 8) (C (C (A 9) (C (A 0xbef7f4) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 60))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))))))))) (C (A 0) (A 2)))))))))))))))
public def ca.yea.battery : Noun := C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) ca.yea.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))
public def ca.yea.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (A 1)) (C (C (A 1) ca.yea.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x616579) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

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

public abbrev recursive_call.axis : Nat := 1372

public def recursive_call.cnt : Noun := C (A 6) (C (C (A 5) (C (C (A 0) (A 121)) (C (A 0) (A 25)))) (C (C (A 4) (C (A 0) (A 13))) (C (A 0) (A 13))))
public def recursive_call.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 250)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 249)) (C (A 0) (A 1001)))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 507)) (C (A 0) (A 1012)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 511)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 54)) (C (A 0) (A 1016)))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 511)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 511)))) (C (A 9) (C (A 341) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 110)) (C (A 0) (A 1016)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 511)))) (C (A 9) (C (A 341) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 110)) (C (A 0) (A 4072)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0x636572)) (C (A 0) (A 1012)))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 5494) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1016)) (C (A 0) (A 4072)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (C (A 1) (A 25960)) (C (C (A 8) (C (C (A 9) (C (A 21982) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1016)) (C (A 0) (A 4072)))) (C (A 0) (A 2)))))))) (C (A 0) (A 505))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 250) (C (A 0) (A 1013))) (C (A 0) (A 3)))))))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 250) (C (A 0) (A 501))) (C (A 0) (A 1)))))))))))
public def recursive_call.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 0x2fbdfc) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) recursive_call.cnt) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 8190)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 1) recursive_call.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))
public def recursive_call.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))) (C (C (A 1) recursive_call.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6c6c61632d657669737275636572) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

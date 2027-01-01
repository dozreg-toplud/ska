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

public abbrev recursive_call.axis : Nat := 1366

public def recursive_call.loop0 : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 122)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 9) (C (A 84) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1006)) (C (A 0) (A 1000)))) (C (A 0) (A 2)))))))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 502)) (C (A 0) (A 500)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 255)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 54)) (C (A 0) (A 504)))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 255)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 255)))) (C (A 9) (C (A 341) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 110)) (C (A 0) (A 504)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 255)))) (C (A 9) (C (A 341) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 110)) (C (A 0) (A 2024)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (A 0) (A 500))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 122) (C (A 0) (A 501))) (C (A 0) (A 3))))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 122) (C (A 0) (A 245))) (C (A 0) (A 1)))))))))))
public def recursive_call.loop1 : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10942) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 5) (C (C (A 0) (A 2)) (C (A 8) (C (C (A 9) (C (A 1518) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 62)))) (C (A 0) (A 2)))))))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 5470) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4088)) (C (A 0) (A 58)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (C (A 1) (A 25960)) (C (C (A 8) (C (C (A 9) (C (A 1372) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4088)) (C (A 0) (A 58)))) (C (A 0) (A 2)))))))) (C (A 0) (A 2041))))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 32735))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 10))) (C (A 0) (A 3))))))))))))))))
public def recursive_call.battery : Noun := C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 84) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 238)) (C (A 0) (A 56)))) (C (A 0) (A 2))))))))))) (C (A 8) (C (C (A 8) (C (C (A 1) recursive_call.loop0) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 990)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 2015))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 4029))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 4) (C (A 0) (A 22))))) (C (A 0) (A 32766)))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10942) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 504))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 4062)) (C (A 8) (C (C (A 1) recursive_call.loop1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) (C (A 1) (A 0))))))))))))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0x636572)) (C (A 0) (A 5))))))))))
public def recursive_call.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (C (A 1) (C (A 0) (A 0))))))) (C (C (A 1) recursive_call.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6c6c61632d657669737275636572) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

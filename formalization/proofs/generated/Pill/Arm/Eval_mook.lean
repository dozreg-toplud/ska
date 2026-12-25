module

public import core.Nock
public import proofs.generated.Pill.Arm.Mook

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

public abbrev eval_mook.axis : Nat := 191

public def eval_mook.loop1 : Noun := C (C (A 1) (A 91)) (C (C (A 1) (A 115)) (C (C (A 1) (A 107)) (C (C (A 1) (A 105)) (C (C (A 1) (A 112)) (C (C (A 1) (A 112)) (C (C (A 1) (A 101)) (C (C (A 1) (A 100)) (C (C (A 1) (A 32)) (C (A 8) (C (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 1498) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 25717)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 79) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1024)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))))) (C (A 1) (C (A 32) (C (A 102) (C (A 114) (C (A 97) (C (A 109) (C (A 101) (C (A 115) (C (A 93) (A 0))))))))))) (C (A 8) (C (C (A 1) mook.rend.loop) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))))))
public def eval_mook.loop2 : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (C (A 1) (A 2)) (C (A 0) (A 6))) (C (A 0) (A 255))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 10) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 511) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2)) (C (A 0) (A 14)))) (C (A 0) (A 3))))))))))))))))))
public def eval_mook.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 12)))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 0x2fbd5) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1024)))))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 9) (C (A 0xbef7f4) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 0x2fbdfd6) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 512)))) (C (A 0) (A 61)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0x65736f6c)) (C (A 8) (C (C (A 9) (C (A 40414) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) eval_mook.loop1) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))) (C (A 0) (A 2))))))))) (C (A 8) (C (C (A 9) (C (A 0xbef5e) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 79) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 512)))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 61)))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 29))))) (C (A 7) (C (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 9) (C (A 0x2fbd7f) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) eval_mook.loop2) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))))) (C (C (A 0) (A 6)) (C (A 0) (A 15)))))
public def eval_mook.arm : Noun := C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 2) (A 0))) (C (C (A 1) eval_mook.battery) (C (A 0) (A 1))))))

end Pill
end Formalization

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

public abbrev eval_rend.axis : Nat := 10

public def eval_rend.loop : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 986)))) (C (C (A 0) (A 14)) (C (A 0) (A 0))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 125))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1fffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0)) (C (A 0) (A 124))))))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1))))))))))))
public def eval_rend.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6361656d)) (C (A 0) (A 12)))) (C (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 48894) (C (A 0) (A 0xffffff))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (C (C (A 1) (A 0x6661656c)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 109) (C (A 111) (C (A 111) (C (A 107) (C (A 46) (C (A 109) (C (A 101) (C (A 97) (C (A 110) (A 0)))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 31))) (C (C (A 0) (A 5)) (C (A 0) (A 31)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6661656d)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 1407) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x65726964)))) (C (C (A 0) (A 122)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 63) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 29289)) (C (A 0) (A 4)))) (C (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) eval_rend.loop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 187) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 2)) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 475))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 0) (A 2)))))))))) (C (C (A 0) (A 118)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 255) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 48894) (C (A 0) (A 0xfffffff))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (C (C (A 1) (A 0x6661656c)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 109) (C (A 111) (C (A 111) (C (A 107) (C (A 46) (C (A 109) (C (A 101) (C (A 97) (C (A 110) (A 0)))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 511))) (C (C (A 0) (A 5)) (C (A 0) (A 511)))))))) (C (C (C (A 1) (A 0x6661656c)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 35) (C (A 35) (C (A 35) (C (A 35) (A 0))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 255)))))))))))))))) (C (A 0) (A 0))))))))))))))) (C (A 0) (A 0))))) (C (A 11) (C (C (A 0x73736f74) (C (A 1) (A 0))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 2810) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 12)) (C (A 0) (A 13))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 4)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 5))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 11)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 0) (A 10)) (C (A 0) (A 31))) (C (A 0) (A 0))))))))))))))
public def eval_rend.arm : Noun := C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) eval_rend.battery) (C (A 0) (A 1))))))

end Pill
end Formalization

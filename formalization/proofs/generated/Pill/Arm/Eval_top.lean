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

public abbrev eval_top.axis : Nat := 22

public def eval_top.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 25))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (A 1) (C (A 2) (A 0))) (C (A 0) (A 15))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 25))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 11)) (C (A 0) (A 50)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 51))) (C (C (A 5) (C (C (A 1) (A 0x65726162)) (C (A 0) (A 102)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 8) (C (C (A 9) (C (A 22524) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 24)) (C (A 0) (A 25))))) (C (A 0) (A 29)))) (C (A 0) (A 2)))))))) (C (A 0) (A 15))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x6c6c7566)))) (C (C (A 0) (A 56)) (C (A 0) (A 57))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 31) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 29289)) (C (A 0) (A 4)))) (C (C (A 8) (C (C (A 0) (A 22)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 10)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (C (A 0x73696874) (A 0))) (C (A 0) (A 4)))) (C (C (A 8) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 120)))) (C (A 1) (C (A 0) (A 0)))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 8) (C (C (A 9) (C (A 187) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 6)) (C (A 1) (A 0))))) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 0) (A 509)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 0))))))))) (C (A 0) (A 0))))) (C (A 0) (A 0))))))) (C (A 0) (A 0))))))))))))))))))
public def eval_top.arm : Noun := C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (C (A 0) (A 0)) (A 0))) (C (C (A 1) eval_top.battery) (C (A 0) (A 1))))))

end Pill
end Formalization

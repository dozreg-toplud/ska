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

public abbrev eval_pair.axis : Nat := 1524

public def eval_pair.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0x707368)) (C (A 0) (A 24)))) (C (C (C (C (A 1) (A 115)) (C (A 0) (A 50))) (C (A 0) (A 26))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x706468)) (C (A 0) (A 24)))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 373) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 230)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) (C (C (C (A 1) (A 100)) (C (A 0) (A 114))) (C (A 0) (A 58))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x706d68)) (C (A 0) (A 24)))) (C (C (C (A 1) (C (A 109) (A 0))) (C (A 0) (A 26))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x706368)) (C (A 0) (A 24)))) (C (C (C (A 1) (C (A 99) (A 0))) (C (A 0) (A 26))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x657368)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 52))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 115)) (C (A 0) (A 104)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 105))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 50)) (C (A 0) (A 105)))) (C (C (A 0) (A 53)) (C (A 0) (A 0))))) (C (A 0) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656d68)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 52))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 109)) (C (A 0) (A 104)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 105))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 53)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656368)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 52))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 104)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 105))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 53)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656468)) (C (A 0) (A 24)))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 373) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 230)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 116))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 100)) (C (A 0) (A 232)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 233))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 114)) (C (A 0) (A 233)))) (C (C (A 0) (A 117)) (C (A 0) (A 0))))) (C (A 0) (A 0))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 1) (A 0))) (C (A 0) (A 26)))))))))))))))))))))))))))
public def eval_pair.arm : Noun := C (A 8) (C (C (A 1) (C (C (A 0x6d7363) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0))))) (C (A 0) (A 0)))) (C (C (A 1) eval_pair.battery) (C (A 0) (A 1))))

end Pill
end Formalization

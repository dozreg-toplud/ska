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

public abbrev msg_anno.axis : Nat := 2746

public def msg_anno.battery : Noun := C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 24)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 48))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 52))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (C (C (A 1) (A 0)) (A 0))) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 56))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 31)))) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 57))) (C (A 0) (A 2))))))))) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 31)))) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 56))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 31)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 57))) (C (A 0) (A 2))))))))) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 31)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2)))))))))))))))))))))
public def msg_anno.arm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (A 0)) (C (C (A 1) (A 0)) (A 0)))) (C (C (A 1) msg_anno.battery) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6f6e6e612d67736d) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))

end Pill
end Formalization

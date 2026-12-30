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

public abbrev eval_sane.axis : Nat := 6103

public def eval_sane.gate : Noun := C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x1fffffff)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))
public def eval_sane.loop0 : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 380) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 507))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (A 0) (A 7))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) eval_sane.gate) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 0) (A 29))) (C (A 0) (A 1)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))))
public def eval_sane.loop1 : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 0) (A 253))) (C (A 0) (A 15)))))) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 4090)))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x3fffffff)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x3fffffff)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))
public def eval_sane.loop2 : Noun := C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 507))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 0xbef7f4) (C (A 0) (A 0xfffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 12)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 0x17defea) (C (A 0) (A 0xfffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 26)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 3050) (C (A 0) (A 127)))))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 1) eval_sane.loop1) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))
public def eval_sane.battery : Noun := C (A 8) (C (C (A 8) (C (C (A 9) (C (A 763) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) eval_sane.loop0) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) eval_sane.loop2) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))))
public def eval_sane.arm : Noun := C (A 8) (C (C (A 1) (C (C (A 0x656e6f6e) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) eval_sane.battery) (C (A 0) (A 1))))

end Pill
end Formalization

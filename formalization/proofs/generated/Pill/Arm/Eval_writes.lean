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

public abbrev eval_writes.axis : Nat := 3050

public def eval_writes.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x766f6d)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6c6174)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x636e69)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x646568)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 0x6d6d69)) (C (A 0) (A 12)))))))))))))))) (C (C (C (A 1) (A 0)) (C (A 0) (A 27))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6c7472)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 27))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6c7363)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x797073)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6c6163)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6e6f63)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 0x6b6f6e)) (C (A 0) (A 12)))))))))))))))) (C (C (C (A 1) (A 0)) (C (A 0) (A 55))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6d6163)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x666163)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x667363)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 0x6d7363)) (C (A 0) (A 12))))))))))))) (C (C (C (A 1) (A 0)) (C (A 0) (A 110))) (C (A 11) (C (C (A 0x73736f74) (C (A 1) (A 0))) (C (A 1) (A 0)))))))))))))))
public def eval_writes.arm : Noun := C (A 8) (C (C (A 1) (C (A 0x6c7472) (C (A 0) (A 0)))) (C (C (A 1) eval_writes.battery) (C (A 0) (A 1))))

end Pill
end Formalization

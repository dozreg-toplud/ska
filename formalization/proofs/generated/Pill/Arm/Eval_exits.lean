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

public abbrev eval_exits.axis : Nat := 380

public def eval_exits.battery : Noun := C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x7a7262)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6e7262)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 0x716c63)) (C (A 0) (A 12)))))))))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x69746c)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 0x717165)) (C (A 0) (A 12))))))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (C (A 0) (A 31)) (C (A 1) (A 0)))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x706f68)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 11) (C (C (A 0x73736f74) (C (A 1) (A 0))) (C (A 1) (A 0))))))))))))
public def eval_exits.arm : Noun := C (A 8) (C (C (A 1) (C (A 0x69746c) (C (A 0) (C (A 0) (C (C (A 0) (A 0)) (C (A 0) (A 0))))))) (C (C (A 1) eval_exits.battery) (C (A 0) (A 1))))

end Pill
end Formalization

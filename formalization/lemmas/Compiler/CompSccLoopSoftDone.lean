import lemmas.Compiler.CompSccIn

/-! # `+soft-done` on any soft map (README Gaps 21.16)

`+soft-done` (line 5292, `sdArm`, 57 cells) is `?: dropping gen`, then the trap over
`~(tap by soft.gen)` that sets `gen` to `(soft-emit i.lis)` at each entry.  Here it is linked
for any soft map that is a tree, with `+soft-emit` a hypothesis: `seCall e` is the formula
`(~(soft-emit comp gen) e)` on the core, and `hE` says it computes `F g e` on the state `g`
(the rest `x` kept). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

/-- The trap of `+soft-done`. -/
def sdTrap : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 30)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 9) (C (A 0x555c) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))))))))

theorem sdArm_eq : sdArm =
    (C (A 6) (C (C (A 9) (C (A 1398) (C (A 0) (A 1)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xfffff)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 7678))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 1) sdTrap) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))) := rfl

/-- `(~(soft-emit comp gen) e)`: the gate of `+soft-emit` (core axis `0x555c`), its sample `e`. -/
def seCall (e : Noun) : Noun :=
  C (A 8) (C (C (A 9) (C (A 0x555c) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 1) e))
    (C (A 0) (A 2)))))))

end Compiler
end Formalization

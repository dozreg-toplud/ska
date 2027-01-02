import proofs.Link.Analysis.EvArms
import proofs.Link.Analysis.Lib

/-!
# The arms `+sock-of` and `+spring-of` of the door `+ev`

`+know` reads the value that a run of `+eval:ev` left at a call: `+sock-of` is what is known of it, where the subject of
the call is known as `suk` (`evSockOf`), and `+spring-of` is where it is from in that subject (`evSpringOf`).  Both are
loops over the value.  The links hold for every value and every sample of the door, a crash included.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

set_option linter.unusedSimpArgs false

/-- The battery of the gate `+sock-of:ev`. -/
def sockOfBat : Noun :=
  (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C
  (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 114)) (C (A 0) (A 12)))) (C (C (A 8) (C (C (A
  7) (C (C (A 9) (C (A 11) (C (A 0) (A 127)))) (C (A 9) (C (A 342) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C
  (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 29)))) (C (A 0) (A 2)))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C
  (C (A 1) (A 99)) (C (A 0) (A 12))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 127)))) (C (A 9) (C (A
  170) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2)
  (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A
  10) (C (C (A 6) (C (A 0) (A 27))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2))))))))))))))))))

/-- The battery of the gate `+spring-of:ev`. -/
def springOfBat : Noun :=
  (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C
  (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 114)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A
  1936945012) (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 12))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 86) (C (A 0) (A
  127)))) (C (A 9) (C (A 86) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A
  3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C
  (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 27))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2))))))))))))))))))

/-- The arm of the gate. -/
def sockOfArm : Noun :=
  C (A 7) (C (C (A 8) (C (C (A 1) (C (A 107) (A 0))) (C (C (A 1) sockOfBat) (C (A 0) (A 1)))))
    (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x666f2d6b636f73) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

theorem sockOf_at : slot? 12 evCoreBat = some sockOfArm := by unfold evCoreBat; kernel_rfl

theorem sockOf_arm (d : Noun) : nock d sockOfArm = some (C sockOfBat (C (C (A 107) (A 0)) d)) := by
  unfold sockOfArm; simp only [nock_exec]

/-- The arm of the gate. -/
def springOfArm : Noun :=
  C (A 7) (C (C (A 8) (C (C (A 1) (C (A 107) (A 0))) (C (C (A 1) springOfBat) (C (A 0) (A 1)))))
    (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x666f2d676e69727073) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))

theorem springOf_at : slot? 106 evCoreBat = some springOfArm := by unfold evCoreBat; kernel_rfl

theorem springOf_arm (d : Noun) : nock d springOfArm = some (C springOfBat (C (C (A 107) (A 0)) d)) := by
  unfold springOfArm; simp only [nock_exec]

/-- **The gate `+sock-of:ev`** is `evSockOf`. -/
theorem sock_of_gate (B s1 : Noun) (suk : Sock) : ∀ v : EvVal,
    nock (C sockOfBat (C v.toNoun (C B (C (C suk.toNoun s1) ana)))) sockOfBat = (evSockOf suk v).map Sock.toNoun := by
  intro v
  induction v with
  | konst n =>
    nock_open sockOfBat
    simp [nock_exec, EvVal.toNoun, evSockOf, sock_mk_toNoun, cape_yes_toNoun]
  | rest a =>
    have hp := so_pull_pill suk a
    nock_open sockOfBat
    simp [nock_exec, EvVal.toNoun, evSockOf, so.lib.arm_at, so_lib_arm, so.pull.arm_at, so_pull_arm, hp]
  | pair x y ihx ihy =>
    nock_open sockOfBat
    simp only [EvVal.toNoun, evSockOf]
    rcases hx : evSockOf suk x with _ | sx <;> rw [hx] at ihx
    · simp [nock_exec, so.lib.arm_at, so_lib_arm, so.knit.arm_at, so_knit_arm, ihx]
    rcases hy : evSockOf suk y with _ | sy <;> rw [hy] at ihy
    · simp [nock_exec, so.lib.arm_at, so_lib_arm, so.knit.arm_at, so_knit_arm, ihx, ihy]
    have hk := so_knit_pill sx sy
    simp [nock_exec, so.lib.arm_at, so_lib_arm, so.knit.arm_at, so_knit_arm, ihx, ihy, hk]

/-- **The gate `+spring-of:ev`** is `evSpringOf`. -/
theorem spring_of_gate (B s : Noun) : ∀ v : EvVal,
    nock (C springOfBat (C v.toNoun (C B (C s ana)))) springOfBat = some (evSpringOf v) := by
  intro v
  induction v with
  | konst n =>
    nock_open springOfBat
    simp [nock_exec, EvVal.toNoun, evSpringOf]
  | rest a =>
    nock_open springOfBat
    simp [nock_exec, EvVal.toNoun, evSpringOf]
  | pair x y ihx ihy =>
    have hc := pi_cons_gate (C pi.battery lib) (evSpringOf x) (evSpringOf y)
    nock_open springOfBat
    simp [nock_exec, EvVal.toNoun, evSpringOf, pi.lib.arm_at, pi_lib_arm, pi.cons.arm_at, pi_cons_arm, ihx, ihy, hc]

attribute [irreducible] sockOfBat springOfBat sockOfArm springOfArm

end Compiler
end Formalization

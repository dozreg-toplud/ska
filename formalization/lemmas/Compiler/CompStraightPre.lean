import lemmas.Compiler.CompUnaryTop
import lemmas.Compiler.CompCopyLink

/-!
# The pushes of `+to-straight` before its `|^` core

The gate battery `tsBat` of `+to-straight` (door arm `6892`) is thirteen
pushes and a call: `[8 F1 [8 F2 ... [8 [1 CORE] [9 190 0 1]]]]`.  Here it is
cut into its rests `tsR2`, ..., `tsR13` (`ts_bat_eq`, a kernel fact), the
pushed gates `tsUnBat` (`unproxy`), `tsRunTrap` (the trap `run`),
`tsRenBat` (`ren`) written out, and the battery `tsCoreBat` of the `|^`
core read from the pill (`slot? 268435453 tsBat`).

The pushes, in order: `blocks` (`[0 990]`, axis `62` of the state), the
gate `unproxy` (built, never run here), `proxies` (`[6 [5 [1 0] [0
0x3f7e]] [1 1] [1 0]]`, `|` when `cond` is `~`), `ins` (`+flatten-need` of
`ned.nex`, door arm `220`), `r0` (`?~(ins 0 i.ins)`), `n-in` (`+lent`,
arm `0x2fbd5` of the library), `run` (the trap, with `+add`), the gate
`ren` (built), `start` (`+got:by` of `then.nex`), the edits of `blocks` by
`+del:by` and `+put:by` at `0`, the bunt `[0 0]` of `[re-gen m]`, and the
core.

On the fragment's sample `[%next [[this+sub ~] ~ ~] ~ o]` with `cond`
empty: `ts_pre1` (pushes 1 to 5), `ts_pre2` (6 to 8: `n-in` is `1`, `run`
is `&`), `ts_pre3` (9 to 13), and `ts_pre` chains them from the state of
the door to the call of arm `190` of the core (`tsCoreSt`), with the
blocks of the model `HoonMap.put (HoonMap.del g.blocks o) 0 start`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

/-- The battery of the gate `unproxy`. -/
def tsUnBat : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 0xff7e))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 0) (A 14)) (C (A 0) (A 10)))))))

/-- The trap `run`: `?~  ins  &`, `?.  =(i.ins (add r0 i))  |`, recur. -/
def tsRunTrap : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 124)) (C (A 8) (C (C (A 9) (C (A 36) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 62)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 125))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1)))))))) (C (A 1) (A 1))))))))

/-- The battery of the gate `ren`. -/
def tsRenBat : Noun :=
  (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 126)))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 9) (C (A 36) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 62)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 36) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 126)) (C (A 0) (A 62)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 9) (C (A 79) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 126)))) (C (A 0) (A 2)))))))) (C (A 0) (A 6))))))))

/-- The battery of the `|^` core, read from the pill. -/
noncomputable def tsCoreBat : Noun := (slot? 268435453 tsBat).getD (A 0)

noncomputable def tsR13 : Noun := C (A 8) (C (C (A 1) tsCoreBat) (C (A 9) (C (A 190) (C (A 0) (A 1)))))
noncomputable def tsR12 : Noun := C (A 8) (C (C (A 1) (C (A 0) (A 0))) tsR13)
noncomputable def tsR11 : Noun :=
  C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 2046))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) tsR12)
noncomputable def tsR10 : Noun :=
  C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 2046))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 0xfff7))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) tsR11)
noncomputable def tsR9 : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x3fffffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 1022))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7ff7))) (C (A 0) (A 2)))))))) tsR10)
noncomputable def tsR8 : Noun := C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) tsRenBat) (C (A 0) (A 1))))) tsR9)
noncomputable def tsR7 : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) tsRunTrap) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) tsR8)
noncomputable def tsR6 : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 9) (C (A 0x2fbd5) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) tsR7)
noncomputable def tsR5 : Noun :=
  C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 0) (A 4))))) tsR6)
noncomputable def tsR4 : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 9) (C (A 348) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 2024))) (C (A 0) (A 2)))))))) tsR5)
noncomputable def tsR3 : Noun :=
  C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 0x3f7e)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) tsR4)
noncomputable def tsR2 : Noun := C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) tsUnBat) (C (A 0) (A 1))))) tsR3)

/-- **The gate of `+to-straight` cut into its pushes**, a kernel fact. -/
theorem ts_bat_eq : tsBat = C (A 8) (C (C (A 0) (A 990)) tsR2) := by kernel_rfl

/-- `layer1` sits one step below `layer2` in the context. -/
theorem ts_layer1 {ctx : Noun} (hc : CompIn ctx) : slot? 524287 ctx = some layer1 := by
  have h1 : slot? 262143 ctx = slot? 1 layer2 := hc
  have := slot_spine (by omega) (by omega) h1 1
  simp only [show 2 ^ 1 * (262143 + 1) - 1 = 524287 from rfl,
    show 2 ^ 1 * (1 + 1) - 1 = 3 from rfl] at this
  rw [this]; exact layer2_layer1

/-- A map with no key is `~`. -/
theorem ts_map_nil {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν)
    (h : ∀ k, HoonMap.get m k = Option.none) : HoonMap.toNoun f m = A 0 := by
  rw [hoonMap_toNoun]
  have hk : ∀ k, m.1.get mugF k = Option.none := fun k => by rw [← hoonMap_get]; exact h k
  generalize m.1 = t at hk ⊢
  cases t with
  | nil => rfl
  | node k v l r =>
    have := hk k
    simp [Tr.get] at this

end Compiler
end Formalization

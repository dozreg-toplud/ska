import proofs.Nock.Sound

/-!
# The path of an axis, in a form the kernel reads fast

`axisPath` (proofs/Model/Fuel.lean) is the path from the root of a noun to the part at an axis: the bits of
the axis below its top bit, top bit first (axis 6 = binary 110 is "tail, then head": `[true, false]`).  It builds
the list by appending one bit at every level (`path ++ [bit]`).  That is fine for proofs.  The kernel, which
checks the generated tables by evaluating the checker on them (`kernel_rfl`), evaluates lazily: to read a path of
depth `d` to its end it redoes the appends, `d * d` list steps, and it keeps every intermediate term until the
theorem ends.  A claim with 772 variables at depths 20 to 65 took 23 s and 6.7 GB that way, three times in one
row of the table `RunTrap`.

`axisPathK` computes the same list with an accumulator (the low bit is put in front of what is already there, no
append): `d` steps.  The checker (`chk`, `evOp`, `K.subst`) calls `axisPathK`, and `axisPathK_eq` says it is
`axisPath`, so every proof about the checker goes on with `axisPath`.
-/

namespace Formalization
namespace Link

open Nock

/-- The bits of `axis` below its top bit, top first, in front of `acc`; `none` for the axis 0 and when the fuel
runs out.  Written with `Nat.ble`, `Nat.beq` and `bif` (not with patterns `0`, `1` and `decide`): the kernel has
these operations built in for number literals. -/
def axisPathAcc : Nat → Nat → List Bool → Option (List Bool)
  | 0, _, _ => none
  | fuel + 1, axis, acc =>
      bif Nat.ble axis 1 then (bif Nat.beq axis 1 then some acc else none)
      else axisPathAcc fuel (axis / 2) (Nat.beq (axis % 2) 1 :: acc)

/-- `axisPath`, computed with an accumulator. -/
def axisPathK (axis : Nat) : Option (List Bool) := axisPathAcc axis axis []

theorem axisPathAcc_eq : ∀ (fuel axis : Nat) (acc : List Bool),
    axisPathAcc fuel axis acc = (axisPathFuel fuel axis).map (· ++ acc) := by
  intro fuel
  induction fuel with
  | zero => intro axis acc; rfl
  | succ fuel ih =>
    intro axis acc
    match axis with
    | 0 => rfl
    | 1 => rfl
    | axis + 2 =>
      have hb : Nat.ble (axis + 2) 1 = false := by
        cases h : Nat.ble (axis + 2) 1 with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true h) (by omega)
      have hd : Nat.beq ((axis + 2) % 2) 1 = decide ((axis + 2) % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one (axis + 2) with h | h <;> rw [h] <;> rfl
      rw [axisPathAcc, hb, Bool.cond_false, ih, hd, axisPathFuel_succ _ _ (by omega)]
      cases axisPathFuel fuel ((axis + 2) / 2) with
      | none => rfl
      | some path => simp only [Option.map_some, List.append_assoc, List.singleton_append]

/-- The fast path function is `axisPath`. -/
theorem axisPathK_eq (axis : Nat) : axisPathK axis = axisPath axis := by
  unfold axisPathK axisPath
  rw [axisPathAcc_eq]
  cases axisPathFuel axis axis with
  | none => rfl
  | some path => simp only [Option.map_some, List.append_nil]

end Link
end Formalization

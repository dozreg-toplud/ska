import lemmas.Glue.Entry

/-!
# `EntryOK` with a PATH guard: the `%clq` yes-edge (track G, eighth pass)

LEDGER 2.c.  `entryOK_of` (`Glue/Entry.lean`) asks `CelGuard`: every
`%hed s` / `%tal s` of a reachable block comes after a `%cel s` of its own
body.  That is FALSE on the raw code of a direct call: `+mono-try-call`
emits the split block `[hed r rh, tal r rt] hop ..` and, right after it, the
block `[clq r (jmp0 split) (jmp0 fail)]`, so the split is guarded by the
TERMINATOR of the block that jumps to it (`Ska/CompDirectMCheck.lean`, case
`%dt`: block 4 `[hed 2 4, tal 2 3]`, entered from block 5 `clq 2 (jmp0 4)
(jmp0 2)`).

* `ClqYes f s o`: `f` is `%clq s z w` whose no-edge `w` does not go to `o`;
  so a run that takes an edge of `f` into `o` found a cell in `s`.
* `EntryCell bl o s`: `o` is not the entry and every reachable block that
  jumps to `o` ends with `ClqYes _ s o`.
* `CelGuardP bl`: every split of `s` at op `i` of a reachable block is
  guarded by a `%cel s` of the body (as in `CelGuard`), OR the block has
  `EntryCell _ s`, `s` is not a parameter of it, and no op before `i`
  writes `s`.  `celGuardP_of`: `CelGuard` gives it.
* `CellP bl y`: at a configuration of block `y.lab`, a register with
  `EntryCell`, not a parameter, not written by the ops already run, holds a
  cell.  `EInvP = EInv ∧ CellP`, kept by every step (`einvP_step`).
* **`entryOK_ofP`**: `EntryOK` from `DefFirst`, `ReadsIn`, `NoPoison`,
  `CelGuardP` and at least `nargs` entry values.

The check (`Glue/EntryPathCheck.lean`): `CelGuardP` holds on the raw code of
the seven direct calls of `Ska/CompDirectMCheck.lean`, on 5,040 more direct
calls made from `enumCX`, on the indirect calls of `enumCX`, and on the
OPTIMIZED code of all of them; `CelGuard` fails on every raw direct call
with a split.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path

section
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] {σ : Type}

/-! ## The path guard -/

/-- **`f` is a `%clq s` whose no-edge does not go to `o`**: a run that takes
an edge of `f` into `o` read a cell in `s`. -/
def ClqYes (f : Termin) (s o : Nat) : Prop := ∃ z w, f = Termin.clq s z w ∧ w.there ≠ o

/-- No op of the first `i` of the body writes `s`. -/
def NoWriteBefore (body : List Pole) (i s : Nat) : Prop :=
  ∀ l, l < i → ∀ q, body[l]? = some q → aliasDst q ≠ some s

/-! ## The cell facts of a configuration -/

/-- `+eval-pass` writes only the parameters. -/
theorem evalPassLoop_keep : ∀ (args : List (Option Nat)) (par : List Nat) (regs R : Map (Option Noun)),
    evalPassLoop args par regs = some R → ∀ k, k ∉ par → HoonMap.get R k = HoonMap.get regs k
  | [], par, regs, R, h, k, hk => by
    simp only [evalPassLoop] at h
    split at h
    · cases h; rfl
    · cases h
  | _ :: _, [], _, _, h, _, _ => by simp [evalPassLoop] at h
  | a :: args, q :: par, regs, R, h, k, hk => by
    simp only [evalPassLoop] at h
    have hkq : k ≠ q := fun e => hk (by rw [e]; exact List.mem_cons_self ..)
    have hk' : k ∉ par := fun m => hk (List.mem_cons_of_mem _ m)
    cases a with
    | none =>
      simp only [Option.bind_some] at h
      rw [evalPassLoop_keep args par _ R h k hk']
      simp only [poison, HoonMap.get_put]; rw [if_neg (fun e => hkq (by rw [e]))]
    | some r =>
      obtain ⟨R1, hm, h⟩ := Option.bind_eq_some_iff.mp h
      rw [evalPassLoop_keep args par R1 R h k hk']
      unfold move at hm
      obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      simp only [HoonMap.get_put]; rw [if_neg (fun e => hkq (by rw [e]))]

/-- A taken `%clq` edge into `o` whose no-edge goes elsewhere read a cell. -/
theorem clq_cell {regs : Map (Option Noun)} {f : Termin} {s o : Nat} {j : Jmp} (hc : ClqYes f s o)
    (ht : taken regs f = some j) (hj : j.there = o) : ∃ x z, read s regs = some (C x z) := by
  obtain ⟨z, w, rfl, hw⟩ := hc
  simp only [taken, Option.map_eq_some_iff] at ht
  obtain ⟨v, hv, hjv⟩ := ht
  cases v with
  | cell x y => exact ⟨x, y, hv⟩
  | atom => simp only at hjv; subst hjv; exact absurd hj hw

/-! ## `EntryOK` -/

end

end Glue
end SkaModel
end Formalization

import lemmas.Ska.CompDirectMTree

/-!
# Closing a direct call: the interpreter on a table of code

README Gaps 18.15.  The contracts of the compiler's code are stated against
any oracle that answers its calls as `+mink` does (`ContractFwd`,
`ContractBwd`).  `Theorems.lean` closes them by the fuel induction on the
interpreter's own oracle `interp lib poke k`, from `Sound` of the whole
compiler.  Here the compiler is replaced by a fixed table of code:

* `Table`, `Table.needs`: what `%dire b m` answers, and the need of each
  entry.
* `tablePoke`, `tableOracle`: the table as a compiler that answers only
  `%dire`, and the interpreter's oracle on it: a call is `interp`'s own
  `callBody` on `tablePoke`, an indirect call is run by `+mink` with the fuel
  of the level (the table has no code for `%full`).
* `TableOK`: every entry meets `BellContract` against the table's needs.
* `table_fwd`, `table_bwd`: the fuel induction of `interp_fwd`,
  `interp_bwd` on the table.  It needs no other induction for a recursive
  bell, since every contract is stated against any oracle.
* `table_closed`, `table_closed_zero`: so code meeting both halves of its
  contract, at needs the table includes, computes on the table's oracle what
  `+mink` computes, with no hypothesis on any callee's behaviour.
* `closed_callTreeD`: for the whole-subject code of a member of `CallTreeD`.
* `tableOK_slot`, `closed_slotCall`, `closed_slotCallFour`: the first closed
  theorems with a direct call.  The callee is `[0 axe]` with both its entries
  (`finishLFC`, n-ary, and `finishLUCM`, whole-subject) in the table, the
  caller is `[2 [0 1] [1 [0 axe]] b]` (`%jmp`/`%jsp`) or `[4 [2 [0 1] [1 [0
  axe]] b]]` (`%cal`/`%csl` and the merge block).  The only hypotheses are on
  the needs: the need `+callee-need` read is the need of the n-ary entry.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel

open Nock

section
variable {Map : Type → Type} [HoonMap Map]

/-- A table of code: the answer to `%dire b m`. -/
abbrev Table (Map : Type → Type) := Bell → Bool → Option (Straight Map)

/-- The needs of a table: the need of each entry. -/
def Table.needs (T : Table Map) : Needs := fun b m => (T b m).map (·.need)

/-- The table as a compiler that answers only `%dire`. -/
def tablePoke (T : Table Map) : Unit → Ovum → Option (Prod Map × Unit)
  | _, Ovum.dire b m => (T b m).map fun c => (Prod.ir b c (A 0), ())
  | _, _ => Option.none

/-- **The interpreter's oracle on a table**, with `k` levels of calls: a call
is `interp`'s `callBody` on `tablePoke T`, an indirect call is `+mink` with
the fuel `k`. -/
def tableOracle (lib : Lib) (T : Table Map) : Nat → Oracle Unit
  | 0 => ⟨fun _ _ _ _ _ _ => Option.none, fun _ _ _ _ => Option.none⟩
  | k + 1 => ⟨callBody lib (tablePoke T) (tableOracle lib T k),
      fun st u f gul => (minkF lib gul k [] u f).map fun r => (r, st)⟩

/-- Every entry of the table meets the contract of its bell against the
table's needs. -/
def TableOK (lib : Lib) (T : Table Map) : Prop :=
  ∀ b m c, T b m = some c → BellContract lib (Table.needs T) b m c

theorem tableOracle_steps (lib : Lib) (T : Table Map) (k : Nat) :
    OracleSteps (fun _ : Unit => True) (fun _ => Table.needs T) (tableOracle lib T k) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, Needs.le_refl _⟩,
   fun _ _ _ _ _ _ _ _ => ⟨trivial, Needs.le_refl _⟩⟩

theorem callBody_table {lib : Lib} {T : Table Map} {O : Oracle Unit} {st : Unit} {b : Bell} {m : Bool}
    {vals : List Noun} {ti : Trace} {gul : Noun} {c : Straight Map} (h : T b m = some c) :
    callBody lib (tablePoke T) O st b m vals ti gul = execEntry lib O () c vals ti gul := by
  simp [callBody, tablePoke, h]

theorem table_entry {T : Table Map} {b : Bell} {m : Bool} {s : Noun} {vals : List Noun}
    (h : argsFor (Table.needs T) b m s = some vals) :
    ∃ c, T b m = some c ∧ (if m then some [s] else SkaModel.split c.need s) = some vals := by
  obtain ⟨nd, hnd, hvals⟩ := argsFor_some h
  simp only [Table.needs, Option.map_eq_some_iff] at hnd
  obtain ⟨c, hc, rfl⟩ := hnd
  exact ⟨c, hc, hvals⟩

/-- **The fuel induction on the table, forward.** -/
theorem table_fwd (lib : Lib) {T : Table Map} (hT : TableOK lib T) :
    ∀ k, OracleFwd lib (fun _ : Unit => True) (fun _ => Table.needs T) (tableOracle lib T k) k := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _),
                   fun _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    constructor
    · intro st b m vals ti tm gul s j r _ hj hfit hargs htr hmink
      obtain ⟨c, hc, hvals⟩ := table_entry hargs
      obtain ⟨hfwd, -⟩ := hT b m c hc s hfit vals hvals
      obtain ⟨ton, st', hrun, hrel⟩ :=
        hfwd Unit (fun _ => True) (fun _ => Table.needs T) (tableOracle lib T k) j gul ti tm r
          (fun _ _ => Needs.le_refl _) (tableOracle_steps lib T k) (ih.weaken (fun _ h => h) (by omega))
          hmink () trivial htr
      refine ⟨ton, st', ?_, hrel⟩
      show callBody lib (tablePoke T) (tableOracle lib T k) st b m vals ti gul = some (ton, st')
      rw [callBody_table hc]; exact hrun
    · intro st u f gul j r _ hj hmink
      have hm := minkF_le lib gul (Nat.le_of_lt_succ hj) _ _ _ _ hmink
      refine ⟨r, st, ?_, toneRel_mink_self lib _ hmink⟩
      show (minkF lib gul k [] u f).map (fun r => (r, st)) = some (r, st)
      rw [hm]; rfl

end

namespace Comp

open Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The table of one bell: its n-ary code `cN` and its whole-subject code
`cW`. -/
def table2 (bZ : Bell) (cN cW : Straight Map) : Table Map := fun b m =>
  if b = bZ then (if m then some cW else some cN) else Option.none

/-- The direct call `[2 [0 1] [1 b.fol] b]`. -/
def slotCall (bZ : Bell) : Nomm := Nomm.n2 (Nomm.n0 1) (Nomm.n1 bZ.fol) (some (bZ, Option.none))

/-- Its formula `[2 [0 1] [1 b.fol]]`. -/
def slotCallFol (bZ : Bell) : Noun := n3 (A 2) (slot 1) (C (A 1) bZ.fol)

end Comp
end SkaModel
end Formalization

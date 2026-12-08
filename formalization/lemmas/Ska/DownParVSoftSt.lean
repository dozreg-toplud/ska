import lemmas.Ska.DownParVRunAt
import lemmas.Ska.RunFamProd

/-!
# The soft clause as a goal-stack family beside `DI` (track C9m)

`DISoftAt` (`DownParVRunAt.lean`) asked every `DI` state whose top is a `%next` goal to have the soft clause
`SoftAt` at the top's tree.  It is FALSE as stated (`not_diSoftAt`: a hand state, no block, `bo = 2`, the empty
soft map, the top's tree with one bond entry at the label `0`; `DI` reads no label of an entry and no `plain` /
`last`).  The clause holds along the run, so it is carried as a second family `SoftSt` beside `DI`.

* **`not_diSoftAt`**: the witness.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `DISoftAt` is false -/

/-- **`DISoftAt` is false** (track C9m, aim 0): at the state with no block, `bo = 2` and the empty soft map,
the stack `[(%next laz (jmp0 1), [], ())]` with `laz` one bond entry `(0, bunt)` holds `DI` (no block, no
register) and `LL laz` (its label `0` below `bo`), but `SoftAt laz` asks the entry's label at least `1`. -/
theorem not_diSoftAt : ¬ DISoftAt (S := S) (Map := Map) := by
  intro h
  let laz : Lazy S := Lazy.mk Sure.bunt [] [(0, ofSure Sure.bunt)]
  let s0 : GenSf Map := ⟨{ (gen0 : Comp.Gen Map) with bo := 2 }, HoonMap.empty⟩
  have hb : ∀ k, HoonMap.get s0.g.blocks k = (Option.none : Option Blob) := fun k => by
    simp [s0, gen0, HoonMap.get_empty]
  have hs : ∀ k, HoonMap.get s0.soft k = (Option.none : Option SoftCall) := fun k => by
    simp [s0, HoonMap.get_empty]
  have hE : ∀ x ∈ elEs ((CGoalL.next laz (jmp0 1), ([] : List (Lazy S)), ()) : GEl S Unit),
      flattenNeed x.2.sure.ned = [] := by
    intro x hx
    simp only [elEs, gTree, treeEs, laz, entries, bondEntries, forkEntries, ofSure, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  have hV : ∀ z q, q ∉ softV s0.soft z ∧
      q ∉ elsV [((CGoalL.next laz (jmp0 1), ([] : List (Lazy S)), ()) : GEl S Unit)] z := fun z q => by
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · simp [softV, hs] at hq
    · obtain ⟨e, he, x, hx, -, hr⟩ := mem_elsV.mp hq
      rw [List.mem_singleton] at he; subst he
      rw [hE x hx] at hr; cases hr
  have D : DI (S := S) [((CGoalL.next laz (jmp0 1), ([] : List (Lazy S)), ()) : GEl S Unit)] s0 :=
    { dpv := fun y b j e => by rw [hb] at e; cases e
      rg := { drop := rfl
              rk := ⟨Nat.le_succ 1, ⟨id, fun k b e => by rw [hb] at e; cases e⟩, fun k b e => by rw [hb] at e; cases e⟩
              lab := fun k b e => by rw [hb] at e; cases e
              ar := fun o b j b2 e => by rw [hb] at e; cases e
              two := fun o b j e => by rw [hb] at e; cases e }
      ab := fun k b e => by rw [hb] at e; cases e
      arg := fun y b j r e => by rw [hb] at e; cases e
      vlt := fun z q hq => by rcases hq with hq | hq; exact absurd hq (hV z q).1; exact absurd hq (hV z q).2
      vbo := fun z q _ => hV z q
      fit := fun e he laz' th hg => by
        rw [List.mem_singleton] at he; subst he; cases hg
        exact ⟨Nat.le_refl _, Nat.lt_succ_self 1, ⟨fun b e => (by rw [hb] at e; cases e), fun _ => rfl⟩⟩
      key := fun k c e => by rw [hs] at e; cases e
      el := fun e he => by rw [List.mem_singleton] at he; subst he; exact elOK_next _ _ _ _ _ }
  have L : LL laz s0.g := by
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [laz, entries, bondEntries, forkEntries, ofSure, List.append_nil, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [Lazy.bond, Lazy.fork]
    · simp only [laz, entries, bondEntries, forkEntries, ofSure, List.append_nil, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at he
      subst he; exact Nat.zero_lt_two
  have := ((h (Γ := Unit) laz (jmp0 1) [] () [] s0 D L).2 0 (by
    simp [Labs, laz, entries, bondEntries, forkEntries, ofSure])).1
  omega

#check @not_diSoftAt

end Raw
end SkaModel
end Formalization

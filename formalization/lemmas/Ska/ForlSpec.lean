import lemmas.Ska.CompSem

/-!
# The one spec of `+forl` (track M35)

    ++  forl
      |=  [r=@uvre o=@uwoo]
      =^  r-0   gen  re
      =^  r-1   gen  re
      =^  barg  gen  (emit ~[r] ~ %hop ~ o)
      =^  if-0  gen  (emit ~ [%imm `*`0 r-0]~ %hop ~[`r-0] barg)
      =^  if-1  gen  (emit ~ [%imm `*`1 r-1]~ %hop ~[`r-1] barg)
      [[if-0 if-1] gen]

Six straight-line steps, so the spec is one equation (`forl_spec`): the state
after is `forlEnd r o g`, the start with `re` up by `2`, `bo` up by `3` and,
unless dropping, the three blocks `forlJoin r o` (`barg`), `forlSide 0 re bo`
(`if-0`) and `forlSide 1 (re + 1) bo` (`if-1`) put at `bo`, `bo + 1`,
`bo + 2` (`forlBlocks`); the result is `(bo + 1, bo + 2)`.  No premise.

The rest is read off it: the fields of `forlEnd`, the blocks of `forlBlocks`
at each label (`forlBlocks_join`, `_side0`, `_side1`, `_old`, `_cases`), and
the same state as three `+emit`s after the registers (`forlEnd_emitted`), for
the step lemmas stated over `Gen.emitted`.
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-- `barg` of `+forl r o`: the parameter `r`, a hop to `o`. -/
def forlJoin (r o : Nat) : Blob := ⟨[r], [], Termin.hop (jmp0 o)⟩

/-- `if-0` / `if-1` of `+forl`: the atom `v` into `x`, a hop passing `x` to `barg`. -/
def forlSide (v x barg : Nat) : Blob := ⟨[], [Pole.imm (A v) x], Termin.hop ⟨[some x], barg⟩⟩

/-- The blocks after `+forl r o` from `g`, when not dropping. -/
def forlBlocks (r o : Nat) (g : Gen Map) : Map Blob :=
  HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo (forlJoin r o)) (g.bo + 1) (forlSide 0 g.re g.bo)) (g.bo + 2)
    (forlSide 1 (g.re + 1) g.bo)

/-- The state after `+forl r o` from `g`. -/
def forlEnd (r o : Nat) (g : Gen Map) : Gen Map :=
  { g with re := g.re + 2, bo := g.bo + 3, blocks := if g.drop then g.blocks else forlBlocks r o g }

/-- **The spec of `+forl`.** -/
theorem forl_spec (r o : Nat) (g : Gen Map) :
    (forl r o : CM Map (Nat × Nat)) g = some ((g.bo + 1, g.bo + 2), forlEnd r o g) := by
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  cases drop <;> rfl

theorem forl_eq {r o : Nat} {g g' : Gen Map} {x : Nat × Nat} (h : (forl r o : CM Map (Nat × Nat)) g = some (x, g')) :
    x = (g.bo + 1, g.bo + 2) ∧ g' = forlEnd r o g := by
  rw [forl_spec] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨h1.symm, h2.symm⟩

@[simp] theorem forlEnd_re (r o : Nat) (g : Gen Map) : (forlEnd r o g).re = g.re + 2 := rfl
@[simp] theorem forlEnd_bo (r o : Nat) (g : Gen Map) : (forlEnd r o g).bo = g.bo + 3 := rfl
@[simp] theorem forlEnd_id (r o : Nat) (g : Gen Map) : (forlEnd r o g).id = g.id := rfl
@[simp] theorem forlEnd_drop (r o : Nat) (g : Gen Map) : (forlEnd r o g).drop = g.drop := rfl
@[simp] theorem forlEnd_tags (r o : Nat) (g : Gen Map) : (forlEnd r o g).tags = g.tags := rfl
@[simp] theorem forlEnd_cond (r o : Nat) (g : Gen Map) : (forlEnd r o g).cond = g.cond := rfl

theorem forlEnd_blocks {r o : Nat} {g : Gen Map} (hd : g.drop = false) : (forlEnd r o g).blocks = forlBlocks r o g := by
  simp [forlEnd, hd]

theorem forlEnd_blocks_drop {r o : Nat} {g : Gen Map} (hd : g.drop = true) : (forlEnd r o g).blocks = g.blocks := by
  simp [forlEnd, hd]

theorem forlBlocks_join (r o : Nat) (g : Gen Map) : HoonMap.get (forlBlocks r o g) g.bo = some (forlJoin r o) := by
  simp [forlBlocks, HoonMap.get_put]

theorem forlBlocks_side0 (r o : Nat) (g : Gen Map) :
    HoonMap.get (forlBlocks r o g) (g.bo + 1) = some (forlSide 0 g.re g.bo) := by
  simp [forlBlocks, HoonMap.get_put]

theorem forlBlocks_side1 (r o : Nat) (g : Gen Map) :
    HoonMap.get (forlBlocks r o g) (g.bo + 2) = some (forlSide 1 (g.re + 1) g.bo) := by
  simp [forlBlocks, HoonMap.get_put]

theorem forlBlocks_old {r o : Nat} {g : Gen Map} {k : Nat} (h0 : k ≠ g.bo) (h1 : k ≠ g.bo + 1) (h2 : k ≠ g.bo + 2) :
    HoonMap.get (forlBlocks r o g) k = HoonMap.get g.blocks k := by
  simp [forlBlocks, HoonMap.get_put, h0, h1, h2]

theorem forlBlocks_lt {r o : Nat} {g : Gen Map} {k : Nat} (hk : k < g.bo) :
    HoonMap.get (forlBlocks r o g) k = HoonMap.get g.blocks k :=
  forlBlocks_old (by omega) (by omega) (by omega)

/-- The blocks after `+forl` below `bo` are the old ones, in either mode. -/
theorem forlEnd_lt {r o : Nat} {g : Gen Map} {k : Nat} (hk : k < g.bo) :
    HoonMap.get (forlEnd r o g).blocks k = HoonMap.get g.blocks k := by
  simp only [forlEnd]; split
  · rfl
  · exact forlBlocks_lt hk

/-- A block after `+forl`: one of the three, or an old one at another label. -/
theorem forlBlocks_cases {r o : Nat} {g : Gen Map} {k : Nat} {b : Blob} (h : HoonMap.get (forlBlocks r o g) k = some b) :
    (k = g.bo ∧ b = forlJoin r o) ∨ (k = g.bo + 1 ∧ b = forlSide 0 g.re g.bo) ∨
      (k = g.bo + 2 ∧ b = forlSide 1 (g.re + 1) g.bo) ∨
      (k ≠ g.bo ∧ k ≠ g.bo + 1 ∧ k ≠ g.bo + 2 ∧ HoonMap.get g.blocks k = some b) := by
  simp only [forlBlocks, HoonMap.get_put] at h
  split at h
  · cases h; exact Or.inr (Or.inr (Or.inl ⟨by assumption, rfl⟩))
  split at h
  · cases h; exact Or.inr (Or.inl ⟨by assumption, rfl⟩)
  split at h
  · cases h; exact Or.inl ⟨by assumption, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by assumption, by assumption, by assumption, h⟩))

/-- A block after `+forl`, in either mode: an old one, or at one of the three new labels. -/
theorem forlEnd_cases {r o : Nat} {g : Gen Map} {k : Nat} {b : Blob} (h : HoonMap.get (forlEnd r o g).blocks k = some b) :
    HoonMap.get g.blocks k = some b ∨ (g.bo ≤ k ∧ k < g.bo + 3) := by
  cases hd : g.drop
  · rw [forlEnd_blocks hd] at h
    rcases forlBlocks_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, -, h⟩
    all_goals first | exact Or.inl h | exact Or.inr (by omega)
  · rw [forlEnd_blocks_drop hd] at h; exact Or.inl h

/-- The same state as the two registers and the three `+emit`s. -/
theorem forlEnd_emitted (r o : Nat) (g : Gen Map) :
    forlEnd r o g = ((({ g with re := g.re + 2 } : Gen Map).emitted (forlJoin r o)).emitted
      (forlSide 0 g.re g.bo)).emitted (forlSide 1 (g.re + 1) g.bo) := by
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  cases drop <;> rfl

/-- The three `+emit`s of `+forl`, from the state after its registers to `forlEnd`, for the step
lemmas stated over an `+emit`. -/
theorem forl_steps (r o : Nat) (g : Gen Map) : ∃ g3 g4 : Gen Map,
    (emit (forlJoin r o) : CM Map Nat) { g with re := g.re + 2 } = some (g.bo, g3) ∧
    (emit (forlSide 0 g.re g.bo) : CM Map Nat) g3 = some (g.bo + 1, g4) ∧
    (emit (forlSide 1 (g.re + 1) g.bo) : CM Map Nat) g4 = some (g.bo + 2, forlEnd r o g) :=
  ⟨_, _, emit_apply _ _, emit_apply _ _, by rw [forlEnd_emitted]; exact emit_apply _ _⟩

end Comp
end SkaModel
end Formalization

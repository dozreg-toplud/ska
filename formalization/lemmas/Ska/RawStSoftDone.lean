import lemmas.Ska.RawStFin

/-!
# `+soft-done` along `RG`: the rank of a batch of re-pointed blocks (track O14)

`+soft-emit` (`softEmit`) puts blocks at labels that OLD blocks already jump to: the entry's `head`
and `last` (bare hops at `+soft-bond`), the call block `plain` (`%call`, `%mean`) and the epilogue
(`%mean`), each re-pointed into fresh blocks that end at old labels.  No single step keeps a rank:
the fresh blocks must rank between their old exits and the re-pointed block.

**`rg_batch`**: a state `g1` reached from `g0` (with `RG` and a rank `ρ0`) where every old block off
a set `R` is kept (`SameAt`), every block at a label of `R` was there and jumps to old labels below it
in `ρ0` or to fresh labels whose `cap` is at most its `ρ0`, and every fresh block jumps down in label
order to fresh labels of no greater `cap` or to old labels below its `cap`, has `RG` (given
`ArityOK` and `TwoNA` of `g1`).  The rank: `M ρ0 x + M - 1` at an old label, `M cap n + (n - g0.bo)` at
a fresh one, `M = g1.bo - g0.bo + 1`.  Each branch of `softEmit` gives its own `cap` (constant on
each segment of fresh blocks: the `ρ0` of its old exit, plus one).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The rank of `rg_batch`. -/
def batchRk (bo M : Nat) (ρ0 cap : Nat → Nat) (x : Nat) : Nat :=
  if x < bo then M * ρ0 x + (M - 1) else M * cap x + (x - bo)

/-- **A batch of re-pointed old blocks and fresh blocks keeps `RG`** (see the header). -/
theorem rg_batch {g0 g1 : Comp.Gen Map} {ρ0 : Nat → Nat} (cap : Nat → Nat) (R : Nat → Prop)
    (h : RG g0) (hρ : DownRk ρ0 g0.blocks) (hbo : g0.bo ≤ g1.bo) (hd : g1.drop = g0.drop)
    (hold : ∀ x, x < g0.bo → ¬ R x → SameAt x g0.blocks g1.blocks)
    (hrep : ∀ a b', R a → HoonMap.get g1.blocks a = some b' →
      (∃ b, HoonMap.get g0.blocks a = some b) ∧ ∀ j ∈ finJumps b'.fin, 1 ≤ j.there ∧
        ((g0.bo ≤ j.there ∧ j.there < g1.bo ∧ cap j.there ≤ ρ0 a) ∨ (j.there < g0.bo ∧ ρ0 j.there < ρ0 a)))
    (hnew : ∀ n b', g0.bo ≤ n → HoonMap.get g1.blocks n = some b' → n < g1.bo ∧ ∀ j ∈ finJumps b'.fin,
      1 ≤ j.there ∧ ((g0.bo ≤ j.there ∧ j.there < n ∧ cap j.there ≤ cap n) ∨ (j.there < g0.bo ∧ ρ0 j.there < cap n)))
    (har : Compiler.ArityOK g1.blocks) (htw : Compiler.TwoNA g1.blocks) : RG g1 := by
  have b1 := h.rk.1
  -- the old block at an old label off `R`
  have oldB : ∀ x b', x < g0.bo → ¬ R x → HoonMap.get g1.blocks x = some b' →
      ∃ b, HoonMap.get g0.blocks x = some b ∧ b'.fin = b.fin := fun x b' hx hR hb' => by
    cases e : HoonMap.get g0.blocks x with
    | none => rw [(hold x hx hR).2 e] at hb'; cases hb'
    | some b =>
      obtain ⟨b'', h'', -, f⟩ := (hold x hx hR).1 b e
      rw [hb'] at h''; cases h''
      exact ⟨b, rfl, f⟩
  -- every block of `g1` is below `g1.bo`, and so is every jump
  have labB : ∀ k b', HoonMap.get g1.blocks k = some b' → k < g1.bo ∧ ∀ j ∈ finJumps b'.fin, j.there < g1.bo := by
    intro k b' hk
    by_cases hk0 : k < g0.bo
    · by_cases hR : R k
      · refine ⟨Nat.lt_of_lt_of_le hk0 hbo, fun j hj => ?_⟩
        rcases ((hrep k b' hR hk).2 j hj).2 with ⟨-, l, -⟩ | ⟨l, -⟩
        · exact l
        · exact Nat.lt_of_lt_of_le l hbo
      · obtain ⟨b, hb, f⟩ := oldB k b' hk0 hR hk
        refine ⟨Nat.lt_of_lt_of_le hk0 hbo, fun j hj => ?_⟩
        rw [f] at hj
        exact Nat.lt_of_lt_of_le (h.rk.2.2 k b hb j hj) hbo
    · obtain ⟨l, J⟩ := hnew k b' (Nat.le_of_not_lt hk0) hk
      refine ⟨l, fun j hj => ?_⟩
      rcases (J j hj).2 with ⟨-, l', -⟩ | ⟨l', -⟩
      · exact Nat.lt_trans l' l
      · exact Nat.lt_of_lt_of_le l' hbo
  refine ⟨hd.trans h.drop, ⟨Nat.le_trans b1 hbo, ⟨batchRk g0.bo (g1.bo - g0.bo + 1) ρ0 cap, ?_⟩,
    fun k b' hk => (labB k b' hk).2⟩, fun k b' hk => (labB k b' hk).1, har, htw⟩
  intro k b' hk
  have hM : 1 ≤ g1.bo - g0.bo + 1 := Nat.le_add_left _ _
  generalize hMd : g1.bo - g0.bo + 1 = M at hM
  by_cases hk0 : k < g0.bo
  · by_cases hR : R k
    · obtain ⟨⟨b, hb⟩, J⟩ := hrep k b' hR hk
      refine ⟨(hρ k b hb).1, fun j hj => ⟨(J j hj).1, ?_⟩⟩
      simp only [batchRk, if_pos hk0]
      rcases (J j hj).2 with ⟨l, l', c⟩ | ⟨l, r⟩
      · rw [if_neg (Nat.not_lt.mpr l)]
        have := Nat.mul_le_mul_left M c
        omega
      · rw [if_pos l]
        have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt r)
        rw [Nat.mul_succ] at this
        omega
    · obtain ⟨b, hb, f⟩ := oldB k b' hk0 hR hk
      refine ⟨(hρ k b hb).1, fun j hj => ?_⟩
      rw [f] at hj
      obtain ⟨j1, r⟩ := (hρ k b hb).2 j hj
      refine ⟨j1, ?_⟩
      simp only [batchRk, if_pos hk0, if_pos (h.rk.2.2 k b hb j hj)]
      have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt r)
      rw [Nat.mul_succ] at this
      omega
  · obtain ⟨l, J⟩ := hnew k b' (Nat.le_of_not_lt hk0) hk
    refine ⟨Nat.le_trans b1 (Nat.le_of_not_lt hk0), fun j hj => ⟨(J j hj).1, ?_⟩⟩
    simp only [batchRk, if_neg hk0]
    rcases (J j hj).2 with ⟨l1, l2, c⟩ | ⟨l1, r⟩
    · rw [if_neg (Nat.not_lt.mpr l1)]
      have := Nat.mul_le_mul_left M c
      omega
    · rw [if_pos l1]
      have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt r)
      rw [Nat.mul_succ] at this
      omega

#check @rg_batch
#print axioms rg_batch

end Raw
end SkaModel
end Formalization

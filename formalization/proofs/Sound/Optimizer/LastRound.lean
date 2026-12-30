import proofs.Sound.Optimizer.AliasNoFold
import proofs.Sound.Optimizer.ArgsFree
import proofs.Sound.Optimizer.OptDriver

/-!
# The loop of `+optimize` returns blocks that block `0` all reaches

`AllReach bl`: every block of the map is reached from block `0`.  The loop of `+optimize` returns the output of
a round of `+optimize-once` that reports no change.  In such a round `+alias` did not fold, so every member of
`topo` is reached in its output and it has no other block (`aliasWalk_allReach`); the checked `+trim-trace-hints`
and `+remove-dead-code` keep the labels of `topo` and every end; `+remove-hops`, `+remove-useless-branching` and
`+remove-empty-middle` reported no change, so they left every end as it was.

* `allReach_of_ends`: a pass that keeps the ends, and a block at every label reached, keeps `AllReach`.
* **`optimizeOnce_allReach`**: the output of a round that reports no change has `AllReach`.
* **`optLoop_allReach`**: so has the output of the loop.

`+switch-chains`, which runs behind the loop, reads the predecessors of a block from `rev`, which lists the
blocks of `topo` only; with `AllReach` these are all the blocks.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- **Every block of the map is reached from block `0`.** -/
def AllReach (bl : Map Blob) : Prop := ∀ k, (HoonMap.get bl k).isSome → Reach bl k

/-- A pass that keeps the end of every block it keeps, and keeps a block at every label reached, keeps what is
reached. -/
theorem reach_of_ends {bl bl' : Map Blob}
    (h1 : ∀ k b', HoonMap.get bl' k = some b' → ∃ b, HoonMap.get bl k = some b ∧ b'.fin = b.fin)
    (h2 : ∀ k, Reach bl k → (HoonMap.get bl k).isSome → (HoonMap.get bl' k).isSome) {k : Nat}
    (h : Reach bl k) : Reach bl' k := by
  induction h with
  | zero => exact Reach.zero
  | @jump o b j ho hb hj ih =>
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (h2 o ho (by rw [hb]; rfl))
    obtain ⟨b0, hb0, hf⟩ := h1 o b' hb'
    rw [hb] at hb0; cases hb0
    exact Reach.jump ih hb' (by rw [hf]; exact hj)

/-- Such a pass keeps `AllReach`. -/
theorem allReach_of_ends {bl bl' : Map Blob}
    (h1 : ∀ k b', HoonMap.get bl' k = some b' → ∃ b, HoonMap.get bl k = some b ∧ b'.fin = b.fin)
    (h2 : ∀ k, Reach bl k → (HoonMap.get bl k).isSome → (HoonMap.get bl' k).isSome)
    (h : AllReach bl) : AllReach bl' := by
  intro k hk
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨b, hb, -⟩ := h1 k b' hb'
  exact reach_of_ends h1 h2 (h k (by rw [hb]; rfl))

/-- The checked `+trim-trace-hints` keeps `AllReach`. -/
theorem trimGuard_allReach {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (h : trimGuard bl topo rev = some bl') (hA : AllReach bl) : AllReach bl' := by
  rcases trimGuard_cases h with ⟨_, _, _, h'⟩ | ⟨e, -⟩
  · obtain ⟨hs, hk⟩ := trim_shape h'
    exact allReach_of_ends (fun k b' hb' => by
      obtain ⟨b, hb, -, hf⟩ := hs k b' hb'
      exact ⟨b, hb, hf⟩) (fun k _ hk' => by rw [hk]; exact hk') hA
  · subst e; exact hA

/-- `+remove-dead-code` keeps `AllReach`, on a `topo` with `TopoOK`. -/
theorem dead_allReach {bl bl' : Map Blob} {topo : List Nat} (ht : TopoOK bl topo)
    (h : removeDeadCode bl topo.reverse = some bl') (hA : AllReach bl) : AllReach bl' := by
  obtain ⟨hs, hall⟩ := dead_shape h
  exact allReach_of_ends (fun k b' hb' => by
    obtain ⟨b, hb, -, hf⟩ := hs k b' hb'
    exact ⟨b, hb, hf⟩) (fun k hr _ => hall k (List.mem_reverse.mpr (ht.2.2.2.1 k hr))) hA

/-- `+remove-hops` without a merge keeps `AllReach`, on a `topo` with `TopoOK`. -/
theorem hops_allReach {fuel : Nat} {bl : Map Blob} {rev : Map (List Nat)} {topo : List Nat} {bl' : Map Blob}
    (ht : TopoOK bl topo) (h : removeHops fuel bl rev topo = some (false, bl')) (hA : AllReach bl) :
    AllReach bl' := by
  obtain ⟨i1, i2⟩ := hops_same ht.1 h
  refine allReach_of_ends (fun k b' hb' => ?_) (fun k hr hk => ?_) hA
  · by_cases hk : k ∈ topo
    · rw [i1 k hk] at hb'; exact ⟨b', hb', rfl⟩
    · rw [i2 k hk] at hb'; cases hb'
  · rw [i1 k (ht.2.2.2.1 k hr)]; exact hk

/-- `+remove-useless-branching` without a change keeps `AllReach`. -/
theorem rub_allReach {bl bl' : Map Blob} (h : removeUselessBranching bl = some (false, bl'))
    (hA : AllReach bl) : AllReach bl' := by
  have hR := rub_blocks h
  refine allReach_of_ends (fun k b' hb' => ?_) (fun k _ hk => ?_) hA
  · cases e : HoonMap.get bl k with
    | none => rw [(hR k).1 e] at hb'; cases hb'
    | some b =>
      obtain ⟨x, hx, hb2⟩ := (hR k).2 b e
      rw [hb2] at hb'; cases hb'
      have hfin := (rvs_rubFold bl _ _ _ h rfl).2 k ((MapKeys.mem_keys bl k).mpr (by simp [e])) b x e hx
      exact ⟨b, rfl, by simp only [rubBlob]; exact hfin⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨x, -, hb2⟩ := (hR k).2 b hb
    rw [hb2]; rfl

/-- `+remove-empty-middle` without a change keeps `AllReach`. -/
theorem mid_allReach {fuel : Nat} {bl bl' : Map Blob} (h : removeEmptyMiddle fuel bl = some (false, bl'))
    (hA : AllReach bl) : AllReach bl' := by
  have hs := mid_same h
  exact allReach_of_ends (fun k b' hb' => ⟨b', by rw [← hs k]; exact hb', rfl⟩)
    (fun k _ hk => by rw [hs k]; exact hk) hA

/-- The model of `+alias` that reports no change returns blocks with `AllReach`. -/
theorem aliasM_allReach {pick : List Nat → Nat} {n : Nat} {bl : Map Blob} {topo : List Nat}
    {rev : Map (List Nat)} {bl' : Map Blob} (hT : TopoInvR bl topo rev)
    (h : aliasM pick n bl rev topo = some (false, bl')) : AllReach bl' := by
  unfold aliasM at h
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨hf, rfl⟩ := he
  obtain ⟨a1, a2⟩ := aliasWalk_allReach hT.1.1 hT.2 hg hf
  exact fun k hk => a1 k (a2 k hk)

variable {fuel : Nat} {P : Passes Map} {BInv : Map Blob → Prop}

/-- **A round of `+optimize-once` that reports no change returns blocks with `AllReach`.** -/
theorem optimizeOnce_allReach (H : DriverHyp fuel P BInv TopoInvR) {pick : List Nat → Nat}
    (ha : P.alias = aliasM pick) (ht : P.trim = trimGuard) {s s' : Straight Map} (hb : BInv s.blocks)
    (h : optimizeOnce fuel P s = some (false, s')) : AllReach s'.blocks := by
  simp only [optimizeOnce, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨topo0, ht0, ⟨tp, rv, bs⟩, hs, ⟨fa, ba⟩, hal, bt, htr, bd, hd, ⟨c1, b1⟩, h1, ⟨c2, b2⟩, h2,
    ⟨c3, b3⟩, h3, h⟩ := h
  simp only [Prod.mk.injEq, Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  obtain ⟨-, j0, i0⟩ := structLoop_keeps H KeepsB.trans fuel s.blocks topo0 _ _ hb (H.topo _ _ hb ht0) hs
  obtain ⟨-, ja, ia⟩ := H.alias _ _ _ _ _ _ j0 i0 hal
  obtain ⟨-, jt, it⟩ := H.trim _ _ _ _ ja ia htr
  obtain ⟨-, jd, idd⟩ := H.dead _ _ _ _ jt it hd
  rw [ha] at hal
  rw [ht] at htr
  have A1 : AllReach ba := aliasM_allReach i0 hal
  have A2 : AllReach bt := trimGuard_allReach htr A1
  have A3 : AllReach bd := dead_allReach it.1.1 hd A2
  have A4 : AllReach b1 := hops_allReach idd.1.1 h1 A3
  have A5 : AllReach b2 := rub_allReach h2 A4
  exact mid_allReach h3 A5

/-- **The loop of `+optimize` returns blocks with `AllReach`.** -/
theorem optLoop_allReach (H : DriverHyp fuel P BInv TopoInvR) {pick : List Nat → Nat}
    (ha : P.alias = aliasM pick) (ht : P.trim = trimGuard) : ∀ (n : Nat) (s s' : Straight Map),
    BInv s.blocks → optLoop fuel P n s = some s' → AllReach s'.blocks
  | 0, _, _, _, h => by cases h
  | n + 1, s, s', hb, h => by
    simp only [optLoop, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ch, s1⟩, h1, h⟩ := h
    cases ch
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h; exact optimizeOnce_allReach H ha ht hb h1
    · simp only [ite_true] at h
      exact optLoop_allReach H ha ht n s1 s' (optimizeOnce_keeps H hb h1).2 h

end Opt
end SkaModel
end Formalization

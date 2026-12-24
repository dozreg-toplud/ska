import lemmas.Ska.OptKidParHops

/-!
# The robust kid through `+remove-useless-branching` where it drops no jump (track O50b)

Track O50 asked of the maps the structural loop hands to `+remove-useless-branching` that no twin test there
is decided toward its second side (`RubSafe`, first form).  That is not enough (`witUnd`,
`checks/Ska/KidUndTwinWitness.lean`): an UNDECIDED twin test `X` (sides `Z`, `O`) whose second side `O` is also
reached from elsewhere.  Raw, `Z` knows the register of `X`'s test from `X`'s side and decides its own test of it,
so the join `J` below has one kept edge (from `O`) and refines there; the pass makes `X` a hop into `Z`, `Z` knows
nothing, `J` has two kept edges, and the model's `+alias` keeps the bad block on the loop's output.  Twins merge
knowledge that the levels kept apart, decided or not.

So `RubSafe` now says that the pass drops no jump of a reachable block: no reachable test has two argument-free
sides that are DIFFERENT blocks with equal blobs.  EXECUTED on the corpus: 2,184 maps handed to the pass, no such
test (`track-o50/R50.lean`); the pass changes 151 reachable tests there, all with ONE target on both sides
(`track-o50b/R50b.lean`), which become hops to it.  Such a test has no test side (`TestSide` asks the other
target to differ), so the pass is a `KSim` at `id` (`rub_ksim`; a crossing block keeps its jumps and its test
sides, `FinSim`), and the robust kids go over level by level (`kidAtR_rub`, by `KSim.kidAtR`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

section
variable {bl bl' : Map Blob} {ch : Bool}

/-- **A reachable block after**: the same parameters, its body and more, and a terminator that keeps the jumps
and the test sides (`FinSim`), when the pass drops no jump of a reachable block. -/
theorem rub_blk (h : removeUselessBranching bl = some (ch, bl'))
    (hS : ∀ P bP e, Reach bl P → HoonMap.get bl P = some bP → rubFin bl bP.fin = some e →
      ∀ j ∈ getJmps bP.fin, j ∈ getJmps e.2)
    {P : Nat} {bP : Blob} (hR : Reach bl P) (hb : HoonMap.get bl P = some bP) :
    ∃ b', HoonMap.get bl' P = some b' ∧ b'.par = bP.par ∧ (∀ p ∈ bP.body, p ∈ b'.body) ∧ FinSim b'.fin bP.fin := by
  obtain ⟨e, he, hb'⟩ := ((rub_blocks h) P).2 bP hb
  refine ⟨_, hb', rfl, fun p hp => List.mem_append_left _ hp, hS P bP e hR hb he, ?_⟩
  have hj := hS P bP e hR hb he
  rcases rubFin_cases he with rfl | ⟨z, o, nz, hz, -, -, -, h2, hf⟩
  · exact fun _ _ _ _ h => h
  · intro all s v L hT
    exfalso
    have ho : o ∈ getJmps e.2 := hj o (by
      rcases hf with ⟨s, hf, -⟩ | ⟨s, hf, -⟩ | ⟨l, r, hf, -⟩ | ⟨s, hf, -⟩ <;> rw [hf] <;> simp [getJmps])
    rw [h2] at ho
    simp only [getJmps, List.mem_singleton] at ho
    have hzo : o.there = z.there := by rw [ho]
    rcases hf with ⟨s', hf, -⟩ | ⟨s', hf, -⟩ | ⟨l, r, hf, -⟩ | ⟨s', hf, -⟩ <;> rw [hf] at hT <;>
      simp only [TestSide] at hT <;> omega

/-- A jump after is a jump before (no hypothesis: a hop the pass makes is to the first side, which passes
nothing). -/
theorem rub_jmp_back (h : removeUselessBranching bl = some (ch, bl')) {p : Nat} {b' : Blob} {j : Jmp}
    (hb : HoonMap.get bl' p = some b') (hj : j ∈ getJmps b'.fin) :
    ∃ b, HoonMap.get bl p = some b ∧ j ∈ getJmps b.fin := by
  obtain ⟨b, e, hb0, he, rfl⟩ := (rub_blocks h).back hb
  refine ⟨b, hb0, ?_⟩
  rcases rubFin_cases he with rfl | ⟨z, o, nz, hz, -, -, -, h2, hf⟩
  · exact hj
  · simp only [rubBlob, h2, getJmps, List.mem_singleton] at hj
    have hz' : j = z := by cases z; simp only at hz; rw [hj, hz]
    subst hz'
    rcases hf with ⟨s, hf, -⟩ | ⟨s, hf, -⟩ | ⟨l, r, hf, -⟩ | ⟨s, hf, -⟩ <;> rw [hf] <;> simp [getJmps]

theorem rub_reach (h : removeUselessBranching bl = some (ch, bl'))
    (hS : ∀ P bP e, Reach bl P → HoonMap.get bl P = some bP → rubFin bl bP.fin = some e →
      ∀ j ∈ getJmps bP.fin, j ∈ getJmps e.2)
    {x : Nat} (hx : Reach bl x) : Reach bl' x := by
  induction hx with
  | zero => exact Reach.zero
  | jump hR hb hj ih =>
    obtain ⟨b', hb', -, -, hf⟩ := rub_blk h hS hR hb
    exact Reach.jump ih hb' (hf.1 _ hj)

/-- **`+remove-useless-branching` at a map where it drops no jump of a reachable block is a `KSim` at `id`.** -/
theorem rub_ksim (h : removeUselessBranching bl = some (ch, bl'))
    (hS : ∀ P bP e, Reach bl P → HoonMap.get bl P = some bP → rubFin bl bP.fin = some e →
      ∀ j ∈ getJmps bP.fin, j ∈ getJmps e.2)
    (hA : Acyclic bl) : KSim bl bl' id where
  reach := fun x hx => rub_reach h hS hx
  lift := by
    intro ex' o π' hπ' hk' x hx e
    subst e
    have hp := bpath_sub (rub_sub h) hπ'
    exact ⟨π', hp, fun y hy => hy, keptPath_mono (fun _ _ _ hx => hx.1) hp hk'⟩
  edge := by
    intro P bP j hRP hbP hj
    obtain ⟨b', hb', -, -, hf⟩ := rub_blk h hS hRP hbP
    exact Or.inl ⟨rfl, b', hb', hf⟩
  back := by
    intro p' b' j' hR hb hj
    obtain ⟨b, hb0, hj0⟩ := rub_jmp_back h hb hj
    exact ⟨p', b, reach_sub (rub_sub h) hR, rfl, hb0, hj0⟩
  mov := by
    intro D bD u s hRD hbD hm
    obtain ⟨b', hb', -, hbd, -⟩ := rub_blk h hS hRD hbD
    exact ⟨b', hb', hbd _ hm⟩
  par := by
    intro J bJ hRJ _ hbJ
    obtain ⟨b', hb', hp, -, -⟩ := rub_blk h hS hRJ hbJ
    exact ⟨b', hb', hp⟩
  zero := by
    intro P bP j hRP hbP hj e
    obtain ⟨ρ, hρ⟩ := hA
    have h1 := hρ P bP j hbP hj
    rw [e] at h1
    have := hk_reach_rank hρ hRP
    omega
  noBack := by
    intro P bP j hRP hbP hj e
    obtain ⟨ρ, hρ⟩ := hA
    have h1 := hρ P bP j hbP hj
    change P = j.there at e
    rw [← e] at h1
    omega

/-- **`+remove-useless-branching` keeps a robust kid at every bad block** at a map where it drops no jump of a
reachable block, in either mode, at the level each had (`hbad`: a bad block after is one before,
`Compiler.rub_bad`). -/
theorem kidAtR_rub (hJ : TotInv bl) (h : removeUselessBranching bl = some (ch, bl'))
    (hS : ∀ P bP e, Reach bl P → HoonMap.get bl P = some bP → rubFin bl bP.fin = some e →
      ∀ j ∈ getJmps bP.fin, j ∈ getJmps e.2)
    {one : Bool} {n : Nat} (hbad : ∀ B, Reach bl' B → BadAt n bl' B → Reach bl B ∧ BadAt n bl B)
    (hK : ∀ B, Reach bl B → BadAt n bl B → ∃ k, KidAtR bl (ExN bl one cp ge k) one cp B) :
    ∀ B, Reach bl' B → BadAt n bl' B → ∃ k, KidAtR bl' (ExN bl' one cp ge k) one cp B := by
  obtain ⟨-, -, hA, -, -, -, -⟩ := totInv_iff.mp hJ
  intro B hR hb
  obtain ⟨hR0, hb0⟩ := hbad B hR hb
  obtain ⟨k, hk⟩ := hK B hR0 hb0
  exact ⟨k, (rub_ksim h hS hA).kidAtR k hR0 hk⟩

end

#check @rub_blk
#check @rub_jmp_back
#check @rub_reach
#check @rub_ksim
#check @kidAtR_rub

end Opt
end SkaModel
end Formalization

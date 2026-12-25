import proofs.Sound.Analysis.PassMeasureW
import proofs.Sound.Analysis.AnaFuel

/-!
# Passes of the pass loop in their fuel (track F, Gaps 16)

* `acc_of_no_chain`: a relation with no infinite chain is accessible at every point (by dependent choice).
* `passOn_mono`: a pass that goes on at fuel `m` goes on at every fuel above.
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **No infinite descending chain gives `Acc`**, by dependent choice. -/
theorem acc_of_no_chain {α : Type} {r : α → α → Prop} (h : ∀ f : Nat → α, ¬ ∀ k, r (f (k + 1)) (f k))
    (x : α) : Acc r x := by
  refine Classical.byContradiction fun hx => ?_
  have step : ∀ y : {y // ¬ Acc r y}, ∃ z : {z // ¬ Acc r z}, r z.1 y.1 := by
    intro y
    refine Classical.byContradiction fun hn => y.2 ⟨_, fun z hz => Classical.byContradiction fun hz' => ?_⟩
    exact hn ⟨⟨z, hz'⟩, hz⟩
  let g : Nat → {y // ¬ Acc r y} := fun k =>
    Nat.rec (motive := fun _ => {y // ¬ Acc r y}) ⟨x, hx⟩ (fun _ y => Classical.choose (step y)) k
  exact h (fun k => (g k).1) (fun k => Classical.choose_spec (step (g k)))

/-- **A pass that goes on at fuel `m` goes on at every fuel above.** -/
theorem passOn_mono {env : Env R} {memoF : Memo M} {m m' : Nat} (h : m ≤ m') {id : Ident} {index pass : Nat}
    {st st' : SkaState M R} (hp : PassOn env memoF m id index pass st st') :
    PassOn env memoF m' id index pass st st' := by
  obtain ⟨ab, members, r, h1, h2, h3, h4, h6⟩ := hp
  exact ⟨ab, members, r, h1,
    fuel_chain (f := fun k => sweep k id (Treap.silt ab) st) (fun k => sweep_fuel k id _ st) h _ h2,
    memberLoop_fuel_le env memoF h _ _ _ _ _ h3, h4, h6⟩

end Ana
end SkaModel
end Formalization

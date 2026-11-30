import lemmas.Ska.PassMeasureW
import lemmas.Ska.AnaFuel

/-!
# The pass loop returns at some fuel (track F, Gaps 16)

`passOn_wf_W` says that the passes of a component that go on are finitely
many.  Here that becomes a statement about fuel: **the pass loop returns at
some fuel whenever each of its passes does**, that is, at every state the
passes reach, the pass either stops on its own (with a continuation that
always fails it still returns: `+sweep`, the member loop, `+cull` and `+pop`
returned) or goes on with a change (`PassOn`, its `+sweep` and member loop
returned), at some fuel, and `next` stays below a bound `B`
(`passLoop_returns`).  Since dab8478 a pass can also go on with no change
(a member that `id` reaches is dirty at the end): such a quiet pass is neither,
so `passLoop_returns` asks that none is reached; that the quiet passes are
finitely many is not proved.

The argument: no infinite chain of passes (`passOn_wf_W`) gives `Acc` of the
pass relation by dependent choice (`acc_of_no_chain`); by induction on it, a
pass that stops returns at its fuel plus two (`passStep_le`), and a pass that
goes on at fuel `m` goes on at every fuel above (`passOn_mono`), so the pass
loop at `max m n' + 1` is the pass loop of the next pass at `max m n'`
(`passLoop_of_on`), which returns by the fuel monotonicity of `AnaFuel.lean`.

Left for the parts: `+sweep` and `+cull` are loops over the members and their
callee sets (each step either consumes one callee of a frame or inserts a new
member into `seen`/`live`), so a fuel of `(|members| + 1) * (K + 1) + 1`, `K`
the largest callee set, is enough; not proved here.  The member loop is
structural over its list, but each step is a `+run`, which is the whole
recursion (`fol-loop`, and `+analyze` of the callees inside it); its fuel is
the open part of `CgHalts`.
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

/-- The states that the passes of the component of `id` reach from `x`
(the pass number and the state), each pass going on at some fuel. -/
inductive PassReach (env : Env R) (memoF : Memo M) (id : Ident) (index : Nat) (x : Nat × SkaState M R) :
    Nat × SkaState M R → Prop
  | refl : PassReach env memoF id index x x
  | step {y : Nat × SkaState M R} {st' : SkaState M R} {m : Nat} :
      PassReach env memoF id index x y → PassOn env memoF m id index y.1 y.2 st' →
      PassReach env memoF id index x (y.1 + 1, st')

end Ana
end SkaModel
end Formalization

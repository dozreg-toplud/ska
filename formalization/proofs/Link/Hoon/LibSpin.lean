module

public import proofs.Link.Hoon.ListsSort
import all proofs.generated.Pill.Arm.Spin
/-!
`+spin` with a gate that is linked only ALONG THE RUN.

A lemma for `+spin` with a total gate would ask the gate's own link at every noun state.  A gate of the compiler
(`|=([e=lazy-ent gen-acc=_gen] ..)`) is linked only at the encodings of states of the model, and only where its
model returns.  `spin_loop_T` is the loop of `+spin` for such a gate: typed items, products and state, the
gate's model `gf` partial, an invariant `I` of the state carried along; where the model of the whole spin
(`spinT`) returns, the Nock returns its encoding.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

/-- `+spin` of a typed partial gate: the products in the order of the list, and the last state. -/
def spinT {α β σ : Type} (gf : α → σ → Option (β × σ)) : List α → σ → Option (List β × σ)
  | [], s => some ([], s)
  | x :: xs, s => (gf x s).bind fun r => (spinT gf xs r.2).map fun q => (r.1 :: q.1, q.2)

theorem spin_loop_T (ctx : Noun) (hc : SpinIn ctx) (cp cs cc : Noun) {α β σ : Type}
    (pn : α → Noun) (pb : β → Noun) (toN : σ → Noun) (gf : α → σ → Option (β × σ)) (I : σ → Prop)
    (hI : ∀ p s r, I s → gf p s = some r → I r.2) : ∀ (L : List α),
    (∀ p ∈ L, ∀ s r, I s → gf p s = some r →
      nock (C cp (C (C (pn p) (toN s)) cc)) cp = some (C (pb r.1) (toN r.2))) →
    ∀ (acc : List Noun) (s s' : σ) (R : List β), I s → spinT gf L s = some (R, s') →
    nock (C spin.loop (C (listN acc) (C spin.battery
        (C (C (listN (L.map pn)) (C (toN s) (C cp (C cs cc)))) ctx)))) spin.loop
      = some (C (listN (acc.reverse ++ R.map pb)) (toN s')) := by
  obtain ⟨hflop, hhomo⟩ := hc
  intro L
  induction L with
  | nil =>
    intro _ acc s s' R _ h
    simp only [spinT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    nock_open spin.loop
    simp [nock_exec, hflop, flop_gate ctx hhomo]
  | cons p L ih =>
    intro hf acc s s' R hs h
    simp only [spinT, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, h1, q, h2, rfl, rfl⟩ := h
    have hx := hf p (by simp) s r hs h1
    have hxs := ih (fun y hy => hf y (by simp [hy])) (pb r.1 :: acc) r.2 q.2 q.1 (hI p s r hs h1) (by rw [h2])
    simp only [listN_cons] at hxs
    nock_open spin.loop
    simp [nock_exec, hx, hxs]

/-- Slamming the `+spin` gate on a list, a state and a gate linked along the run. -/
theorem spin_gate_T (ctx : Noun) (hc : SpinIn ctx) (cp cs cc : Noun) {α β σ : Type}
    (pn : α → Noun) (pb : β → Noun) (toN : σ → Noun) (gf : α → σ → Option (β × σ)) (I : σ → Prop)
    (hI : ∀ p s r, I s → gf p s = some r → I r.2) (L : List α)
    (hf : ∀ p ∈ L, ∀ s r, I s → gf p s = some r →
      nock (C cp (C (C (pn p) (toN s)) cc)) cp = some (C (pb r.1) (toN r.2)))
    (s s' : σ) (R : List β) (hs : I s) (hr : spinT gf L s = some (R, s')) :
    nock (C spin.battery (C (C (listN (L.map pn)) (C (toN s) (C cp (C cs cc)))) ctx)) spin.battery
      = some (C (listN (R.map pb)) (toN s')) := by
  nock_open spin.battery
  have h := spin_loop_T ctx hc cp cs cc pn pb toN gf I hI L hf [] s s' R hs hr
  simp only [listN_nil, List.reverse_nil, List.nil_append] at h
  simp only [nock_exec, h]

end Hoon
end Formalization

end

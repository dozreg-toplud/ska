import proofs.Link.Support.SfForm
import proofs.Link.Hoon.LibSpin
import proofs.Link.Run.SpinSplit

/-!
# The mode of `gen` through `+spin` and `+spin-split` on `GenSf`

A caller that goes on after the fold (`+copy-lazy`: the gate of its `+skip` knows `mode.gen = %run`) needs the mode of
the state that the fold returns.  These instances let `link_drops_soft` find it: the fold of a gate whose model keeps the mode
keeps it.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Hoon

variable {Map : Type → Type}

theorem spinT_drop {α β : Type} (f : α → CMS Map β) (hf : ∀ p, KeepsDropS (f p)) : ∀ (L : List α) (s : GenSf Map)
    (r : List β × GenSf Map), spinT (fun p s => f p s) L s = some r → r.2.g.drop = s.g.drop
  | [], s, r, h => by simp only [spinT, Option.some.injEq] at h; subst h; rfl
  | x :: xs, s, r, h => by
    simp only [spinT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, h1, b, h2, rfl⟩ := h
    exact (spinT_drop f hf xs a.2 b h2).trans ((hf x).keeps s a h1)

instance keepsDropS_spinT {α β : Type} (f : α → CMS Map β) [hf : ∀ p, KeepsDropS (f p)] (L : List α) :
    KeepsDropS (fun s => spinT (fun p s => f p s) L s : CMS Map (List β)) :=
  ⟨fun s r h => spinT_drop f hf L s r h⟩

end Link
end Formalization

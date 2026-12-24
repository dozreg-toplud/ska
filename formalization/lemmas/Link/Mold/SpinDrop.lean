import lemmas.Link.SfForm
import lemmas.Hoon.LibSpin
import lemmas.Link.Pg.SpinSplit

/-!
# The mode of `gen` through `+spin` and `+spin-split` on `GenSf` (helper k20)

A caller that goes on after the fold (`+copy-lazy`: the gate of its `+skip` knows `mode.gen = %run`) needs the mode of
the state that the fold returns.  These instances let `l2_dropsS` find it: the fold of a gate whose model keeps the mode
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

theorem spinSplitT_drop {α β γ : Type} (f : α → CMS Map (β × γ)) (hf : ∀ p, KeepsDropS (f p)) : ∀ (L : List α)
    (s : GenSf Map) (r : (List β × List γ) × GenSf Map), spinSplitT (fun p s => f p s) L s = some r → r.2.g.drop = s.g.drop
  | [], s, r, h => by simp only [spinSplitT, Option.some.injEq] at h; subst h; rfl
  | x :: xs, s, r, h => by
    simp only [spinSplitT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, h1, b, h2, rfl⟩ := h
    exact (spinSplitT_drop f hf xs a.2 b h2).trans ((hf x).keeps s a h1)

instance keepsDropS_spinSplitT {α β γ : Type} (f : α → CMS Map (β × γ)) [hf : ∀ p, KeepsDropS (f p)] (L : List α) :
    KeepsDropS (fun s => spinSplitT (fun p s => f p s) L s : CMS Map (List β × List γ)) :=
  ⟨fun s r h => spinSplitT_drop f hf L s r h⟩

end Link
end Formalization

#print axioms Formalization.Link.spinT_drop
#print axioms Formalization.Link.spinSplitT_drop

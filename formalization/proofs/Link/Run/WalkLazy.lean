import proofs.Model.Ska.CollapseSpecSoft

/-!
# `+walk-lazy`: the model's walk as a fold, and its invariant

`+walk-lazy` (Hoon `desk/lib/nock-compilation.hoon`, `++  walk-lazy`) runs its gate `f` on the sure need, then
`%+  roll  ents.laz` with the gate on each entry, the accumulator being `gen`.  The model `walkLazyS`
(`proofs/Model/Ska/CollapseSpecSoft.lean`) is the first call and the recursion `walkEntsS`.  Here:
* `walkEntsS_foldlM`: the recursion is the `foldlM` that `roll_link` reads (the state alone);
* `walkLazyS_split`: where the walk returns, the first call returns and the fold over the entries returns;
-/

namespace Formalization
namespace Link

open SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

theorem walkEntsS_foldlM (f : Nat → Sure S → CMS Map Unit) :
    ∀ (L : List (LazyEnt S)) (s : GenSf Map),
      walkEntsS f L s = (L.foldlM (fun s e => (f e.o e.sure s).map Prod.snd) s).map (fun r => ((), r))
  | [], s => rfl
  | e :: rest, s => by
    simp only [walkEntsS, bind, StateT.bind, List.foldlM_cons]
    cases h : f e.o e.sure s with
    | none => rfl
    | some r =>
      obtain ⟨⟨⟩, s1⟩ := r
      simp only [Option.bind_some, Option.map_some]
      exact walkEntsS_foldlM f rest s1

theorem walkLazyS_split {f : Nat → Sure S → CMS Map Unit} {o : Nat} {laz : Lazy S} {s : GenSf Map}
    {r : Unit × GenSf Map} (h : walkLazyS f o laz s = some r) :
    ∃ s1, f o laz.sure s = some ((), s1) ∧
      laz.ents.foldlM (fun s e => (f e.o e.sure s).map Prod.snd) s1 = some r.2 := by
  simp only [walkLazyS, bind, StateT.bind] at h
  cases h1 : f o laz.sure s with
  | none => rw [h1] at h; cases h
  | some q =>
    obtain ⟨⟨⟩, s1⟩ := q
    rw [h1, Option.bind_some, walkEntsS_foldlM, Option.map_eq_some_iff] at h
    obtain ⟨s2, h2, rfl⟩ := h
    exact ⟨s1, rfl, h2⟩

/-- The step of the fold, as `roll_link` asks its invariant. -/
theorem walk_gf_inv {f : Nat → Sure S → CMS Map Unit} {I : GenSf Map → Prop}
    (hI : ∀ (o : Nat) (sur : Sure S) (s s' : GenSf Map), I s → f o sur s = some ((), s') → I s') :
    ∀ (p : LazyEnt S) (s s' : GenSf Map), I s → (f p.o p.sure s).map Prod.snd = some s' → I s' := by
  intro p s s' hs h
  obtain ⟨⟨⟨⟩, s2⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hI _ _ _ _ hs h2

/-- A step of the fold that returns is a call of the gate that returns. -/
theorem walk_gf_some {f : Nat → Sure S → CMS Map Unit} {p : LazyEnt S} {s s' : GenSf Map}
    (h : (f p.o p.sure s).map Prod.snd = some s') : f p.o p.sure s = some ((), s') := by
  obtain ⟨⟨⟨⟩, s2⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  exact h2

end Link
end Formalization

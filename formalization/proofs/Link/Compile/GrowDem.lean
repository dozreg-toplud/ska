import proofs.Link.Compile.Grow
import proofs.Total.DemKeep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The laws of `Grow` at the compile on demand

The binders of an arm's theorem in the form of `Grow.lean` (`R`, `E`, `B`, with the order `Le` of the model's
environments) are instantiated here for `+run` at mono `|` inside the compile of a class with the members `X`:

* `Le := CallLe` (the order of two environments of `+run`, `proofs/Total/WalkMono.lean`).
* `RDem T S X c asks c'`: the chain `DemL T S X c asks c'` of the compiles on demand (`DemBridge.lean`), with `CacheLe
  X c c'` and "no bell of `asks` has a straight in `c`" (both follow from the chain at a cache with whole classes:
  `demL_keep`; they are kept beside it so that the law `nil` holds at every cache).
* `E c := Drv.envOf T scc ml top c`.
* `BDem X E asks c' e2`: `e2` has no need of some `k` of `asks` and is above the environment of a cache `cn`
  behind `c'` without the straight of `k`.  With `e2 := Drv.envOf .. c2` this is the cache `c2` of the clause
  "asked" of `Dem.miss`: above `delKey cn k`, no straight of `k`.

So the form has the instance the closing induction needs: the laws are not empty.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

/-- Two chains of compiles on demand, one after the other. -/
theorem demL_append {T : Drv.Tab} {S : Bell → List Bell × List Bell} :
    ∀ {X : List Bell} {c : Drv.Cache} {a : List Bell} {c1 : Drv.Cache} {b : List Bell} {c' : Drv.Cache},
      DemL T S X c a c1 → DemL T S X c1 b c' → DemL T S X c (a ++ b) c'
  | _, _, _, _, _, _, DemL.nil, h2 => h2
  | _, _, _, _, _, _, DemL.cons hk hkX hs hD hs' hsure hL, h2 =>
    DemL.cons hk hkX hs hD hs' hsure (demL_append hL h2)

/-- **The cache grew from `c` to `c'` by the compiles on demand of `asks`**, seen from the class `X`. -/
def RDem (T : Drv.Tab) (S : Bell → List Bell × List Bell) (X : List Bell) (c : Drv.Cache) (asks : List Bell)
    (c' : Drv.Cache) : Prop :=
  DemL T S X c asks c' ∧ CacheLe X c c' ∧ ∀ k ∈ asks, Drv.get c.nary k = Option.none

theorem rDem_nil (T : Drv.Tab) (S : Bell → List Bell × List Bell) (X : List Bell) (c : Drv.Cache) :
    RDem T S X c [] c :=
  ⟨DemL.nil, CacheLe.refl X c, fun _ hk => nomatch hk⟩

theorem rDem_app {T : Drv.Tab} {S : Bell → List Bell × List Bell} {X : List Bell} {c c1 c' : Drv.Cache}
    {a b : List Bell} (h1 : RDem T S X c a c1) (h2 : RDem T S X c1 b c') : RDem T S X c (a ++ b) c' := by
  refine ⟨demL_append h1.1 h2.1, h1.2.1.trans h2.2.1, fun k hk => ?_⟩
  rcases List.mem_append.mp hk with ha | hb
  · exact h1.2.2 k ha
  · cases hc : Drv.get c.nary k with
    | none => rfl
    | some s =>
      have h := h1.2.1.1 k s hc
      rw [h2.2.2 k hb] at h
      cases h

/-! ## The same laws for any order of environments: `+run-shape` and `+run` at mono `&` -/

/-- The environments excluded behind `c'`, for an order `Le` and a read `need` of an environment. -/
def BGen {ε : Type} (X : List Bell) (Le : ε → ε → Prop) (E : Drv.Cache → ε) (need : ε → Bell → Option NeedOrd)
    (asks : List Bell) (c' : Drv.Cache) (e2 : ε) : Prop :=
  ∃ k ∈ asks, ∃ cn, CacheLe X c' cn ∧ Le (E (delKey cn k)) e2 ∧ need e2 k = Option.none

/-- **The laws at the compile on demand, for a transitive order under which the environment of a cache grows
with the cache.** -/
theorem growLaws_of {ε κ : Type} (f : κ → Drv.Cache) (T : Drv.Tab) (S : Bell → List Bell × List Bell)
    {X : List Bell} (Le : ε → ε → Prop) (E : Drv.Cache → ε) (need : ε → Bell → Option NeedOrd)
    (htrans : ∀ a b c, Le a b → Le b c → Le a c) (hE : ∀ c c', CacheLe X c c' → Le (E c) (E c')) :
    GrowLaws Le (fun c a c' => RDem T S X (f c) a (f c')) (fun c => E (f c))
      (fun a c' e2 => BGen X Le E need a (f c') e2) where
  nil := fun c => rDem_nil T S X (f c)
  app := fun _ _ _ _ _ h1 h2 => rDem_app h1 h2
  leE := fun _ _ _ h => hE _ _ h.2.1
  leB := fun c1 a c' e2 h hB => by
    obtain ⟨k, hk, cn, hcn, hle, -⟩ := hB
    exact htrans _ _ _ (hE _ _ ((h.2.1.trans hcn).delKey (h.2.2 k hk))) hle
  split := fun a b c' e2 hB => by
    obtain ⟨k, hk, hr⟩ := hB
    rcases List.mem_append.mp hk with ha | hb
    · exact Or.inl ⟨k, ha, hr⟩
    · exact Or.inr ⟨k, hb, hr⟩
  back := fun c1 b c' a e2 h hB => by
    obtain ⟨k, hk, cn, hcn, hr⟩ := hB
    exact ⟨k, hk, cn, h.2.1.trans hcn, hr⟩
  none := fun c e2 hB => by
    obtain ⟨k, hk, -⟩ := hB
    cases hk

end Formalization.Link

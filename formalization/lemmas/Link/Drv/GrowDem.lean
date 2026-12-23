import lemmas.Link.Drv.Grow
import lemmas.Total.DemKeep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The laws of `Grow` at the compile on demand (track DRV, run one)

The binders of an arm's theorem in the form of `Grow.lean` (`R`, `E`, `B`, with the order `Le` of the model's
environments) are instantiated here for `+run` at mono `|` inside the compile of a class with the members `X`:

* `Le := CallLe` (TOT's order of two environments of `+run`, `lemmas/Total/WalkMono.lean`); `callLe_trans`.
* `RDem T S X c asks c'`: TOT's chain `DemL T S X c asks c'` of the compiles on demand (`DemBridge.lean`), with
  `CacheLe X c c'` and "no bell of `asks` has a straight in `c`" (both follow from the chain at a cache with whole
  classes: `demL_keep`; they are kept beside it so that the law `nil` holds at every cache).
* `E c := Drv.envOf T scc ml top c`.
* `BDem X E asks c' e2`: `e2` has no need of some `k` of `asks` and is above the environment of a cache `cn`
  behind `c'` without the straight of `k`.  With `e2 := Drv.envOf .. c2` this is the cache `c2` of the clause
  "asked" of `Dem.miss`: above `delKey cn k`, no straight of `k`.
* **`growLaws_dem`**: the seven laws, for caches read through any `f : κ → Drv.Cache` (the door's cache is
  `Total.cacheOf` of the pill's).

So the form handed to track PIL has the instance the closing induction needs: the laws are not empty.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

/-- **`CallLe` is transitive.** -/
theorem callLe_trans {e1 e2 e3 : CallEnv} (h : CallLe e1 e2) (h' : CallLe e2 e3) : CallLe e1 e3 where
  need := fun b nd hb => h'.need b nd (h.need b nd hb)
  pure := h'.pure.trans h.pure
  ring := h'.ring.trans h.ring
  cod := h'.cod.trans h.cod
  konst := h'.konst.trans h.konst
  sure := fun b nd hb => (h'.sure b nd (h.need b nd hb)).trans (h.sure b nd hb)
  sof := fun m p q b nd nd' hb => (h'.sof m p q b nd nd' (h.need b nd' hb)).trans (h.sof m p q b nd nd' hb)
  sofThis := h.sofThis
  sofThis' := h'.sofThis'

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

/-- **The environments excluded behind `c'`**: no need of an ask `k`, above the environment of a later cache
without the straight of `k`. -/
def BDem (X : List Bell) (E : Drv.Cache → CallEnv) (asks : List Bell) (c' : Drv.Cache) (e2 : CallEnv) : Prop :=
  ∃ k ∈ asks, ∃ cn, CacheLe X c' cn ∧ CallLe (E (delKey cn k)) e2 ∧ e2.need k = Option.none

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

/-- **The laws of `Grow.lean` at the compile on demand**, for the environment of `+run` in the compile of the
class `X` (`scc ⊆ X`), over caches read through `f`. -/
theorem growLaws_dem {κ : Type} (f : κ → Drv.Cache) (T : Drv.Tab) (S : Bell → List Bell × List Bell)
    {X scc : List Bell} (ml top : Drv.Tbl NeedOrd) (hsub : ∀ b ∈ scc, b ∈ X) :
    GrowLaws CallLe (fun c a c' => RDem T S X (f c) a (f c')) (fun c => Drv.envOf T scc ml top (f c))
      (fun a c' e2 => BDem X (Drv.envOf T scc ml top) a (f c') e2) where
  nil := fun c => rDem_nil T S X (f c)
  app := fun _ _ _ _ _ h1 h2 => rDem_app h1 h2
  leE := fun _ _ _ h => envOf_le h.2.1 hsub
  leB := fun c1 a c' e2 h hB => by
    obtain ⟨k, hk, cn, hcn, hle, -⟩ := hB
    exact callLe_trans (envOf_le ((h.2.1.trans hcn).delKey (h.2.2 k hk)) hsub) hle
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

#print axioms Formalization.Link.callLe_trans
#print axioms Formalization.Link.demL_append
#print axioms Formalization.Link.growLaws_dem

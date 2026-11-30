import lemmas.Ska.CompGenClass

/-!
# The class `NextGC`: the leaves and `[7 p q]`

README Gaps 12.39, item 12.  `[0 a]` (`a ≥ 2`, `closedN0`) and `[1 k]`
(`closedN1`) are in the class at every `P`, and `[7 p q]` with both parts in
it is (`closedN7`: `q` at the goal, `p` at `q`'s result, `runOKGen_sevenGF`;
no goal entry re-pointed since `GrowU` keeps every old block's `fin` and an
old block hops up only below `bo`).  `nextGC_all`: the induction with these
three closures, the cons, `[3 p]`, `[4 p]` and `[5 p q]` as hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The result of `+from` is in the class's result side**: the moved needs
read the registers of the original ones at the same label. -/
theorem ca_resG_fromL {axe : Nat} {L L' : Lazy S} {g : Gen Map} (hf : fromL axe L = some L')
    (lu : Raw.LabUniq L) (cl : Clean L.sure.ned) (ecl : ∀ e ∈ entries L, Clean e.2.sure.ned)
    (sa : SureApart L) : ResG (Map := Map) L g g L' := by
  have hs := fromL_sure hf
  have E := fromL_ent axe _ _ hf
  refine ⟨Raw.lu_fromL axe L L' hf lu, clean_fromSure hs cl, fun e he => ?_, fun e he r hr hs' => ?_,
    fun e he r hr => ?_⟩
  · obtain ⟨l, h1, h2⟩ := E.mem_right he
    exact clean_fromSure (fromL_sure h1) (ecl _ h2)
  · obtain ⟨e0, he0, -, hm, -⟩ := Raw.fromEnt_back E he
    exact sa e0 he0 r (hm r hr) (Raw.fromSure_nmem_back hs hs')
  · obtain ⟨e0, he0, h1, hm, -⟩ := Raw.fromEnt_back E he
    exact Or.inl ⟨e0, he0, h1, hm r hr⟩

/-- **The result `ofSure s` is in the class's result side** when `s` is
clean. -/
theorem ca_resG_ofSure {L : Lazy S} {g0 g1 : Gen Map} {s : Sure S} (hc : Clean s.ned) :
    ResG (Map := Map) L g0 g1 (ofSure s) :=
  ⟨Raw.labUniq_ofSure s, hc, fun e he => by simp [entries_ofSure] at he,
    fun e he => by simp [entries_ofSure] at he, fun e he => by simp [entries_ofSure] at he⟩

/-- **`GrowU` re-points no goal entry**: the old block of a goal entry hops,
`GrowU` keeps its `fin`, and below `UpBelow` an old block hops up only below
`bo`, while a re-pointed one hops to a fresh label. -/
theorem ca_not_repoint {L : Lazy S} {th : Jmp} {g0 g2 : Gen Map} (G : GoalG (Map := Map) L th g0)
    (hu : UpBelow g0) (hg : GrowU g0 g2) : ∀ a ∈ (entries L).map Prod.fst, ¬ RepointG g0 g2 a := by
  intro a ha ⟨B, fin, F, o1, o2, F2, h0, h2, l1, _, _, _, _⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, hlt, B', th', hb⟩ := G.lab e he
  obtain ⟨b', hb', _, hfin⟩ := hg.keep _ _ hlt hb
  rw [h2] at hb'
  cases hb'
  have : th' = ⟨[], o1⟩ := by
    simp only at hfin
    exact (Termin.hop.inj hfin).symm
  subst this
  have := hu e.1 o1 ⟨_, ⟨[], o1⟩, hb, rfl, rfl, by omega⟩
  omega

end Comp
end SkaModel
end Formalization

import lemmas.Ska.CompGenConsF

/-!
# The cons of two leaves: the fill chain at one label, the root, the fronts

README Gaps 12.39, item 11.  At one label the ops of `[[0 a] [0 b]]` are the
copy's `Pc` (the merged needs `Ms` held by the subject to the firsts `Fs` and
the seconds `Ts`), in front of the split's `Ps` (the goal's needs `Es` for
`[x y]` from the head halves `Hs` at `x` and the tail halves `Ts'` at `y`);
`Fs` are `+from` of `Hs` at `a`, `Ts` of `Ts'` at `b`.

* `frontLG_cons00`: the chain as a front (`FrontLG` with `pureWit`).
* `goalSemD_cons00`: the chain at the root, through the two blocks.
* `frontsG_cons00`: `FrontsG` of the cons of two leaves.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The fronts of the cons of two leaves -/

theorem ch_emitted_ne (g : Gen Map) (b : Blob) {k : Nat} (hk : k ≠ g.bo) :
    HoonMap.get (g.emitted b).blocks k = HoonMap.get g.blocks k := by
  unfold Gen.emitted
  cases g.drop <;> simp [HoonMap.get_put, hk]

theorem ch_pref_uniq {g g' : Gen Map} {P P' : Nat → List Pole} (h : Pref g g' P) (h' : Pref g g' P') {k : Nat}
    {b : Blob} (hb : HoonMap.get g.blocks k = some b) : P k = P' k := by
  have e := (h.get k).symm.trans (h'.get k)
  rw [hb] at e
  simp only [Option.map_some, Option.some.injEq, preBody] at e
  have := congrArg Blob.body e
  simpa using this

theorem ch_regsIn_flatten {α : Type} {P : Nat → Prop} (f : α → List Pole) (ps : List α)
    (h : ∀ p ∈ ps, RegsIn P (f p)) : RegsIn P (ps.map f).flatten := by
  intro q hq x hx
  obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  exact h p hp q hql x hx

end Comp
end SkaModel
end Formalization

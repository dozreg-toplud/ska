import proofs.Link.Compile.LayOf
import proofs.Link.Run.LerfArm
import proofs.Link.RunShape.PureCongr

/-!
# `+lerf` at the lay that the Nock reads

`+run` calls `+lerf` with its flag `mono`, and `+lay-of` reads the shapes of the callees of `q` and `r` in
`rets.cache` (`layOfX c mono`).  The model has `layOf` at `&` and `layOfR rt` at `|`, `rt` its own table of shapes.
A call of `+lerf` that returns with the model's lay returns the same with the lay of the cache, where the cache has
the entries of `rt` at the callees of `q` and `r`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

/-- `+lerf` reads its lay at `q` and `r` only, at the place `%p`. -/
theorem lerfS_lay {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {nex : NextL S} {q r : Nomm}
    {lay lay' : Nomm → Lay → Option Lay} {g : GenSf Map} {x : Option (NextL S) × GenSf Map}
    (hq : ∀ l, lay q Lay.p = some l → lay' q Lay.p = some l) (hr : ∀ l, lay r Lay.p = some l → lay' r Lay.p = some l)
    (he : lerfS nex q r lay g = some x) : lerfS nex q r lay' g = some x := by
  obtain ⟨w, a, b, -, ha, hb, -⟩ := lerfS_cases he
  rw [← he]
  unfold lerfS
  rw [ha, hb, hq a ha, hr b hb]

/-- `+lay-of` with a table that has the entries of `f` at the callees of the formula. -/
theorem layOfR_mono_callees {f g : Bell → Option Rets} (n : Nomm) (h : ∀ b ∈ nommCallees n, ∀ v, f b = some v → g b = some v)
    (sub l : Lay) (hl : layOfR f n sub = some l) : layOfR g n sub = some l := by
  classical
  have e : layOfR f n sub = layOfR (fun b => if b ∈ nommCallees n then f b else none) n sub :=
    layOfR_callees n sub fun b hb => by simp [hb]
  rw [e] at hl
  refine layOfR_mono (fun b v hv => ?_) n sub l hl
  by_cases hb : b ∈ nommCallees n
  · exact h b hb v (by simpa [hb] using hv)
  · simp [hb] at hv

/-- **`+lerf` at `mono` `&`**. -/
theorem lerfS_layt {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {nex : NextL S} {q r : Nomm}
    {g : GenSf Map} {x : Option (NextL S) × GenSf Map} (c : CacheX) (he : lerfS nex q r layOf g = some x) :
    lerfS nex q r (layOfX c true) g = some x :=
  lerfS_lay (fun l h => by rw [layOfX_true]; exact h) (fun l h => by rw [layOfX_true]; exact h) he

/-- **`+lerf` at `mono` `|`**, from the model's table of shapes to the cache. -/
theorem lerfS_layf {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {nex : NextL S} {q r : Nomm}
    {rt : Bell → Option Rets} {g : GenSf Map} {x : Option (NextL S) × GenSf Map} (c : CacheX)
    (hc : ∀ b ∈ nommCallees q ++ nommCallees r, ∀ v, rt b = some v → retsOfC c b = some v)
    (he : lerfS nex q r (layOfR rt) g = some x) : lerfS nex q r (layOfX c false) g = some x :=
  lerfS_lay
    (fun l h => by
      rw [layOfX_false]
      exact layOfR_mono_callees q (fun b hb => hc b (List.mem_append_left _ hb)) _ l h)
    (fun l h => by
      rw [layOfX_false]
      exact layOfR_mono_callees r (fun b hb => hc b (List.mem_append_right _ hb)) _ l h) he

end Link
end Formalization

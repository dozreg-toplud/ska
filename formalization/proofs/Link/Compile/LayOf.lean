import proofs.Link.Compile.Callee
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompRets

/-!
# `+callee-rets` and `+lay-of` on the cache of the poke model

    ++  callee-rets
      |=  [b-callee=bell key=(unit *)]
      ^-  rets
      ?^  key  ~
      ~|  %rets-missing-callee
      (~(got by rets.cache.gen) b-callee)

`+lay-of` takes the flag `mono`: at `&` a direct call makes its product whole (`layOf`), at `|` it makes it of
parts along the shape its callee returns it in (`layOfR` at the shapes of `rets.cache.gen`).  `layOfX` is one
recursion with the flag, as the Hoon has it; `layOfX_true` and `layOfX_false` give the two models.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill
open Formalization.SkaModel.Raw.RawStGenCheck

/-- `rets.cache`: the fourth part of `comp-cache`. -/
theorem cacheNoun_rets (c : CacheX) : slot? 30 (Frame.cacheNoun c) = some (FinMap.toNoun Rets.toNoun c.rest.rets) := by
  simp [Frame.cacheNoun, nock_exec]

/-- The shapes of `rets.cache`, as `ShapeEnv.rets` reads them. -/
noncomputable def retsOfC (c : CacheX) (b : Bell) : Option Rets := Treap.get c.rest.rets b

/-- **`+callee-rets`** on the cache of the poke model. -/
noncomputable def calleeRetsX (c : CacheX) (b : Bell) : Option Noun → Option Rets
  | some _ => some Rets.one
  | none => Treap.get c.rest.rets b

/-- `calleeRetsX` is `calleeRets` at an environment that reads the shapes of the cache. -/
theorem calleeRetsX_eq (env : CallEnv) (c : CacheX) (h : env.rets = retsOfC c) (b : Bell) (key : Option Noun) :
    calleeRetsX c b key = calleeRets env b key := by
  cases key <;> simp [calleeRetsX, calleeRets, h, retsOfC]

/-- **`+lay-of`** with its flag `mono`. -/
noncomputable def layOfX (c : CacheX) (mono : Bool) : Nomm → Lay → Option Lay
  | Nomm.cons a b, sub => (layOfX c mono a sub).bind fun h => (layOfX c mono b sub).map fun t => Lay.cell h t
  | Nomm.n0 p, sub => some (if p = 0 then Lay.x else laySlot sub p)
  | Nomm.n1 _, _ => some Lay.w
  | Nomm.n3 _, _ => some Lay.w
  | Nomm.n4 _, _ => some Lay.w
  | Nomm.n5 _ _, _ => some Lay.w
  | Nomm.n12 _ _, _ => some Lay.w
  | Nomm.n6 _ q r, sub => (layOfX c mono q sub).bind fun a => (layOfX c mono r sub).map fun b => layJoin a b
  | Nomm.n7 p q, sub => (layOfX c mono p sub).bind fun s => layOfX c mono q s
  | Nomm.n10 a v q, sub =>
    (layOfX c mono q sub).bind fun rec => (layOfX c mono v sub).bind fun don => layEdit rec a don
  | Nomm.n11s _ q _, sub => layOfX c mono q sub
  | Nomm.n11d _ _ q _, sub => layOfX c mono q sub
  | Nomm.mean _ _ q _ _, sub => layOfX c mono q sub
  | Nomm.n2 _ _ Option.none, _ => some Lay.w
  | Nomm.n2 _ _ (some (b, none, _)), _ =>
    if mono = true then some Lay.w else (calleeRetsX c b none).map retsLay
  | Nomm.n2 _ _ (some (b, some k, _)), _ =>
    if mono = true then some Lay.w else (calleeRetsX c b (some k)).map retsLay

/-- At `mono` `&` the arm is `layOf`. -/
theorem layOfX_true (c : CacheX) : ∀ (n : Nomm) (sub : Lay), layOfX c true n sub = layOf n sub := by
  intro n
  induction n with
  | n2 p q info _ _ => intro sub; rcases info with _ | ⟨b, _ | k, s⟩ <;> simp [layOfX, layOf]
  | _ => intro sub; simp_all [layOfX, layOf]

/-- At `mono` `|` the arm is `layOfR` at the shapes of the cache. -/
theorem layOfX_false (c : CacheX) : ∀ (n : Nomm) (sub : Lay), layOfX c false n sub = layOfR (retsOfC c) n sub := by
  intro n
  induction n with
  | n2 p q info _ _ =>
    intro sub
    rcases info with _ | ⟨b, _ | k, s⟩ <;> simp [layOfX, layOfR, calleeRetsX, retsOfC, retsLay]
  | _ => intro sub; simp_all [layOfX, layOfR]

/-- `layOfR` with more shapes gives what it gave. -/
theorem layOfR_mono {f g : Bell → Option Rets} (h : ∀ b r, f b = some r → g b = some r) :
    ∀ (n : Nomm) (sub l : Lay), layOfR f n sub = some l → layOfR g n sub = some l := by
  intro n
  induction n with
  | n2 p q info _ _ =>
    intro sub l hl
    rcases info with _ | ⟨b, _ | k, s⟩
    · simpa [layOfR] using hl
    · simp only [layOfR, Option.map_eq_some_iff] at hl ⊢
      obtain ⟨r, hr, rfl⟩ := hl
      exact ⟨r, h b r hr, rfl⟩
    · simpa [layOfR] using hl
  | cons a b iha ihb =>
    intro sub l hl
    simp only [layOfR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl ⊢
    obtain ⟨u, hx, y, hy, rfl⟩ := hl
    exact ⟨u, iha _ _ hx, y, ihb _ _ hy, rfl⟩
  | n6 p q r _ ihq ihr =>
    intro sub l hl
    simp only [layOfR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl ⊢
    obtain ⟨u, hx, y, hy, rfl⟩ := hl
    exact ⟨u, ihq _ _ hx, y, ihr _ _ hy, rfl⟩
  | n7 p q ihp ihq =>
    intro sub l hl
    simp only [layOfR, Option.bind_eq_some_iff] at hl ⊢
    obtain ⟨u, hx, hy⟩ := hl
    exact ⟨u, ihp _ _ hx, ihq _ _ hy⟩
  | n10 a v q ihv ihq =>
    intro sub l hl
    simp only [layOfR, Option.bind_eq_some_iff] at hl ⊢
    obtain ⟨u, hx, y, hy, hz⟩ := hl
    exact ⟨u, ihq _ _ hx, y, ihv _ _ hy, hz⟩
  | n11s _ q _ ih => intro sub l hl; simp only [layOfR] at hl ⊢; exact ih _ _ hl
  | n11d _ p q _ _ ih => intro sub l hl; simp only [layOfR] at hl ⊢; exact ih _ _ hl
  | mean p b q _ _ _ ih => intro sub l hl; simp only [layOfR] at hl ⊢; exact ih _ _ hl
  | _ => intro sub l hl; simpa [layOfR] using hl

end Link
end Formalization

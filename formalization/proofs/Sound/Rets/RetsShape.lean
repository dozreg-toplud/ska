import proofs.Sound.Rets.RetsPlan

/-!
# The table of shapes for every bell that has code

`rets.cache` holds the bells `+rets-scc` was asked for and their callees by direct call.  The model of the driver
compiles more functions than the compiler does (the plan has every function that can be asked; the ones the
compiler did not reach are taken out afterwards), and each of them needs the shape its product is returned in.
`shapeAt .. r b` is that shape as a function of the table `r` of the state: `+rets-scc` at the SCC of `b`, run
from `r`.

* `shapeAt_of_good`: the entry of `b` in ANY table that `+rets-scc` could have left is `shapeAt .. r b`.  With
  the table `r` itself: an entry of `rets.cache` is the value (`shapeAt_of_entry`).  With the table of a later
  state: the value does not move when the cache grows (`shapeAt_grow`).  With the table handed to the driver:
  `retsAll_le_shapeAt`.
* `shapeAt_isSome`: every bell that has code has a value (the cover).
* `shapeAt_sound`: the value is true of every product of the function (P1).
-/

namespace Formalization
namespace SkaModel

open Nock Bake

section

variable {lib : Lib} {code : Bell → Option Nomm}
variable {inl : Bell → Option Nomm} {hot : Bell → Bool} {kids : Bell → List Bell} {S : Bell → List Bell}
variable {D : Bell → Prop} {rk : Bell → Nat}

/-- `shapeAt` taken apart. -/
theorem shapeAt_some {fuel : Nat} {r : RTbl} {b : Bell} {v : Rets} :
    shapeAt inl hot kids S fuel r b = some v ↔
      ∃ r', retsScc inl hot kids S fuel (S b) r = some r' ∧ rget r' b = some v := by
  unfold shapeAt
  exact Option.bind_eq_some_iff

/-- The SCC of a bell that has code, as `+rets-scc` wants it. -/
theorem KidRank.scc (hK : KidRank D kids S rk) {b : Bell} (hb : D b) : ∀ m, m ∈ S b → D m ∧ S m = S b :=
  fun m hm => ⟨(hK.cls b m hb hm).1, (hK.cls b m hb hm).2.2⟩

/-- **The cover**: every bell that has code has a shape, at a bound above its rank. -/
theorem shapeAt_isSome (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    (hinl : ∀ m, D m → ∃ nm, inl m = some nm ∧ NoEdit0 nm)
    {fuel : Nat} {r : RTbl} (hg : RetsGood inl hot D kids S r) {b : Bell} (hb : D b) (hf : rk b < fuel) :
    (shapeAt inl hot kids S fuel r b).isSome = true := by
  have hs := retsScc_isSome (hot := hot) hK hinl fuel (S b) r
    (fun m hm => ⟨(hK.cls b m hb hm).1, (hK.cls b m hb hm).2.1 ▸ hf, fun x hx => (hK.cls b m hb hm).2.2 ▸ hx⟩)
    (fun h => by rw [h] at hf; exact Nat.not_lt_zero _ hf)
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hs
  have hst := retsScc_spec hK hsub fuel (S b) r r' (hK.scc hb) hg hr'
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hst.mem b (hK.self b hb))
  exact Option.isSome_iff_exists.mpr ⟨v, shapeAt_some.mpr ⟨r', hr', hv⟩⟩

/-- **A shape and an entry of any good table are the same**: when `shapeAt .. r b` has a value, it is the entry of
`b` in every table that `+rets-scc` could have left. -/
theorem shapeAt_agree (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    {fuel : Nat} {r r2 : RTbl} (hg : RetsGood inl hot D kids S r) (hg2 : RetsGood inl hot D kids S r2)
    {b : Bell} {v w : Rets} (hv : shapeAt inl hot kids S fuel r b = some v) (hw : rget r2 b = some w) : v = w := by
  obtain ⟨r', hr', e⟩ := shapeAt_some.mp hv
  have hb : D b := hg2.dom b (by unfold RetsHas; rw [hw]; rfl)
  have hst := retsScc_spec hK hsub fuel (S b) r r' (hK.scc hb) hg hr'
  exact retsGood_agree hK hsub hst.good hg2 (rk b) b v w (Nat.le_refl _) e hw

/-- **The entry of `b` in a good table is `shapeAt .. r b`**, whatever good table `r` the shape is taken from. -/
theorem shapeAt_of_good (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    (hinl : ∀ m, D m → ∃ nm, inl m = some nm ∧ NoEdit0 nm)
    {fuel : Nat} {r r2 : RTbl} (hg : RetsGood inl hot D kids S r) (hg2 : RetsGood inl hot D kids S r2)
    {b : Bell} {w : Rets} (hw : rget r2 b = some w) (hf : rk b < fuel) :
    shapeAt inl hot kids S fuel r b = some w := by
  have hb : D b := hg2.dom b (by unfold RetsHas; rw [hw]; rfl)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (shapeAt_isSome hK hsub hinl hg hb hf)
  rw [hv, shapeAt_agree hK hsub hg hg2 hv hw]

/-- **An entry of `rets.cache` is the shape of its bell.** -/
theorem shapeAt_of_entry (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    (hinl : ∀ m, D m → ∃ nm, inl m = some nm ∧ NoEdit0 nm)
    {fuel : Nat} {r : RTbl} (hg : RetsGood inl hot D kids S r) {b : Bell} {w : Rets} (hw : rget r b = some w)
    (hf : rk b < fuel) : shapeAt inl hot kids S fuel r b = some w :=
  shapeAt_of_good hK hsub hinl hg hg hw hf

/-- **The shapes do not move when `rets.cache` changes to another good table**: a function that only the model
compiled at one poke and that a later poke compiles for real has the same shape at both. -/
theorem shapeAt_grow (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    (hinl : ∀ m, D m → ∃ nm, inl m = some nm ∧ NoEdit0 nm)
    {f1 f2 : Nat} {r r2 : RTbl} (hg : RetsGood inl hot D kids S r) (hg2 : RetsGood inl hot D kids S r2)
    {b : Bell} {v : Rets} (hb : D b) (hv : shapeAt inl hot kids S f1 r b = some v) (hf : rk b < f2) :
    shapeAt inl hot kids S f2 r2 b = some v := by
  obtain ⟨r', hr', e⟩ := shapeAt_some.mp hv
  have hst := retsScc_spec hK hsub f1 (S b) r r' (hK.scc hb) hg hr'
  exact shapeAt_of_good hK hsub hinl hg2 hst.good e hf

/-- **The table handed to the driver is below the shapes**: an entry that `+rets-scc` at a list of SCCs left is
the shape of its bell. -/
theorem retsAll_le_shapeAt (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    (hinl : ∀ m, D m → ∃ nm, inl m = some nm ∧ NoEdit0 nm)
    {f1 fuel : Nat} {l : List (List Bell)} {r ra : RTbl} (hcl : ∀ X, X ∈ l → ∀ m, m ∈ X → D m ∧ S m = X)
    (hg : RetsGood inl hot D kids S r) (ha : retsAll inl hot kids S f1 l r = some ra)
    {b : Bell} {w : Rets} (hw : rget ra b = some w) (hf : rk b < fuel) :
    shapeAt inl hot kids S fuel r b = some w :=
  shapeAt_of_good hK hsub hinl hg (retsAll_good hK hsub hcl hg ha).1 hw hf

/-- **Every shape is true of the products of its function** (P1), from a table whose entries are. -/
theorem shapeAt_sound (hc : CodeOK lib code)
    (hinl : ∀ m nm, inl m = some nm → Annot lib code (Fits m.less) m.fol nm)
    {fuel : Nat} {r : RTbl} (hs : RetsAllSound lib (rget r)) {b : Bell} {v : Rets}
    (hv : shapeAt inl hot kids S fuel r b = some v) : RetsSound lib b v := by
  obtain ⟨r', hr', e⟩ := shapeAt_some.mp hv
  exact retsScc_sound hc hinl fuel (S b) r r' hs hr' b v e

/-- The shapes as one table: `RetsAllSound` of it. -/
theorem shapeAt_allSound (hc : CodeOK lib code)
    (hinl : ∀ m nm, inl m = some nm → Annot lib code (Fits m.less) m.fol nm)
    {fuel : Nat} {r : RTbl} (hs : RetsAllSound lib (rget r)) :
    RetsAllSound lib (shapeAt inl hot kids S fuel r) :=
  fun _ _ hv => shapeAt_sound hc hinl hs hv

end

end SkaModel
end Formalization

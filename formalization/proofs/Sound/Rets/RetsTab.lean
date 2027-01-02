import proofs.Sound.Rets.RetsShape

/-!
# `+rets-scc` reads the tables at the bells it reaches

`+rets-scc` reads the inlined nomm, the driver flag, the callees and the SCC of the members and of what they
reach by direct calls, and nothing else.  A `%dire` or `%full` poke only adds functions to the code table: a
function that had code before keeps its nomm, its callees, its SCC and its driver.  So over such a poke
`+rets-scc` gives the same on the old functions.

* `RetsTabs D ..`: two readings of the tables agree at the bells of `D`.
* `retsScc_tabs`, `shapeAt_tabs`: `+rets-scc` at an SCC inside `D` is the same on both, for `D` closed under the
  callees and the SCCs.
* `RetsGood.tabs`: a table that is good for the old tables is good for the new ones, on a larger `D`.
* `shapeAt_step`: the shape of an old bell from the old table and the old tables is its shape from the new table
  and the new tables.
-/

namespace Formalization
namespace SkaModel

open Nock Bake

/-- Two readings of the tables agree at the bells of `D`. -/
structure RetsTabs (D : Bell → Prop) (inl inl' : Bell → Option Nomm) (hot hot' : Bell → Bool)
    (kids kids' S S' : Bell → List Bell) : Prop where
  inl : ∀ b, D b → inl' b = inl b
  hot : ∀ b, D b → hot' b = hot b
  kids : ∀ b, D b → kids' b = kids b
  scc : ∀ b, D b → S' b = S b

section

variable {inl inl' : Bell → Option Nomm} {hot hot' : Bell → Bool} {scc : List Bell} {ext : Bell → Option Rets}

theorem retsLoc0_tabs (h : ∀ m, m ∈ scc → hot' m = hot m) : retsLoc0 hot' scc = retsLoc0 hot scc := by
  funext b
  unfold retsLoc0
  by_cases hb : b ∈ scc
  · rw [h b hb]
  · simp [hb]

theorem retsStep_tabs (x : Bool × Loc) (m : Bell) (hi : inl' m = inl m) (hh : hot' m = hot m) :
    retsStep inl' hot' scc ext x m = retsStep inl hot scc ext x m := by
  unfold retsStep
  rw [hi, hh]

theorem retsRound_tabs (loc : Loc) (h : ∀ m, m ∈ scc → inl' m = inl m ∧ hot' m = hot m) :
    retsRound inl' hot' scc ext loc = retsRound inl hot scc ext loc :=
  rfold_congr scc (fun x m hm => retsStep_tabs x m (h m hm).1 (h m hm).2) _

theorem retsLoop_tabs (h : ∀ m, m ∈ scc → inl' m = inl m ∧ hot' m = hot m) : ∀ (fuel : Nat) (loc : Loc),
    retsLoop inl' hot' scc ext fuel loc = retsLoop inl hot scc ext fuel loc := by
  intro fuel
  induction fuel with
  | zero => intro loc; simp only [retsLoop, retsRound_tabs loc h]
  | succ fuel ih => intro loc; simp only [retsLoop, retsRound_tabs loc h, ih]

theorem retsFix_tabs (r : RTbl) (h : ∀ m, m ∈ scc → inl' m = inl m ∧ hot' m = hot m) :
    retsFix inl' hot' scc r = retsFix inl hot scc r := by
  unfold retsFix
  rw [retsLoop_tabs h, retsLoc0_tabs fun m hm => (h m hm).2]

end

section

variable {inl inl' : Bell → Option Nomm} {hot hot' : Bell → Bool} {kids kids' S S' : Bell → List Bell}
variable {D : Bell → Prop} {rk : Bell → Nat}

/-- One callee of a member, in `+rets-scc`. -/
theorem retsKid_tabs {scc : List Bell} {fuel : Nat} {c : Bell} (y : RTbl) (hS : S' c = S c)
    (ih : ∀ r, retsScc inl' hot' kids' S' fuel (S c) r = retsScc inl hot kids S fuel (S c) r) :
    (if c ∈ scc ∨ (rget y c).isSome = true then some y else retsScc inl' hot' kids' S' fuel (S' c) y) =
      (if c ∈ scc ∨ (rget y c).isSome = true then some y else retsScc inl hot kids S fuel (S c) y) := by
  rw [hS, ih y]

/-- One member, in the first roll of `+rets-scc`. -/
theorem retsMem_tabs {scc : List Bell} {fuel : Nat} {m : Bell} (x : RTbl) (hi : inl' m = inl m)
    (hk : kids' m = kids m) (hS : ∀ c, c ∈ kids m → S' c = S c)
    (ih : ∀ c, c ∈ kids m → ∀ r, retsScc inl' hot' kids' S' fuel (S c) r = retsScc inl hot kids S fuel (S c) r) :
    ((inl' m).bind fun _ =>
        (kids' m).foldlM (fun rets c =>
          if c ∈ scc ∨ (rget rets c).isSome = true then some rets
          else retsScc inl' hot' kids' S' fuel (S' c) rets) x) =
      ((inl m).bind fun _ =>
        (kids m).foldlM (fun rets c =>
          if c ∈ scc ∨ (rget rets c).isSome = true then some rets
          else retsScc inl hot kids S fuel (S c) rets) x) := by
  rw [hi, hk]
  cases inl m with
  | none => simp only [Option.bind_none]
  | some nm =>
    simp only [Option.bind_some]
    exact rfold_congr (kids m) (fun y c hc => retsKid_tabs y (hS c hc) (ih c hc)) x

/-- **`+rets-scc` at an SCC inside `D` is the same on two readings of the tables that agree on `D`.** -/
theorem retsScc_tabs (hK : KidRank D kids S rk) (hT : RetsTabs D inl inl' hot hot' kids kids' S S') :
    ∀ (fuel : Nat) (scc : List Bell) (r : RTbl), (∀ m, m ∈ scc → D m) →
      retsScc inl' hot' kids' S' fuel scc r = retsScc inl hot kids S fuel scc r := by
  intro fuel
  induction fuel with
  | zero => intro scc r _; rw [retsScc, retsScc]
  | succ fuel ih =>
    intro scc r hD
    rw [retsScc, retsScc]
    by_cases ha : (scc.all fun m => (rget r m).isSome) = true
    · rw [ite_eq_left ha, ite_eq_left ha]
    · rw [ite_eq_right ha, ite_eq_right ha]
      have h1 := rfold_congr scc (fun x m hm =>
        retsMem_tabs (scc := scc) (fuel := fuel) x (hT.inl m (hD m hm)) (hT.kids m (hD m hm))
          (fun c hc => hT.scc c (hK.kid m c (hD m hm) hc).1)
          (fun c hc y => ih (S c) y fun z hz => (hK.cls c z (hK.kid m c (hD m hm) hc).1 hz).1)) r
      rw [h1]
      have h2 : (fun r1 => retsFix inl' hot' scc r1) = fun r1 => retsFix inl hot scc r1 :=
        funext fun r1 => retsFix_tabs r1 fun m hm => ⟨hT.inl m (hD m hm), hT.hot m (hD m hm)⟩
      rw [h2]

/-- **The shape of a bell of `D` is the same on two readings of the tables that agree on `D`.** -/
theorem shapeAt_tabs (hK : KidRank D kids S rk) (hT : RetsTabs D inl inl' hot hot' kids kids' S S')
    (fuel : Nat) (r : RTbl) {b : Bell} (hb : D b) :
    shapeAt inl' hot' kids' S' fuel r b = shapeAt inl hot kids S fuel r b := by
  unfold shapeAt
  rw [hT.scc b hb, retsScc_tabs hK hT fuel (S b) r fun m hm => (hK.cls b m hb hm).1]

/-- **A table that is good for the old tables is good for the new ones**, whose bells with code are `D'`. -/
theorem RetsGood.tabs (hT : RetsTabs D inl inl' hot hot' kids kids' S S') {D' : Bell → Prop}
    (hDD : ∀ b, D b → D' b) (hcls : ∀ b m, D b → m ∈ S b → D m) {r : RTbl}
    (hg : RetsGood inl hot D kids S r) : RetsGood inl' hot' D' kids' S' r where
  dom := fun b hb => hDD b (hg.dom b hb)
  whole := fun b hb m hm => hg.whole b hb m (hT.scc b (hg.dom b hb) ▸ hm)
  closed := fun b hb c hc => hg.closed b hb c (hT.kids b (hg.dom b hb) ▸ hc)
  fixed := fun b v hv => by
    have hb : D b := hg.dom b (by unfold RetsHas; rw [hv]; rfl)
    obtain ⟨loc, hl, e⟩ := hg.fixed b v hv
    refine ⟨loc, ?_, e⟩
    rw [hT.scc b hb, retsLoop_tabs (fun m hm => ⟨hT.inl m (hcls b m hb hm), hT.hot m (hcls b m hb hm)⟩),
      retsLoc0_tabs (fun m hm => hT.hot m (hcls b m hb hm))]
    exact hl

/-- **The invariant of `rets.cache` over a poke that only adds code**: P1 does not read the tables, and
`nary.cache` is the same. -/
theorem RetsInv.tabs {lib : Lib} {nary : Bell → Prop} (hT : RetsTabs D inl inl' hot hot' kids kids' S S')
    {D' : Bell → Prop} (hDD : ∀ b, D b → D' b) (hcls : ∀ b m, D b → m ∈ S b → D m) {r : RTbl}
    (h : RetsInv lib inl hot D kids S nary r) : RetsInv lib inl' hot' D' kids' S' nary r :=
  ⟨h.good.tabs hT hDD hcls, h.sound, h.nary⟩

/-- **The shapes over a poke that only adds code**: the shape of an old bell, taken from the old table on the
old tables, is its shape taken from the new table on the new tables.  `hK'` and `hsub'`, `hinl'` are the facts
of the new tables; `hg2` says that the new `rets.cache` is good for them. -/
theorem shapeAt_step (hK : KidRank D kids S rk) (hT : RetsTabs D inl inl' hot hot' kids kids' S S')
    {D' : Bell → Prop} {rk' : Bell → Nat} (hDD : ∀ b, D b → D' b)
    (hK' : KidRank D' kids' S' rk')
    (hsub' : ∀ m nm, inl' m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids' m)
    (hinl' : ∀ m, D' m → ∃ nm, inl' m = some nm ∧ NoEdit0 nm)
    {f1 f2 : Nat} {r r2 : RTbl} (hg : RetsGood inl hot D kids S r) (hg2 : RetsGood inl' hot' D' kids' S' r2)
    {b : Bell} {v : Rets} (hb : D b) (hv : shapeAt inl hot kids S f1 r b = some v) (hf : rk' b < f2) :
    shapeAt inl' hot' kids' S' f2 r2 b = some v := by
  have hg' : RetsGood inl' hot' D' kids' S' r :=
    hg.tabs hT hDD (fun b m hb hm => (hK.cls b m hb hm).1)
  rw [← shapeAt_tabs hK hT f1 r hb] at hv
  exact shapeAt_grow hK' hsub' hinl' hg' hg2 (hDD b hb) hv hf

end

end SkaModel
end Formalization

import lemmas.Ska.TotInvFinCoerce
import lemmas.Ska.TotInvSoftDone
import lemmas.Ska.BakeNeed

/-!
# `DefUniq` at the `FinState` (track O46)

The last steps of `FinState` past `du_coerced` (`TotInvFinCoerce.lean`): `+soft-done` and the baked
immediates.

* **`DAx.bakedImm`**: `+add-ops` of the immediates `(bake n).2` counts the need's registers out but
  those of the residual need `(bake n).1`, when `bake` meets `BakeRegs` (each baked register and each
  register of the residual is a register of the need, at most as often in all;
  `bakeRegs_bakeNeed`, `BakeNeed.lean`: `+bake-need` meets it at every sock).
* **`du_bakedImm`**: `DefUniq` after the immediates from the potential of the need's registers.
* **`SoftDoneCnt`**: `+soft-done` counts the req potential out at the state the finish hands it
  (`softEmit`'s count from an entry's req registers to none; a theorem from the named per-entry facts
  `SoftCntSt`: `softDoneCnt_of`, `Ska/RawInvSoftEmit.lean`, track O47).
* **`du_finState`**: `DefUniq` at the `FinState` from `SoftDoneCnt` and `BakeRegs`: `du_coerced`
  (`TotInvFinCoerce.lean`), then `SoftDoneCnt`, then `du_bakedImm`.
-/

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-! ## The baked immediates -/

theorem defsOf_immL : ∀ l : List (Nat × Noun), defsOf (l.map fun (r, v) => Pole.imm v r) = l.map Prod.fst
  | [] => rfl
  | (r, v) :: l => by
    simp only [List.map_cons, defsOf, List.filterMap_cons, aliasDst]; exact congrArg _ (defsOf_immL l)

/-- **The baked immediates at a measure**: `+add-ops` of `(bake n).2` from the need's registers to
those of the residual need `(bake n).1` (track K1b; before, to none), when `bake` meets `BakeRegs`. -/
theorem DAx.bakedImm {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    {bake : Need → Need × List (Nat × Noun)} (hB : BakeRegs bake) (n : Need) (o : Nat) :
    kurT id (fun _ => True) (fun _ => True) (flattenNeed n)
      (Comp.addOps o ((bake n).2.map fun (r, v) => Pole.imm v r) : CM Map Unit) (fun _ _ => True)
      (fun _ => flattenNeed (bake n).1) D :=
  Dx.addOps o _ _ _ fun y => by rw [defsOf_immL]; exact hB n y

/-- **`DefUniq` after the baked immediates** from the potential of the need's registers at most one. -/
theorem du_bakedImm [MapKeys Map] {bake : Need → Need × List (Nat × Noun)} (hB : BakeRegs bake) {n : Need} {o : Nat}
    {g g' : Comp.Gen Map} (hg : GXD defD g (flattenNeed n))
    (e : (addOps o ((bake n).2.map fun (r, v) => Pole.imm v r) : CM Map Unit) g = some ((), g')) :
    DefUniq g'.blocks :=
  (du_of_kurT (dAx_defD.bakedImm hB n o) trivial e (X := fun _ => []) hg).1

/-! ## `DefUniq` at the `FinState` -/

/-- **`+soft-done` counts the req potential out** at the state the finish hands it (track O46): from the
potential of `reqPot` and any registers `R` at most one, to that of `R` (track K1: at every `R`, so that
`KeyDefFree` rides along on the keys of `cond`, `keyDefFree_finState`): `softEmit`'s count from its entry's req registers to none (`softCutsM`, `softConsM`,
`softFlag`, `softEmitMean`, `softFreeF`).  Track O47: `softDoneCnt_of` (`Ska/RawInvSoftEmit.lean`)
proves it from `SoftCntSt` and `tapS` listing the map's entries once. -/
def SoftDoneCnt [MapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (tapS : Map SoftCall → List (Nat × SoftCall)) (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ (nex : NextL S) (g1 : GenSf Map) (nedFinal : Need) (g2 : Comp.Gen Map) (g3 : GenSf Map) (g3' : Comp.Gen Map),
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some ((), g3) →
    softDone softEmit tapS g3 = some g3' →
    ∀ R : List Nat, GXD defD g3.g (reqPot g3.soft ++ R) → GXD defD g3' R

/-- **`DefUniq` at the `FinState`** from the count of `+soft-done` and `BakeRegs` of the `bake`. -/
theorem du_finState [MapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {g4 : Comp.Gen Map}
    (hS : SoftDoneCnt (S := S) env snd tapS nm ord less) (hB : BakeRegs bake)
    (hF : FinState (S := S) env snd tapS nm ord less bake g4) : DefUniq g4.blocks := by
  obtain ⟨nex, g1, nedFinal, g2, g3, g3', h1, h2, h3, h4, h5⟩ := hF
  exact du_bakedImm hB (hS nex g1 nedFinal g2 g3 g3' h1 h2 h3 h4 _ (du_coerced (dFam_blind fun _ _ => rfl)
    (fun _ => dAx_defD) (fun _ => kuSteps_defD) (K := fun _ => false) gxd_gen0 env snd nm ord less h1 h2 h3)) h5

#check @defsOf_immL
#check @DAx.bakedImm
#check @du_bakedImm
#print axioms du_bakedImm
#check @SoftDoneCnt
#check @du_finState
#print axioms du_finState

end Raw
end SkaModel
end Formalization

import lemmas.Ska.TotInvSoftReq
import lemmas.Ska.RawInvCLKUFin
import lemmas.Ska.RawInvSoftPot

/-!
# `DefUniq` up to `+soft-done` (track O45)

The state of `FinState` after the run, `+need-ord-alloc-regs` and `+coerce-lazy` (the state
`+soft-done` reads): its blocks define each register at most once, below `re`, and none of the
input need's registers (`du_coerced`).  The count at `defD` from `du_runLCS2`'s end (the tree's
registers `sarR` undefined) through `kus_needOrdAllocRegs` (fresh registers) and
`kurs_coerceLazyLS` (the tree's registers defined or asked, none counted out).

Track O46: the count runs at the req potential (`reqPot`, `RawInvSoftPot.lean`: `+soft-ask` moves the
asked need's registers from the count into the soft map), so the state `+soft-done` reads has the
req registers undefined, each listed once, apart from the input need's (`du_coerced`, the potential
at most one).  Left for `DefUniq` at the `FinState`: the count of `+soft-done` from `reqPot` to none,
then the baked immediates (`du_bakedImm`, `TotInvFinDone.lean`).
-/

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **The potential at the state `+soft-done` reads** (the first three steps of `FinState`; track O45,
the req potential since track O46): the run, `+need-ord-alloc-regs` and `+coerce-lazy` define each
register at most once and below `re`, and none of the req registers of the soft map (`reqPot`) or of
the input need's, each listed once in all.  (`du_of_gxd` gives O45's three facts from it.)  Track K1:
at every family of measures `Df` (`DFam`, `kurs_run`) from the potential at `gen0`; `defD` is the
constant family (`dFam_blind`, `gxd_gen0`), `keyDK` the family of `KeyDefFree`. -/
theorem du_coerced [MapKeys Map] {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df)
    (Dx : ∀ K, DAx (Map := Map) (Df K)) (St : ∀ K, KUSteps S Map (Df K)) {K : Nat → Bool}
    (h0 : GXD (Df K) (gen0 : Comp.Gen Map) [])
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd)
    (less : Cape) {nex : NextL S} {g1 : GenSf Map} {nedFinal : Need} {g2 : Comp.Gen Map} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2))
    (h3 : coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some ((), g3)) :
    GXD (Df K) g3.g (reqPot g3.soft ++ flattenNeed nedFinal) := by
  have Ki : KUStepsIS S Map (fun _ => True) reqPot := kuStepsIS_true softPot_req
  have G1 : GXD (Df K) g1.g (reqPot g1.soft ++ sarR nex.laz) :=
    gxd_of_kurT (kurs_run Fm Dx St (fun K => kuStepsS (Dx K)) (gFam_const _) (KUStepsIS.toG Ki kuForkI_true) env snd K nm
      Option.none [] () [] CGoalL.done [] goalJ_done) trivial h1 (by
        show GXD (Df K) gen0 (reqPot (HoonMap.empty : Map SoftCall) ++ [])
        simp only [reqPot, mapPot_empty, List.append_nil]; exact h0)
  have G2 : GXD (Df K) g2 ([] ++ (flattenNeed nedFinal ++ (reqPot g1.soft ++ sarR nex.laz))) :=
    gxd_of_kurT (kur_frame (kus_needOrdAllocRegs (Dx K) ord) (reqPot g1.soft ++ sarR nex.laz)
      (F := fun _ => True) (fun _ _ _ _ => trivial)) ⟨trivial, trivial⟩ h2 (by
        show GXD (Df K) g1.g ([] ++ ([] ++ (reqPot g1.soft ++ sarR nex.laz))); simpa using G1)
  exact gxd_of_kurT (kurs_frameC (kurs_coerceLazyLS Ki (Dx K) nedFinal less nex.th.there nex.laz)
    (X := flattenNeed nedFinal) (ri' := flattenNeed nedFinal ++ sarR nex.laz) fun y => by
      simp only [List.count_append]; omega) (s := ⟨g2, g1.soft⟩) trivial h3
    (gxd_sub G2 fun y => by simp only [softX, List.count_append, List.count_nil]; omega)

#check @du_coerced
#print axioms du_coerced

end Raw
end SkaModel
end Formalization

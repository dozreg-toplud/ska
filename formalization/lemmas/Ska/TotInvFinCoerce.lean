import lemmas.Ska.TotInvSoftReq
import lemmas.Ska.RawInvCLKUFin

/-!
# `DefUniq` up to `+soft-done` (track O45)

The state of `FinState` after the run, `+need-ord-alloc-regs` and `+coerce-lazy` (the state
`+soft-done` reads): its blocks define each register at most once, below `re`, and none of the
input need's registers (`du_coerced`).  The count at `defD` from `du_runLCS2`'s end (the tree's
registers `sarR` undefined) through `kus_needOrdAllocRegs` (fresh registers) and
`kurs_coerceLazyLS` (the tree's registers defined or asked, none counted out).

Left for `DefUniq` at the `FinState`: `+soft-done`'s merges define the req registers, which the
count dropped at `+soft-ask` (the potential of O41 3.2), and the baked immediates define registers
of `bake`'s list (a parameter; they are undefined here when they are registers of `nedFinal`).
-/

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **`DefUniq` at the state `+soft-done` reads** (the first three steps of `FinState`): the run,
`+need-ord-alloc-regs` and `+coerce-lazy` define each register at most once and below `re`, and not
the input need's registers. -/
theorem du_coerced [MapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd)
    (less : Cape) {nex : NextL S} {g1 : GenSf Map} {nedFinal : Need} {g2 : Comp.Gen Map} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2))
    (h3 : coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some ((), g3)) :
    DefUniq g3.g.blocks ∧ (∀ y, Defd g3.g.blocks y → y < g3.g.re) ∧
      ∀ y ∈ flattenNeed nedFinal, ¬ Defd g3.g.blocks y := by
  obtain ⟨l1, -, c1, -, -⟩ := kurs_run dAx_defD kuSteps_defD (kuStepsS dAx_defD) kuStepsIS_true env snd nm
    Option.none CGoalL.done [] goalJ_done _ nex g1 trivial h1
  have G1 : GXD defD g1.g (sarR nex.laz) := gxd_of_count gxd_gen0 l1 c1
  obtain ⟨l2, -, c2, -, -⟩ := kur_frame (kus_needOrdAllocRegs (dAx_defD (Map := Map)) ord) (sarR nex.laz)
    (F := fun _ => True) (fun _ _ _ _ => trivial) g1.g nedFinal g2 ⟨trivial, trivial⟩ h2
  have G2 : GXD defD g2 (flattenNeed nedFinal ++ sarR nex.laz) :=
    gxd_of_count (ri := [] ++ sarR nex.laz) G1 l2 c2
  exact du_of_kurT (kurs_frameC (kurs_coerceLazyLS kuStepsIS_true dAx_defD nedFinal less nex.th.there nex.laz)
    (X := flattenNeed nedFinal) fun y => by simp only [List.count_append]; omega) (s := ⟨g2, g1.soft⟩) trivial h3 G2

#check @du_coerced
#print axioms du_coerced

end Raw
end SkaModel
end Formalization

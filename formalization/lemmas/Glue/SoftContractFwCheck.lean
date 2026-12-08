import lemmas.Glue.SoftContractFw
import lemmas.Glue.SoftContractPessCheck

/-!
# S4's model witness under the new contract (track S5)

The pessimized finish of `[0 6]` (`pesS` of `Glue/SoftContractPessCheck.lean`, the model's
`finishLFCR .. (some (bellS, [~ this]))`) has the need `[~ this]` and the five blocks of
`bellContractAt_fall` (`#guard`ed below; S4 guarded the need and blocks `0`, `2`).  So it fails the
old contract (`pesS_not_contract`, S4) and MEETS the new one (`pesS_contractAt`): the defect S4
found is the framework's fuel accounting, and `BellContractAt` repairs it on this code.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Glue

/-- **The pessimized finish of `[0 6]` meets `BellContractAt`**, and not `BellContract`, given its
shape (the `#guard`s below) and that the needs know `bellS` by subject. -/
theorem pesS_contractAt {lib : Lib} {N : Needs} {c : Straight FM} {nd : NeedOrd} (hn : c.need = npS)
    (h0 : HoonMap.get c.blocks 0 = some ⟨[], [], Termin.clq 0 ⟨[], 4⟩ ⟨[], 2⟩⟩)
    (h1 : HoonMap.get c.blocks 1 = some ⟨[], [Pole.mov 2 1], Termin.don 1⟩)
    (h2 : HoonMap.get c.blocks 2 = some ⟨[], [Pole.imm (A 0) 3, Pole.con 3 0 4], Termin.jsp bellS 4⟩)
    (h3 : HoonMap.get c.blocks 3 = some ⟨[], [Pole.mov 6 2], Termin.hop ⟨[], 1⟩⟩)
    (h4 : HoonMap.get c.blocks 4 = some ⟨[], [Pole.hed 0 6, Pole.tal 0 5], Termin.hop ⟨[], 3⟩⟩)
    (hN : N bellS true = some nd) :
    BellContractAt lib N bellS false c ∧ ¬ BellContract lib N bellS false c :=
  ⟨bellContractAt_fall rfl rfl hn h0 h1 h2 h3 h4 hN, pesS_not_contract hn h0 h2⟩

-- the three blocks of the cell side (S4's guard has the need and blocks `0`, `2`)
#guard pesS.map (fun c =>
  HoonMap.get c.blocks 1 == some ⟨[], [Pole.mov 2 1], Termin.don 1⟩ &&
  HoonMap.get c.blocks 3 == some ⟨[], [Pole.mov 6 2], Termin.hop ⟨[], 1⟩⟩ &&
  HoonMap.get c.blocks 4 == some ⟨[], [Pole.hed 0 6, Pole.tal 0 5], Termin.hop ⟨[], 3⟩⟩) == some true

#check @pesS_contractAt
#print axioms pesS_contractAt

end Comp
end SkaModel
end Formalization

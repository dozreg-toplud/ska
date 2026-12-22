import lemmas.Total.InstanceXFuel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `lemmas/Total/InstanceXFuel.lean` (track TOT, run sixteen): the statements and their axioms. -/

open Formalization.SkaModel.Total

#check @scanArmX_fuel
#check @sccArmF_fuel
#check @sccX_fuel
#check @unaryArmX_fuel
#check @pokeS_full_congr
#check @fullPoke_fuelX

#print axioms scanArmX_fuel
#print axioms sccArmF_fuel
#print axioms sccX_fuel
#print axioms unaryArmX_fuel
#print axioms pokeS_full_congr
#print axioms fullPoke_fuelX

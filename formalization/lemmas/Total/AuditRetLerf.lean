import lemmas.Total.RetLerf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axioms of `lemmas/Total/RetLerf.lean` (track TOT, run seven), and the statements owed. -/

open Formalization.SkaModel.Total

#print axioms layOf_some
#print axioms allocRegsLax_ret
#print axioms wantEnts_some
#print axioms lazySoftOk_ret
#print axioms lerfGateS_ret
#print axioms walkEntsLerf_sharp
#print axioms lerfOK
#print Axis10
#check @layOf_some
#check @allocRegsLax_ret
#check @wantEnts_some
#check @lazySoftOk_ret
#check @lerfGateS_ret
#check @walkEntsLerf_sharp
#check @lerfOK
#print LerfOK

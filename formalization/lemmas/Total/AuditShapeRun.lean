import lemmas.Total.ShapeRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Audit of `lemmas/Total/ShapeRun.lean` (track TOT, run twelve) -/

open Formalization.SkaModel.Total

#check @LazeOK
#check @ShOK
#check @lazeSplit_ret
#check @lazeInto_ret
#check @lazeFrom_ret
#check @lazeCopy_ret
#check @lazeSect_ret
#check @lazePast_ret
#check @lazePastIf_ret
#check @lazeLerf_ret
#check @copy_node
#check @runShape_ret
#check @runShape_done
#check @lazeCollapseT_ret
#check @lazeMay_ret
#check @bakeNeedOrd_ret
#check @sweepRes_ret
#check @memberSweep_ret
#check @SndD
#check @CalledS
#check @MeanOK
#check @soundFar_some
#check @shOK_of
#check @memberSweep_ret'

#print axioms lazeSplit_ret
#print axioms lazeInto_ret
#print axioms lazeFrom_ret
#print axioms lazeCopy_ret
#print axioms lazeSect_ret
#print axioms lazePast_ret
#print axioms lazePastIf_ret
#print axioms lazeLerf_ret
#print axioms softTest_some
#print axioms sixShape_ret
#print axioms runShape_ret
#print axioms runShape_done
#print axioms sweepRes_ret
#print axioms memberSweep_ret
#print axioms soundFar_some
#print axioms shOK_of
#print axioms memberSweep_ret'

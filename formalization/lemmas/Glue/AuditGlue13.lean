import lemmas.Glue.Assemble13
import lemmas.Glue.NskProxy
import lemmas.Compiler.CompSccLoopSoftLoop
import lemmas.Compiler.CompRunShapeTen
import lemmas.Ska.CompGenConsG
import lemmas.Ska.CompGenConsJ
import lemmas.Ska.CompHintTenEx
import lemmas.Ska.PassGrow
import lemmas.Ska.AnnotSDet

/-!
# Audit of the thirteenth pass (track G)

The assembly `gap13` and its records (`Glue/Assemble13.lean`), and the names
of other tracks that the LEDGER's thirteenth pass cites from digest [306] to
[315] (those in the tree at e4345c23).  A separate file from `AuditGlue.lean`
so that neither exceeds the 3500M cap of a single target.
-/

namespace Formalization

-- thirteenth pass, track G: THE ASSEMBLY
#check @SkaModel.Glue.Route13
#check @SkaModel.Glue.PokeLeaves13
#check @SkaModel.Glue.CompLeaves13
#check @SkaModel.Glue.ClassLeaves13
#check @SkaModel.Glue.HaltLeaves13
#check @SkaModel.Glue.FormatLeaves13
#check @Compiler.PokeOther13
#check @SkaModel.Glue.PlainCallsM
#check @SkaModel.Glue.PlainCallsN
#print axioms SkaModel.Glue.gap13
#print axioms SkaModel.Glue.compHyp13
#print axioms SkaModel.Glue.classLeaves_or
#print axioms SkaModel.Glue.classLeaves_fragX
#print axioms Compiler.pokeModel_of_fullOther
#print axioms Compiler.monoLinkGood6_of_rest5
#print axioms Compiler.pokeModel_fullReachP6G
#print axioms Compiler.unaryFinish_of_rest5

-- thirteenth pass, track G: toward `NskEndC`
#check @SkaModel.Glue.SDW
#check @SkaModel.Glue.SDWEndC

-- other tracks, digest [306] to [315], in the tree at e4345c23
#check @Compiler.GateRest5
#check @Compiler.cu_gate_dir_sccDS
#check @Compiler.csi_gate_ranked_soft
#check @Compiler.sccsLeafAt_of_tarjan
#check @Compiler.optimize_total_finishLFX
#check @SkaModel.AnnotSF.inlAnnot_of_inv
#check @Tarjan.tarjanM_spec
#check @SkaModel.Comp.finishLUC_contractGD
#check @SkaModel.AnnotSF.sffOn_of_detK

end Formalization

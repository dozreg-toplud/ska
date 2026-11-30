import lemmas.Ska.BakeHalt
import lemmas.Ska.BakeHaltNorm
import lemmas.Ska.BakeTotal

/-! Axioms of the track Q `BakeEnds` files (`Ska/BakeHalt.lean`, `Ska/BakeHaltNorm.lean`, `Ska/BakeTotal.lean`, README Gaps 31). -/

open Formalization.SkaModel

#print axioms Bake.kapX_sub
#print axioms Bake.kapXS_lt
#print axioms Bake.rebakeG_kapX
#print axioms Bake.bakeLoop_halts_of_drop
#print axioms Bake.bakeLoop_halts
#print axioms Bake.put_drop
#print axioms Bake.touchFold_drop
#print axioms Bake.bakeStep_drop
#print axioms PokeM.bakeEnds_of_halts
#print axioms PokeM.bakeHalts_of_ends
#print axioms PokeM.bakeEnds_mono

-- no tie: the normal floor (`Ska/BakeHaltNorm.lean`, Gaps 31.7)
#print axioms Bake.touchStep_nInv
#print axioms Bake.touchStep_noTie
#print axioms Bake.bakeStep_nInv
#print axioms Bake.bakeStep_drop_of_W
#print axioms Bake.bakeLoop_halts_of_dropsAt
#print axioms PokeM.bakeHalts_of_drops
#print axioms PokeM.bakeEnds_of_drops
#print axioms Bake.touchStep_old_fits

-- the measure from the facts of the analysis (`Ska/BakeTotal.lean`, Gaps 31.7)
#print axioms Bake.knowGo_nf_some
#print axioms Bake.knowGo_tp
#print axioms Bake.newFold_some
#print axioms Bake.touchFold_some
#print axioms Bake.bakeDropsAt_of
#print axioms PokeM.bakeDrops_of_ok

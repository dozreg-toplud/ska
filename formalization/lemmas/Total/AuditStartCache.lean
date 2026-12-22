import lemmas.Total.StartCache

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `StartCache.lean` (track TOT, run twenty-one, task 3): FIN's `CacheOK` of the cache at the start of a
poke. -/

open Formalization.SkaModel.Total

#print InvXS
#check @cacheOK_of
#check @stepKeepsS
#check @reachI_invS
#check @startCacheOK
#check @startNaryOK

#print axioms cacheOK_of
#print axioms demandRun_cacheOK
#print axioms demandScc_cacheOK
#print axioms stepKeepsS
#print axioms direKeepsS
#print axioms fullKeepsS
#print axioms fastKeepsS
#print axioms pokeKeepsSI
#print axioms reachI_invS
#print axioms startCacheOK
#print axioms startNaryOK

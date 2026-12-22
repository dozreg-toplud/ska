import lemmas.Total.InterpKeeps

/-! Audit of `lemmas/Total/InterpKeeps.lean` (track TOT, run twenty): the statements and their axioms. -/

open Formalization.SkaModel

#print PokeKeeps
#print OracleKeeps
#check @interp_keeps
#check @evalMookLoop_keeps
#check @evalTop_keeps
#check @evalMook_keeps
#check @reachI_keeps

#print axioms interp_keeps
#print axioms evalMookLoop_keeps
#print axioms evalTop_keeps
#print axioms evalMook_keeps
#print axioms reachI_keeps

import lemmas.Total.TermKerf
import lemmas.Total.TermHop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Axiom audit of `lemmas/Total/Term.lean`, `TermHop.lean` and `TermKerf.lean` (track TOT, run twelve), and the
statements. -/

open Formalization.SkaModel.Total

#print axioms TermB.put_new
#print axioms TermB.put_old
#print axioms TermB.put_body
#print axioms TermB.empty
#print axioms TermB.fork
#print axioms TermB.insertHop
#print axioms emit_ret
#print axioms forkNeed_ret
#print axioms sectThread_ret
#print axioms laxPre_ret
#print axioms straightPre_of_term
#print axioms kerf_retF

#check @FinOK
#check @TermL
#check @Acyc
#check @TermB
#check @TermOK
#check @Keeps.term
#check @FinB
#check @emit_ret
#check @TermB.fork
#check @TermB.insertHop
#check @sectThread_ret
#check @straightPre_of_term
#check @kerf_retF

import lemmas.Compiler.SkaPoke
import lemmas.Compiler.RegisterFastShape
import lemmas.Ska.AnaEnvLe
import lemmas.Link.Drv.MemModel
import lemmas.Link.Sco.Whole
import lemmas.Link.Mold.All
import lemmas.Link.Gate.GateTop
import lemmas.Compiler.SkaPokeTop
import lemmas.Compiler.AnaRestSeek
import lemmas.Compiler.AnaRestEnd
import lemmas.Compiler.AnaRestTop
import lemmas.Compiler.AnaRestPays

/-! Track ANA, 2026-12-24: the roots of the repaired analysis half import beside the audited line's
`Link/Drv/MemModel`, `Link/Sco/Whole` and the mold index `Link/Mold/All` (no clash of names). -/

#check @Formalization.Compiler.ska_poke_ana_iff
#check @Formalization.Compiler.registerFast_out
#check @Formalization.SkaModel.Ana.skaPoke_rfLe
#check @Formalization.SkaModel.Top.fullTopE
#check @Formalization.Compiler.AnaR.tailLinkAt
#check @Formalization.Compiler.AnaR.loopLinkAt
#check @Formalization.Compiler.AnaR.spRestPays_of_bake
#check @Formalization.Compiler.AnaR.fullTop_of_bake
#check @Formalization.Compiler.AnaR.spRestPays
#check @Formalization.Compiler.AnaR.skaPokeL_paid
#check @Formalization.Compiler.AnaR.fullTopF

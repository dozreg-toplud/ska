import lemmas.Compiler.AnaImportCheck
import lemmas.Compiler.AnaRest
import lemmas.Compiler.AnaRestBase
import lemmas.Compiler.AnaRestNew
import lemmas.Compiler.AnaRestSeek
import lemmas.Compiler.SkaPokeTop
import lemmas.Compiler.AnaBakeBase
import lemmas.Compiler.AnaBakeCut
import lemmas.Compiler.AnaBakeLink
import lemmas.Compiler.AnaBakeTouch
import lemmas.Compiler.AnaBakeKnow
import lemmas.Compiler.AnaBakeStep
import lemmas.Compiler.AnaBakeGate
import lemmas.Compiler.AnaBakeSide
import lemmas.Compiler.AnaBakeJet
import lemmas.Compiler.AnaBakeFinal

/-! Track BAKE, 2026-12-24: every `AnaBake*.lean` imports beside the roots of the analysis half
(`AnaImportCheck.lean`), ANA's `AnaRest*.lean` and `SkaPokeTop.lean` (no clash of names). -/

#check @Formalization.Compiler.AnaR.bakeLinkAt
#check @Formalization.Compiler.AnaR.bake_run
#check @Formalization.Compiler.AnaR.bake_of_scan
#check @Formalization.Compiler.AnaR.jetLinkAt
#check @Formalization.Compiler.AnaR.bakeLinkAt_of
#check @Formalization.Compiler.AnaR.bakeEnv_ok

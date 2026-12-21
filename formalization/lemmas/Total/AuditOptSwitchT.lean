import lemmas.Total.OptSwitchT
import lemmas.Total.OptKeysT

/-! Audit of `lemmas/Total/OptSwitchT.lean` and `lemmas/Total/OptKeysT.lean` (track TOT, run seventeen): the carried
model of `+switch-chains` and the keys of the optimizer's models on treaps. -/

open Formalization.SkaModel Formalization.SkaModel.TotOpt

#print TotOpt.Opt.switchChains
#print TotOpt.Opt.switchWalk
#check @TotOpt.rap_keys_nodup
#check @TotOpt.optMapKeys

#print axioms TotOpt.Opt.switchChains
#print axioms TotOpt.rap_keys_nodup
#print axioms TotOpt.optMapKeys

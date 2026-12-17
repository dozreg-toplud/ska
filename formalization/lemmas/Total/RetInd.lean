import lemmas.Total.RetHint

/-! # The induction on the nomm at mono `|`: what is proved and what is owed (track TOT, run four, 2026-12-17)

`OpenCases env snd` lists the cases of `+run` at mono `|` that are NOT proved yet, each in the form the induction
uses.  It is a work list, not a premise of the project: `runKeeps_of` shows that the cases proved so far
(`[p q]`, `%0`, `%1`, `%3`, `%4`, `%5`, `%7`, %12) and the open ones together give `RunKeeps` of every nomm,
so each open case is owed as a theorem of exactly its field's statement.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The cases of the induction that are still owed (2026-12-17, run five): `%2`, `%6`, `%10`, `%mean`. -/
structure OpenCases (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop where
  n2 : ∀ p q info, RunKeeps env snd p → RunKeeps env snd q → RunKeeps env snd (Nomm.n2 p q info)
  n6 : ∀ p q r, RunKeeps env snd p → RunKeeps env snd q → RunKeeps env snd r → RunKeeps env snd (Nomm.n6 p q r)
  n10 : ∀ a v q, RunKeeps env snd v → RunKeeps env snd q → RunKeeps env snd (Nomm.n10 a v q)
  mean : ∀ p b q body k, RunKeeps env snd p → RunKeeps env snd q → RunKeeps env snd (Nomm.mean p b q body k)

/-- The induction, over the cases proved and the cases owed. -/
theorem runKeeps_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (h : OpenCases env snd) :
    ∀ nm : Nomm, RunKeeps env snd nm
  | Nomm.cons p q => runKeeps_cons (runKeeps_of hs h p) (runKeeps_of hs h q)
  | Nomm.n0 ax => runKeeps_n0 env snd ax
  | Nomm.n1 k => runKeeps_n1 env snd k
  | Nomm.n2 p q info => h.n2 p q info (runKeeps_of hs h p) (runKeeps_of hs h q)
  | Nomm.n3 p => runKeeps_n3 (runKeeps_of hs h p)
  | Nomm.n4 p => runKeeps_n4 (runKeeps_of hs h p)
  | Nomm.n5 p q => runKeeps_n5 (runKeeps_of hs h p) (runKeeps_of hs h q)
  | Nomm.n6 p q r => h.n6 p q r (runKeeps_of hs h p) (runKeeps_of hs h q) (runKeeps_of hs h r)
  | Nomm.n7 p q => runKeeps_n7 (runKeeps_of hs h p) (runKeeps_of hs h q)
  | Nomm.n10 a v q => h.n10 a v q (runKeeps_of hs h v) (runKeeps_of hs h q)
  | Nomm.n11s tag q body => runKeeps_n11s hs (runKeeps_of hs h q)
  | Nomm.n11d tag hh q body => runKeeps_n11d hs (runKeeps_of hs h hh) (runKeeps_of hs h q)
  | Nomm.n12 p q => runKeeps_n12 (runKeeps_of hs h p) (runKeeps_of hs h q)
  | Nomm.mean p b q body k => h.mean p b q body k (runKeeps_of hs h p) (runKeeps_of hs h q)

end Formalization.SkaModel.Total

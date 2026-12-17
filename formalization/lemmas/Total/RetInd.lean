import lemmas.Total.RetKerf

/-! # The induction on the nomm at mono `|`: what is proved and what is owed (track TOT, run four, 2026-12-17)

`OpenCases env snd` lists the cases of `+run` at mono `|` that are NOT proved yet, each in the form the induction
uses.  It is a work list, not a premise of the project: `runKeeps_of` shows that the cases proved so far
(`[p q]`, `%0`, `%1`, `%3`, `%4`, `%5`, `%7`, `%12`) and the open ones together give `RunKeeps` of every nomm,
so each open case is owed as a theorem of exactly its field's statement.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The cases of the induction that are still owed (2026-12-17): `%2`, `%6`, `%10`, the two `%11`, `%mean`. -/
structure OpenCases (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop where
  n2 : ∀ p q info, RunKeeps env snd p → RunKeeps env snd q → RunKeeps env snd (Nomm.n2 p q info)
  n6 : ∀ p q r, RunKeeps env snd p → RunKeeps env snd q → RunKeeps env snd r → RunKeeps env snd (Nomm.n6 p q r)
  n10 : ∀ a v q, RunKeeps env snd v → RunKeeps env snd q → RunKeeps env snd (Nomm.n10 a v q)
  n11s : ∀ tag q body, RunKeeps env snd q → RunKeeps env snd (Nomm.n11s tag q body)
  n11d : ∀ tag h q body, RunKeeps env snd h → RunKeeps env snd q → RunKeeps env snd (Nomm.n11d tag h q body)
  mean : ∀ p b q body k, RunKeeps env snd p → RunKeeps env snd q → RunKeeps env snd (Nomm.mean p b q body k)

/-- The induction, over the cases proved and the cases owed. -/
theorem runKeeps_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (h : OpenCases env snd) :
    ∀ nm : Nomm, RunKeeps env snd nm
  | Nomm.cons p q => runKeeps_cons (runKeeps_of h p) (runKeeps_of h q)
  | Nomm.n0 ax => runKeeps_n0 env snd ax
  | Nomm.n1 k => runKeeps_n1 env snd k
  | Nomm.n2 p q info => h.n2 p q info (runKeeps_of h p) (runKeeps_of h q)
  | Nomm.n3 p => runKeeps_n3 (runKeeps_of h p)
  | Nomm.n4 p => runKeeps_n4 (runKeeps_of h p)
  | Nomm.n5 p q => runKeeps_n5 (runKeeps_of h p) (runKeeps_of h q)
  | Nomm.n6 p q r => h.n6 p q r (runKeeps_of h p) (runKeeps_of h q) (runKeeps_of h r)
  | Nomm.n7 p q => runKeeps_n7 (runKeeps_of h p) (runKeeps_of h q)
  | Nomm.n10 a v q => h.n10 a v q (runKeeps_of h v) (runKeeps_of h q)
  | Nomm.n11s tag q body => h.n11s tag q body (runKeeps_of h q)
  | Nomm.n11d tag hh q body => h.n11d tag hh q body (runKeeps_of h hh) (runKeeps_of h q)
  | Nomm.n12 p q => runKeeps_n12 (runKeeps_of h p) (runKeeps_of h q)
  | Nomm.mean p b q body k => h.mean p b q body k (runKeeps_of h p) (runKeeps_of h q)

end Formalization.SkaModel.Total

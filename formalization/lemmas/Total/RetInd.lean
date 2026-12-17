import lemmas.Total.RetFork

/-! # The induction on the nomm at mono `|`: what is proved and what is owed (track TOT, run four, 2026-12-17)

`OpenCases env snd` lists the cases of `+run` at mono `|` that are NOT proved yet, each in the form the induction
uses.  It is a work list, not a premise of the project: `runKeeps_of` shows that the cases proved so far
(`[p q]`, `%0`, `%1`, `%2`, `%3`, `%4`, `%5`, `%6` but for `+lerf`, `%7`, `%11`, `%12`, `%mean`) and the open ones together give `RunKeeps` of every nomm,
so each open case is owed as a theorem of exactly its field's statement.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- (CALLED), the static hypothesis on the callees of a formula, hereditary like (HINTED): at every direct call
`[%2 p q [b key]]` the need of the callee (`b-ned`, Hoon 3956 to 3960: `this` on a cell memo key, else
`+callee-need`) is defined and is a normalized shape with no `%lax` (`ShapeOK`); at every `[%mean p b q]` with no
constant of `+mean-konst` the need of the trap's arm is.  Row `totNeedDef` (runs T15, T16): 87,933 of 87,933
sub-runs in each mode, 6,618 of them direct calls and 432 `%mean`.  It is owed by whoever builds `CallEnv`:
`+callee-need` is defined on a bell of the code table (A3), and a need of a compiled function is a shape of
that form (the normalization of `$need`, Hoon 2828 to 2830; `%lax-in-a-shape`, Hoon 3791). -/
def Called (env : CallEnv) : Nomm → Prop
  | Nomm.cons p q => Called env p ∧ Called env q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info =>
      (∀ b key, info = some (b, key) → ∃ n, memoNeed key (env.need b) = some n ∧ ShapeOK n) ∧
        Called env p ∧ Called env q
  | Nomm.n3 p => Called env p
  | Nomm.n4 p => Called env p
  | Nomm.n5 p q => Called env p ∧ Called env q
  | Nomm.n6 p q r => Called env p ∧ Called env q ∧ Called env r
  | Nomm.n7 p q => Called env p ∧ Called env q
  | Nomm.n10 _ v q => Called env v ∧ Called env q
  | Nomm.n11s _ q _ => Called env q
  | Nomm.n11d _ h q _ => Called env h ∧ Called env q
  | Nomm.n12 p q => Called env p ∧ Called env q
  | Nomm.mean p b q _ k =>
      (meanKonst env b k = Option.none → ∃ n, env.need b = some n ∧ ShapeOK n) ∧ Called env p ∧ Called env q

/-- What of the induction is still owed (2026-12-17, run five): `+lerf` of the case `%6` at a goal `%next` whose
need has entries (`LerfOK`, `RetFork.lean`), and the case `%10`. -/
structure OpenCases (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop where
  lerf : ∀ q r, LerfOK q r
  n10 : ∀ a v q, RunKeeps env snd v → RunKeeps env snd q → RunKeeps env snd (Nomm.n10 a v q)

/-- The induction, over the cases proved and the cases owed: under (SND), (SOF) and (CALLED). -/
theorem runKeeps_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (hso : SofOK env snd)
    (h : OpenCases env snd) : ∀ nm : Nomm, Called env nm → RunKeeps env snd nm
  | Nomm.cons p q, c => runKeeps_cons (runKeeps_of hs hso h p c.1) (runKeeps_of hs hso h q c.2)
  | Nomm.n0 ax, _ => runKeeps_n0 env snd ax
  | Nomm.n1 k, _ => runKeeps_n1 env snd k
  | Nomm.n2 p q info, c => runKeeps_n2 hs hso c.1 (runKeeps_of hs hso h p c.2.1) (runKeeps_of hs hso h q c.2.2)
  | Nomm.n3 p, c => runKeeps_n3 (runKeeps_of hs hso h p c)
  | Nomm.n4 p, c => runKeeps_n4 (runKeeps_of hs hso h p c)
  | Nomm.n5 p q, c => runKeeps_n5 (runKeeps_of hs hso h p c.1) (runKeeps_of hs hso h q c.2)
  | Nomm.n6 p q r, c =>
      runKeeps_n6 (h.lerf q r) (runKeeps_of hs hso h p c.1) (runKeeps_of hs hso h q c.2.1)
        (runKeeps_of hs hso h r c.2.2)
  | Nomm.n7 p q, c => runKeeps_n7 (runKeeps_of hs hso h p c.1) (runKeeps_of hs hso h q c.2)
  | Nomm.n10 a v q, c => h.n10 a v q (runKeeps_of hs hso h v c.1) (runKeeps_of hs hso h q c.2)
  | Nomm.n11s tag q body, c => runKeeps_n11s hs (runKeeps_of hs hso h q c)
  | Nomm.n11d tag hh q body, c => runKeeps_n11d hs (runKeeps_of hs hso h hh c.1) (runKeeps_of hs hso h q c.2)
  | Nomm.n12 p q, c => runKeeps_n12 (runKeeps_of hs hso h p c.1) (runKeeps_of hs hso h q c.2)
  | Nomm.mean p b q body k, c =>
      runKeeps_mean hs c.1 (runKeeps_of hs hso h p c.2.1) (runKeeps_of hs hso h q c.2.2)

end Formalization.SkaModel.Total

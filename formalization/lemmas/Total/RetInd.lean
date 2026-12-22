import lemmas.Total.RetLerf
import lemmas.Total.RetTen

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The induction on the nomm at mono `|` (track TOT; run four 2026-12-17, closed in run seven 2026-12-20)

`runKeeps_of`: every case of `+run` at mono `|` returns and keeps the clauses of the bundle, so `RunKeeps` holds
of every nomm, under the static hypotheses (CALLED) and (N10-AXIS) (and (HINTED), which `RunKeeps` takes
itself).  No case is open: the work list `OpenCases` of runs four to six is gone (`+lerf` is `lerfOK`,
`RetLerf.lean`; the case `%10` is `runKeeps_n10`, `RetTen.lean`).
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
      (meanKonst env b = Option.none → ∃ n, env.need b = some n ∧ ShapeOK n) ∧ Called env p ∧ Called env q

/-- **The induction**: under (SND), (SOF), (CALLED) and (N10-AXIS), every nomm has `RunKeeps`. -/
theorem runKeeps_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (hso : SofOK env snd) :
    ∀ nm : Nomm, Called env nm → Axis10 nm → RunKeeps env snd nm
  | Nomm.cons p q, c, x =>
      StepKeeps.run (runKeeps_cons (runKeeps_of hs hso p c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.n0 ax, _, _ => StepKeeps.run (runKeeps_n0 env snd _ ax)
  | Nomm.n1 k, _, _ => StepKeeps.run (runKeeps_n1 env snd _ k)
  | Nomm.n2 p q info, c, x =>
      StepKeeps.run (runKeeps_n2 hs hso c.1 (runKeeps_of hs hso p c.2.1 x.1) (runKeeps_of hs hso q c.2.2 x.2))
  | Nomm.n3 p, c, x => StepKeeps.run (runKeeps_n3 (runKeeps_of hs hso p c x))
  | Nomm.n4 p, c, x => StepKeeps.run (runKeeps_n4 (runKeeps_of hs hso p c x))
  | Nomm.n5 p q, c, x =>
      StepKeeps.run (runKeeps_n5 (runKeeps_of hs hso p c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.n6 p q r, c, x =>
      StepKeeps.run (runKeeps_n6 (lerfOK x.2.1 x.2.2) (runKeeps_of hs hso p c.1 x.1)
        (runKeeps_of hs hso q c.2.1 x.2.1) (runKeeps_of hs hso r c.2.2 x.2.2))
  | Nomm.n7 p q, c, x =>
      StepKeeps.run (runKeeps_n7 (runKeeps_of hs hso p c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.n10 a v q, c, x =>
      StepKeeps.run (runKeeps_n10 x.1 (runKeeps_of hs hso v c.1 x.2.1) (runKeeps_of hs hso q c.2 x.2.2))
  | Nomm.n11s tag q body, c, x => StepKeeps.run (runKeeps_n11s hs (runKeeps_of hs hso q c x))
  | Nomm.n11d tag hh q body, c, x =>
      StepKeeps.run (runKeeps_n11d hs (runKeeps_of hs hso hh c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.n12 p q, c, x =>
      StepKeeps.run (runKeeps_n12 (runKeeps_of hs hso p c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.mean p b q body k, c, x =>
      StepKeeps.run (runKeeps_mean hs c.1 (runKeeps_of hs hso p c.2.1 x.1) (runKeeps_of hs hso q c.2.2 x.2))

/-- `runKeeps_of` under the name of the brief of run seven: every nomm, with no open case. -/
theorem runKeeps_all {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (hso : SofOK env snd)
    {nm : Nomm} (hc : Called env nm) (hx : Axis10 nm) : RunKeeps env snd nm := runKeeps_of hs hso nm hc hx

end Formalization.SkaModel.Total

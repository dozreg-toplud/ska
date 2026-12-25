import proofs.Total.RetLerf
import proofs.Total.RetTen

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The induction on the nomm at mono `|`

`runKeeps_of`: every case of `+run` at mono `|` returns and keeps the clauses of the bundle, so `RunKeeps` holds
of every nomm, under the static hypotheses (CALLED) and (N10-AXIS) (and (HINTED), which `RunKeeps` takes
itself).  (`+lerf` is `lerfOK`, `RetLerf.lean`; the case `%10` is `runKeeps_n10`, `RetTen.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- (CALLED), the static hypothesis on the callees of a formula, hereditary like (HINTED): at every direct call
`[%2 p q [b key a]]` the need of the callee (`b-ned`, Hoon 4087 to 4091: `this` on a cell memo key, else
`+callee-need`) is defined and is a normalized shape with no `%lax` (`ShapeOK`); at every `[%mean p b q]` with no
constant of `+mean-konst` the need of the trap's arm is.  The driver's environment has it (`called_of`,
`DrvFinal.lean`):
`+callee-need` is defined on a bell of the code table (A3), and a need of a compiled function is a shape of
that form (the normalization of `$need`, Hoon 2915 to 2917; `%lax-in-a-shape`, Hoon 3877). -/
def Called (env : CallEnv) : Nomm → Prop
  | Nomm.cons p q => Called env p ∧ Called env q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info =>
      (∀ b key a, info = some (b, key, a) → ∃ n, memoNeed key (env.need b) = some n ∧ ShapeOK n) ∧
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

end Formalization.SkaModel.Total

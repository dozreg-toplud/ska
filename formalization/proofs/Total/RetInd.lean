import proofs.Total.RetLerf
import proofs.Total.RetTen
import proofs.Total.RetCall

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
`[%2 p q [b key a]]` the need of the callee (`b-ned`, Hoon 4672 to 4676: `this` on a cell memo key, else
`+callee-need`) is defined and is a normalized shape with no `%lax` (`ShapeOK`); at every `[%mean p b q]` with no
constant of `+mean-konst` the need of the trap's arm is; at every direct call without a memo key the shape of the
callee's product is defined (`+callee-rets`, whose crash is `%rets-missing-callee`; `+lay-of` and the call that
receives its product in parts read it).  The driver's environment has it (`called_of`,
`DrvFinal.lean`):
`+callee-need` is defined on a bell of the code table (A3), and a need of a compiled function is a shape of
that form (the normalization of `$need`, Hoon 3103 to 3105; `%lax-in-a-shape`, Hoon 4459). -/
def Called (env : CallEnv) : Nomm → Prop
  | Nomm.cons p q => Called env p ∧ Called env q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info =>
      ((∀ b key a, info = some (b, key, a) → ∃ n, memoNeed key (env.need b) = some n ∧ ShapeOK n) ∧
          ∀ b a, info = some (b, Option.none, a) → ∃ r, env.rets b = some r) ∧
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

/-- **`+lay-of` at mono `|` returns** on a formula with (N10-AXIS) and (CALLED): at a direct call without a memo key
the shape of the callee's product is defined. -/
theorem layOfR_called {env : CallEnv} : ∀ (nm : Nomm) (sub : Lay), Axis10 nm → Called env nm →
    ∃ l, layOfR env.rets nm sub = some l
  | Nomm.cons a b, sub, h, c => by
    obtain ⟨u, hu⟩ := layOfR_called a sub h.1 c.1
    obtain ⟨y, hy⟩ := layOfR_called b sub h.2 c.2
    exact ⟨Lay.cell u y, by simp only [layOfR, hu, hy, Option.bind_some, Option.map_some]⟩
  | Nomm.n0 _, _, _, _ => ⟨_, rfl⟩
  | Nomm.n1 _, _, _, _ => ⟨_, rfl⟩
  | Nomm.n2 _ _ info, _, _, c => by
    cases info with
    | none => exact ⟨_, rfl⟩
    | some bk =>
      obtain ⟨b, key, a⟩ := bk
      cases key with
      | some _ => exact ⟨_, rfl⟩
      | none =>
        obtain ⟨r, hr⟩ := c.1.2 b a rfl
        exact ⟨retsLay r, by simp only [layOfR, hr, Option.map_some]⟩
  | Nomm.n3 _, _, _, _ => ⟨_, rfl⟩
  | Nomm.n4 _, _, _, _ => ⟨_, rfl⟩
  | Nomm.n5 _ _, _, _, _ => ⟨_, rfl⟩
  | Nomm.n12 _ _, _, _, _ => ⟨_, rfl⟩
  | Nomm.n6 _ q r, sub, h, c => by
    obtain ⟨u, hu⟩ := layOfR_called q sub h.2.1 c.2.1
    obtain ⟨y, hy⟩ := layOfR_called r sub h.2.2 c.2.2
    exact ⟨layJoin u y, by simp only [layOfR, hu, hy, Option.bind_some, Option.map_some]⟩
  | Nomm.n7 p q, sub, h, c => by
    obtain ⟨u, hu⟩ := layOfR_called p sub h.1 c.1
    obtain ⟨y, hy⟩ := layOfR_called q u h.2 c.2
    exact ⟨y, by simp only [layOfR, hu, Option.bind_some, hy]⟩
  | Nomm.n10 a v q, sub, h, c => by
    obtain ⟨u, hu⟩ := layOfR_called q sub h.2.2 c.2
    obtain ⟨y, hy⟩ := layOfR_called v sub h.2.1 c.1
    obtain ⟨z, hz⟩ := layEdit_some a h.1 u y
    exact ⟨z, by simp only [layOfR, hu, hy, Option.bind_some, hz]⟩
  | Nomm.n11s _ q _, sub, h, c => by
    obtain ⟨u, hu⟩ := layOfR_called q sub h c
    exact ⟨u, by simp only [layOfR, hu]⟩
  | Nomm.n11d _ _ q _, sub, h, c => by
    obtain ⟨u, hu⟩ := layOfR_called q sub h.2 c.2
    exact ⟨u, by simp only [layOfR, hu]⟩
  | Nomm.mean _ _ q _ _, sub, h, c => by
    obtain ⟨u, hu⟩ := layOfR_called q sub h.2 c.2.2
    exact ⟨u, by simp only [layOfR, hu]⟩

/-- **The induction**: under (SND), (SOF), (CALLED) and (N10-AXIS), every nomm has `RunKeeps`. -/
theorem runKeeps_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) (hso : SofOK env snd) :
    ∀ nm : Nomm, Called env nm → Axis10 nm → RunKeeps env snd nm
  | Nomm.cons p q, c, x =>
      StepKeeps.run (runKeeps_cons (runKeeps_of hs hso p c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.n0 ax, _, _ => StepKeeps.run (runKeeps_n0 env snd _ _ _ ax)
  | Nomm.n1 k, _, _ => StepKeeps.run (runKeeps_n1 env snd _ _ _ k)
  | Nomm.n2 p q info, c, x =>
      StepKeeps.run (runKeeps_n2 hs hso c.1.1 c.1.2 (runKeeps_of hs hso p c.2.1 x.1)
        (runKeeps_of hs hso q c.2.2 x.2))
  | Nomm.n3 p, c, x => StepKeeps.run (runKeeps_n3 (runKeeps_of hs hso p c x))
  | Nomm.n4 p, c, x => StepKeeps.run (runKeeps_n4 (runKeeps_of hs hso p c x))
  | Nomm.n5 p q, c, x =>
      StepKeeps.run (runKeeps_n5 (runKeeps_of hs hso p c.1 x.1) (runKeeps_of hs hso q c.2 x.2))
  | Nomm.n6 p q r, c, x =>
      StepKeeps.run (runKeeps_n6 (lerfOK (layOfR_called q Lay.p x.2.1 c.2.1) (layOfR_called r Lay.p x.2.2 c.2.2))
        (runKeeps_of hs hso p c.1 x.1)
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

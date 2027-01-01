import proofs.Sound.Run.OracleAt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # What a caller may take of the product of a callee that returns in parts (`RetsAt`)

`+callee-rets` gives the shape in which a callee returns its product (`rets.cache`).  A caller that receives the
product in parts (`+spread`), and `+lay-of` at a direct call, read that shape as a fact about the product: it has
the pairs of the shape.  That fact is the theorem about the shapes (`RetsSound`, `proofs/Sound/Rets`), and the
laws of `+run` take it only as a premise, in the words of a run of the code table: `RetsAt` for one callee,
`EnvRets` for a table of shapes.  `retsSound_nomm` (`proofs/Sound/Rets/RetsSound.lean`) has the conclusion of
`RetsAt`; the field `rets` of `EnvOK` (`RunDirect.lean`) is `EnvRets` of the environment.

An answer of the answers of a law (`CallAns`) is a run of the code table by the clause `prod` of `OracleAtA`, so
the premise reaches the product of every direct call of a law. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- **The product of the callee `b` has the pairs of the shape `ret`**, on every subject that fits the bell, at
every fuel, trace and scry gate. -/
def RetsAt (code : Bell → Option Nomm) (b : Bell) (ret : Rets) (gul : Noun := A 0) : Prop :=
  ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x →
    ∀ m t v, nommF libT gul code m t x nb = some (Tone.zero v) → (ret.parts v).isSome = true

/-- **Every shape of the table `rets` is true of its callee.** -/
def EnvRets (rets : Bell → Option Rets) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ b ret, rets b = some ret → RetsAt (libS := libS) code b ret gul

/-- The shape `~` says nothing. -/
theorem RetsAt.one (code : Bell → Option Nomm) (b : Bell) (gul : Noun) : RetsAt (libS := libS) code b Rets.one gul :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- A noun that has the pairs of a shape fits the lay of the shape (`retsLay`, the lay that `+lay-of` gives a
direct call of a callee that returns in parts). -/
theorem fitsLay_retsLay : ∀ (ret : Rets) (v : Noun), (ret.parts v).isSome = true → fitsLay (retsLay ret) v = true
  | Rets.one, v, _ => by cases v <;> rfl
  | Rets.pair _ _, Noun.atom _, h => by
    have h' : (Option.none : Option (List Noun)).isSome = true := h
    cases h'
  | Rets.pair p q, Noun.cell a b, h => by
    have h' : ((Rets.parts p a).bind fun x => (Rets.parts q b).map fun y => x ++ y).isSome = true := h
    cases hp : Rets.parts p a with
    | none => rw [hp] at h'; cases h'
    | some x =>
      cases hq : Rets.parts q b with
      | none => rw [hp, hq] at h'; cases h'
      | some y =>
        show (fitsLay (retsLay p) a && fitsLay (retsLay q) b) = true
        rw [fitsLay_retsLay p a (by rw [hp]; rfl), fitsLay_retsLay q b (by rw [hq]; rfl)]
        rfl

end Formalization.SkaModel.RunSpec

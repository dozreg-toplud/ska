import proofs.Sound.Converse.BwdArgs
import proofs.Sound.Interpreter.ToneSame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (NEED-DET) at the likeness of `ToneRel`: `NeedDetS`, the statement that `ToneRel` backward rests on

(NEED-DET) (`NeedDet`, `proofs/Sound/Compile/FinProg.lean`) says that the reference on a subject and on the subject that
`+soft-cons` rebuilds returns the same outcome UP TO THE CONTENT OF MEAN FRAMES.  The contract's `ToneRel` reads the
trap of a `%mean` frame through `+mack`, so the converse with `ToneRel` in the place of the coarse blur needs the
finer fact: the two outcomes are `ToneSame` (`proofs/Sound/Interpreter/ToneSame.lean`: equal, or crash traces that differ at
`%mean` frames whose traps have the same `+mack`).

* `NeedDetS code need gul`: a statement, not proved in this file.  At the states of the pokes it follows from
  the theorem `needDetMJ` (`proofs/Sound/Compile/FinNeedDetMJ.lean`) by `needDetS_of_needDetMJ`
  (`BwdToneCode.lean`).  (The form `NeedDetM` over `minkF` gives this one by `CodeOK`, `Reb.fits` and
  `nomm_agree` on both subjects; the fuel is not kept, `nomm_agree` loses it.)  WHY THE CONVERSE NEEDS IT: the oracle of the
  converse (`escH`) answers a call by arguments by the reference on SOME subject with that split (`refA`), so it
  is right against the reference on every such subject, at a likeness finer than the coarse one, only if the
  reference does not tell such subjects apart at that likeness.  It does not follow from the node fact (M)
  (`hotMack`: `+mack` of the trap of ONE node, at the empty trace): the frames here are pushed anywhere below the
  callee.
* `ArgsDetS`, `argsDetS_of_needDetS`: of two subjects that fit the bell and split alike, from `NeedDetS` and
  (NEED-DET) in the other direction (`NeedDetT`), as `argsDet_of_needDet`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {gul : Noun}

/-- **(NEED-DET) at the likeness of `ToneRel`**: `NeedDet` with `ToneSame` in the place of the coarse blur, the
fuel not kept.  A hypothesis of the theorems of this file.  At the states of the pokes it is supplied by
`needDetS_of_needDetMJ` (`BwdToneCode.lean`) from the theorem `needDetMJ`. -/
def NeedDetS (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ b nm nd x y t m r, code b = some nm → need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    nommF libT gul code m t x nm = some r →
    ∃ m' r', nommF libT gul code m' t y nm = some r' ∧ ToneSame libT r' r

/-- `ArgsDet` at the likeness of `ToneRel`. -/
def ArgsDetS (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ b nm x y vals t m r, code b = some nm → SkaModel.Fits b.less x → SkaModel.Fits b.less y →
    (need b).bind (fun nd => split nd x) = some vals → (need b).bind (fun nd => split nd y) = some vals →
    nommF libT gul code m t x nm = some r →
    ∃ m' r', nommF libT gul code m' t y nm = some r' ∧ ToneSame libT r' r

/-- **`ArgsDetS` from `NeedDetS` and (NEED-DET) in the other direction.** -/
theorem argsDetS_of_needDetS {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}
    (h1 : NeedDetS (gul := gul) code need) (h2 : NeedDetT (gul := gul) code need) :
    ArgsDetS (gul := gul) code need := by
  intro b nm x y vals t m r hcb hx hy hsx hsy hr
  cases hn : need b with
  | none => rw [hn] at hsx; cases hsx
  | some nd =>
    rw [hn] at hsx hsy
    have hsx' : split nd x = some vals := hsx
    have hsy' : split nd y = some vals := hsy
    have ec := canon_split nd b.less x y vals hx hy hsx' hsy'
    obtain ⟨m1, r1, hr1, hb1⟩ := h1 b nm nd x (canon nd b.less x) t m r hcb hn hx (reb_canon nd b.less x) hr
    have hyr : Reb nd b.less y (canon nd b.less x) := by rw [ec]; exact reb_canon nd b.less y
    obtain ⟨m', hm'⟩ := h2 b nm nd y (canon nd b.less x) t m1 hcb hn hy hyr (by rw [hr1]; rfl)
    obtain ⟨r2, hr2⟩ := Option.isSome_iff_exists.1 hm'
    obtain ⟨m3, r3, hr3, hb3⟩ := h1 b nm nd y (canon nd b.less x) t m' r2 hcb hn hy hyr hr2
    have e13 : r1 = r3 := nommF_det code gul hr1 hr3
    subst e13
    exact ⟨m', r2, hr2, hb3.symm.trans hb1⟩

end Formalization.SkaModel.RunSpec

import lemmas.Fin.FinDetPoke
import lemmas.RunS.RunCallN
import lemmas.Ska.Contract

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The frame of the cold path of a deferred `%mean`: `MackSame` of the rebuilt trap (track FIN, run eighteen)

On the cold path of a soft call whose callee is the arm of a deferred `%mean`, the code pushes `[%mean rub]`, `rub`
the trap REBUILT by `+soft-cons` from the registers of the arm's need and the data of its bell's sock (`+soft-emit`,
`[%hdp %mean rub body]`).  The contract relates that frame to `+mink`'s `[%mean trap]` by `FrameRel.mear`, whose
premise is `MackSame lib rub trap`: `+mack` of the two agree.

`mackSame_reb` is that premise, from (NEED-DET) of the arm's bell in both directions and ONE NAMED PREMISE,
`hhead`: THE HEAD OF THE REBUILT TRAP IS THE ARM'S FORMULA.  The premise is false at the Hoon before the seventh
round: where the arm's need has nothing at axis 2 and its bell's sock does not know axis 2, `+soft-cons` put the
data of the sock, 0 (reproduced on the real Hoon 2026-12-23: `F/r18/hd/repro.hoon`; `+mook` of `+mink` 99,
`eval-mook` "####").  The seventh round hands `+soft-cons` the sock with axis 2 known as `fol.b`; the model of
`+soft-emit` (owner: RN1) gives `hhead` from it.  `Reb` (`lemmas/Run/OracleAt.lean`) already allows a rebuilt leaf
to be the noun itself, so `hreb` is not changed by the round.

Why `FrameRel.same` would not do after the round: below a need `%none` with an unknown sock the rebuilt noun has 0
where the trap has what the arm does not read.

**The gate.**  Both theorems are at the scry gate `A 0` BY THE DEFINITION they conclude: `MackSame`
(`lemmas/Ska/Contract.lean`) runs the trap by `Mink lib (A 0)`, as `+mook` does.  So (NEED-DET) is read at `A 0`
here (`NeedDet (gul := A 0)`, `needDet_real`), and `NeedDetC` names `A 0`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

/-- **The converse half of (NEED-DET)** (the statement of `needDetT_real`, `lemmas/Fin/FinDetPoke.lean`): where
the reference returns on the rebuilt subject it returns on the subject. -/
def NeedDetC (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) : Prop :=
  ∀ b nm nd x y t m, code b = some nm → need b = some nd → SkaModel.Fits b.less x →
    Reb nd b.less x y → (nommF libT (A 0) code m t y nm).isSome = true →
    ∃ m', (nommF libT (A 0) code m' t x nm).isSome = true

/-- **`+mack` of the rebuilt trap is `+mack` of the trap.**  `[h t]` is the trap of `+mink` (it fits the arm's
bell `b`, and its head is the arm's formula), `y` the trap rebuilt for the need of `b` (`hreb`).  `hhead` is the
named premise: the head of `y` is `h`. -/
theorem mackSame_reb {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} (hc : CodeOK libT code)
    (hD : NeedDet (gul := A 0) code need) (hDC : NeedDetC code need) {b : Bell} {nm : Nomm} {nd : NeedOrd}
    (hb : code b = some nm) (hn : need b = some nd) {h t y : Noun} (hfit : SkaModel.Fits b.less (C h t))
    (hf : b.fol = h) (hreb : Reb nd b.less (C h t) y) (hhead : ∃ t', y = C h t') :
    MackSame libT y (C h t) := by
  obtain ⟨t', rfl⟩ := hhead
  subst hf
  have hfy : SkaModel.Fits b.less (C b.fol t') := Reb.fits hfit hreb
  have ax := fun r => nomm_agree libT (A 0) code hc (hc b nm hb) hfit [] r
  have ay := fun r => nomm_agree libT (A 0) code hc (hc b nm hb) hfy [] r
  -- the reference on the trap, from the reference on the rebuilt trap
  have back : ∀ m r, nommF libT (A 0) code m [] (C b.fol t') nm = some r →
      ∃ m' r0, nommF libT (A 0) code m' [] (C b.fol t) nm = some r0 ∧ RunSpec.blur (some r) = RunSpec.blur (some r0) := by
    intro m r hm
    obtain ⟨m', hs⟩ := hDC b nm nd _ _ [] m hb hn hfit hreb (by rw [hm]; rfl)
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨r', hr', hbl⟩ := hD b nm nd _ _ [] m' r0 hb hn hfit hreb hr0
    have e1 := nommF_le libT (A 0) code (Nat.le_max_left m m') [] _ nm _ hm
    have e2 := nommF_le libT (A 0) code (Nat.le_max_right m m') [] _ nm _ hr'
    rw [e1] at e2
    cases e2
    exact ⟨m', r0, hr0, hbl⟩
  refine ⟨_, _, _, _, rfl, rfl, fun n => ⟨fun hm => ?_, fun hm => ?_⟩, ⟨fun ⟨r, hm⟩ => ?_, fun ⟨r, hm⟩ => ?_⟩⟩
  · obtain ⟨m, hm⟩ := (ay _).1 hm
    obtain ⟨m', r0, hr0, hbl⟩ := back m _ hm
    rcases blur_cases hbl with ⟨v, e1, e2⟩ | ⟨v, e1, _⟩ | ⟨_, _, e1, _⟩
    · cases e1
      exact (ax _).2 ⟨m', by rw [hr0, e2]⟩
    · cases e1
    · cases e1
  · obtain ⟨m, hm⟩ := (ax _).1 hm
    obtain ⟨r', hr', hbl⟩ := hD b nm nd _ _ [] m _ hb hn hfit hreb hm
    rcases blur_cases hbl with ⟨v, e1, e2⟩ | ⟨v, _, e2⟩ | ⟨_, _, _, e2⟩
    · cases e2
      exact (ay _).2 ⟨m, by rw [hr', e1]⟩
    · cases e2
    · cases e2
  · obtain ⟨m, hm⟩ := (ay _).1 hm
    obtain ⟨m', r0, hr0, -⟩ := back m _ hm
    exact ⟨r0, (ax _).2 ⟨m', hr0⟩⟩
  · obtain ⟨m, hm⟩ := (ax _).1 hm
    obtain ⟨r', hr', -⟩ := hD b nm nd _ _ [] m _ hb hn hfit hreb hm
    exact ⟨r', (ay _).2 ⟨m, hr'⟩⟩

/-- **The frame of the cold path stands for `+mink`'s**, at the code table of a state of the pokes and a table of
straights whose entries are entries of the table of trees (the premises of `needDet_real`). -/
theorem frameRel_mear_real {M : Type → Type → Type} [Treap M] {L : LongB M} (hK : InvK libT L)
    {G : Bell → Option (Straight TM)}
    (hG : ∀ b s, G b = some s → TreeEnt (realOf L.code) (gneed G) (PureS (realOf L.code)) b s.need)
    {N : Needs} {b : Bell} {nm : Nomm} {nd : NeedOrd} (hb : realOf L.code b = some nm)
    (hn : gneed G b = some nd) {h t y : Noun} (hfit : SkaModel.Fits b.less (C h t)) (hf : b.fol = h)
    (hreb : Reb nd b.less (C h t) y) (hhead : ∃ t', y = C h t') :
    FrameRel libT N (Tag.mean, y) (Tag.mean, C h t) :=
  FrameRel.mear (mackSame_reb hK.codeOKS.toCodeOK (needDet_real hK hG) (needDetT_real hK hG) hb hn hfit hf hreb
    hhead)

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.mackSame_reb
#print axioms Formalization.SkaModel.QRet.frameRel_mear_real

import lemmas.Fin.FinOracleM
import lemmas.Fin.FinProg
import lemmas.Bwd.BwdArgs
import lemmas.RunS.RunBlurTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (ORACLE-M): the state-free oracle of `+mink` has the five facts `OracleMink` (track FIN, run twenty-one; (N1))

`minkO need c` (`FinOracleM.lean`) answers a call by arguments by `+mink` on A CHOSEN subject that fits the bell
and splits to the arguments.  That it answers as `+mink` on the subject of the caller is the law of `+mink` at
the same fuel on two subjects that agree at the need of the bell (`BellMAll`, `Drv.bellM_all`):

* `blur_of_toneSame`: two tones that are `ToneSame` are the same up to the content of mean frames (the coarse
  instance of `BlurAt`, at which `OracleMink` is stated).
* `minkO_two`: `+mink` on a second fitting subject that agrees at the need answers as on the first.
* **`minkOOK_of_bellM`**: `MinkOOK code env` from `BellMAll code env.need`.  Clause `args`: the chosen subject
  and the subject of the caller have the same canonical rebuilt subject (BWD's `canon_split`), and each agrees
  with it at the need (`reb_canon`, `Reb.sameOn`); two steps of the law.  Clause `soft`: `Reb.fits`,
  `Reb.sameOn`.  Clause `trace`: `minkF_trace`, `blur_app`.  Clauses `subj`, `nok`: the definition, `minkF_le`.

No premise other than `BellMAll`, which is a theorem at the states of the pokes (`QRet.bellMJ`,
`FinNeedDetMJ.lean`): `QRet.minkOOK_J` there.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {σ : Type}

theorem blurFrame_of_same {f g : Frame} (h : FrameSame libT f g) : blurFrame f = blurFrame g := by
  cases h with
  | refl => rfl
  | mean _ => simp [blurFrame]

theorem map_blurFrame_of_same : ∀ {t t' : Trace}, Forall2 (FrameSame libT) t t' →
    t.map blurFrame = t'.map blurFrame
  | _, _, Forall2.nil => rfl
  | _, _, Forall2.cons h hl => by
    simp only [List.map_cons, blurFrame_of_same h, map_blurFrame_of_same hl]

/-- Two tones that are `ToneSame` are the same up to the content of mean frames. -/
theorem blur_of_toneSame {r r' : Tone} (h : ToneSame libT r r') : blur (some r) = blur (some r') := by
  cases h with
  | refl => rfl
  | two hl =>
    show some (Tone.two _) = some (Tone.two _)
    rw [map_blurFrame_of_same hl]

variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {c : Nat}

/-- `+mink` with the fuel `c` on a second subject that fits the bell and agrees with the first at the need of
the bell answers as on the first. -/
theorem minkO_two (hB : BellMAll code need) {b : Bell} {nb : Nomm} {nd : NeedOrd} (hc : code b = some nb)
    (hn : need b = some nd) {x y : Noun} (hx : SkaModel.Fits b.less x) (hy : SkaModel.Fits b.less y)
    (hag : Drv.agO nd x y) (gul : Noun) (t : Trace) {r : Tone} (hr : minkF libT gul c t x b.fol = some r) :
    ∃ r', minkF libT gul c t y b.fol = some r' ∧ ToneSame libT r r' :=
  hB gul c b nb nd hc hn x y t t r hx hy hag (Forall2.refl' (fun f => FrameSame.refl f) t) hr

/-- **(ORACLE-M)**: the state-free oracle of `+mink` with a cap has the five facts `OracleMink`, where `+mink`
ends at the same fuel, with tones that are `ToneSame`, on two subjects that fit a bell and agree at its need. -/
theorem minkOOK_of_bellM {env : CallEnv} (hB : BellMAll code env.need) : MinkOOK code env := by
  intro σ gul c n k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- args
    intro st b nm x vals t r hc hx hv hr
    cases hn : env.need b with
    | none => rw [hn] at hv; cases hv
    | some nd =>
      obtain ⟨x', hx', hv', he⟩ := minkO_args_of (need := env.need) (c := c) hx hv st t gul
      rw [he]
      rw [hn] at hv hv'
      have hv1 : split nd x = some vals := hv
      have hv2 : split nd x' = some vals := hv'
      have ec := canon_split nd b.less x x' vals hx hx' hv1 hv2
      have hz : SkaModel.Fits b.less (canon nd b.less x) := Reb.fits hx (reb_canon nd b.less x)
      have a1 : Drv.agO nd x (canon nd b.less x) := Drv.agO_of_sameOn nd _ _ (Reb.sameOn (reb_canon nd b.less x))
      have a2 : Drv.agO nd (canon nd b.less x) x' := by
        rw [ec]
        exact Drv.agO_symm nd _ _ (Drv.agO_of_sameOn nd _ _ (Reb.sameOn (reb_canon nd b.less x')))
      obtain ⟨r1, h1, s1⟩ := minkO_two hB hc hn hx hz a1 gul t hr
      obtain ⟨r2, h2, s2⟩ := minkO_two hB hc hn hz hx' a2 gul t h1
      rw [h2]
      exact ⟨(blur_of_toneSame (s1.trans s2)).symm, rfl⟩
  · -- subj
    intro st b nm x t r hc hx hr
    rw [minkO_subj, hr]
    exact ⟨rfl, rfl⟩
  · -- soft
    intro st b nm nd x y t r hc hn hx hreb hr
    obtain ⟨r1, h1, s1⟩ := minkO_two hB hc hn hx (Reb.fits hx hreb)
      (Drv.agO_of_sameOn nd _ _ (Reb.sameOn hreb)) gul t hr
    rw [minkO_subj, h1]
    exact ⟨(blur_of_toneSame s1).symm, rfl⟩
  · -- nok
    intro st u f r m _ hr
    rw [minkO_nok, minkF_le libT gul (Nat.min_le_right m c) [] u f r hr]
    rfl
  · -- trace
    intro st b m vals t t' gul' ht
    have key : ∀ x : Noun, sameAnswer ((minkF libT gul' c t x b.fol).map fun r => (r, st))
        ((minkF libT gul' c t' x b.fol).map fun r => (r, st)) := by
      intro x
      refine sameAnswer_map st ?_
      rw [minkF_trace libT gul' c t, minkF_trace libT gul' c t']
      exact blur_app ht _
    cases m with
    | true =>
      cases vals with
      | nil => exact ⟨rfl, rfl⟩
      | cons x l =>
        cases l with
        | nil =>
          rw [minkO_subj, minkO_subj]
          exact key x
        | cons _ _ => exact ⟨rfl, rfl⟩
    | false =>
      simp only [minkO, Bool.false_eq_true, if_false]
      split
      · exact key _
      · exact ⟨rfl, rfl⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.minkOOK_of_bellM

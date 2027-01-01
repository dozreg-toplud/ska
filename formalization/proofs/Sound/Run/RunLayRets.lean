import proofs.Sound.Run.RunMeanMono
import proofs.Sound.Run.RunTenN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+lay-of` with the shapes of the callees

At `mono` `|` a direct call without a memo key has the lay of the shape in which its callee returns the product
(`layOfR`).  `law_layOfR` is the law of `+lay-of` there: the product of a formula fits its lay, on a subject that fits
the formula and the lay of the subject.  It takes of the callees that a product of the callee has the parts of its
shape (`EnvRets`, `RetsAt.lean`).  `layFits_layOfR` is the form that the law of `[%6 p q r]` takes (`LayFits`, `RunSixLaw.lean`).
Example: `[%6 p q r]` whose branch `q` is a call of a gate that returns `[%pair [%one ~] [%one ~]]`: the lay of `q`
is a cell, so `+lerf` asks for the head and the tail of the product in two registers. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-- **The law of `+lay-of` at `mono` `|`**: the product of a formula fits the lay of the formula, for a subject that
fits the formula and the lay of the subject. -/
theorem law_layOfR {code : Bell → Option Nomm} {rets : Bell → Option Rets} (hc : CodeOK libT code)
    (hrets : EnvRets (libS := libS) rets code gul) :
    ∀ (nm : Nomm) (sub lay : Lay) (s v : Noun) (fuel : Nat) (t : Trace), layOfR rets nm sub = some lay →
      fitsLay sub s = true → Fits (gul := gul) code nm s → nommF libT gul code fuel t s nm = some (Tone.zero v) →
      fitsLay lay v = true := by
  intro nm sub lay s v fuel
  induction fuel generalizing nm sub lay s v with
  | zero => intro t _ _ _ h; cases h
  | succ n ih =>
    intro t hl hs hF h
    have h' : nommStep libT gul code (nommF libT gul code n) (minkF libT gul n) t s nm =
        some (Tone.zero v) := h
    cases nm with
    | cons a b =>
      simp only [layOfR] at hl
      obtain ⟨la, ea, hl⟩ := Option.bind_eq_some_iff.1 hl
      obtain ⟨lb, eb, rfl⟩ := Option.map_eq_some_iff.1 hl
      simp only [nommStep] at h'
      obtain ⟨x, hx, h'⟩ := tbind_zero h'
      obtain ⟨y, hy, h'⟩ := tbind_zero h'
      cases h'
      show (fitsLay la x && fitsLay lb y) = true
      rw [ih a sub la s x t ea hs hF.cons.1 hx, ih b sub lb s y t eb hs hF.cons.2 hy]; rfl
    | n0 p =>
      simp only [layOfR, Option.some.injEq] at hl
      simp only [nommStep] at h'
      cases es : slot? p s with
      | none => rw [es] at h'; cases h'
      | some q =>
        rw [es] at h'
        cases h'
        by_cases hp : p = 0
        · subst hp
          have : slot? 0 s = none := rfl
          rw [this] at es; cases es
        · rw [ite_eq_right hp] at hl
          subst hl
          exact laySlot_fits p (by omega) sub s v hs es
    | n1 k => simp only [layOfR, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n2 a b info =>
      rcases info with _ | ⟨bl, _ | k, ka⟩
      · simp only [layOfR, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
      · simp only [layOfR] at hl
        obtain ⟨ret, er, rfl⟩ := Option.map_eq_some_iff.1 hl
        obtain ⟨_, _, _, nb, hnb, hfit⟩ := hF.direct hc
        simp only [nommStep] at h'
        obtain ⟨x, hx, h'⟩ := tbind_zero h'
        obtain ⟨y, _, h'⟩ := tbind_zero h'
        rw [hnb] at h'
        exact fitsLay_retsLay ret v (hrets bl ret er nb hnb x (hfit n t x hx) n t v h')
      · simp only [layOfR, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n3 a => simp only [layOfR, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n4 a => simp only [layOfR, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n5 a b => simp only [layOfR, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n12 a b => simp only [layOfR, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n6 a b c =>
      simp only [layOfR] at hl
      obtain ⟨lb, eb, hl⟩ := Option.bind_eq_some_iff.1 hl
      obtain ⟨lc, ec, rfl⟩ := Option.map_eq_some_iff.1 hl
      simp only [nommStep] at h'
      obtain ⟨x, _, h'⟩ := tbind_zero h'
      cases x with
      | cell _ _ => cases h'
      | atom k =>
        match k, h' with
        | 0, h' => exact layJoin_fits lb lc v (Or.inl (ih b sub lb s v t eb hs hF.six.2.1 h'))
        | 1, h' => exact layJoin_fits lb lc v (Or.inr (ih c sub lc s v t ec hs hF.six.2.2 h'))
        | _ + 2, h' => cases h'
    | n7 a b =>
      simp only [layOfR] at hl
      obtain ⟨la, ea, hl⟩ := Option.bind_eq_some_iff.1 hl
      simp only [nommStep] at h'
      obtain ⟨x, hx, h'⟩ := tbind_zero h'
      exact ih b la lay x v t hl (ih a sub la s x t ea hs (hF.seven hc).1 hx) ((hF.seven hc).2 n t x hx) h'
    | n10 ax a b =>
      simp only [layOfR] at hl
      obtain ⟨lb, eb, hl⟩ := Option.bind_eq_some_iff.1 hl
      obtain ⟨la, ea, hl⟩ := Option.bind_eq_some_iff.1 hl
      simp only [nommStep] at h'
      by_cases h0 : ax = 0
      · rw [ite_eq_left h0] at h'; cases h'
      · rw [ite_eq_right h0] at h'
        obtain ⟨x, hx, h'⟩ := tbind_zero h'
        obtain ⟨y, hy, h'⟩ := tbind_zero h'
        cases ee : edit? ax y x with
        | none => rw [ee] at h'; cases h'
        | some r =>
          rw [ee] at h'
          cases h'
          exact layEdit_fits ax (by omega) lb la lay x y v (ih b sub lb s x t eb hs hF.ten.2 hx)
            (ih a sub la s y t ea hs hF.ten.1 hy) ee hl
    | n11s tag a body =>
      simp only [layOfR] at hl
      simp only [nommStep] at h'
      obtain ⟨x, hx, h'⟩ := tbind_zero h'
      cases h'
      exact ih a sub lay s v t hl hs hF.hintS hx
    | n11d tag a b body =>
      simp only [layOfR] at hl
      simp only [nommStep] at h'
      obtain ⟨c, _, h'⟩ := tbind_zero h'
      obtain ⟨x, hx, h'⟩ := tbind_zero h'
      cases h'
      exact ih b sub lay s v _ hl hs hF.hintD.2 hx
    | mean a bl b body k =>
      simp only [layOfR] at hl
      simp only [nommStep] at h'
      obtain ⟨c, _, h'⟩ := tbind_zero h'
      obtain ⟨x, hx, h'⟩ := tbind_zero h'
      cases h'
      exact ih b sub lay s v _ hl hs hF.meanDyn.hintD.2 hx

/-- `+lay-of` at `mono` `|` is right about every nomm, in the form that the law of `[%6 p q r]` takes. -/
theorem layFits_layOfR {code : Bell → Option Nomm} {rets : Bell → Option Rets} (hc : CodeOK libT code)
    (hrets : EnvRets (libS := libS) rets code gul) (nm : Nomm) :
    LayFits (gul := gul) code (layOfR rets) nm :=
  fun l s v fuel t hl hF h => law_layOfR hc hrets nm Lay.p l s v fuel t hl (fitsLay_p s) hF h

end Formalization.SkaModel.RunSpec

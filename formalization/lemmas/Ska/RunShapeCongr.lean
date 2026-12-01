import lemmas.Ska.RunShape
import lemmas.Ska.CompEnvCongr

/-! # `+run-shape` reads `+callee-need` and `+callee-sure` at the direct calls only (track M2, F1)

`runShape` (`Ska/RunShape.lean`) reads its environment `ShapeEnv` at five places: the callee's
`pure` flag, its need (`+callee-need`) and its sure need (`+callee-sure`, unless the callee is a
hot jet) at a direct call (lines 596 to 604 of the model), the need of the trap of a `%mean` (line
660), and, through `+hinted` and `+sound-far`, the flags `pure` and the nomms `cod` of the code
table.

**`runShape_congr`**: two environments with the same `jet`, `pure` and `cod` that agree on `need`
and `sure` at the direct calls of a nomm (`Comp.callInfos`) and on `need` at the traps of its
`%mean`s (`Comp.trapBells`) give the same run, at every `sup`, goal and state.  ONE induction on
the nomm; the `%6` case is `sixShape_env` (the helpers read `pure` and `cod` only).

This is the half of F1 (track M1's list) that `Hyp.kidsOnly` needs: the views of a member compile
change `need` and `sure` only.  The other half (two code tables: `pure` and `cod` where `+hinted`
and `+sound-far` read them) is not here. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

variable {S : Type} [HoonSet S]

/-- The `%6` case reads `pure` and `cod` only. -/
theorem sixShape_env (env : ShapeEnv) (need' : Bell → Option NeedOrd) (sure' : Bell → NeedOrd)
    (rp rq rr : GoalS S → SM S (Laze S)) (p q r : Nomm) :
    ∀ (fuel : Nat) (laz : Laze S), sixShape ⟨need', sure', env.jet, env.pure, env.cod⟩ rp rq rr p q r fuel laz =
      sixShape env rp rq rr p q r fuel laz
  | 0, _ => rfl
  | fuel + 1, laz => by
    simp only [sixShape, sixShape_env env need' sure' rp rq rr p q r fuel]
    rfl

/-- **`+run-shape` on two environments that agree on `need` and `sure` at the direct calls of the
nomm, and on `need` at the traps of its `%mean`s.** -/
theorem runShape_congr (env : ShapeEnv) (need' : Bell → Option NeedOrd) (sure' : Bell → NeedOrd) :
    ∀ (nm : Nomm), (∀ i ∈ callInfos nm, env.need i.1 = need' i.1 ∧ env.sure i.1 = sure' i.1) →
      (∀ b ∈ trapBells nm, env.need b = need' b) →
      ∀ sup, runShape (S := S) env sup nm = runShape ⟨need', sure', env.jet, env.pure, env.cod⟩ sup nm := by
  intro nm
  induction nm with
  | n0 a => intro _ _ sup; funext goal; simp only [runShape]
  | n1 k => intro _ _ sup; funext goal; simp only [runShape]
  | cons p q ihp ihq =>
    intro hc ht sup
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hp, ← hq]
    rfl
  | n2 p q info ihp ihq =>
    intro hc ht sup
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    cases info with
    | none => simp only [runShape, ← hp, ← hq]; rfl
    | some i =>
      obtain ⟨b, k⟩ := i
      obtain ⟨h1, h2⟩ := hc (b, k) (by simp [callInfos])
      simp only at h1 h2
      simp only [runShape, ← hp, ← hq, ← h1, ← h2]
      rfl
  | n3 p ihp =>
    intro hc ht sup
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hp]
  | n4 p ihp =>
    intro hc ht sup
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hp]
  | n5 p q ihp ihq =>
    intro hc ht sup
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hp, ← hq]
    rfl
  | n6 p q r ihp ihq ihr =>
    intro hc ht sup
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hr := ihr (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hp, ← hq, ← hr, sixShape_env]
    rfl
  | n7 p q ihp ihq =>
    intro hc ht sup
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hp, ← hq]
  | n10 a v q ihv ihq =>
    intro hc ht sup
    have hv := ihv (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hv, ← hq]
    rfl
  | n11s tag q body ihq =>
    intro hc ht sup
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hq]
    rfl
  | n11d tag h q body ihh ihq =>
    intro hc ht sup
    have hh := ihh (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hh, ← hq]
    rfl
  | n12 p q ihp ihq =>
    intro hc ht sup
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    funext goal
    simp only [runShape, ← hp, ← hq]
    rfl
  | mean p b q body k ihp ihq =>
    intro hc ht sup
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
    have h1 := ht b (by simp [trapBells])
    funext goal
    simp only [runShape, ← hp, ← hq, ← h1]
    rfl

end Comp
end SkaModel
end Formalization

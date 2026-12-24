import lemmas.Total.ShapeRun

/-!
# `+run-shape` reads the `pure` flags at the direct callees (helper k30, 2026-12-24)

`runShape_pure`: two environments that differ in `pure` only, and agree there at every direct callee of the nomm
(`infoB`), give one run.  The code table of the pill holds the flags of the bells WITH CODE; the driver's table
reads `flags`, which may know more bells.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock
open Formalization.SkaModel.Total (infoB)

theorem hinted_pureB {f f' : Bell → Option Bool} : ∀ nm : Nomm, (∀ b ∈ infoB nm, f b = f' b) →
    hinted f nm = hinted f' nm := by
  intro nm
  induction nm with
  | n2 p q info ihp ihq =>
    intro h
    rcases info with _ | ⟨b, k⟩
    · rfl
    · simp only [hinted, h b (by simp [infoB]), ihp fun c hc => h c (by simp [infoB, hc]),
        ihq fun c hc => h c (by simp [infoB, hc])]
  | n6 p q r ihp ihq ihr =>
    intro h
    simp only [hinted, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]),
      ihr fun c hc => h c (by simp [infoB, hc])]
  | n0 _ | n1 _ | n12 _ _ | mean _ _ _ _ _ => intro _; rfl
  | n3 p ihp | n4 p ihp | n11s _ p _ ihp => intro h; simp only [hinted, ihp fun c hc => h c (by simpa [infoB] using hc)]
  | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n10 _ p q ihp ihq | n11d _ p q _ ihp ihq =>
    intro h
    simp only [hinted, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc])]

section
variable {S : Type} [HoonSet S]

theorem lazePast_pure (env : ShapeEnv) (f' : Bell → Option Bool) {nm : Nomm} (h : ∀ b ∈ infoB nm, env.pure b = f' b)
    (l : Laze S) : lazePast { env with pure := f' } l nm = lazePast env l nm := by
  simp only [lazePast, hinted_pureB nm h]

theorem runShape_pure (env : ShapeEnv) (f' : Bell → Option Bool) : ∀ (nm : Nomm),
    (∀ b ∈ infoB nm, env.pure b = f' b) → ∀ (sup : Option Nomm) (goal : GoalS S),
    runShape (S := S) { env with pure := f' } sup nm goal = runShape env sup nm goal := by
  have pif : ∀ (l : Laze S) (n : Nomm), lazePastIf { env with pure := f' } l n = lazePastIf env l n := fun _ _ => rfl
  intro nm
  induction nm with
  | n0 a => intro _ _ _; simp only [runShape]
  | n1 k => intro _ _ _; simp only [runShape]
  | n2 p q info ihp ihq =>
    intro h sup goal
    have hp := ihp fun c hc => h c (by rcases info with _ | ⟨b, k⟩ <;> simp [infoB, hc])
    have hq := ihq fun c hc => h c (by rcases info with _ | ⟨b, k⟩ <;> simp [infoB, hc])
    have cp := lazePast_pure (S := S) env f' (nm := p) fun c hc => h c (by rcases info with _ | ⟨b, k⟩ <;> simp [infoB, hc])
    rcases info with _ | ⟨b, k⟩
    · simp only [runShape, hp, hq, cp]
    · have hb : f' b = env.pure b := (h b (by simp [infoB])).symm
      have hst : ∀ ned sur, softTest { env with pure := f' } p q b k ned sur sup = softTest env p q b k ned sur sup := by
        intro ned sur
        simp only [softTest, soundS, hinted_pureB p fun c hc => h c (by simp [infoB, hc]),
          hinted_pureB q fun c hc => h c (by simp [infoB, hc])]
      simp only [runShape, hp, hq, cp, hb, hst]
  | n3 p ihp => intro h sup goal; simp only [runShape, ihp h]
  | n4 p ihp => intro h sup goal; simp only [runShape, ihp h]
  | n6 p q r ihp ihq ihr =>
    intro h sup goal
    simp only [runShape, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]),
      ihr fun c hc => h c (by simp [infoB, hc]), sixShape, sixBranch]
  | cons p q ihp ihq =>
    intro h sup goal
    simp only [runShape, consNext, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := p) fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := q) fun c hc => h c (by simp [infoB, hc])]
  | n5 p q ihp ihq | n7 p q ihp ihq | n12 p q ihp ihq =>
    intro h sup goal
    simp only [runShape, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := p) fun c hc => h c (by simp [infoB, hc])]
  | n10 a v q ihv ihq =>
    intro h sup goal
    simp only [runShape, ihv fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := v) fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := q) fun c hc => h c (by simp [infoB, hc])]
  | n11s tag q body ihq => intro h sup goal; simp only [runShape, ihq h, pif]
  | n11d tag hn q body ihh ihq =>
    intro h sup goal
    simp only [runShape, ihh fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]), pif,
      lazePast_pure env f' (nm := hn) fun c hc => h c (by simp [infoB, hc])]
  | mean p b q body k ihp ihq =>
    intro h sup goal
    simp only [runShape, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]), pif]
    rfl
end

end Comp
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Comp.runShape_pure

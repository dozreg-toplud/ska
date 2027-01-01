import proofs.Total.ShapeRun

/-!
# `+run-shape` reads the `pure` flags at the direct callees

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
    (∀ b ∈ infoB nm, env.pure b = f' b) → ∀ (goal : GoalS S),
    runShape (S := S) { env with pure := f' } nm goal = runShape env nm goal := by
  have pif : ∀ (l : Laze S) (n : Nomm), lazePastIf { env with pure := f' } l n = lazePastIf env l n := fun _ _ => rfl
  intro nm
  induction nm with
  | n0 a => intro _ _; simp only [runShape]
  | n1 k => intro _ _; simp only [runShape]
  | n2 p q info ihp ihq =>
    intro h goal
    have hp := ihp fun c hc => h c (by rcases info with _ | ⟨b, k⟩ <;> simp [infoB, hc])
    have hq := ihq fun c hc => h c (by rcases info with _ | ⟨b, k⟩ <;> simp [infoB, hc])
    have cp := lazePast_pure (S := S) env f' (nm := p) fun c hc => h c (by rcases info with _ | ⟨b, k⟩ <;> simp [infoB, hc])
    rcases info with _ | ⟨b, k, a⟩
    · simp only [runShape, hp, hq, cp]
    · have hb : f' b = env.pure b := (h b (by simp [infoB])).symm
      have hst : ∀ ned sur, softTest { env with pure := f' } p q b k a ned sur = softTest env p q b k a ned sur := by
        intro ned sur
        simp only [softTest, hinted_pureB p fun c hc => h c (by simp [infoB, hc]),
          hinted_pureB q fun c hc => h c (by simp [infoB, hc])]
      simp only [runShape, hp, hq, cp, hb, hst]
  | n3 p ihp => intro h goal; simp only [runShape, ihp h]
  | n4 p ihp => intro h goal; simp only [runShape, ihp h]
  | n6 p q r ihp ihq ihr =>
    intro h goal
    simp only [runShape, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]),
      ihr fun c hc => h c (by simp [infoB, hc]), sixShape, sixBranch]
  | cons p q ihp ihq =>
    intro h goal
    simp only [runShape, consNext, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := p) fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := q) fun c hc => h c (by simp [infoB, hc])]
  | n5 p q ihp ihq | n7 p q ihp ihq | n12 p q ihp ihq =>
    intro h goal
    simp only [runShape, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := p) fun c hc => h c (by simp [infoB, hc])]
  | n10 a v q ihv ihq =>
    intro h goal
    simp only [runShape, ihv fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := v) fun c hc => h c (by simp [infoB, hc]),
      lazePast_pure env f' (nm := q) fun c hc => h c (by simp [infoB, hc])]
  | n11s tag q body ihq => intro h goal; simp only [runShape, ihq h, pif]
  | n11d tag hn q body ihh ihq =>
    intro h goal
    simp only [runShape, ihh fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]), pif,
      lazePast_pure env f' (nm := hn) fun c hc => h c (by simp [infoB, hc])]
  | mean p b q body k ihp ihq =>
    intro h goal
    simp only [runShape, ihp fun c hc => h c (by simp [infoB, hc]), ihq fun c hc => h c (by simp [infoB, hc]), pif]
    rfl

theorem layOfR_callees {rt rt' : Bell → Option Rets} : ∀ (nm : Nomm) (sub : Lay), (∀ b ∈ nommCallees nm, rt b = rt' b) →
    layOfR rt nm sub = layOfR rt' nm sub := by
  intro nm
  induction nm with
  | n0 _ | n1 _ | n3 _ _ | n4 _ _ | n5 _ _ _ _ | n12 _ _ _ _ => intro sub h; rfl
  | n11s _ q _ ih => intro sub h; exact ih sub h
  | n11d _ _ q _ _ ih => intro sub h; exact ih sub fun b hb => h b (List.mem_append_right _ hb)
  | mean _ _ q _ _ _ ih => intro sub h; exact ih sub fun b hb => h b (List.mem_append_right _ hb)
  | cons a b iha ihb | n7 a b iha ihb | n10 _ a b iha ihb =>
    intro sub h
    simp only [layOfR, iha _ fun b hb => h b (List.mem_append_left _ hb), ihb _ fun b hb => h b (List.mem_append_right _ hb)]
  | n6 _ q r _ iha ihb =>
    intro sub h
    simp only [layOfR, iha _ fun b hb => h b (List.mem_append_left _ (List.mem_append_right _ hb)),
      ihb _ fun b hb => h b (List.mem_append_right _ hb)]
  | n2 p q info _ _ =>
    intro sub h
    rcases info with _ | ⟨b, _ | k, a⟩
    · rfl
    · simp only [layOfR, h b (by simp [nommCallees])]
    · rfl

/-- `+run-shape` reads the shapes of the direct callees of its nomm only. -/
theorem runShape_callees (env : ShapeEnv) (rt' : Bell → Option Rets) : ∀ (nm : Nomm),
    (∀ b ∈ nommCallees nm, env.rets b = rt' b) → ∀ (goal : GoalS S),
    runShape (S := S) { env with rets := rt' } nm goal = runShape env nm goal := by
  have past : ∀ (l : Laze S) (n : Nomm), lazePast { env with rets := rt' } l n = lazePast env l n := fun _ _ => rfl
  have pif : ∀ (l : Laze S) (n : Nomm), lazePastIf { env with rets := rt' } l n = lazePastIf env l n := fun _ _ => rfl
  have soft : ∀ p q b k a ned sur, softTest { env with rets := rt' } p q b k a ned sur = softTest env p q b k a ned sur :=
    fun _ _ _ _ _ _ _ => rfl
  intro nm
  induction nm with
  | n0 a => intro _ _; simp only [runShape]
  | n1 k => intro _ _; simp only [runShape]
  | n2 p q info ihp ihq =>
    intro h goal
    have hp := ihp fun c hc => h c (by simp [nommCallees, hc])
    have hq := ihq fun c hc => h c (by simp [nommCallees, hc])
    rcases info with _ | ⟨b, k, a⟩
    · simp only [runShape, hp, hq, past]
    · simp only [runShape, hp, hq, past, soft]
  | n3 p ihp => intro h goal; simp only [runShape, ihp h]
  | n4 p ihp => intro h goal; simp only [runShape, ihp h]
  | n6 p q r ihp ihq ihr =>
    intro h goal
    have hq : ∀ sub, layOfR rt' q sub = layOfR env.rets q sub := fun sub =>
      (layOfR_callees q sub fun c hc => h c (by simp [nommCallees, hc])).symm
    have hr : ∀ sub, layOfR rt' r sub = layOfR env.rets r sub := fun sub =>
      (layOfR_callees r sub fun c hc => h c (by simp [nommCallees, hc])).symm
    simp only [runShape, ihp fun c hc => h c (by simp [nommCallees, hc]), ihq fun c hc => h c (by simp [nommCallees, hc]),
      ihr fun c hc => h c (by simp [nommCallees, hc]), sixShape, sixBranch, lazeLerf, hq, hr]
  | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n12 p q ihp ihq | n10 _ p q ihp ihq =>
    intro h goal
    simp only [runShape, consNext, ihp fun c hc => h c (by simp [nommCallees, hc]),
      ihq fun c hc => h c (by simp [nommCallees, hc]), past]
  | n11s tag q body ihq => intro h goal; simp only [runShape, ihq h, pif]
  | n11d tag hn q body ihh ihq =>
    intro h goal
    simp only [runShape, ihh fun c hc => h c (by simp [nommCallees, hc]), ihq fun c hc => h c (by simp [nommCallees, hc]), pif, past]
  | mean p b q body k ihp ihq =>
    intro h goal
    simp only [runShape, ihp fun c hc => h c (by simp [nommCallees, hc]), ihq fun c hc => h c (by simp [nommCallees, hc]), pif]
    rfl
end

end Comp
end SkaModel
end Formalization

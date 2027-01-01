import proofs.Sound.Optimizer.SwitchSane
import proofs.Sound.Optimizer.SafeWalks

/-!
# `+optimize` keeps the static bracket of the hints

`Safe bl 0 []` (`proofs/Sound/Interpreter/PairOf.lean`): block `0` may be entered with no open hint.  The passes of
the loop of `+optimize` keep it (`SafeStruct.lean`, `SafeWalks.lean`), and so does `+switch-chains`
(`switchChains_safe`, `SwitchSane.lean`).

* `driverHypS`: every field of `DriverHyp` at the block invariant of `driverHypX` (`PreSw.lean`) with the
  bracket beside it.
* `optLoop_safe`: the loop.
* **`optArm_safe`**: the arm of the poke model, on a straight with `OptPre`, `ArgsFree` and the clause of
  products in parts.
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Raw.RawStGenCheck

section Gen
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- **Every pass of the driver keeps the bracket**, beside the invariant of `driverHypX`. -/
theorem driverHypS {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick) (ht : P.trim = trimGuard)
    (hsw : P.switch = switchChains sfuel) (ρ : Nat → Nat) (L : List Nat) (N : Nat) (R : Shapes) (r : Rets) :
    DriverHyp fuel P (fun bl => ((TotInv bl ∧ RetsWf R r bl) ∧ TotOpt.StInv ρ L bl ∧ ArgsFree N bl) ∧
      SkaModel.Safe bl 0 []) TopoInvR :=
  have D := driverHypX (fuel := fuel) hpick ha ht hsw ρ L N R r
  { topo := fun bl topo hb h => D.topo bl topo hb.1 h
    hops := fun bl topo rev ch bl' hb hi h => by
      obtain ⟨k, d, t⟩ := D.hops bl topo rev ch bl' hb.1 hi h
      obtain ⟨m, hm, -⟩ := (hops_blocks hi.1.1.1 hi.1.1.2.1 h).zero
      exact ⟨k, ⟨d, hops_safe hi.1 h hb.2 Reach.zero m hm⟩, t⟩
    rub := fun bl topo rev ch bl' hb h => by
      obtain ⟨k, d, t⟩ := D.rub bl topo rev ch bl' hb.1 h
      exact ⟨k, ⟨d, rub_safe h hb.2⟩, t⟩
    middle := fun bl topo rev ch bl' hb h => by
      obtain ⟨k, d, t⟩ := D.middle bl topo rev ch bl' hb.1 h
      exact ⟨k, ⟨d, mid_safe h hb.2⟩, t⟩
    alias := fun n bl topo rev f bl' hb hi h => by
      obtain ⟨k, d, t⟩ := D.alias n bl topo rev f bl' hb.1 hi h
      have h' := h
      rw [ha] at h'
      unfold aliasM at h'
      obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h'
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      obtain ⟨_l, _g2, _b0, _st0, _rb, _rf, _e1, _e2, _e3, _e4, _e5, _e6, _e7, hg0⟩ := alias_zero hi.1.1 hg
      exact ⟨k, ⟨d, alias_safe hi hg hb.2 (by rw [hg0]; rfl)⟩, t⟩
    trim := fun bl topo rev bl' hb hi h => by
      obtain ⟨k, d, t⟩ := D.trim bl topo rev bl' hb.1 hi h
      have h' := h
      rw [ht] at h'
      exact ⟨k, ⟨d, trim_safe hi.1.1 (show trimTraceHints bl topo rev = some bl' from h') hb.2⟩, t⟩
    dead := fun bl topo rev bl' hb hi h => by
      obtain ⟨k, d, t⟩ := D.dead bl topo rev bl' hb.1 hi h
      exact ⟨k, ⟨d, dead_safe hi.1.1 h hb.2 Reach.zero⟩, t⟩
    switch := fun bl bl' hb h => D.switch bl bl' hb.1 h }

/-- **The loop of `+optimize` keeps the bracket.** -/
theorem optLoop_safe {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick) (ht : P.trim = trimGuard)
    (hsw : P.switch = switchChains sfuel) {ρ : Nat → Nat} {L : List Nat} {N n : Nat} {s s' : Straight Map}
    {R : Shapes} {r : Rets} (hT : TotInv s.blocks) (hW : RetsWf R r s.blocks) (hI : TotOpt.StInv ρ L s.blocks)
    (hA : ArgsFree N s.blocks) (hS : SkaModel.Safe s.blocks 0 []) (h : optLoop fuel P n s = some s') :
    SkaModel.Safe s'.blocks 0 [] :=
  (optLoop_keeps (driverHypS (fuel := fuel) hpick ha ht hsw ρ L N R r) n s s' ⟨⟨⟨hT, hW⟩, hI, hA⟩, hS⟩ h).2.2

end Gen

/-- **The arm of the poke model keeps the bracket**: on a straight with `OptPre`, `ArgsFree` and the clause of
products in parts whose block `0` may be entered with no open hint, the code that `+optimize` returns has the
same. -/
theorem optArm_safe {s s' : Straight TM} (hok : Total.OptPre s) {R : Shapes} {r : Rets}
    (hW : RetsWf R r s.blocks) (hA : ArgsFree s.nargs s.blocks)
    (ho : Total.optArm Total.passesH s = some s') (hS : SkaModel.Safe s.blocks 0 []) :
    SkaModel.Safe s'.blocks 0 [] := by
  obtain ⟨ρ, L, hI, hJ, -⟩ := hok
  obtain ⟨F, sf, h⟩ := optArm_some ho
  have hT : TotInv s.blocks := ⟨⟨hJ.1.1, trivial⟩, defFirst_same hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩
  simp only [optimizeF, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨s1, h1, bl', hsw, rfl⟩ := h
  have hP : PreSw s.nargs R r s1.blocks :=
    optLoop_preSw (sfuel := sf) (P := Total.passesH sf) Total.pickH_mem rfl rfl rfl hT hW hI hA h1
  have h2 := optLoop_safe (sfuel := sf) (P := Total.passesH sf) Total.pickH_mem rfl rfl rfl hT hW hI hA hS h1
  exact switchChains_safe hP hsw h2

end Opt
end SkaModel
end Formalization

import lemmas.Link.Mold.OptOnce

/-!
# The glue of the optimizer IS the model where no block ends in `%lti` (helper k23)

`optOnceG` and `optimizeG` of lemmas/Link/Mold/OptOnce.lean at the model's passes are `Opt.optimizeOnce` and
`Opt.optimizeF`, over an invariant `I` of the blocks that every pass keeps and that excludes `%lti` (`+get-jmps` of the
Nock answers there, the model's does not: the side condition of `+bb-topo` and `+rev-cfg`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

/-- The passes keep `I`, and `I` excludes `%lti`. -/
structure KeepI (fuel : Nat) (P : Passes (TreapMap Hoon.mugF)) (I : BlM → Prop) : Prop where
  noLti : ∀ b, I b → ∀ o x, HoonMap.get b o = some x → ∀ n s z o', x.fin ≠ Termin.lti n s z o'
  hops : ∀ b rev topo r, I b → removeHops fuel b rev topo = some r → I r.2
  rub : ∀ b r, I b → removeUselessBranching b = some r → I r.2
  mid : ∀ b r, I b → removeEmptyMiddle fuel b = some r → I r.2
  ali : ∀ n b rev topo r, I b → P.alias n b rev topo = some r → I r.2
  tri : ∀ b topo rev r, I b → P.trim b topo rev = some r → I r
  dea : ∀ b l r, I b → removeDeadCode b l = some r → I r

variable {fuel : Nat} {P : Passes (TreapMap Hoon.mugF)} {I : BlM → Prop}

theorem revSy_eq (K : KeepI fuel P I) {b : BlM} (h : I b) (topo : List Nat) : revCfgC b (syL topo) = revCfg b topo := by
  rw [revCfgC_eq b _ (K.noLti b h)]
  exact revCfgT_eq b topo

theorem structG_eq (K : KeepI fuel P I) : ∀ (n : Nat) (bl : BlM) (tt : List Nat) (rev : RevM), I bl →
    structG (removeEmptyMiddle fuel) fuel n bl tt rev
      = (structLoop fuel n bl (0 :: tt) rev).map fun r => ((r.1, r.2.1), r.2.2)
  | 0, _, _, _, _ => rfl
  | n + 1, bl, tt, rev, hb => by
    rw [structG, structLoop, removeHopsT_eq]
    cases h1 : removeHops fuel bl rev (0 :: tt) with
    | none => rfl
    | some r1 =>
      obtain ⟨c1, b1⟩ := r1
      have i1 := K.hops _ _ _ _ hb h1
      simp only [Option.bind_some]
      cases h2 : removeUselessBranching b1 with
      | none => rfl
      | some r2 =>
        obtain ⟨c2, b2⟩ := r2
        have i2 := K.rub _ _ i1 h2
        simp only [Option.bind_some]
        cases h3 : removeEmptyMiddle fuel b2 with
        | none => rfl
        | some r3 =>
          obtain ⟨c3, b3⟩ := r3
          have i3 := K.mid _ _ i2 h3
          simp only [Option.bind_some]
          have ht := bbTopoC_eq (S := LS) fuel b3 (K.noLti b3 i3)
          cases hc : (c1 || c2 || c3) with
          | false => simp
          | true =>
            simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
            rw [← ht]
            cases h4 : bbTopoC LS fuel b3 with
            | none => rfl
            | some t =>
              obtain ⟨t2, rfl⟩ := bbTopoC_head h4
              simp only [Option.bind_some, revSy_eq K i3]
              exact structG_eq K n b3 t2 _ i3

/-- **`+optimize-once`: the glue at the model's passes is the model.** -/
theorem optOnceG_eq (K : KeepI fuel P I) (s : Straight (TreapMap Hoon.mugF)) (hb : I s.blocks)
    (kstruct : ∀ n b topo rev r, I b → structLoop fuel n b topo rev = some r → I r.2.2) :
    optOnceG (removeEmptyMiddle fuel) P.alias P.trim removeDeadCode fuel s = optimizeOnce fuel P s := by
  have ht := bbTopoC_eq (S := LS) fuel s.blocks (K.noLti _ hb)
  unfold optOnceG optimizeOnce
  rw [← ht]
  cases h4 : bbTopoC LS fuel s.blocks with
  | none => rfl
  | some t =>
    obtain ⟨tt, rfl⟩ := bbTopoC_head h4
    simp only [Option.bind_some, revSy_eq K hb, structG_eq K _ _ _ _ hb]
    cases h5 : structLoop fuel fuel s.blocks (0 :: tt) (revCfg s.blocks (0 :: tt)) with
    | none => rfl
    | some r =>
      have ir := kstruct _ _ _ _ _ hb h5
      simp only [Option.map_some, Option.bind_some]
      cases h6 : P.alias s.nargs r.2.2 r.2.1 r.1 with
      | none => rfl
      | some ra =>
        have ia := K.ali _ _ _ _ _ ir h6
        simp only [Option.bind_some, revSy_eq K ia, removeHopsT_eq]
        rfl

theorem structLoop_keepI (K : KeepI fuel P I) : ∀ n b topo rev r, I b → structLoop fuel n b topo rev = some r → I r.2.2
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, b, topo, rev, r, hb, h => by
    simp only [structLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, r2, h2, r3, h3, h⟩ := h
    have i3 := K.mid _ _ (K.rub _ _ (K.hops _ _ _ _ hb h1) h2) h3
    split at h
    · cases h; exact i3
    · obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
      exact structLoop_keepI K n _ _ _ _ i3 h

theorem optOnce_keepI (K : KeepI fuel P I) {s : Straight (TreapMap Hoon.mugF)} {r : Bool × Straight (TreapMap Hoon.mugF)}
    (hb : I s.blocks) (h : optimizeOnce fuel P s = some r) : I r.2.blocks := by
  simp only [optimizeOnce, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, r0, h0, ra, h1, bt, h2, bd, h3, r1, h4, r2, h5, r3, h6, rfl⟩ := h
  exact K.mid _ _ (K.rub _ _ (K.hops _ _ _ _ (K.dea _ _ _ (K.tri _ _ _ _ (K.ali _ _ _ _ _
    (structLoop_keepI K _ _ _ _ _ hb h0) h1) h2) h3) h4) h5) h6

theorem optLoopG_eq (K : KeepI fuel P I)
    (onc : Straight (TreapMap Hoon.mugF) → Option (Bool × Straight (TreapMap Hoon.mugF)))
    (ho : ∀ s, I s.blocks → onc s = optimizeOnce fuel P s) : ∀ (n : Nat) (s : Straight (TreapMap Hoon.mugF)), I s.blocks →
      optLoopG onc n s = optLoop fuel P n s
  | 0, _, _ => rfl
  | n + 1, s, hb => by
    rw [optLoopG, optLoop, ho s hb]
    cases h : optimizeOnce fuel P s with
    | none => rfl
    | some r =>
      obtain ⟨c, s2⟩ := r
      have i2 := optOnce_keepI K hb h
      cases c with
      | true => simp only [Option.bind_some, if_true]; exact optLoopG_eq K onc ho n s2 i2
      | false => simp

/-- **`+optimize`: the glue at the model's passes is the model.** -/
theorem optimizeG_eq (K : KeepI fuel P I) (s : Straight (TreapMap Hoon.mugF)) (hb : I s.blocks) :
    optimizeG (optOnceG (removeEmptyMiddle fuel) P.alias P.trim removeDeadCode fuel) P.switch fuel s
      = optimizeF fuel P s := by
  unfold optimizeG optimizeF
  rw [optLoopG_eq K _ (fun s h => optOnceG_eq K s h (structLoop_keepI K)) fuel s hb]
  rfl

end Link
end Formalization

#print axioms Formalization.Link.optimizeG_eq
#print axioms Formalization.Link.optOnceG_eq

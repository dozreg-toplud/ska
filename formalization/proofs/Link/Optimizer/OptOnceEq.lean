import proofs.Link.Optimizer.OptOnce
import proofs.Link.Optimizer.DoxNe
import proofs.Sound.Optimizer.OptAliasBrz
import proofs.Sound.Optimizer.OptTrimBr
import proofs.Total.OptPasses

/-!
# The glue of the optimizer IS the model where no block ends in `%lti` or in a `%dox` of no registers

`optOnceG` and `optimizeG` of proofs/Link/Optimizer/OptOnce.lean at the model's passes are `Opt.optimizeOnce` and
`Opt.optimizeF`, on blocks with `LinkOK` (`proofs/Link/Optimizer/DoxNe.lean`): `Opt.NoLti` (`+get-jmps` of the Nock
answers at `%lti`, the model's does not: the side condition of `+bb-topo` and `+rev-cfg`), and no `%dox` with an empty
list (the side condition of `+alias`).  The passes keep the first part by `nolti_rub`, `nolti_mid`, `nolti_shape` of
proofs/Sound/Optimizer/OptAliasLti.lean and `aliasM_noLti`, the second by the lemmas of `DoxNe.lean`.  The caller
supplies `LinkOK s.blocks` at the entry: `linkOK_of_ok` of proofs/Link/Poke/Opt.lean gives it from the input invariant
of `+optimize`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

/-- The two passes that the driver takes as parameters keep `LinkOK`. -/
structure KeepN (P : Passes (TreapMap Hoon.mugF)) : Prop where
  ali : ∀ n b rev topo r, LinkOK b → P.alias n b rev topo = some r → LinkOK r.2
  tri : ∀ b topo rev r, LinkOK b → P.trim b topo rev = some r → LinkOK r

variable {fuel : Nat} {P : Passes (TreapMap Hoon.mugF)}

theorem kHops {b : BlM} {rev : RevM} {topo : List Nat} {r : Bool × BlM} (h : LinkOK b)
    (e : removeHops fuel b rev topo = some r) : LinkOK r.2 :=
  ⟨hops_ends (P := fun f => ∀ n s z o', f ≠ Termin.lti n s z o') h.1 (ch := r.1) (b' := r.2) e,
    hops_ends (P := fun f => ∀ n, f ≠ Termin.dox [] n) h.2 (ch := r.1) (b' := r.2) e⟩
theorem kRub {b : BlM} {r : Bool × BlM} (h : LinkOK b) (e : removeUselessBranching b = some r) : LinkOK r.2 :=
  ⟨Opt.nolti_rub (ch := r.1) (bl' := r.2) h.1 e, doxNe_rub (ch := r.1) (bl' := r.2) h.2 e⟩
theorem kMid {b : BlM} {r : Bool × BlM} (h : LinkOK b) (e : removeEmptyMiddle fuel b = some r) : LinkOK r.2 :=
  ⟨Opt.nolti_mid (ch := r.1) (bl' := r.2) h.1 e, doxNe_mid (ch := r.1) (bl' := r.2) h.2 e⟩
theorem kDea {b r : BlM} {l : List Nat} (h : LinkOK b) (e : removeDeadCode b l = some r) : LinkOK r :=
  ⟨Opt.nolti_shape h.1 (Opt.dead_shape e).1, doxNe_shape h.2 (Opt.dead_shape e).1⟩

theorem revSy_eq {b : BlM} (h : Opt.NoLti b) (topo : List Nat) : revCfgC b (syL topo) = revCfg b topo := by
  rw [revCfgC_eq b _ h]
  exact revCfgT_eq b topo

theorem structG_eq (K : KeepN P) : ∀ (n : Nat) (bl : BlM) (tt : List Nat) (rev : RevM), LinkOK bl →
    structG (removeEmptyMiddle fuel) fuel n bl tt rev
      = (structLoop fuel n bl (0 :: tt) rev).map fun r => ((r.1, r.2.1), r.2.2)
  | 0, _, _, _, _ => rfl
  | n + 1, bl, tt, rev, hb => by
    rw [structG, structLoop, removeHopsT_eq]
    cases h1 : removeHops fuel bl rev (0 :: tt) with
    | none => rfl
    | some r1 =>
      obtain ⟨c1, b1⟩ := r1
      have i1 := kHops hb h1
      simp only [Option.bind_some]
      cases h2 : removeUselessBranching b1 with
      | none => rfl
      | some r2 =>
        obtain ⟨c2, b2⟩ := r2
        have i2 := kRub i1 h2
        simp only [Option.bind_some]
        cases h3 : removeEmptyMiddle fuel b2 with
        | none => rfl
        | some r3 =>
          obtain ⟨c3, b3⟩ := r3
          have i3 := kMid i2 h3
          simp only [Option.bind_some]
          have ht := bbTopoC_eq (S := LS) fuel b3 i3.1
          cases hc : (c1 || c2 || c3) with
          | false => simp
          | true =>
            simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
            rw [← ht]
            cases h4 : bbTopoC LS fuel b3 with
            | none => rfl
            | some t =>
              obtain ⟨t2, rfl⟩ := bbTopoC_head h4
              simp only [Option.bind_some, revSy_eq i3.1]
              exact structG_eq K n b3 t2 _ i3

/-- **`+optimize-once`: the glue at the model's passes is the model.** -/
theorem optOnceG_eq (K : KeepN P) (s : Straight (TreapMap Hoon.mugF)) (hb : LinkOK s.blocks)
    (kstruct : ∀ (n : Nat) (b : BlM) (topo : List Nat) (rev : RevM) (r : List Nat × RevM × BlM), LinkOK b → structLoop fuel n b topo rev = some r → LinkOK r.2.2) :
    optOnceG (removeEmptyMiddle fuel) P.alias P.trim removeDeadCode fuel s = optimizeOnce fuel P s := by
  have ht := bbTopoC_eq (S := LS) fuel s.blocks hb.1
  unfold optOnceG optimizeOnce
  rw [← ht]
  cases h4 : bbTopoC LS fuel s.blocks with
  | none => rfl
  | some t =>
    obtain ⟨tt, rfl⟩ := bbTopoC_head h4
    simp only [Option.bind_some, revSy_eq hb.1, structG_eq K _ _ _ _ hb]
    cases h5 : structLoop fuel fuel s.blocks (0 :: tt) (revCfg s.blocks (0 :: tt)) with
    | none => rfl
    | some r =>
      have ir := kstruct _ _ _ _ _ hb h5
      simp only [Option.map_some, Option.bind_some]
      cases h6 : P.alias s.nargs r.2.2 r.2.1 r.1 with
      | none => rfl
      | some ra =>
        have ia := K.ali _ _ _ _ _ ir h6
        simp only [Option.bind_some, revSy_eq ia.1, removeHopsT_eq]
        rfl

theorem structLoop_keepI (K : KeepN P) : ∀ (n : Nat) (b : BlM) (topo : List Nat) (rev : RevM) (r : List Nat × RevM × BlM),
    LinkOK b → structLoop fuel n b topo rev = some r → LinkOK r.2.2
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, b, topo, rev, r, hb, h => by
    simp only [structLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, r2, h2, r3, h3, h⟩ := h
    have i3 := kMid (kRub (kHops hb h1) h2) h3
    split at h
    · cases h; exact i3
    · obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
      exact structLoop_keepI K n _ _ _ _ i3 h

theorem optOnce_keepI (K : KeepN P) {s : Straight (TreapMap Hoon.mugF)} {r : Bool × Straight (TreapMap Hoon.mugF)}
    (hb : LinkOK s.blocks) (h : optimizeOnce fuel P s = some r) : LinkOK r.2.blocks := by
  simp only [optimizeOnce, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, r0, h0, ra, h1, bt, h2, bd, h3, r1, h4, r2, h5, r3, h6, rfl⟩ := h
  exact kMid (kRub (kHops (kDea (K.tri _ _ _ _ (K.ali _ _ _ _ _
    (structLoop_keepI K _ _ _ _ _ hb h0) h1) h2) h3) h4) h5) h6

theorem optLoopG_eq (K : KeepN P)
    (onc : Straight (TreapMap Hoon.mugF) → Option (Bool × Straight (TreapMap Hoon.mugF)))
    (ho : ∀ s, LinkOK s.blocks → onc s = optimizeOnce fuel P s) : ∀ (n : Nat) (s : Straight (TreapMap Hoon.mugF)), LinkOK s.blocks →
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
      | true => simp only [Option.bind_some, ite_true]; exact optLoopG_eq K onc ho n s2 i2
      | false => simp

/-- The Hoon's `+alias` and `+trim-trace-hints` keep `LinkOK`. -/
theorem keepN_passesH (sfuel : Nat) : KeepN (Total.passesH sfuel) where
  ali := fun _ _ _ _ _ h e => ⟨aliasM_noLti h.1 e, doxNe_alias h.2 e⟩
  tri := fun b topo rev r h e => by
    have e2 : trimTraceHints b topo rev = some r := e
    exact ⟨Opt.nolti_shape h.1 (Opt.trim_shape e2).1, doxNe_shape h.2 (Opt.trim_shape e2).1⟩

end Link
end Formalization

import lemmas.Link.Mold.OptOnce
import lemmas.Ska.OptAliasBrz
import lemmas.Ska.OptTrimGuard
import lemmas.Total.OptPasses

/-!
# The glue of the optimizer IS the model where no block ends in `%lti` (helper k23)

`optOnceG` and `optimizeG` of lemmas/Link/Mold/OptOnce.lean at the model's passes are `Opt.optimizeOnce` and
`Opt.optimizeF`, on blocks with `Opt.NoLti` (`+get-jmps` of the Nock answers at `%lti`, the model's does not: the side
condition of `+bb-topo` and `+rev-cfg`).  That the passes keep it is known (`nolti_rub`, `nolti_mid`, `nolti_shape` of
lemmas/Ska/OptAliasLti.lean, `aliasM_noLti`); `noltiHops` is `noLti_hops` of the unbuilt lemmas/Compiler/OptLinkNoLti.lean
at `Opt.NoLti` (`nolti_hops` of OptAliasLti asks that `topo` has no copies and begins with 0).  THE CALLER OWES
`Opt.NoLti s.blocks` at the entry: `finishLUCH_noLti`, `finishLFC_noLti`, `finishLFCS2_noLti` of
lemmas/Ska/NoLtiStraight.lean say it of the code of the emission, but that file does not build at the relinked model (it
imports lemmas/Ska/CompModel.lean).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

/-- The two passes that the driver takes as parameters keep `Opt.NoLti`. -/
structure KeepN (P : Passes (TreapMap Hoon.mugF)) : Prop where
  ali : ∀ n b rev topo r, Opt.NoLti b → P.alias n b rev topo = some r → Opt.NoLti r.2
  tri : ∀ b topo rev r, Opt.NoLti b → P.trim b topo rev = some r → Opt.NoLti r

variable {fuel : Nat} {P : Passes (TreapMap Hoon.mugF)}

theorem hopChain_nolti {bl : BlM} {rev : RevM} (hl : Opt.NoLti bl) :
    ∀ (n o : Nat) (bnew : Blob) (segs : List (List Pole)) (saw : List Nat) (r : Blob × List Nat),
    hopChain bl rev n o bnew segs saw = some r → (∀ n s z o', bnew.fin ≠ Termin.lti n s z o') →
      ∀ n s z o', r.1.fin ≠ Termin.lti n s z o' := by
  intro n
  induction n with
  | zero => intro o bnew segs saw r h; simp [hopChain] at h
  | succ n ih =>
    intro o bnew segs saw r h hf
    simp only [hopChain] at h
    split at h
    · split at h
      · cases h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; simpa [hopDone] using hf
        · obtain ⟨b1, hb1, h2⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨seg, -, h3⟩ := Option.bind_eq_some_iff.mp h2
          exact ih _ _ _ _ _ h3 (hl _ b1 hb1)
    · simp only [Option.some.injEq] at h; subst h; simpa [hopDone] using hf

theorem noltiHops {b : BlM} {rev : RevM} {topo : List Nat} {ch : Bool} {b' : BlM} (hl : Opt.NoLti b)
    (h : removeHops fuel b rev topo = some (ch, b')) : Opt.NoLti b' := by
  unfold removeHops at h
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  have key : ∀ (l : List Nat) (acc r : BlM × List Nat), Opt.NoLti acc.1 →
      l.foldlM (hopsStep fuel b rev) acc = some r → Opt.NoLti r.1 := by
    intro l
    induction l with
    | nil => intro acc r ha h; simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact ha
    | cons o l ih =>
      intro acc r ha h
      simp only [List.foldlM_cons] at h
      cases e1 : hopsStep fuel b rev acc o with
      | none => rw [e1] at h; cases h
      | some a1 =>
        rw [e1] at h
        refine ih a1 r ?_ h
        unfold hopsStep at e1
        split at e1
        · simp only [Option.some.injEq] at e1; subst e1; exact ha
        · obtain ⟨b1, hb, h2⟩ := Option.bind_eq_some_iff.mp e1
          obtain ⟨rc, hrc, rfl⟩ := Option.map_eq_some_iff.mp h2
          intro k b2 hb2
          simp only [HoonMap.get_put] at hb2
          split at hb2
          · simp only [Option.some.injEq] at hb2; subst hb2
            exact hopChain_nolti hl fuel o b1 [] acc.2 rc hrc (hl o b1 hb)
          · exact ha k b2 hb2
  exact key topo (HoonMap.empty, []) r (fun k b hb => by simp [HoonMap.get_empty] at hb) hr

theorem kHops {b : BlM} {rev : RevM} {topo : List Nat} {r : Bool × BlM} (h : Opt.NoLti b)
    (e : removeHops fuel b rev topo = some r) : Opt.NoLti r.2 := noltiHops (ch := r.1) (b' := r.2) h e
theorem kRub {b : BlM} {r : Bool × BlM} (h : Opt.NoLti b) (e : removeUselessBranching b = some r) : Opt.NoLti r.2 :=
  Opt.nolti_rub (ch := r.1) (bl' := r.2) h e
theorem kMid {b : BlM} {r : Bool × BlM} (h : Opt.NoLti b) (e : removeEmptyMiddle fuel b = some r) : Opt.NoLti r.2 :=
  Opt.nolti_mid (ch := r.1) (bl' := r.2) h e
theorem kDea {b r : BlM} {l : List Nat} (h : Opt.NoLti b) (e : removeDeadCode b l = some r) : Opt.NoLti r :=
  Opt.nolti_shape h (Opt.dead_shape e).1

theorem revSy_eq {b : BlM} (h : Opt.NoLti b) (topo : List Nat) : revCfgC b (syL topo) = revCfg b topo := by
  rw [revCfgC_eq b _ h]
  exact revCfgT_eq b topo

theorem structG_eq (K : KeepN P) : ∀ (n : Nat) (bl : BlM) (tt : List Nat) (rev : RevM), Opt.NoLti bl →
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
          have ht := bbTopoC_eq (S := LS) fuel b3 i3
          cases hc : (c1 || c2 || c3) with
          | false => simp
          | true =>
            simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
            rw [← ht]
            cases h4 : bbTopoC LS fuel b3 with
            | none => rfl
            | some t =>
              obtain ⟨t2, rfl⟩ := bbTopoC_head h4
              simp only [Option.bind_some, revSy_eq i3]
              exact structG_eq K n b3 t2 _ i3

/-- **`+optimize-once`: the glue at the model's passes is the model.** -/
theorem optOnceG_eq (K : KeepN P) (s : Straight (TreapMap Hoon.mugF)) (hb : Opt.NoLti s.blocks)
    (kstruct : ∀ (n : Nat) (b : BlM) (topo : List Nat) (rev : RevM) (r : List Nat × RevM × BlM), Opt.NoLti b → structLoop fuel n b topo rev = some r → Opt.NoLti r.2.2) :
    optOnceG (removeEmptyMiddle fuel) P.alias P.trim removeDeadCode fuel s = optimizeOnce fuel P s := by
  have ht := bbTopoC_eq (S := LS) fuel s.blocks hb
  unfold optOnceG optimizeOnce
  rw [← ht]
  cases h4 : bbTopoC LS fuel s.blocks with
  | none => rfl
  | some t =>
    obtain ⟨tt, rfl⟩ := bbTopoC_head h4
    simp only [Option.bind_some, revSy_eq hb, structG_eq K _ _ _ _ hb]
    cases h5 : structLoop fuel fuel s.blocks (0 :: tt) (revCfg s.blocks (0 :: tt)) with
    | none => rfl
    | some r =>
      have ir := kstruct _ _ _ _ _ hb h5
      simp only [Option.map_some, Option.bind_some]
      cases h6 : P.alias s.nargs r.2.2 r.2.1 r.1 with
      | none => rfl
      | some ra =>
        have ia := K.ali _ _ _ _ _ ir h6
        simp only [Option.bind_some, revSy_eq ia, removeHopsT_eq]
        rfl

theorem structLoop_keepI (K : KeepN P) : ∀ (n : Nat) (b : BlM) (topo : List Nat) (rev : RevM) (r : List Nat × RevM × BlM),
    Opt.NoLti b → structLoop fuel n b topo rev = some r → Opt.NoLti r.2.2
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
    (hb : Opt.NoLti s.blocks) (h : optimizeOnce fuel P s = some r) : Opt.NoLti r.2.blocks := by
  simp only [optimizeOnce, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, r0, h0, ra, h1, bt, h2, bd, h3, r1, h4, r2, h5, r3, h6, rfl⟩ := h
  exact kMid (kRub (kHops (kDea (K.tri _ _ _ _ (K.ali _ _ _ _ _
    (structLoop_keepI K _ _ _ _ _ hb h0) h1) h2) h3) h4) h5) h6

theorem optLoopG_eq (K : KeepN P)
    (onc : Straight (TreapMap Hoon.mugF) → Option (Bool × Straight (TreapMap Hoon.mugF)))
    (ho : ∀ s, Opt.NoLti s.blocks → onc s = optimizeOnce fuel P s) : ∀ (n : Nat) (s : Straight (TreapMap Hoon.mugF)), Opt.NoLti s.blocks →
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
theorem optimizeG_eq (K : KeepN P) (s : Straight (TreapMap Hoon.mugF)) (hb : Opt.NoLti s.blocks) :
    optimizeG (optOnceG (removeEmptyMiddle fuel) P.alias P.trim removeDeadCode fuel) P.switch fuel s
      = optimizeF fuel P s := by
  unfold optimizeG optimizeF
  rw [optLoopG_eq K _ (fun s h => optOnceG_eq K s h (structLoop_keepI K)) fuel s hb]
  rfl

/-- The Hoon's `+alias` and `+trim-trace-hints` keep `Opt.NoLti`. -/
theorem keepN_passesH (sfuel : Nat) : KeepN (Total.passesH sfuel) where
  ali := fun _ _ _ _ _ h e => aliasM_noLti h e
  tri := fun b topo rev r h e => by
    rcases trimGuard_cases (show trimGuard b topo rev = some r from e) with ⟨_, _, _, e2⟩ | ⟨e2, _⟩
    · exact Opt.nolti_shape h (Opt.trim_shape e2).1
    · exact e2 ▸ h

/-- **`+optimize` with the Hoon's passes: the glue is `optimizeH`**, on blocks with no `%lti`. -/
theorem optimizeG_eqH (fuel sfuel : Nat) (s : Straight (TreapMap Hoon.mugF)) (hb : Opt.NoLti s.blocks) :
    optimizeG (optOnceG (removeEmptyMiddle fuel) (Total.passesH sfuel).alias (Total.passesH sfuel).trim removeDeadCode fuel)
      (Total.passesH sfuel).switch fuel s = Total.optimizeH fuel sfuel s :=
  optimizeG_eq (keepN_passesH sfuel) s hb

end Link
end Formalization

#print axioms Formalization.Link.optimizeG_eqH
#print axioms Formalization.Link.optimizeG_eq
#print axioms Formalization.Link.optOnceG_eq

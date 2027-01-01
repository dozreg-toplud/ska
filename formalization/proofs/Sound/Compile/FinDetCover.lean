import proofs.Sound.Compile.FinDetWalk
import proofs.Sound.Compile.FinGate
import proofs.Sound.Compile.FinEnvPure
import proofs.Total.ColTree
import proofs.Total.CoHeld
import proofs.Total.HeldKept

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET), part (b): the need of a member covers its laze

`TreeTab` (`FinDetTree.lean`) asks, of the laze `lb` of a bell's run of `+run-shape`, that two subjects which fit
the bell's sock and agree at the bell's need agree at `lb` (`AgrL`).  The need is made of the laze by
`+laze-collapse` (to its fixed point) and `+bake-need-ord` (`sweepRes`, `proofs/Model/Ska/MemberSweep.lean`).
This file proves that passage:

* `leO_agO`: agreement at a shape gives agreement at every shape under it in the order `LeO` of `proofs/Total`
  (`proofs/Total/LaxOrd.lean`); `inO_agA`: agreement at a shape that answers a look (`InO`) gives agreement at the
  look;
* `lazeCol_cover`: the product of `+laze-collapse` is above the sure need of the laze and of every entry, and answers
  every look that the cape does not know.  It is `shapeCol_cover` (`proofs/Total/ColTree.lean`) said of a `laze`: the
  same four lemmas (`waysToI1_cover`, `i12_cover`, `orig_cover`, `leO_laxOut`); the fixed point is not read;
* `bake_agO`: `+bake-need-ord` drops only what two subjects that fit the sock share: a part that the sock knows
  wholly.  A pair that bakes to `%none` keeps the cell: the cape knows something under it, and the cape is
  NORMALIZED (`capeNorm`: for the cape `[| |]` an atom fits, and the claim is false);
* a look that the cape knows is at a place that every subject that fits a normalized cape has (`axeInCape_slot`,
  `FinGate.lean`);
* `cover_laze`: the three together; `sweep_cover`: at the record of `member` in a `%must` sweep, with the tree of
  `FinDetWalk.lean`: the clauses of `TreeTab` at the sweep's own shape.

No hypothesis beyond (S-STATIC) (`ShOK`) and the normal cape of the bell.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total

/-! ## 1. The order of shapes, the looks -/

/-- **Agreement goes down the order of shapes.** -/
theorem leO_agO : ∀ (t s : NeedOrd) (x y : Noun), LeO t s → agO s x y → agO t x y := by
  intro t
  induction t with
  | none => intro s x y _ _; simp only [agO]
  | this =>
    intro s x y hl h
    cases s <;> simp only [LeO] at hl <;> simp only [agO] at h ⊢ <;> exact h
  | both a b _ _ =>
    intro s x y hl h
    cases s <;> simp only [LeO] at hl <;> simp only [agO] at h ⊢ <;> exact h
  | pair tp tq ihp ihq =>
    intro s x y hl h
    cases s with
    | none => simp only [LeO] at hl
    | this => simp only [agO] at h; exact agO_eq h
    | both _ _ => simp only [agO] at h; exact agO_eq h
    | lax _ _ => simp only [LeO] at hl
    | pair sp sq =>
      simp only [LeO] at hl
      simp only [agO] at h ⊢
      rcases h with h | ⟨a, b, c, d, rfl, rfl, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, c, d, rfl, rfl, ihp _ _ _ hl.1 h1, ihq _ _ _ hl.2 h2⟩
  | lax tp tq ihp ihq =>
    intro s x y hl h
    cases s with
    | none => simp only [LeO] at hl
    | this => simp only [agO] at h; exact agO_eq h
    | both _ _ => simp only [agO] at h; exact agO_eq h
    | lax sp sq =>
      simp only [LeO] at hl
      simp only [agO] at h ⊢
      rcases h with h | ⟨a, b, c, d, rfl, rfl, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, c, d, rfl, rfl, ihp _ _ _ hl.1 h1, ihq _ _ _ hl.2 h2⟩
    | pair sp sq =>
      simp only [LeO] at hl
      simp only [agO] at h ⊢
      rcases h with h | ⟨a, b, c, d, rfl, rfl, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, c, d, rfl, rfl, ihp _ _ _ hl.1 h1, ihq _ _ _ hl.2 h2⟩

/-- Two nouns that agree at a shape whose noun can be consed are equal: nothing of the noun is left out. -/
theorem agO_full : ∀ (s : NeedOrd) (x y : Noun), FullO s = true → agO s x y → x = y := by
  intro s
  induction s with
  | none => intro x y hf _; simp [FullO] at hf
  | lax _ _ _ _ => intro x y hf _; simp [FullO] at hf
  | this => intro x y _ h; simp only [agO] at h; exact h
  | both _ _ _ _ => intro x y _ h; simp only [agO] at h; exact h
  | pair p q ihp ihq =>
    intro x y hf h
    have hpq := fullO_pair.1 hf
    simp only [agO] at h
    rcases h with h | ⟨a, b, c, d, rfl, rfl, h1, h2⟩
    · exact h
    · rw [ihp a c hpq.1 h1, ihq b d hpq.2 h2]

/-- **Agreement goes down the order with conses** (`LeH`): where the target wants a noun whole and the shape has
a cell that can be consed, the two nouns agree at every part of the cell, so they are equal. -/
theorem leH_agO : ∀ (t s : NeedOrd) (x y : Noun), LeH t s → agO s x y → agO t x y := by
  intro t
  induction t with
  | none => intro s x y _ _; simp only [agO]
  | this =>
    intro s x y hl h
    cases s with
    | none => simp only [LeH] at hl
    | lax _ _ => simp only [LeH] at hl
    | this => simp only [agO] at h ⊢; exact h
    | both _ _ => simp only [agO] at h ⊢; exact h
    | pair sp sq => simp only [LeH] at hl; simp only [agO]; exact agO_full _ x y hl h
  | both a b _ _ =>
    intro s x y hl h
    cases s with
    | none => simp only [LeH] at hl
    | lax _ _ => simp only [LeH] at hl
    | this => simp only [agO] at h ⊢; exact h
    | both _ _ => simp only [agO] at h ⊢; exact h
    | pair sp sq => simp only [LeH] at hl; simp only [agO]; exact agO_full _ x y hl h
  | pair tp tq ihp ihq =>
    intro s x y hl h
    cases s with
    | none => simp only [LeH] at hl
    | this => simp only [agO] at h; exact agO_eq h
    | both _ _ => simp only [agO] at h; exact agO_eq h
    | lax _ _ => simp only [LeH] at hl
    | pair sp sq =>
      simp only [LeH] at hl
      simp only [agO] at h ⊢
      rcases h with h | ⟨a, b, c, d, rfl, rfl, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, c, d, rfl, rfl, ihp _ _ _ hl.1 h1, ihq _ _ _ hl.2 h2⟩
  | lax tp tq ihp ihq =>
    intro s x y hl h
    cases s with
    | none => simp only [LeH] at hl
    | this => simp only [agO] at h; exact agO_eq h
    | both _ _ => simp only [agO] at h; exact agO_eq h
    | lax sp sq =>
      simp only [LeH] at hl
      simp only [agO] at h ⊢
      rcases h with h | ⟨a, b, c, d, rfl, rfl, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, c, d, rfl, rfl, ihp _ _ _ hl.1 h1, ihq _ _ _ hl.2 h2⟩
    | pair sp sq =>
      simp only [LeH] at hl
      simp only [agO] at h ⊢
      rcases h with h | ⟨a, b, c, d, rfl, rfl, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, c, d, rfl, rfl, ihp _ _ _ hl.1 h1, ihq _ _ _ hl.2 h2⟩

/-- `+full-ord` of a normal shape is normal. -/
theorem fullOrd_normO : ∀ (a : NeedOrd) (f : Cape) (r : NeedOrd), NormO a → fullOrd a f = some r → NormO r := by
  intro a
  induction a with
  | none => intro f r _ h; simp only [fullOrd, Option.some.injEq] at h; subst h; trivial
  | this => intro f r _ h; simp only [fullOrd, Option.some.injEq] at h; subst h; trivial
  | lax a b _ _ => intro f r _ h; simp [fullOrd] at h
  | both p q _ _ => intro f r hn h; simp only [fullOrd, Option.some.injEq] at h; subst h; exact hn
  | pair p q ihp ihq =>
    intro f r hn h
    cases f with
    | cell fh ft =>
      simp only [fullOrd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      exact ⟨fun e => fullOrd_ne_none ha e.1, ihp _ _ hn.2.1 ha, ihq _ _ hn.2.2 hb⟩
    | yes => simp only [fullOrd, Option.some.injEq] at h; subst h; exact ⟨hn.2.1, hn.2.2⟩
    | no => simp only [fullOrd, Option.some.injEq] at h; subst h; exact ⟨hn.2.1, hn.2.2⟩

/-- **`+held-out` of a normal shape is normal.** -/
theorem heldOut_normO : ∀ (n : NeedOrd) (f : Cape) (m : NeedOrd), NormO n → heldOut n f = some m → NormO m := by
  intro n
  induction n with
  | none => intro f m _ h; rw [heldOut_none_eq] at h; cases h; trivial
  | this => intro f m _ h; rw [heldOut_this_eq] at h; cases h; trivial
  | lax a b _ _ =>
    intro f m hn h
    cases f with
    | cell fh ft => simp [heldOut] at h
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact hn
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact hn
  | pair p q ihp ihq =>
    intro f m hn h
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      exact ⟨fun e => hn.1 ⟨heldOut_none (e.1 ▸ ha), heldOut_none (e.2 ▸ hb)⟩, ihp _ _ hn.2.1 ha, ihq _ _ hn.2.2 hb⟩
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact hn
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact hn
  | both p q ihp ihq =>
    intro f m hn h
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, a', ha', b, hb, b', hb', rfl⟩ := h
      exact ⟨fun e => fullOrd_ne_none ha' e.1, fullOrd_normO _ _ _ (ihp _ _ hn.1 ha) ha',
        fullOrd_normO _ _ _ (ihq _ _ hn.2 hb) hb'⟩
    | yes => rw [heldOut_atom _ rfl] at h; cases h; exact hn
    | no => rw [heldOut_atom _ rfl] at h; cases h; exact hn

/-- **A shape that answers a look**: two nouns that agree at the shape agree at the look. -/
theorem inO_agA : ∀ (P : NeedOrd) (a : Nat) (x y : Noun), InO P a → agO P x y → agA a x y := by
  intro P
  induction P with
  | none => intro a x y hi _; simp only [InO] at hi; exact agA_le_one hi x y
  | lax _ _ _ _ => intro a x y hi _; simp only [InO] at hi; exact agA_le_one hi x y
  | this => intro a x y _ h; simp only [agO] at h; exact agA_eq h
  | both _ _ _ _ => intro a x y _ h; simp only [agO] at h; exact agA_eq h
  | pair p q ihp ihq =>
    intro a x y hi h
    simp only [InO] at hi
    by_cases ha : a ≤ 1
    · exact agA_le_one ha x y
    have hi' := hi.resolve_left ha
    simp only [agO] at h
    rcases h with h | ⟨a1, b1, c1, d1, rfl, rfl, h1, h2⟩
    · exact agA_eq h
    · rw [agA_cap (by omega)]
      show agA (mas a) (if cap a = 2 then a1 else b1) (if cap a = 2 then c1 else d1)
      by_cases hc : cap a = 2
      · rw [ite_eq_left hc] at hi' ⊢
        rw [ite_eq_left hc]
        exact ihp _ _ _ hi' h1
      · rw [ite_eq_right hc] at hi' ⊢
        rw [ite_eq_right hc]
        exact ihq _ _ _ hi' h2

/-! ## 2. `+laze-collapse` is above the laze -/

/-- **The product of `+laze-collapse` is above every sure need of the laze and answers its looks** that the cape does
not know (`shapeCol_cover`, of a `laze`). -/
theorem lazeCol_cover {n : Nat} {laz : Laze LS} {less : Lore} {P : NeedOrd} (hl : LazeOK n laz)
    (h : lazeCollapseT laz less = some P) :
    NormO P ∧ ∀ sur : SureO LS, (sur = laz.sure ∨ ∃ e ∈ laz.ents, sur = e.sure) →
      LeO sur.ned P ∧ ∀ a ∈ HoonSet.toList sur.lok, a ≠ 0 → axeInCape a less.les = false → InO P a := by
  obtain ⟨t1, h1, a1⟩ := lazeToI1_ok hl
  obtain ⟨t2, h2, a2⟩ := i12_ok less.les t1 a1
  unfold lazeCollapseT lazeCollapse at h
  rw [h1] at h
  simp only [Option.bind_some, h2] at h
  unfold inter2Collapse at h
  cases h3 : fixLoop less (colFuel (some t2)) t2 with
  | none => rw [h3] at h; cases h
  | some fx =>
    rw [h3] at h
    simp only [Option.bind_some] at h
    cases h4 : orig less t2 fx with
    | none => rw [h4] at h; cases h
    | some o =>
      rw [h4] at h
      cases h
      obtain ⟨no, co⟩ := orig_cover less t2 fx o a2 h4
      have hc : anyN1 (fun n l => LeO laz.sure.ned n ∧
            ∀ a ∈ HoonSet.toList laz.sure.lok, a ∈ HoonSet.toList l) t1 ∧
          ∀ e ∈ laz.ents.map (fun e => ((e.way, e.sure.ned, e.sure.lok) : WayEnt LS)),
            anyN1 (EntIn e) t1 := by
        have h1' := h1
        unfold lazeToI1 waysFuel at h1'
        refine waysToI1_cover _ _ _ _ t1 (fun e hin => ?_) hl.sure.1 hl.sure.2 h1'
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hin
        exact ⟨Nat.lt_succ_of_le (le_foldl_max _ 0 _ (Or.inl (List.mem_map.2 ⟨_, hin, rfl⟩))),
          (hl.ent x hx).1.1, (hl.ent x hx).1.2⟩
      have key : ∀ e : WayEnt LS, anyN1 (EntIn e) t1 →
          LeO e.2.1 (laxOut true o) ∧
            ∀ a ∈ HoonSet.toList e.2.2, a ≠ 0 → axeInCape a less.les = false → InO (laxOut true o) a := by
        intro e hq
        obtain ⟨s, hs, as⟩ := anyI_ex t2 (i12_cover less.les e t1 t2 a1 h2 hq)
        have hso : LeO s (laxOut true o) := leO_laxOut o s no (co s as)
        exact ⟨leO_trans hs.1 hso, fun a ha ha0 hac => inO_mono _ _ _ (hs.2 a ha ha0 hac) hso⟩
      refine ⟨?_, fun sur hsur => ?_⟩
      · have hal := laxOut_alloc true o
        generalize laxOut true o = q at hal
        clear key hc co no h4 h3 h2 h1 a1 a2
        induction q with
        | none => trivial
        | this => trivial
        | lax _ _ _ _ => exact hal.elim
        | pair p q ihp ihq => exact ⟨hal.1, ihp hal.2.1, ihq hal.2.2⟩
        | both p q ihp ihq => exact ⟨ihp hal.2.1, ihq hal.2.2⟩
      · rcases hsur with rfl | ⟨e, hin, rfl⟩
        · exact key ([], laz.sure.ned, laz.sure.lok) hc.1
        · exact key (e.way, e.sure.ned, e.sure.lok) (hc.2 _ (List.mem_map.2 ⟨e, hin, rfl⟩))

/-! ## 3. `+bake-need-ord` -/

/-- The test of a node of the bake holds only at a sock that two fitting nouns share whole. -/
theorem bakeTest_eq {fits : Noun → Option Bool} {k : Sock} {x y : Noun} (h : bakeTest fits k = some true)
    (hx : SkaModel.Fits k x) (hy : SkaModel.Fits k y) : x = y := by
  cases k with
  | void => exact hx.elim
  | mk c d =>
    simp only [bakeTest] at h
    by_cases ha : Ca.all c = true
    · exact (all_fits ha hx).trans (all_fits ha hy).symm
    · rw [ite_eq_right ha] at h; cases h

theorem consOrd_none {l r : NeedOrd} (h : consOrd l r = NeedOrd.none) : l = NeedOrd.none ∧ r = NeedOrd.none := by
  unfold consOrd at h
  by_cases hc : l = NeedOrd.none ∧ r = NeedOrd.none
  · exact hc
  · rw [ite_eq_right hc] at h; cases h

theorem bakeTest_dunno (fits : Noun → Option Bool) : bakeTest fits Sock.dunno = some false := rfl

/-- **At a sock that knows nothing the bake drops nothing.** -/
theorem bake_dunno : ∀ (p : NeedOrd), NormO p → bakeNeedOrd p Sock.dunno = some NeedOrd.none → p = NeedOrd.none := by
  intro p
  induction p with
  | none => intro _ _; rfl
  | this => intro _ h; simp [bakeNeedOrd, bakeTest_dunno] at h
  | lax _ _ _ _ => intro _ h; simp [bakeNeedOrd, bakeTest_dunno] at h
  | both a b _ _ =>
    intro _ h
    simp only [bakeNeedOrd, bakeTest_dunno, Option.bind_some, Bool.false_eq_true, ite_false] at h
    cases ha : bakeNeedOrd a (So.hed Sock.dunno) with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h
      simp only [Option.bind_some] at h
      cases hb : bakeNeedOrd b (So.tel Sock.dunno) with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb] at h
        simp only [Option.map_some] at h
        cases hcons : consOrd a' b' <;> rw [hcons] at h <;> cases h
  | pair p q ihp ihq =>
    intro hn h
    simp only [bakeNeedOrd, bakeTest_dunno, Option.bind_some, Bool.false_eq_true, ite_false] at h
    cases ha : bakeNeedOrd p (So.hed Sock.dunno) with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h
      simp only [Option.bind_some] at h
      cases hb : bakeNeedOrd q (So.tel Sock.dunno) with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb] at h
        simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := consOrd_none h
        exact absurd ⟨ihp hn.2.1 ha, ihq hn.2.2 hb⟩ hn.1

/-- **Two nouns that fit a normalized sock and agree at the baked shape agree at the shape.** -/
theorem bake_agO : ∀ (col : NeedOrd) (k : Sock) (shape : NeedOrd) (x y : Noun), NormO col → sockNorm k = true →
    bakeNeedOrd col k = some shape → SkaModel.Fits k x → SkaModel.Fits k y → agO shape x y → agO col x y := by
  intro col
  induction col with
  | none => intro k shape x y _ _ _ _ _ _; simp only [agO]
  | this =>
    intro k shape x y _ _ hb hx hy h
    simp only [bakeNeedOrd] at hb
    cases ht : bakeTest (ordFits NeedOrd.this) k with
    | none => rw [ht] at hb; cases hb
    | some fit =>
      cases fit with
      | true => exact agO_eq (bakeTest_eq ht hx hy)
      | false =>
        rw [ht] at hb
        simp only [Option.bind_some, Bool.false_eq_true, ite_false, Option.some.injEq] at hb
        subst hb
        exact h
  | lax a b _ _ =>
    intro k shape x y _ _ hb hx hy h
    simp only [bakeNeedOrd] at hb
    cases ht : bakeTest (ordFits (NeedOrd.lax a b)) k with
    | none => rw [ht] at hb; cases hb
    | some fit =>
      cases fit with
      | true => exact agO_eq (bakeTest_eq ht hx hy)
      | false => rw [ht] at hb; simp at hb
  | both a b _ _ =>
    intro k shape x y _ _ hb hx hy h
    simp only [bakeNeedOrd] at hb
    cases ht : bakeTest (ordFits (NeedOrd.both a b)) k with
    | none => rw [ht] at hb; cases hb
    | some fit =>
      cases fit with
      | true => exact agO_eq (bakeTest_eq ht hx hy)
      | false =>
        rw [ht] at hb
        simp only [Option.bind_some, Bool.false_eq_true, ite_false] at hb
        cases ha : bakeNeedOrd a (So.hed k) with
        | none => rw [ha] at hb; cases hb
        | some a' =>
          rw [ha] at hb
          simp only [Option.bind_some] at hb
          cases hbb : bakeNeedOrd b (So.tel k) with
          | none => rw [hbb] at hb; cases hb
          | some b' =>
            rw [hbb] at hb
            simp only [Option.map_some, Option.some.injEq] at hb
            cases hcons : consOrd a' b' <;> rw [hcons] at hb <;> subst hb <;> simp only [agO] at h ⊢ <;> exact h
  | pair p q ihp ihq =>
    intro k shape x y hn hk hb hx hy h
    simp only [bakeNeedOrd] at hb
    cases ht : bakeTest (ordFits (NeedOrd.pair p q)) k with
    | none => rw [ht] at hb; cases hb
    | some fit =>
      cases fit with
      | true => exact agO_eq (bakeTest_eq ht hx hy)
      | false =>
        rw [ht] at hb
        simp only [Option.bind_some, Bool.false_eq_true, ite_false] at hb
        cases ha : bakeNeedOrd p (So.hed k) with
        | none => rw [ha] at hb; cases hb
        | some l =>
          rw [ha] at hb
          simp only [Option.bind_some] at hb
          cases hbb : bakeNeedOrd q (So.tel k) with
          | none => rw [hbb] at hb; cases hb
          | some r =>
            rw [hbb] at hb
            simp only [Option.map_some, Option.some.injEq] at hb
            -- the two nouns are equal, or cells whose halves agree at the baked halves
            have hcells : x = y ∨ ∃ a b c d, x = Noun.cell a b ∧ y = Noun.cell c d ∧ agO l a c ∧ agO r b d := by
              by_cases hc : l = NeedOrd.none ∧ r = NeedOrd.none
              · obtain ⟨rfl, rfl⟩ := hc
                cases k with
                | void => exact hx.elim
                | mk c d =>
                  cases c with
                  | yes => exact Or.inl ((all_fits (c := Cape.yes) rfl hx).trans (all_fits (c := Cape.yes) rfl hy).symm)
                  | no =>
                    have e1 : So.hed (Sock.mk Cape.no d) = Sock.dunno := by cases d <;> rfl
                    have e2 : So.tel (Sock.mk Cape.no d) = Sock.dunno := by cases d <;> rfl
                    rw [e1] at ha
                    rw [e2] at hbb
                    exact absurd ⟨bake_dunno p hn.2.1 ha, bake_dunno q hn.2.2 hbb⟩ hn.1
                  | cell ch ct =>
                    simp only [sockNorm, capeNorm, Bool.and_eq_true, Bool.not_eq_true'] at hk
                    simp only [SkaModel.Fits, FitsCape] at hx hy
                    rcases hx with hx | ⟨dh, dt, a, b, rfl, rfl, _, _⟩
                    · rw [hk.1.1] at hx; cases hx
                    rcases hy with hy | ⟨dh', dt', c', d', _, rfl, _, _⟩
                    · rw [hk.1.1] at hy; cases hy
                    exact Or.inr ⟨a, b, c', d', rfl, rfl, by simp only [agO], by simp only [agO]⟩
              · unfold consOrd at hb
                rw [ite_eq_right hc] at hb
                subst hb
                simp only [agO] at h
                exact h
            rcases hcells with e | ⟨a, b, c, d, rfl, rfl, h1, h2⟩
            · exact agO_eq e
            · simp only [agO]
              exact Or.inr ⟨a, b, c, d, rfl, rfl,
                ihp _ _ _ _ hn.2.1 (hed_norm hk) ha (hed_fits hx) (hed_fits hy) h1,
                ihq _ _ _ _ hn.2.2 (tel_norm hk) hbb (tel_fits hx) (tel_fits hy) h2⟩

/-! ## 4. The need of a member covers its laze -/

/-- **Two subjects that fit a normalized sock and agree at a shape from which a sure need is met, with conses,
agree at the sure need.** -/
theorem agrS_of_cover {sur : SureO LS} {P : NeedOrd} {cape : Cape} {data x y : Noun}
    (hle : LeH sur.ned P)
    (hin : ∀ a ∈ HoonSet.toList sur.lok, a ≠ 0 → axeInCape a cape = false → InO P a)
    (hcn : capeNorm cape = true) (hx : FitsCape cape data x) (hy : FitsCape cape data y) (h : agO P x y) :
    AgrS sur x y := by
  refine ⟨leH_agO _ _ _ _ hle h, fun a ha => ?_⟩
  by_cases h0 : a = 0
  · exact agA_le_one (by omega) x y
  cases hc : axeInCape a cape with
  | false => exact inO_agA _ _ _ _ (hin a ha h0 hc) h
  | true =>
    exact agA_of_slots (axeInCape_slot a cape data x (by omega) hcn hx hc)
      (axeInCape_slot a cape data y (by omega) hcn hy hc)

/-- **(b): the collapsed and baked shape of a laze covers the laze**, on the subjects that fit the sock.  The
shape is the collapse through `+held-out`: a sure need of the laze is met from it with conses (`leH_heldOut`), and
it answers the looks (`inO_heldOut`), for every cape `fre`. -/
theorem cover_laze {n : Nat} {l : Laze LS} {cape : Cape} {data : Noun} {col shape : NeedOrd} {x y : Noun}
    (hl : LazeOK n l) (hcn : capeNorm cape = true) (hc : lazeCollapseH l ⟨cape, hel⟩ fre = some col)
    (hb : bakeNeedOrd col (Sock.mk cape data) = some shape)
    (hx : SkaModel.Fits (Sock.mk cape data) x) (hy : SkaModel.Fits (Sock.mk cape data) y) (h : agO shape x y) :
    AgrL l x y := by
  unfold lazeCollapseH at hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨p, hp, hho⟩ := hc
  obtain ⟨hn, hcov⟩ := lazeCol_cover hl hp
  have hcol : agO col x y :=
    bake_agO col (Sock.mk cape data) shape x y (heldOut_normO _ _ _ hn hho) hcn hb hx hy h
  refine ⟨?_, fun e he => ?_⟩
  · obtain ⟨h1, h2⟩ := hcov l.sure (Or.inl rfl)
    exact agrS_of_cover (leH_heldOut _ _ _ _ hho h1)
      (fun a ha h0 hc => inO_heldOut _ _ _ a hho (h2 a ha h0 hc)) hcn hx hy hcol
  · obtain ⟨h1, h2⟩ := hcov e.sure (Or.inr ⟨e, he, rfl⟩)
    exact agrS_of_cover (leH_heldOut _ _ _ _ hho h1)
      (fun a ha h0 hc => inO_heldOut _ _ _ a hho (h2 a ha h0 hc)) hcn hx hy hcol

/-- **The record of `member` in a `%must` sweep**: its laze is the tree of the simulation, and two subjects that
fit the bell's sock and agree at the sweep's shape agree at the laze. -/
theorem sweep_cover {env : ShapeEnv} (hkon : KonOK env) {nm : Nomm} {less : Sock} {r : SweepRes} (hs : ShOK env nm)
    (hk : sockNorm less = true) (e : sweepRes env true nm less hel fre = some r) :
    Tr env.need (PureE env) nm GoalS.done r.l ∧
      ∀ x y, SkaModel.Fits less x → SkaModel.Fits less y → agO r.shape x y → AgrL r.l x y := by
  cases less with
  | void => simp [sweepRes] at e
  | mk cape data =>
    simp only [sweepRes, ite_true] at e
    cases e1 : runShape (S := LS) env nm GoalS.done rsSt0 with
    | none => rw [e1] at e; cases e
    | some ls =>
      obtain ⟨l, st⟩ := ls
      rw [e1] at e
      simp only [Option.bind_some] at e
      cases e2 : lazeCollapseH l ⟨cape, hel⟩ fre with
      | none => rw [e2] at e; cases e
      | some col =>
        rw [e2] at e
        simp only [Option.bind_some] at e
        cases e3 : bakeNeedOrd col (Sock.mk cape data) with
        | none => rw [e3] at e; cases e
        | some shape =>
          rw [e3] at e
          simp only [Option.bind_some] at e
          cases e4 : sureOfS l.sure.ned l.sure.lok cape with
          | none => rw [e4] at e; cases e
          | some sur =>
            rw [e4] at e
            simp only [Option.map_some, Option.some.injEq] at e
            subst e
            have hok : LazeOK st.idg l :=
              (sr_det (runShape_ret env nm hs GoalS.done rsSt0
                (lazeOK_done _ env.mine)) e1).2.1
            exact ⟨tr_of_runShape hkon hs e1, fun x y hx hy h => cover_laze hok hk e2 e3 hx hy h⟩

end Drv
end Formalization.SkaModel.RunSpec

import proofs.Total.PesMidProof
import proofs.Sound.Optimizer.FlatFinish

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `PesFlat` is a theorem (`+coerce-soft` keeps the flat poison certificate)

`PesFlat` (`proofs/Sound/Optimizer/FlatFinish.lean`) is a hypothesis of `memberQ_pois`.  It is proved here on the shape
facts of `proofs/Total/PesMidProof.lean`, with the same two
cases (no request; the block `fail` and the chain of the tries).

* `ZMin V`: the LEAST set of a view closed under "a parameter passed `~` or a register of the set" and under
  `%mov`.  `poisFlatV_min`: a flat certificate at any `Z` is one at `ZMin V`; `ZMin.defd`: a register of `ZMin V`
  is a parameter of a block of `V` or the destination of a `%mov` of one.  The shrinking is needed: the `Z` of the
  hypothesis may hold registers that no block of the old view defines, and the new blocks read new registers.
* `NewOK Z b`: a block without parameters, whose jumps pass no argument, whose ops and end read no register of
  `Z` and whose `%mov` sources are outside `Z`; `PoisFlatV.ext`: a view whose every block is a block of the old
  view or `NewOK` keeps the certificate.
* **`pesFlat : PesFlat`**: an old block is kept; block 0 of the view and every block that `+coerce-soft` emits is
  `NewOK (ZMin V)`: its registers are given or new (`newGood`), and a register of `ZMin V` is defined by an old block,
  which defines no given and no new register.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Opt

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.SkaModel.Total

/-- **The least set of the flat certificate of a view.** -/
inductive ZMin (V : Nat → Option Blob) : Nat → Prop
  | none {o : Nat} {b : Blob} {j : Jmp} {bt : Blob} {a : Nat × Option Nat} : V o = some b → j ∈ getJmps b.fin →
      V j.there = some bt → a ∈ bt.par.zip j.args → a.2 = Option.none → ZMin V a.1
  | pass {o : Nat} {b : Blob} {j : Jmp} {bt : Blob} {a : Nat × Option Nat} {r : Nat} : V o = some b →
      j ∈ getJmps b.fin → V j.there = some bt → a ∈ bt.par.zip j.args → a.2 = some r → ZMin V r → ZMin V a.1
  | mov {o : Nat} {b : Blob} {q : Pole} {s d : Nat} : V o = some b → q ∈ b.body → movSrc q = some s →
      aliasDst q = some d → ZMin V s → ZMin V d

theorem ZMin.sub {V : Nat → Option Blob} {Z : Nat → Prop} (h : PoisFlatV V Z) {r : Nat} (hz : ZMin V r) : Z r := by
  induction hz with
  | none hb hj hbt ha h0 => exact h.pass _ _ _ _ _ hb hj hbt ha (Or.inl h0)
  | pass hb hj hbt ha hr _ ih => exact h.pass _ _ _ _ _ hb hj hbt ha (Or.inr ⟨_, hr, ih⟩)
  | mov hb hq hs hd _ ih => exact h.mov _ _ _ _ _ hb hq hs hd ih

/-- **A flat certificate at any set is one at the least set.** -/
theorem poisFlatV_min {V : Nat → Option Blob} {Z : Nat → Prop} (h : PoisFlatV V Z) : PoisFlatV V (ZMin V) where
  pass := fun o b j bt a hb hj hbt ha hz => by
    rcases hz with h0 | ⟨r, hr, hz⟩
    · exact ZMin.none hb hj hbt ha h0
    · exact ZMin.pass hb hj hbt ha hr hz
  mov := fun o b q s d hb hq hs hd hz => ZMin.mov hb hq hs hd hz
  body := fun o b p r hb hp hr hz => h.body o b p r hb hp hr (ZMin.sub h hz)
  fin := fun o b r hb hr hz => h.fin o b r hb hr (ZMin.sub h hz)

/-- A register of the least set is a parameter of a block of the view or the destination of a `%mov` of one. -/
theorem ZMin.defd {V : Nat → Option Blob} {r : Nat} (hz : ZMin V r) :
    ∃ o b, V o = some b ∧ (r ∈ b.par ∨ ∃ q ∈ b.body, movSrc q ≠ Option.none ∧ aliasDst q = some r) := by
  cases hz with
  | none hb hj hbt ha h0 => exact ⟨_, _, hbt, Or.inl (List.of_mem_zip ha).1⟩
  | pass hb hj hbt ha hr _ => exact ⟨_, _, hbt, Or.inl (List.of_mem_zip ha).1⟩
  | mov hb hq hs hd _ => exact ⟨_, _, hb, Or.inr ⟨_, hq, (by rw [hs]; exact Option.some_ne_none _), hd⟩⟩

/-- **A block that adds nothing to the certificate at `Z`.** -/
def NewOK (Z : Nat → Prop) (b : Blob) : Prop :=
  b.par = [] ∧ (∀ j ∈ getJmps b.fin, j.args = []) ∧ (∀ q ∈ b.body, ∀ s, movSrc q = some s → ¬ Z s) ∧
    (∀ p ∈ b.body, ∀ r ∈ poleReads (A 1) p, ¬ Z r) ∧ ∀ r ∈ finReads b.fin, ¬ Z r

/-- **A view whose every block is a block of the old view or `NewOK` keeps the flat certificate.** -/
theorem PoisFlatV.ext {V V' : Nat → Option Blob} {Z : Nat → Prop} (h : PoisFlatV V Z)
    (hcl : ∀ k b', V' k = some b' → V k = some b' ∨ NewOK Z b') : PoisFlatV V' Z where
  pass := fun o b j bt a hb hj hbt ha hz => by
    rcases hcl o b hb with hb0 | hn
    · rcases hcl j.there bt hbt with hbt0 | hnt
      · exact h.pass o b j bt a hb0 hj hbt0 ha hz
      · rw [hnt.1] at ha
        cases ha
    · rw [hn.2.1 j hj, List.zip_nil_right] at ha
      cases ha
  mov := fun o b q s d hb hq hs hd hz => by
    rcases hcl o b hb with hb0 | hn
    · exact h.mov o b q s d hb0 hq hs hd hz
    · exact absurd hz (hn.2.2.1 q hq s hs)
  body := fun o b p r hb hp hr hz => by
    rcases hcl o b hb with hb0 | hn
    · exact h.body o b p r hb0 hp hr hz
    · exact hn.2.2.2.1 p hp r hr hz
  fin := fun o b r hb hr hz => by
    rcases hcl o b hb with hb0 | hn
    · exact h.fin o b r hb0 hr hz
    · exact hn.2.2.2.2 r hr hz

theorem poleReads_regs (g : Noun) (p : Pole) : ∀ r ∈ poleReads g p, r ∈ Opt.poleRegs p := by
  intro r hr
  cases p <;> simp only [poleReads, Opt.poleRegs] at hr ⊢ <;> (try split at hr) <;> simp_all <;>
    rcases hr with h | h <;> simp [h]

theorem movSrc_regs {p : Pole} {s : Nat} (h : movSrc p = some s) : s ∈ Opt.poleRegs p := by
  cases p <;> simp_all [movSrc, Opt.poleRegs]

theorem finReads_regs (f : Termin) : ∀ r ∈ finReads f, r ∈ Opt.finRegs f := by
  intro r hr
  cases f <;> simp_all [finReads, Opt.finRegs] <;> rcases hr with h | h <;> simp [h]

/-- Block 0 of a view is `NewOK`. -/
theorem newOK_fill (Z : Nat → Prop) (giv : List Nat) (e : Nat) :
    NewOK Z ⟨[], fillOps giv, Termin.hop ⟨[], e⟩⟩ := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [getJmps, List.mem_singleton] at hj
    subst hj
    rfl
  · intro q hq s hs
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
    cases hs
  · intro p hp r hr
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    simp [poleReads] at hr
  · intro r hr
    simp [finReads] at hr

/-- A block without parameters whose jumps pass no argument and whose registers are outside `Z` is `NewOK`. -/
theorem newOK_regs {Z : Nat → Prop} {b : Blob} (hp : b.par = []) (hj : ∀ j ∈ getJmps b.fin, j.args = [])
    (hr : ∀ r ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, ¬ Z r) : NewOK Z b :=
  ⟨hp, hj, fun q hq s hs => hr s (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, movSrc_regs hs⟩)),
    fun p hp' r hr' => hr r (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp', poleReads_regs _ p r hr'⟩)),
    fun r hr' => hr r (List.mem_append_right _ (finReads_regs _ r hr'))⟩

end Formalization.SkaModel.Opt

namespace Formalization.SkaModel.Total.OptP

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.Opt (ReadAt)

/-- **`PesFlat` is a theorem**: `+coerce-soft` keeps the flat poison certificate of the view. -/
theorem pesFlat : Opt.PesFlat := by
  intro g4 g5 o first ned nd b rin np M SP hlab hF hrun
  unfold coerceSoftM at hrun
  obtain ⟨⟨nd', req⟩, g1, hW, hrun⟩ := bindO_some hrun
  obtain ⟨gx, s1, hget, hrun⟩ := bindO_some hrun
  have eg : some (g1, g1) = some (gx, s1) := hget
  cases eg
  obtain ⟨u1, c1, req1, e1, W⟩ := coerceSoftW_regs np ned [] g4 nd' req g1 hW (fun a ha => (M.given.2.1 a ha).2)
  have ereq : req1 = req := by rw [e1, List.append_nil]
  subst ereq
  have hd1 : g1.drop = false := u1.drop.trans M.live
  have hb1 : g1.blocks = g4.blocks := u1.blocks
  -- the registers of the pessimized need
  have givlt : ∀ a ∈ flattenNeed nd', a < g1.re := fun a ha => by
    by_cases c : a < g4.re
    · exact Nat.lt_of_lt_of_le c u1.re
    · exact (W.high a (Nat.le_of_not_lt c)).2 (Or.inl ha)
  have nedc : ∀ a, (flattenNeed ned).count a ≤ 1 := List.nodup_iff_count.1 M.given.1
  have nd_nodup : (flattenNeed nd').Nodup := List.nodup_iff_count.2 fun a => by
    by_cases c : a < g4.re
    · have := W.low a c; have := nedc a; omega
    · have := (W.high a (Nat.le_of_not_lt c)).1; omega
  have giv_split : ∀ r ∈ flattenNeed nd', r ∈ flattenNeed ned ∨ g4.re ≤ r := fun r hr => by
    by_cases c : r < g4.re
    · have h1 := W.low r c
      have h2 : 0 < (flattenNeed nd').count r := List.count_pos_iff.2 hr
      exact Or.inl (List.count_pos_iff.1 (by omega))
    · exact Or.inr (Nat.le_of_not_lt c)
  have cn : ∀ r, (r ∈ flattenNeed ned ∨ g4.re ≤ r) → HoonMap.get g4.cond r = none := fun r hr => by
    rcases hr with hr | hr
    · exact (M.given.2.1 r hr).1
    · cases hc : HoonMap.get g4.cond r with
      | none => rfl
      | some e => have := (M.regs.2.2 r e hc).1; omega
  have giv_cond : ∀ r ∈ flattenNeed nd', HoonMap.get g4.cond r = none := fun r hr => cn r (giv_split r hr)
  have giv_old : ∀ r ∈ flattenNeed nd', ∀ k bl, HoonMap.get g4.blocks k = some bl → r ∉ blockDefs bl :=
    fun r hr k bl hk hd => by
      rcases giv_split r hr with c | c
      · exact M.given.2.2 r c k bl hk hd
      · have := M.regs.1 k bl hk r (List.mem_append_right _ hd); omega
  have oldD : ∀ y bv, y ≠ 0 → midView g4 o (flattenNeed ned) (fun _ => []) y = some bv → ∀ r ∈ blockDefs bv,
      ∃ bl, HoonMap.get g4.blocks y = some bl ∧ r ∈ blockDefs bl := by
    intro y bv hy hbv r hr
    rw [midView_pos hy] at hbv
    cases hbl : HoonMap.get g4.blocks y with
    | none => rw [hbl] at hbv; cases hbv
    | some bl =>
      rw [hbl] at hbv
      have e : some (renBlob (unproxy g4.cond) bl) = some bv := hbv
      cases e
      rw [view_defs (M.proxy.1 y bl hbl)] at hr
      exact ⟨bl, rfl, hr⟩
  obtain ⟨Z0, hZ0⟩ := hF
  have hZ := Opt.poisFlatV_min hZ0
  have zOld : ∀ r, Opt.ZMin (midView g4 o (flattenNeed ned) (fun _ => [])) r →
      ¬ (r ∈ flattenNeed ned ∨ g4.re ≤ r) := by
    intro r hz hg
    obtain ⟨y, bv, hbv, hd⟩ := Opt.ZMin.defd hz
    by_cases hy : y = 0
    · subst hy
      have e0 : midView g4 o (flattenNeed ned) (fun _ => []) 0 =
          some ⟨[], fillOps (flattenNeed ned), Termin.hop ⟨[], o⟩⟩ := rfl
      rw [e0] at hbv
      cases hbv
      rcases hd with hd | ⟨q, hq, hm, -⟩
      · cases hd
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
        exact hm rfl
    · have hdef : r ∈ blockDefs bv := by
        rcases hd with hd | ⟨q, hq, -, hdq⟩
        · exact List.mem_append_left _ hd
        · exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨q, hq, hdq⟩)
      obtain ⟨bl, hbl, hd'⟩ := oldD y bv hy hbv r hdef
      rcases hg with c | c
      · exact M.given.2.2 r c y bl hbl hd'
      · have := M.regs.1 y bl hbl r (List.mem_append_right _ hd'); omega
  by_cases c : req1 = [] ∨ g1.drop = true
  · -- no request: the blocks of before, block 0 fills more
    have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', o) : CM TM (Need × Nat)) else _) g1 =
        some ((nd, first), g5) := hrun
    rw [ite_eq_left c] at hrun'
    have e2 : some ((nd', o), g1) = some ((nd, first), g5) := hrun'
    cases e2
    have hreq : req1 = [] := by
      rcases c with c | c
      · exact c
      · rw [hd1] at c; cases c
    refine ⟨_, Opt.PoisFlatV.ext hZ (fun k b' hk => ?_)⟩
    by_cases k0 : k = 0
    · right
      subst k0
      have e0 : midView g5 o (flattenNeed nd) (fun _ => []) 0 =
          some ⟨[], fillOps (flattenNeed nd), Termin.hop ⟨[], o⟩⟩ := rfl
      rw [e0] at hk
      cases hk
      exact Opt.newOK_fill _ _ _
    · left
      have e : midView g5 o (flattenNeed nd) (fun _ => []) k = midView g4 o (flattenNeed ned) (fun _ => []) k := by
        rw [midView_pos k0, midView_pos k0, hb1, c1]
      rw [e] at hk
      exact hk
  · -- requests: the block `fail` and the chain of the tries
    have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', o) : CM TM (Need × Nat)) else _) g1 =
        some ((nd, first), g5) := hrun
    rw [ite_eq_right c] at hrun'
    obtain ⟨⟨wal, kon, rub⟩, g2, hS, hrun'⟩ := bindO_some hrun'
    obtain ⟨fail, g3, hE, hrun'⟩ := bindO_some hrun'
    obtain ⟨first', g5', hfold, hrun'⟩ := bindO_some hrun'
    have e5 : some ((nd', first'), g5') = some ((nd, first), g5) := hrun'
    cases e5
    obtain ⟨u2, c2, D, hm, hDn, hDr, hK, hrub⟩ := softCons_reg nd 1 b.less g1 wal kon rub g2 hS givlt
    have hd2 : g2.drop = false := u2.drop.trans hd1
    have hfail : fail = g2.bo ∧ g3.bo = g2.bo + 1 ∧ g3.re = g2.re ∧ g3.cond = g2.cond ∧ g3.drop = g2.drop ∧
        ∀ x, HoonMap.get g3.blocks x =
          if x = g2.bo then some ⟨[], kon, jumpOpR b rin (some rub) []⟩ else HoonMap.get g2.blocks x := by
      have he := (emit_eqL hd2 (⟨[], kon, jumpOpR b rin (some rub) []⟩ : Blob)).symm.trans hE
      cases he
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun x => HoonMap.get_put _ _ _ _⟩
    obtain ⟨rfl, hbo3, hre3, hc3, hd3, hget3⟩ := hfail
    have hbo2 : g2.bo = g4.bo := u2.bo.trans u1.bo
    have hb2 : g2.blocks = g4.blocks := u2.blocks.trans hb1
    have hre12 : g1.re ≤ g2.re := u2.re
    have hre41 : g4.re ≤ g1.re := u1.re
    have hlab3 : Lab g3 := fun x bl hx => by
      rw [hget3] at hx
      by_cases cx : x = g2.bo
      · omega
      · rw [ite_eq_right cx, hb2] at hx; have := hlab x bl hx; omega
    have hreqne : ∃ rm ∈ req1, rm.2 ≠ Need.none := by
      cases hq : req1 with
      | nil => exact absurd (Or.inl hq) c
      | cons rm rest => exact ⟨rm, List.mem_cons_self, by have := (W.src rm (by rw [hq]; exact List.mem_cons_self)).2.2; exact this⟩
    have hsubK : ∀ x ∈ reqFlat req1, x < g4.re := fun x hx => (M.given.2.1 x (W.sub x hx)).2
    have hqn : (reqFlat req1).Nodup := List.nodup_iff_count.2 fun a => by
      by_cases ha : a ∈ reqFlat req1
      · have := W.low a (hsubK a ha); have := nedc a; omega
      · have := List.count_eq_zero.2 ha; omega
    obtain ⟨S, hfirst, cov, hlt⟩ := pesFold_seg (L0 := g2.bo) (e := o) (K := g4.re)
      (f := fun nxt (x : Nat × Need) => match x with | (r, n) => monoTryCall n nxt r g2.bo)
      (fun nxt rm => by obtain ⟨r, n⟩ := rm; rfl) req1 o g3 first g5 hfold (hd3.trans hd2) hlab3 (by omega)
      (by rw [hbo3]; simp [prevL]) hqn hsubK (by omega)
      (fun rm hrm => by have := givlt rm.1 (W.src rm hrm).1; omega)
    have hbo5 : g3.bo < g5.bo := hlt hreqne
    have hfirst' : first = g5.bo - 1 := by
      rw [hfirst]; unfold prevL; rw [ite_eq_right (by omega)]
    have c5 : g5.cond = g4.cond := S.cond.trans (hc3.trans (c2.trans c1))
    have hre35 : g3.re ≤ g5.re := S.re
    have hd5 : g5.drop = false := S.drop.trans (hd3.trans hd2)
    -- the entry block and the jumps of the old blocks
    have ho : o ≠ 0 ∧ o < g4.bo := by
      obtain ⟨be, hbe⟩ := Option.isSome_iff_exists.mp SP.blk
      refine ⟨fun e0 => ?_, hlab o be hbe⟩
      rw [e0, SP.zero] at hbe; cases hbe
    have tgt_ok : ∀ x bl j0, HoonMap.get g4.blocks x = some bl → j0 ∈ getJmps bl.fin →
        j0.there ≠ 0 ∧ j0.there < g4.bo := by
      intro x bl j0 hx hj
      have ht : j0.there ∈ finTargets bl.fin := by
        rw [RunSpec.finTargets_getJmps]; exact List.mem_map.mpr ⟨j0, hj, rfl⟩
      obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp (SP.chase.tgt x bl hx j0.there ht)
      refine ⟨fun e0 => ?_, hlab _ bt hbt⟩
      rw [e0, SP.zero] at hbt; cases hbt
    -- the blocks of the new state
    have K1 : ∀ x, x < g2.bo → HoonMap.get g5.blocks x = HoonMap.get g4.blocks x := fun x hx => by
      rw [S.keep x (by omega), hget3, ite_eq_right (by omega), hb2]
    have K2 : HoonMap.get g5.blocks g2.bo = some ⟨[], kon, jumpOpR b rin (some rub) []⟩ := by
      rw [S.keep g2.bo (by omega), hget3, ite_eq_left rfl]
    have tri : ∀ k bl, HoonMap.get g5.blocks k = some bl → (k < g2.bo ∧ HoonMap.get g4.blocks k = some bl) ∨
        (k = g2.bo ∧ bl = ⟨[], kon, jumpOpR b rin (some rub) []⟩) ∨ g3.bo ≤ k := by
      intro k bl hk
      by_cases c1 : k < g2.bo
      · exact Or.inl ⟨c1, by rw [← K1 k c1]; exact hk⟩
      · by_cases c2 : k = g2.bo
        · rw [c2, K2] at hk; cases hk; exact Or.inr (Or.inl ⟨c2, rfl⟩)
        · exact Or.inr (Or.inr (by omega))
    have FD : blockDefs (⟨[], kon, jumpOpR b rin (some rub) []⟩ : Blob) = D := by
      show [] ++ kon.filterMap aliasDst = D
      rw [filterMap_of_map hm]; rfl
    have FR : ∀ i r, ReadAt (⟨[], kon, jumpOpR b rin (some rub) []⟩ : Blob) i r →
        r ∈ (kon.take i).filterMap aliasDst ∨ r ∈ flattenNeed nd := by
      intro i r hr
      rcases readAt_inv hr with ⟨op, hop, hr'⟩ | ⟨hi, hr'⟩
      · exact (KonOK.read hK hop hr').symm
      · have er : r = rub := jumpOpR_regs hr'
        have hi' : i = kon.length := hi
        rcases hrub with h | h
        · exact Or.inr (by rw [er]; exact h)
        · left
          rw [hi', List.take_length, filterMap_of_map hm, er]; exact h
    have newPar : ∀ x bl, g2.bo ≤ x → HoonMap.get g5.blocks x = some bl → bl.par = [] := by
      intro x bl hx hbl
      rcases tri x bl hbl with ⟨h1, _⟩ | ⟨_, rfl⟩ | h1
      · omega
      · rfl
      · exact (S.shape x bl h1 hbl).1
    have newD : ∀ x bl, g2.bo ≤ x → HoonMap.get g5.blocks x = some bl → ∀ r ∈ blockDefs bl,
        r ∈ reqFlat req1 ∨ (g1.re ≤ r ∧ r < g5.re) := by
      intro x bl hx hbl r hr
      rcases tri x bl hbl with ⟨h1, _⟩ | ⟨_, rfl⟩ | h1
      · omega
      · rw [FD] at hr
        have := hDr r hr
        exact Or.inr ⟨this.1, by omega⟩
      · rcases S.defs x bl r h1 hbl hr with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h.2⟩
    have newRead : ∀ x bl, g2.bo ≤ x → HoonMap.get g5.blocks x = some bl → ∀ i r, ReadAt bl i r →
        r ∈ flattenNeed nd ∨ ∃ y b', g2.bo ≤ y ∧ HoonMap.get g5.blocks y = some b' ∧ r ∈ blockDefs b' := by
      intro x bl hx hbl i r hr
      rcases tri x bl hbl with ⟨h1, _⟩ | ⟨h1, rfl⟩ | h1
      · omega
      · rcases FR i r hr with h | h
        · exact Or.inr ⟨g2.bo, _, Nat.le_refl _, K2, take_defs h⟩
        · exact Or.inl h
      · rcases S.reads x bl i r h1 hbl hr with ⟨rm, hrm, rfl⟩ | ⟨y, b', hy, hb', hr'⟩
        · exact Or.inl (W.src rm hrm).1
        · exact Or.inr ⟨y, b', by omega, hb', hr'⟩
    have dGood : ∀ r, (r ∈ reqFlat req1 ∨ (g1.re ≤ r ∧ r < g5.re)) →
        (r ∈ flattenNeed ned ∨ g4.re ≤ r) ∧ r < g5.re := fun r hr => by
      rcases hr with h | h
      · exact ⟨Or.inl (W.sub r h), by have := hsubK r h; omega⟩
      · exact ⟨Or.inr (by omega), h.2⟩
    have newGood : ∀ x bl, g2.bo ≤ x → HoonMap.get g5.blocks x = some bl →
        ∀ r ∈ bl.body.flatMap poleRegs ++ finRegs bl.fin, (r ∈ flattenNeed ned ∨ g4.re ≤ r) ∧ r < g5.re := by
      intro x bl hx hbl r hr
      rcases blob_regs hr with ⟨i, hi⟩ | hdf
      · rcases newRead x bl hx hbl i r hi with h | ⟨y, b', hy, hb', hr'⟩
        · exact ⟨giv_split r h, by have := givlt r h; omega⟩
        · exact dGood r (newD y b' hy hb' r hr')
      · exact dGood r (newD x bl hx hbl r hdf)
    have newNotGiv : ∀ r, (r ∈ reqFlat req1 ∨ (g1.re ≤ r ∧ r < g5.re)) → r ∉ flattenNeed nd := by
      intro r hr hin
      rcases hr with h | h
      · have h1 := W.low r (hsubK r h)
        have h2 : 0 < (reqFlat req1).count r := List.count_pos_iff.2 h
        have h3 : 0 < (flattenNeed nd).count r := List.count_pos_iff.2 hin
        have := nedc r
        omega
      · have := givlt r hin; omega
    have newNotOld : ∀ r, (r ∈ reqFlat req1 ∨ (g1.re ≤ r ∧ r < g5.re)) → ∀ y bl,
        HoonMap.get g4.blocks y = some bl → r ∉ blockDefs bl := by
      intro r hr y bl hbl hd
      rcases hr with h | h
      · exact M.given.2.2 r (W.sub r h) y bl hbl hd
      · have := M.regs.1 y bl hbl r (List.mem_append_right _ hd); omega
    -- the view shows the new blocks as they are
    have vEq : ∀ x, g2.bo ≤ x → midView g5 first (flattenNeed nd) (fun _ => []) x = HoonMap.get g5.blocks x := by
      intro x hx
      rw [midView_pos (by omega)]
      cases hbl : HoonMap.get g5.blocks x with
      | none => rfl
      | some bl =>
        show some (renBlob (unproxy g5.cond) bl) = some bl
        rw [renBlob_fix (newPar x bl hx hbl) (fun r hr => by rw [c5]; exact cn r (newGood x bl hx hbl r hr).1)]
    refine ⟨_, Opt.PoisFlatV.ext hZ (fun k b' hk => ?_)⟩
    by_cases k0 : k = 0
    · right
      subst k0
      have e0 : midView g5 first (flattenNeed nd) (fun _ => []) 0 =
          some ⟨[], fillOps (flattenNeed nd), Termin.hop ⟨[], first⟩⟩ := rfl
      rw [e0] at hk
      cases hk
      exact Opt.newOK_fill _ _ _
    · by_cases kl : k < g2.bo
      · left
        have e : midView g5 first (flattenNeed nd) (fun _ => []) k =
            midView g4 o (flattenNeed ned) (fun _ => []) k := by
          rw [midView_pos k0, midView_pos k0, K1 k kl, c5]
        rw [e] at hk
        exact hk
      · right
        rw [vEq k (by omega)] at hk
        refine Opt.newOK_regs (newPar k b' (by omega) hk) ?_
          (fun r hr hz => zOld r hz (newGood k b' (by omega) hk r hr).1)
        intro j hj
        rcases tri k b' hk with ⟨h1, _⟩ | ⟨_, rfl⟩ | h1
        · omega
        · rw [jumpOpR_jmps] at hj
          cases hj
        · exact ((S.shape k b' h1 hk).2.1 j hj).1

end Formalization.SkaModel.Total.OptP

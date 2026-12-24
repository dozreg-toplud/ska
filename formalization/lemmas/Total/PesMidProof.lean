import lemmas.Total.PesWalk
import lemmas.RunS.RunPrep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `PesMid` is a theorem (track TOT, run twenty-two, task 1)

`+coerce-soft` at a pessimized shape (Hoon 6673) keeps `MidN`: the view of the state behind it, entered at the
first block of the tries with the registers of the pessimized need given, has the four path clauses and the
local clauses.

Two cases, as in the Hoon.  With no request the blocks are those of before and block 0 of the view fills more
registers (the new ones of the walk, which no block defines): `gInv_fill`.  With requests the state has the block
`fail` and the chain of the tries in front of the old entry block: `ChainExt` of the two views is assembled from
`Seg` (`pesFold_seg`), the counted registers of the walk (`coerceSoftW_regs`) and the ops of `+soft-cons`
(`softCons_reg`), and `gInv_chain` gives the path clauses.  A new block has no proxy register, so the view shows
it as it is (`renBlob_fix`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## Block 0 fills more registers -/

theorem gPath_mem {G : BG} {e : Nat} {l : List Nat} (h : GPath G e l) : e ∈ l := by
  induction h with
  | start => exact List.mem_cons_self
  | step _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- **The path clauses are kept when block 0 fills more registers**, if no other block defines what it fills. -/
theorem gInv_fill {G G' : BG} {e : Nat} {giv giv' : List Nat} {F : Nat → Prop}
    (h0 : G 0 = some ⟨[], fillOps giv, Termin.hop ⟨[], e⟩⟩)
    (h0' : G' 0 = some ⟨[], fillOps giv', Termin.hop ⟨[], e⟩⟩)
    (hk : ∀ k, k ≠ 0 → G' k = G k) (hsub : ∀ r ∈ giv, r ∈ giv') (hg1 : giv'.Nodup)
    (hnew : ∀ r ∈ giv', ∀ y b, y ≠ 0 → G y = some b → r ∉ blockDefs b)
    (h : GInv F G 0) : GInv F G' 0 := by
  have sk : ∀ k b', G' k = some b' → ∃ b0, G k = some b0 ∧ b0.par = b'.par ∧ b0.fin = b'.fin := by
    intro k b' hb2
    by_cases k0 : k = 0
    · rw [k0, h0'] at hb2; cases hb2
      exact ⟨⟨[], fillOps giv, Termin.hop ⟨[], e⟩⟩, by rw [k0]; exact h0, rfl, rfl⟩
    · exact ⟨b', by rw [← hk k k0]; exact hb2, rfl, rfl⟩
  have gf : ∀ {x z : Nat}, GFrom G' x z → GFrom G x z := by
    intro x z hf
    induction hf with
    | refl x => exact GFrom.refl x
    | step hb2 hj _ ih =>
      obtain ⟨b0, hb0, _, ef⟩ := sk _ _ hb2
      exact GFrom.step hb0 (by rw [ef]; exact hj) ih
  have gp : ∀ {l : List Nat}, GPath G' 0 l → GPath G 0 l := by
    intro l hp
    induction hp with
    | start => exact GPath.start
    | step _ hb2 hj ih =>
      obtain ⟨b0, hb0, _, ef⟩ := sk _ _ hb2
      exact GPath.step ih hb0 (by rw [ef]; exact hj)
  have dfwd : ∀ r, GDefd G r → GDefd G' r := by
    intro r ⟨o1, b1, hb1, hr⟩
    by_cases c : o1 = 0
    · rw [c, h0] at hb1; cases hb1
      rw [blockDefs_fill] at hr
      exact ⟨0, _, h0', by rw [blockDefs_fill]; exact hsub r hr⟩
    · exact ⟨o1, b1, by rw [hk o1 c]; exact hb1, hr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y by' j hy hj r hr z bz hz hbz
    obtain ⟨b0, hb0, _, ef⟩ := sk y by' hy
    obtain ⟨bz0, hbz0, ep, _⟩ := sk z bz hbz
    rw [← ep]
    exact h.down y b0 j hb0 (by rw [ef]; exact hj) r hr z bz0 (gf hz) hbz0
  · intro x p bx hp hx i r hread hdef
    by_cases x0 : x = 0
    · rw [x0, h0'] at hx; cases hx; exact (fill_noread hread rfl).elim
    · have hx' : G x = some bx := by rw [← hk x x0]; exact hx
      have in0 : (0 : Nat) ∈ p := by
        rcases List.mem_cons.mp (gPath_mem hp) with c | c
        · exact absurd c.symm x0
        · exact c
      obtain ⟨o1, b1, hb1, hr1⟩ := hdef
      by_cases c : o1 = 0
      · rw [c, h0'] at hb1; cases hb1
        exact Or.inr (Or.inr ⟨0, in0, _, h0', hr1⟩)
      · rcases h.first x p bx (gp hp) hx' i r hread ⟨o1, b1, by rw [← hk o1 c]; exact hb1, hr1⟩ with
          q | q | ⟨o', ho', b', hb', hr'⟩
        · exact Or.inl q
        · exact Or.inr (Or.inl q)
        · by_cases c' : o' = 0
          · rw [c', h0] at hb'; cases hb'
            rw [blockDefs_fill] at hr'
            exact Or.inr (Or.inr ⟨0, in0, _, h0', by rw [blockDefs_fill]; exact hsub r hr'⟩)
          · exact Or.inr (Or.inr ⟨o', ho', b', by rw [hk o' c']; exact hb', hr'⟩)
  · intro r s s' h1 d1 h2 d2
    obtain ⟨k, oi⟩ := s
    obtain ⟨k', oi'⟩ := s'
    have site0 : ∀ {oi : Option Nat}, GDefSite G' r (0, oi) → ∃ i, oi = some i ∧ giv'[i]? = some r := by
      intro oi d
      cases oi with
      | none =>
        obtain ⟨b2, hb2, hr⟩ := d
        rw [h0'] at hb2; cases hb2
        exact (List.not_mem_nil hr).elim
      | some i =>
        obtain ⟨b2, op, hb2, hop, hd⟩ := d
        rw [h0'] at hb2; cases hb2
        exact ⟨i, rfl, fill_get hop hd⟩
    have siteN : ∀ {k : Nat} {oi : Option Nat}, k ≠ 0 → GDefSite G' r (k, oi) → GDefSite G r (k, oi) := by
      intro k oi hk0 d
      cases oi with
      | none =>
        obtain ⟨b2, hb2, hr⟩ := d
        exact ⟨b2, by rw [← hk k hk0]; exact hb2, hr⟩
      | some i =>
        obtain ⟨b2, op, hb2, hop, hd⟩ := d
        exact ⟨b2, op, by rw [← hk k hk0]; exact hb2, hop, hd⟩
    have clash : ∀ {k : Nat} {oi oi' : Option Nat}, k ≠ 0 → GDefSite G' r (k, oi) → GDefSite G' r (0, oi') →
        False := by
      intro k oi oi' hk0 d d0
      obtain ⟨i, _, hi⟩ := site0 d0
      obtain ⟨b, hb, hr⟩ := site_defs (siteN hk0 d)
      exact hnew r (List.mem_of_getElem? hi) k b hk0 hb hr
    by_cases c : k = 0
    · by_cases c' : k' = 0
      · subst c; subst c'
        obtain ⟨i, e1, hi⟩ := site0 d1
        obtain ⟨i', e2, hi'⟩ := site0 d2
        rw [e1, e2, nodup_idx hg1 i i' r hi hi']
      · subst c; exact (clash c' d2 d1).elim
    · by_cases c' : k' = 0
      · subst c'; exact (clash c d1 d2).elim
      · exact h.once r (k, oi) (k', oi') (gf h1) (siteN c d1) (gf h2) (siteN c' d2)
  · intro x bx i r hx hbx hread
    by_cases x0 : x = 0
    · rw [x0, h0'] at hbx; cases hbx; exact (fill_noread hread rfl).elim
    · rcases h.reads x bx i r (gf hx) (by rw [← hk x x0]; exact hbx) hread with c | c
      · exact Or.inl (dfwd r c)
      · exact Or.inr c

/-! ## The registers of a block; a block with no proxy register -/

theorem regs_cases {op : Pole} {x : Nat} (h : x ∈ poleRegs op) : x ∈ aliasReads op ∨ aliasDst op = some x := by
  unfold aliasReads
  cases hd : aliasDst op with
  | none => exact Or.inl h
  | some d =>
    by_cases c : x = d
    · exact Or.inr (by rw [c])
    · exact Or.inl ((List.mem_erase_of_ne c).mpr h)

theorem readAt_body {b : Blob} {i : Nat} {op : Pole} {r : Nat} (hop : b.body[i]? = some op)
    (hr : r ∈ aliasReads op) : ReadAt b i r := by
  left
  rw [List.head?_drop, hop]
  exact hr

theorem readAt_inv {b : Blob} {i r : Nat} (h : ReadAt b i r) :
    (∃ op, b.body[i]? = some op ∧ r ∈ aliasReads op) ∨ (i = b.body.length ∧ r ∈ finRegs b.fin) := by
  rcases h with h | h
  · left
    rw [List.head?_drop] at h
    cases hop : b.body[i]? with
    | none => rw [hop] at h; exact absurd h List.not_mem_nil
    | some op => rw [hop] at h; exact ⟨op, rfl, h⟩
  · exact Or.inr h

/-- A register of a block is read by it or defined by it. -/
theorem blob_regs {b : Blob} {x : Nat} (h : x ∈ b.body.flatMap poleRegs ++ finRegs b.fin) :
    (∃ i, ReadAt b i x) ∨ x ∈ blockDefs b := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨op, hop, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
    rcases regs_cases hx with c | c
    · exact Or.inl ⟨i, readAt_body hi c⟩
    · exact Or.inr (dst_mem hi c)
  · exact Or.inl ⟨b.body.length, Or.inr ⟨rfl, h⟩⟩

theorem renJmp_idT (j : Jmp) : renJmp id j = j := by
  cases j
  simp [renJmp]

theorem renFin_idT (f : Termin) : renFin id f = f := by
  cases f <;> simp [renFin, renJmp_idT]

/-- **The view shows a block with no proxy register as it is.** -/
theorem renBlob_fix {c : TM (Nat × List Nat)} {b : Blob} (hp : b.par = [])
    (h : ∀ x ∈ b.body.flatMap poleRegs ++ finRegs b.fin, HoonMap.get c x = none) :
    renBlob (unproxy c) b = b := by
  obtain ⟨par, body, fin⟩ := b
  have hp' : par = [] := hp
  subst hp'
  have e1 : body.map (renPole (unproxy c)) = body := by
    have : ∀ p ∈ body, renPole (unproxy c) p = id p := fun p hp' =>
      RunSpec.renPole_id (unproxy c) p fun x hx =>
        unp_none (h x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp', hx⟩)))
    rw [List.map_congr_left this, List.map_id]
  have e2 : renFin (unproxy c) fin = fin := by
    rw [RunSpec.renFin_congr (unproxy c) id fin (fun x hx => unp_none (h x (List.mem_append_right _ hx))),
      renFin_idT]
  show Blob.mk [] (body.map (renPole (unproxy c))) (renFin (unproxy c) fin) = Blob.mk [] body fin
  rw [e1, e2]

theorem midView_pos {g : Comp.Gen TM} {o : Nat} {giv : List Nat} {k : Nat} (hk : k ≠ 0) :
    midView g o giv (fun _ => []) k = (HoonMap.get g.blocks k).map (renBlob (unproxy g.cond)) := by
  unfold midView
  rw [if_neg hk]
  simp only [List.append_nil]
  rfl

theorem view_defs {c : TM (Nat × List Nat)} {b : Blob} (h : ∀ r ∈ blockDefs b, HoonMap.get c r = none) :
    blockDefs (renBlob (unproxy c) b) = blockDefs b := by
  rw [blockDefs_ren]
  exact RunSpec.map_fix (fun x hx => unp_none (h x hx))

theorem jumpOpR_regs {b : Bell} {rin : Option Noun} {rub r : Nat} (h : r ∈ finRegs (jumpOpR b rin (some rub) [])) :
    r = rub := by
  cases rin <;> simpa [jumpOpR, finRegs] using h

theorem jumpOpR_jmps (b : Bell) (rin : Option Noun) (rub : Nat) : getJmps (jumpOpR b rin (some rub) []) = [] := by
  cases rin <;> rfl

/-! ## `PesMid` -/

/-- **`+coerce-soft` at a pessimized shape keeps `MidN`**, at the first block of the tries and the pessimized
need. -/
theorem pesMid : PesMid := by
  intro g4 g5 o first ned nd b rin np M SP hlab hrun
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
  by_cases c : req1 = [] ∨ g1.drop = true
  · -- no request: the blocks of before, block 0 fills more
    have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', o) : CM TM (Need × Nat)) else _) g1 =
        some ((nd, first), g5) := hrun
    rw [if_pos c] at hrun'
    have e2 : some ((nd', o), g1) = some ((nd, first), g5) := hrun'
    cases e2
    have hreq : req1 = [] := by
      rcases c with c | c
      · exact c
      · rw [hd1] at c; cases c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hd1, (by intro _ _ _ _ _ _ _ _ h; simp at h), (by intro _ _ _ h; simp at h), ?_,
      (by intro _ _ _ _ _ h; simp at h), (by intro _ _ _ _ h; simp at h)⟩
    · intro k bl hk; rw [hb1] at hk; exact M.par k bl hk
    · intro k bl j hk; rw [hb1] at hk; exact M.two k bl j hk
    · intro k bl j b2 hk hj h2; rw [hb1] at hk h2; exact M.arity k bl j b2 hk hj h2
    · rw [hb1, c1]; exact M.proxy
    · refine ⟨nd_nodup, fun r hr => ⟨by rw [c1]; exact giv_cond r hr, givlt r hr⟩, fun r hr k bl hk => ?_⟩
      rw [hb1] at hk; exact giv_old r hr k bl hk
    · rw [hb1]; exact M.ent
    · refine ⟨fun k bl hk x hx => ?_, fun k bl hk x hx => ?_, fun k e hk => ?_⟩
      · rw [hb1] at hk; exact Nat.lt_of_lt_of_le (M.regs.1 k bl hk x hx) u1.re
      · rw [hb1] at hk; exact Nat.lt_of_lt_of_le (M.regs.2.1 k bl hk x hx) u1.re
      · rw [c1] at hk; have := M.regs.2.2 k e hk; have := u1.re; omega
    · refine gInv_fill (G := midView g4 o (flattenNeed ned) (fun _ => [])) (giv := flattenNeed ned) (e := o)
        rfl rfl ?_ ?_ nd_nodup ?_ M.view
      · intro k hk
        rw [midView_pos hk, midView_pos hk, hb1, c1]
      · intro r hr
        have h1 := W.low r (M.given.2.1 r hr).2
        have h2 : 0 < (flattenNeed ned).count r := List.count_pos_iff.2 hr
        have h3 : (reqFlat req1).count r = 0 := by rw [hreq]; rfl
        exact List.count_pos_iff.1 (by omega)
      · intro r hr y bv hy hbv hd
        obtain ⟨bl, hbl, hd'⟩ := oldD y bv hy hbv r hd
        exact giv_old r hr y bl hbl hd'
  · -- requests: the block `fail` and the chain of the tries
    have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', o) : CM TM (Need × Nat)) else _) g1 =
        some ((nd, first), g5) := hrun
    rw [if_neg c] at hrun'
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
      · rw [if_neg cx, hb2] at hx; have := hlab x bl hx; omega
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
      rw [hfirst]; unfold prevL; rw [if_neg (by omega)]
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
      rw [S.keep x (by omega), hget3, if_neg (by omega), hb2]
    have K2 : HoonMap.get g5.blocks g2.bo = some ⟨[], kon, jumpOpR b rin (some rub) []⟩ := by
      rw [S.keep g2.bo (by omega), hget3, if_pos rfl]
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
    have CE : ChainExt (midView g4 o (flattenNeed ned) (fun _ => []))
        (midView g5 first (flattenNeed nd) (fun _ => [])) o first g2.bo (flattenNeed ned) (flattenNeed nd) := by
      refine ⟨rfl, rfl, ?_, ?_, ?_, ⟨ho.1, by omega⟩, by omega, ?_, ?_, ?_, ?_, ?_, nd_nodup, ?_, ?_, ?_⟩
      · intro x hx hlt'
        rw [midView_pos hx, midView_pos hx, K1 x hlt', c5]
      · intro x hx
        rw [midView_pos (by omega)]
        cases hbl : HoonMap.get g4.blocks x with
        | none => rfl
        | some bl => have := hlab x bl hbl; omega
      · intro x bv j hx hbv hj
        rw [midView_pos hx] at hbv
        cases hbl : HoonMap.get g4.blocks x with
        | none => rw [hbl] at hbv; cases hbv
        | some bl =>
          rw [hbl] at hbv
          have e : some (renBlob (unproxy g4.cond) bl) = some bv := hbv
          cases e
          have hj' : j ∈ getJmps (renFin (unproxy g4.cond) bl.fin) := hj
          rw [getJmps_ren] at hj'
          obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj'
          have := tgt_ok x bl j0 hbl hj0
          exact ⟨this.1, by have := this.2; show j0.there < g2.bo; omega⟩
      · intro bv hbv
        rw [vEq g2.bo (Nat.le_refl _), K2] at hbv
        cases hbv
        exact ⟨rfl, jumpOpR_jmps b rin rub⟩
      · intro x bv hx hbv
        rw [vEq x (by omega)] at hbv
        have sh := S.shape x bv (by omega) hbv
        have := S.lab x bv hbv
        exact ⟨sh.1, by omega, sh.2.1⟩
      · intro bv i r hbv hr
        rw [vEq g2.bo (Nat.le_refl _), K2] at hbv
        cases hbv
        exact FR i r hr
      · intro x bv i r hx hbv hr
        rw [vEq x (by omega)] at hbv
        rcases S.reads x bv i r (by omega) hbv hr with ⟨rm, hrm, rfl⟩ | ⟨y, b', hy, hb', hr'⟩
        · exact Or.inr (Or.inl (W.src rm hrm).1)
        · exact Or.inr (Or.inr ⟨y, b', hy, by rw [vEq y (by omega)]; exact hb', hr'⟩)
      · intro r hr
        have h1 := W.low r (M.given.2.1 r hr).2
        have h2 : 0 < (flattenNeed ned).count r := List.count_pos_iff.2 hr
        by_cases cr : r ∈ flattenNeed nd
        · exact Or.inl cr
        · have h3 := List.count_eq_zero.2 cr
          have h4 : r ∈ reqFlat req1 := List.count_pos_iff.1 (by omega)
          obtain ⟨x, bl, hx, hbl, hrd⟩ := cov r h4
          exact Or.inr ⟨x, bl, by omega, by rw [vEq x (by omega)]; exact hbl, hrd⟩
      · intro x bv x' bv' i i' op op' r hx hx' hbv hbv' hop hop' hd hd'
        rw [vEq x hx] at hbv
        rw [vEq x' hx'] at hbv'
        have hr1 := newD x bv hx hbv r (dst_mem hop hd)
        rcases tri x bv hbv with ⟨h1, _⟩ | ⟨h1, rfl⟩ | h1
        · omega
        · rcases tri x' bv' hbv' with ⟨h2, _⟩ | ⟨h2, rfl⟩ | h2
          · omega
          · exact ⟨by rw [h1, h2], dst_idx hm hDn i i' op op' r hop hop' hd hd'⟩
          · exfalso
            have a1 := hDr r (by rw [← FD]; exact dst_mem hop hd)
            rcases S.defs x' bv' r h2 hbv' (dst_mem hop' hd') with h | h
            · have := hsubK r h; omega
            · omega
        · rcases tri x' bv' hbv' with ⟨h2, _⟩ | ⟨h2, rfl⟩ | h2
          · omega
          · exfalso
            have a1 := hDr r (by rw [← FD]; exact dst_mem hop' hd')
            rcases S.defs x bv r h1 hbv (dst_mem hop hd) with h | h
            · have := hsubK r h; omega
            · omega
          · exact S.uniq x bv x' bv' i i' op op' r h1 h2 hbv hbv' hop hop' hd hd'
      · intro x bv r hx hbv hr
        rw [vEq x hx] at hbv
        have hn := newD x bv hx hbv r hr
        refine ⟨newNotGiv r hn, fun y b' hy hb' hd => ?_⟩
        obtain ⟨bl, hbl, hd'⟩ := oldD y b' hy hb' r hd
        exact newNotOld r hn y bl hbl hd'
      · intro r hr y b' hy hb' hd
        obtain ⟨bl, hbl, hd'⟩ := oldD y b' hy hb' r hd
        exact giv_old r hr y bl hbl hd'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hd5, (by intro _ _ _ _ _ _ _ _ h; simp at h), (by intro _ _ _ h; simp at h), gInv_chain CE M.view,
      (by intro _ _ _ _ _ h; simp at h), (by intro _ _ _ _ h; simp at h)⟩
    · intro k bl hk
      rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩ | h1
      · exact M.par k bl h1
      · exact List.nodup_nil
      · rw [(S.shape k bl h1 hk).1]; exact List.nodup_nil
    · intro k bl j hk htw hj
      rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩ | h1
      · exact M.two k bl j h1 htw hj
      · have hj' : j ∈ getJmps (jumpOpR b rin (some rub) []) := hj
        rw [jumpOpR_jmps] at hj'; exact absurd hj' List.not_mem_nil
      · exact ((S.shape k bl h1 hk).2.1 j hj).1
    · intro k bl j b2 hk hj h2
      rcases tri k bl hk with ⟨hlt', h1⟩ | ⟨_, rfl⟩ | h1
      · have ht := tgt_ok k bl j h1 hj
        rw [K1 j.there (by omega)] at h2
        exact M.arity k bl j b2 h1 hj h2
      · have hj' : j ∈ getJmps (jumpOpR b rin (some rub) []) := hj
        rw [jumpOpR_jmps] at hj'; exact absurd hj' List.not_mem_nil
      · obtain ⟨ha, ht⟩ := (S.shape k bl h1 hk).2.1 j hj
        have hp2 : b2.par = [] := by
          rcases tri j.there b2 h2 with ⟨hlt', h2'⟩ | ⟨_, rfl⟩ | hge
          · have eo : j.there = o := by
              rcases ht with e | e
              · omega
              · unfold prevL at e
                split at e <;> omega
            obtain ⟨be, hbe, hpe⟩ := M.ent
            rw [eo, hbe] at h2'
            cases h2'
            exact hpe
          · rfl
          · exact (S.shape j.there b2 hge h2).1
        rw [ha, hp2]
        rfl
    · refine ⟨fun k bl hk r hr => ?_, by rw [c5]; exact M.proxy.2⟩
      rw [c5]
      rcases tri k bl hk with ⟨_, h1⟩ | ⟨h1, rfl⟩ | h1
      · exact M.proxy.1 k bl h1 r hr
      · exact cn r (dGood r (newD g2.bo _ (Nat.le_refl _) K2 r hr)).1
      · exact cn r (dGood r (newD k bl (by omega) hk r hr)).1
    · refine ⟨nd_nodup, fun r hr => ⟨by rw [c5]; exact giv_cond r hr, by have := givlt r hr; omega⟩,
        fun r hr k bl hk hd => ?_⟩
      rcases tri k bl hk with ⟨_, h1⟩ | ⟨h1, rfl⟩ | h1
      · exact giv_old r hr k bl h1 hd
      · exact newNotGiv r (newD g2.bo _ (Nat.le_refl _) K2 r hd) hr
      · exact newNotGiv r (newD k bl (by omega) hk r hd) hr
    · have dense := S.dense (fun x h1 h2 => by
        have ex : x = g2.bo := by omega
        rw [ex, hget3, if_pos rfl]; rfl)
      obtain ⟨bl, hbl⟩ := Option.isSome_iff_exists.mp (dense first (by omega) (by omega))
      exact ⟨bl, hbl, (S.shape first bl (by omega) hbl).1⟩
    · refine ⟨fun k bl hk x hx => ?_, fun k bl hk x hx => ?_, fun k e hk => ?_⟩
      · rcases tri k bl hk with ⟨_, h1⟩ | ⟨h1, rfl⟩ | h1
        · have := M.regs.1 k bl h1 x hx; omega
        · have hx' : x ∈ blockDefs (⟨[], kon, jumpOpR b rin (some rub) []⟩ : Blob) := by
            rcases List.mem_append.mp hx with h | h
            · exact absurd h List.not_mem_nil
            · exact h
          exact (dGood x (newD g2.bo _ (Nat.le_refl _) K2 x hx')).2
        · have hx' : x ∈ blockDefs bl := by
            rcases List.mem_append.mp hx with h | h
            · rw [(S.shape k bl h1 hk).1] at h; exact absurd h List.not_mem_nil
            · exact h
          exact (dGood x (newD k bl (by omega) hk x hx')).2
      · rcases tri k bl hk with ⟨_, h1⟩ | ⟨h1, rfl⟩ | h1
        · have := M.regs.2.1 k bl h1 x hx; omega
        · exact (newGood g2.bo _ (Nat.le_refl _) K2 x hx).2
        · exact (newGood k bl (by omega) hk x hx).2
      · rw [c5] at hk; have := M.regs.2.2 k e hk; omega

end Formalization.SkaModel.Total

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

/-- **The flat certificate at a state whose blocks are those of before, or blocks without parameters whose jumps
pass nothing and whose registers are given or new.**  A register of the least set of the old view is defined by an
old block, which defines no given and no new register. -/
theorem flat_close {g4 g5 : Comp.Gen TM} {o first : Nat} {ned nd : Need}
    (M : MidN g4 o (flattenNeed ned) (fun _ => []))
    (hF : Opt.FlatMid g4 o (flattenNeed ned) (fun _ => [])) (c5 : g5.cond = g4.cond)
    (hB : ∀ k bl, HoonMap.get g5.blocks k = some bl → HoonMap.get g4.blocks k = some bl ∨
      (bl.par = [] ∧ (∀ j ∈ getJmps bl.fin, j.args = []) ∧
        ∀ r ∈ bl.body.flatMap poleRegs ++ finRegs bl.fin, r ∈ flattenNeed ned ∨ g4.re ≤ r)) :
    Opt.FlatMid g5 first (flattenNeed nd) (fun _ => []) := by
  have cn : ∀ r, (r ∈ flattenNeed ned ∨ g4.re ≤ r) → HoonMap.get g4.cond r = none := fun r hr => by
    rcases hr with hr | hr
    · exact (M.given.2.1 r hr).1
    · cases hc : HoonMap.get g4.cond r with
      | none => rfl
      | some e => have := (M.regs.2.2 r e hc).1; omega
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
      obtain ⟨bl, hbl, hd'⟩ := view_oldD M hy hbv hdef
      rcases hg with c | c
      · exact M.given.2.2 r c y bl hbl hd'
      · have := M.regs.1 y bl hbl r (List.mem_append_right _ hd'); omega
  refine ⟨_, Opt.PoisFlatV.ext hZ (fun k b' hk => ?_)⟩
  by_cases k0 : k = 0
  · right
    subst k0
    have e0 : midView g5 first (flattenNeed nd) (fun _ => []) 0 =
        some ⟨[], fillOps (flattenNeed nd), Termin.hop ⟨[], first⟩⟩ := rfl
    rw [e0] at hk
    cases hk
    exact Opt.newOK_fill _ _ _
  · rw [midView_pos k0] at hk
    cases hbl : HoonMap.get g5.blocks k with
    | none => rw [hbl] at hk; cases hk
    | some bl =>
      rw [hbl] at hk
      have e : some (renBlob (unproxy g5.cond) bl) = some b' := hk
      rcases hB k bl hbl with h4 | ⟨hp, hj, hr⟩
      · left
        rw [midView_pos k0, h4, ← c5]
        exact e
      · right
        rw [renBlob_fix hp (fun r hr' => by rw [c5]; exact cn r (hr r hr'))] at e
        cases e
        exact Opt.newOK_regs hp hj (fun r hr' hz => zOld r hz (hr r hr'))

/-- **`PesFlat` is a theorem**: `+coerce-soft` keeps the flat poison certificate of the view.  The blocks it emits
(the block of the conses of the walk, the block of `+soft-back`, the tries) name registers of the code's need and
new registers only. -/
theorem pesFlat : Opt.PesFlat := by
  intro mine g4 g5 o first ned nd b rin np M SP hlab hF hrun
  unfold coerceSoftM at hrun
  obtain ⟨⟨nd', req, kon⟩, g1, hW, hrun⟩ := bindO_some hrun
  obtain ⟨gx, s1, hget, hrun⟩ := bindO_some hrun
  have eg : some (g1, g1) = some (gx, s1) := hget
  cases eg
  obtain ⟨u1, c1, req1, k1, e1, ek, hK, W⟩ := coerceSoftW_regs np ned [] [] g4 nd' req kon g1 hW
    (fun a ha => (M.given.2.1 a ha).2)
  have ereq : req1 = req := by rw [e1, List.append_nil]
  subst ereq
  have ekon : kon = k1 := ek
  subst ekon
  have hd1 : g1.drop = false := u1.drop.trans M.live
  have hb1 : g1.blocks = g4.blocks := u1.blocks
  have hbo1 : g1.bo = g4.bo := u1.bo
  have hre41 : g4.re ≤ g1.re := u1.re
  obtain ⟨body, gb, hb, hrun⟩ := bindO_some hrun
  -- the registers behind the walk are those of the code's need or new
  have good : ∀ r, (r ∈ flattenNeed nd' ∨ r ∈ reqFlat req1 ∨ r ∈ kon.filterMap aliasDst) →
      (r ∈ flattenNeed ned ∨ g4.re ≤ r) ∧ r < g1.re := fun r hr => by
    by_cases c : r < g4.re
    · refine ⟨Or.inl (List.count_pos_iff.1 ?_), Nat.lt_of_lt_of_le c hre41⟩
      have h1 := W.low r c
      rcases hr with hr | hr | hr
      · have h2 := List.count_pos_iff.2 hr; omega
      · have h2 := List.count_pos_iff.2 hr; omega
      · have h2 := List.count_pos_iff.2 hr; omega
    · exact ⟨Or.inr (Nat.le_of_not_lt c), (W.high r (Nat.le_of_not_lt c)).2 hr⟩
  have givlt : ∀ a ∈ flattenNeed nd', a < g1.re := fun a ha => (good a (Or.inl ha)).2
  have nedc : ∀ a, (flattenNeed ned).count a ≤ 1 := List.nodup_iff_count.1 M.given.1
  -- the block of the conses of the walk, if there is one
  have hbody : gb.cond = g1.cond ∧ gb.re = g1.re ∧ gb.drop = false ∧ Lab gb ∧
      ∀ x bl, HoonMap.get gb.blocks x = some bl → HoonMap.get g4.blocks x = some bl ∨
        bl = ⟨[], kon, Termin.hop (jmp0 o)⟩ := by
    by_cases ck : kon = []
    · rw [ite_eq_left (Or.inl ck)] at hb
      have e2 : some (o, g1) = some (body, gb) := hb
      cases e2
      exact ⟨rfl, rfl, hd1, fun x bl hx => by rw [hb1] at hx; rw [hbo1]; exact hlab x bl hx,
        fun x bl hx => Or.inl (by rw [← hb1]; exact hx)⟩
    · rw [ite_eq_right (by rw [hd1]; simpa using ck)] at hb
      have he := (emit_eqL hd1 (⟨[], kon, Termin.hop (jmp0 o)⟩ : Blob)).symm.trans hb
      cases he
      refine ⟨rfl, rfl, hd1, fun x bl hx => ?_, fun x bl hx => ?_⟩
      · have hx' : HoonMap.get (HoonMap.put g1.blocks g1.bo (⟨[], kon, Termin.hop (jmp0 o)⟩ : Blob)) x =
            some bl := hx
        rw [HoonMap.get_put] at hx'
        show x < g1.bo + 1
        by_cases cx : x = g1.bo
        · omega
        · rw [ite_eq_right cx, hb1] at hx'; have := hlab x bl hx'; omega
      · have hx' : HoonMap.get (HoonMap.put g1.blocks g1.bo (⟨[], kon, Termin.hop (jmp0 o)⟩ : Blob)) x =
            some bl := hx
        rw [HoonMap.get_put] at hx'
        by_cases cx : x = g1.bo
        · rw [ite_eq_left cx] at hx'; cases hx'; exact Or.inr rfl
        · rw [ite_eq_right cx, hb1] at hx'; exact Or.inl hx'
  obtain ⟨cb, hreb, hdb, hlabb, hblkb⟩ := hbody
  have hbd : ∀ (f : Termin) r, r ∈ blockDefs (⟨[], kon, f⟩ : Blob) → r ∈ kon.filterMap aliasDst := fun f r h => by
    have h' : r ∈ [] ++ kon.filterMap aliasDst := h
    simpa using h'
  have konNew : ∀ r ∈ kon.flatMap poleRegs ++ finRegs (Termin.hop (jmp0 o)), r ∈ flattenNeed ned ∨ g4.re ≤ r := by
    intro r hr
    rcases blob_regs (b := (⟨[], kon, Termin.hop (jmp0 o)⟩ : Blob)) hr with ⟨i, hi⟩ | hdf
    · rcases readAt_inv hi with ⟨op, hop, hr'⟩ | ⟨-, hr'⟩
      · rcases KonOK.read hK hop hr' with h | h
        · exact (good r (Or.inl h)).1
        · exact (good r (Or.inr (Or.inr (hbd _ r
            (take_defs (b := (⟨[], kon, Termin.hop (jmp0 o)⟩ : Blob)) h))))).1
      · simp [finRegs, Opt.jmpRegs, jmp0] at hr'
    · exact (good r (Or.inr (Or.inr (hbd _ r hdf)))).1
  have konBlk : ∀ bl : Blob, bl = ⟨[], kon, Termin.hop (jmp0 o)⟩ →
      bl.par = [] ∧ (∀ j ∈ getJmps bl.fin, j.args = []) ∧
        ∀ r ∈ bl.body.flatMap poleRegs ++ finRegs bl.fin, r ∈ flattenNeed ned ∨ g4.re ≤ r := by
    intro bl e
    subst e
    refine ⟨rfl, fun j hj => ?_, konNew⟩
    have hj' : j ∈ [jmp0 o] := hj
    rw [List.mem_singleton.1 hj']
    rfl
  by_cases c : req1 = []
  · -- no request: the blocks of before and the block of the conses
    have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', body) : CM TM (Need × Nat)) else _) gb =
        some ((nd, first), g5) := hrun
    rw [ite_eq_left (Or.inl c)] at hrun'
    have e2 : some ((nd', body), gb) = some ((nd, first), g5) := hrun'
    cases e2
    exact flat_close M hF (cb.trans c1) (fun k bl hk => (hblkb k bl hk).imp id (konBlk bl))
  · -- requests: the block of `+soft-back` and the chain of the tries
    have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', body) : CM TM (Need × Nat)) else _) gb =
        some ((nd, first), g5) := hrun
    rw [ite_eq_right (by rw [hd1]; simpa using c)] at hrun'
    obtain ⟨⟨wal, kon2, rub⟩, g2, hS, hrun'⟩ := bindO_some hrun'
    obtain ⟨fail, g3, hE, hrun'⟩ := bindO_some hrun'
    obtain ⟨first', g5', hfold, hrun'⟩ := bindO_some hrun'
    have e5 : some ((nd', first'), g5') = some ((nd, first), g5) := hrun'
    cases e5
    obtain ⟨u2, c2, D, hm, hDn, hDr, hK2, hrub⟩ := softCons_reg nd 1 b.less gb wal kon2 rub g2 hS
      (fun a ha => by rw [hreb]; exact givlt a ha)
    have hd2 : g2.drop = false := u2.drop.trans hdb
    have fm := filterMap_of_map hm
    obtain ⟨bP, R, hR, hE', T⟩ := softBack_kon hE hK2 (by rw [fm]; exact hDn)
      (fun d hd => by rw [fm] at hd; exact (hDr d hd).2) (by rw [fm]; exact hrub)
    have hfail : fail = g2.bo ∧ g3.bo = g2.bo + 1 ∧ g3.re = R ∧ g3.cond = g2.cond ∧ g3.drop = g2.drop ∧
        ∀ x, HoonMap.get g3.blocks x = if x = g2.bo then some bP else HoonMap.get g2.blocks x := by
      have he := (emit_eqL (g := { g2 with re := R }) hd2 bP).symm.trans hE'
      cases he
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun x => HoonMap.get_put _ _ _ _⟩
    obtain ⟨rfl, hbo3, hre3, hc3, hd3, hget3⟩ := hfail
    have hb2 : g2.blocks = gb.blocks := u2.blocks
    have hre12 : gb.re ≤ g2.re := u2.re
    have hlab3 : Lab g3 := fun x bl hx => by
      rw [hget3] at hx
      by_cases cx : x = g2.bo
      · omega
      · rw [ite_eq_right cx, hb2] at hx; have := hlabb x bl hx; have := u2.bo; omega
    have hsubK : ∀ x ∈ reqFlat req1, x < g4.re := fun x hx => (M.given.2.1 x (W.sub x hx)).2
    have hqn : (reqFlat req1).Nodup := List.nodup_iff_count.2 fun a => by
      by_cases ha : a ∈ reqFlat req1
      · have := W.low a (hsubK a ha); have := nedc a; omega
      · have := List.count_eq_zero.2 ha; omega
    obtain ⟨S, -, -, -⟩ := pesFold_seg (L0 := g2.bo) (e := body) (K := g4.re)
      (f := fun nxt (x : Nat × Need) => match x with | (r, n) => monoTryCall n nxt r g2.bo)
      (fun nxt rm => by obtain ⟨r, n⟩ := rm; rfl) req1 body g3 first g5 hfold (hd3.trans hd2) hlab3 (by omega)
      (by rw [hbo3]; simp [prevL]) hqn hsubK (by omega)
      (fun rm hrm => by have := givlt rm.1 (W.src rm hrm).1; omega)
    have c5 : g5.cond = g4.cond := S.cond.trans (hc3.trans (c2.trans (cb.trans c1)))
    have dfsGood : ∀ r, (r ∈ reqFlat req1 ∨ (g3.re ≤ r ∧ r < g5.re)) → r ∈ flattenNeed ned ∨ g4.re ≤ r :=
      fun r hr => by
        rcases hr with h | h
        · exact Or.inl (W.sub r h)
        · exact Or.inr (by omega)
    have FD : ∀ r ∈ blockDefs bP, g4.re ≤ r := fun r hr => by
      rcases T.defs r hr with h | h
      · rw [fm] at h; have := (hDr r h).1; omega
      · omega
    have K2 : HoonMap.get g5.blocks g2.bo = some bP := by
      rw [S.keep g2.bo (by omega), hget3, ite_eq_left rfl]
    -- a definition and a read of a block from the block of `+soft-back` on
    have newD : ∀ x bl, g2.bo ≤ x → HoonMap.get g5.blocks x = some bl → ∀ r ∈ blockDefs bl,
        r ∈ flattenNeed ned ∨ g4.re ≤ r := by
      intro x bl hx hbl r hr
      by_cases cx : x = g2.bo
      · rw [cx, K2] at hbl; cases hbl; exact Or.inr (FD r hr)
      · exact dfsGood r (S.defs x bl r (by omega) hbl hr)
    have newRead : ∀ x bl, g2.bo ≤ x → HoonMap.get g5.blocks x = some bl → ∀ i r, ReadAt bl i r →
        r ∈ flattenNeed ned ∨ g4.re ≤ r := by
      intro x bl hx hbl i r hr
      by_cases cx : x = g2.bo
      · rw [cx, K2] at hbl; cases hbl
        rcases T.read i r hr with h | h
        · exact Or.inr (FD r (take_defs h))
        · exact (good r (Or.inl h)).1
      · rcases S.reads x bl i r (by omega) hbl hr with ⟨rm, hrm, rfl⟩ | ⟨y, b', hy, hb', hr'⟩
        · exact (good _ (Or.inl (W.src rm hrm).1)).1
        · exact newD y b' (by omega) hb' r hr'
    refine flat_close M hF c5 (fun k bl hk => ?_)
    by_cases kl : k < g2.bo
    · have hk' : HoonMap.get gb.blocks k = some bl := by
        have h1 := S.keep k (by omega)
        rw [hget3, ite_eq_right (by omega), hb2] at h1
        rw [← h1]; exact hk
      exact (hblkb k bl hk').imp id (konBlk bl)
    · right
      refine ⟨?_, ?_, fun r hr => ?_⟩
      · by_cases cx : k = g2.bo
        · rw [cx, K2] at hk; cases hk; exact T.par
        · exact (S.shape k bl (by omega) hk).1
      · intro j hj
        by_cases cx : k = g2.bo
        · rw [cx, K2] at hk; cases hk; rw [T.jmps] at hj; cases hj
        · exact ((S.shape k bl (by omega) hk).2.1 j hj).1
      · rcases blob_regs hr with ⟨i, hi⟩ | hdf
        · exact newRead k bl (by omega) hk i r hi
        · exact newD k bl (by omega) hk r hdf

end Formalization.SkaModel.Total.OptP

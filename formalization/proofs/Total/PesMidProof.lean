import proofs.Total.ConvStatic
import proofs.Sound.Run.RunPrep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `PesMid` is a theorem

`+coerce-soft` at a pessimized shape keeps `MidN`: the view of the state behind it, entered at the
first block of the tries with the registers of the pessimized need given, has the four path clauses and the
local clauses.

Two steps, as in the Hoon.  Between them the given registers are those of the pessimized need and of the needs of the
requests.  First the conses of the walk (`pesMid_kon`): with none the blocks are those of before and block 0 of the
view fills more registers (the new ones of the walk, which no block defines): `gInv_fill`.  With some they are a block
of their own in front of the old entry block: `gInv_front`.  Then the requests (`pesMid_req`): with some the state has the block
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
open Formalization.SkaModel.Opt (ReadAt)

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

/-! ## One block in front of the entry block -/

/-- **`G'` is `G` with one block `n` in front of its entry block `e`**: the block has no parameter, reads what it
defined before or what block 0 fills, and hops to `e`.  Block 0 of `G'` fills `giv'`: what of `giv` is not there is
defined by the block. -/
structure FrontExt (G G' : BG) (e n : Nat) (giv giv' : List Nat) (b : Blob) : Prop where
  g0 : G 0 = some ⟨[], fillOps giv, Termin.hop ⟨[], e⟩⟩
  g0' : G' 0 = some ⟨[], fillOps giv', Termin.hop ⟨[], n⟩⟩
  gn : G' n = some b
  par : b.par = []
  fin : b.fin = Termin.hop ⟨[], e⟩
  old : ∀ x, x ≠ 0 → x ≠ n → G' x = G x
  fresh : G n = none
  ne : n ≠ 0 ∧ e ≠ 0 ∧ e ≠ n
  clos : ∀ x b j, x ≠ 0 → G x = some b → j ∈ getJmps b.fin → j.there ≠ 0 ∧ j.there ≠ n
  reads : ∀ i r, ReadAt b i r → r ∈ (b.body.take i).filterMap aliasDst ∨ r ∈ giv'
  cover : ∀ r ∈ giv, r ∈ giv' ∨ r ∈ blockDefs b
  nd : giv'.Nodup
  nb : (b.body.filterMap aliasDst).Nodup
  newdef : ∀ r ∈ blockDefs b, r ∉ giv' ∧ ∀ y b', y ≠ 0 → G y = some b' → r ∉ blockDefs b'
  givdef : ∀ r ∈ giv', ∀ y b', y ≠ 0 → G y = some b' → r ∉ blockDefs b'

/-- The ops of a list whose destinations are distinct define a register at one place. -/
theorem dst_idx_nodup : ∀ {l : List Pole}, (l.filterMap aliasDst).Nodup →
    ∀ (i i' : Nat) (op op' : Pole) (r : Nat), l[i]? = some op → l[i']? = some op' →
      aliasDst op = some r → aliasDst op' = some r → i = i'
  | [], _, i, i', op, op', r, h, _, _, _ => by simp at h
  | a :: l, hn, i, i', op, op', r, h, h', d, d' => by
    have tl : (l.filterMap aliasDst).Nodup := by
      rw [List.filterMap_cons] at hn
      split at hn
      · exact hn
      · exact (List.nodup_cons.1 hn).2
    have hd : ∀ (k : Nat) (o : Pole), aliasDst a = some r → l[k]? = some o → aliasDst o = some r → False := by
      intro k o da hk dk
      rw [List.filterMap_cons, da] at hn
      exact (List.nodup_cons.1 hn).1 (List.mem_filterMap.2 ⟨o, List.mem_of_getElem? hk, dk⟩)
    cases i with
    | zero =>
      cases i' with
      | zero => rfl
      | succ i' =>
        have e : a = op := by simpa using h
        subst e
        exact (hd i' op' d (by simpa using h') d').elim
    | succ i =>
      cases i' with
      | zero =>
        have e : a = op' := by simpa using h'
        subst e
        exact (hd i op d' (by simpa using h) d).elim
      | succ i' =>
        exact congrArg Nat.succ (dst_idx_nodup tl i i' op op' r (by simpa using h) (by simpa using h') d d')

section
variable {G G' : BG} {e n : Nat} {giv giv' : List Nat} {b : Blob}

theorem FrontExt.oldFrom (h : FrontExt G G' e n giv giv' b) {x z : Nat} (hf : GFrom G' x z) :
    x ≠ 0 → x ≠ n → GFrom G x z ∧ z ≠ 0 ∧ z ≠ n := by
  induction hf with
  | refl x => exact fun h0 hl => ⟨GFrom.refl x, h0, hl⟩
  | @step x z b1 j hb hj hfr ih =>
    intro h0 hl
    rw [h.old x h0 hl] at hb
    obtain ⟨t0, tl⟩ := h.clos x b1 j h0 hb hj
    obtain ⟨f, z0, zl⟩ := ih t0 tl
    exact ⟨GFrom.step hb hj f, z0, zl⟩

theorem FrontExt.jmp0 (h : FrontExt G G' e n giv giv' b) {b1 : Blob} {j : Jmp} (hb : G' 0 = some b1)
    (hj : j ∈ getJmps b1.fin) : j = ⟨[], n⟩ := by
  rw [h.g0'] at hb
  cases hb
  simpa [getJmps] using hj

theorem FrontExt.jmpn (h : FrontExt G G' e n giv giv' b) {b1 : Blob} {j : Jmp} (hb : G' n = some b1)
    (hj : j ∈ getJmps b1.fin) : j = ⟨[], e⟩ := by
  rw [h.gn] at hb
  cases hb
  rw [h.fin] at hj
  simpa [getJmps] using hj

theorem FrontExt.cls (h : FrontExt G G' e n giv giv' b) {x z : Nat} (hf : GFrom G' x z) :
    (x = 0 ∨ x = n ∨ (x ≠ 0 ∧ x ≠ n ∧ GFrom G 0 x)) → (z = 0 ∨ z = n ∨ (z ≠ 0 ∧ z ≠ n ∧ GFrom G 0 z)) := by
  induction hf with
  | refl x => exact id
  | @step x z b1 j hb hj hfr ih =>
    intro hc
    apply ih
    rcases hc with x0 | xn | ⟨h0, hl, hfr'⟩
    · subst x0
      rw [h.jmp0 hb hj]
      exact Or.inr (Or.inl rfl)
    · subst xn
      rw [h.jmpn hb hj]
      exact Or.inr (Or.inr ⟨h.ne.2.1, h.ne.2.2, GFrom.step h.g0 (hop_mem_jmps _) (GFrom.refl _)⟩)
    · rw [h.old x h0 hl] at hb
      obtain ⟨t0, tl⟩ := h.clos x b1 j h0 hb hj
      exact Or.inr (Or.inr ⟨t0, tl, hfr'.snoc hb hj⟩)

/-- **The paths of `G'` from its block 0**: a path to the block `n` has passed block 0, and a path to an old block has
passed block 0 and the block `n`. -/
theorem FrontExt.path (h : FrontExt G G' e n giv giv' b) {l : List Nat} (hp : GPath G' 0 l) :
    ∀ z p, l = z :: p → (z = 0 ∧ p = []) ∨ (z = n ∧ 0 ∈ p) ∨
      (z ≠ 0 ∧ z ≠ n ∧ 0 ∈ p ∧ n ∈ p ∧ ∃ q, GPath G 0 (z :: q) ∧ ∀ y ∈ q, y ≠ 0 → y ∈ p) := by
  induction hp with
  | start => intro z p e'; cases e'; exact Or.inl ⟨rfl, rfl⟩
  | @step p o b1 j hp hb hj ih =>
    intro z p' e'
    cases e'
    rcases ih o p rfl with ⟨o0, p0⟩ | ⟨on, h0⟩ | ⟨h0, hl, hp0, hpn, q, hq, hqp⟩
    · subst o0
      rw [h.jmp0 hb hj]
      exact Or.inr (Or.inl ⟨rfl, List.mem_cons_self⟩)
    · subst on
      rw [h.jmpn hb hj]
      refine Or.inr (Or.inr ⟨h.ne.2.1, h.ne.2.2, List.mem_cons_of_mem _ h0, List.mem_cons_self, [0],
        GPath.step GPath.start h.g0 (hop_mem_jmps _), fun y hy hy0 => absurd (List.mem_singleton.mp hy) hy0⟩)
    · have hb' := hb
      rw [h.old o h0 hl] at hb'
      obtain ⟨t0, tl⟩ := h.clos o b1 j h0 hb' hj
      refine Or.inr (Or.inr ⟨t0, tl, List.mem_cons_of_mem _ hp0, List.mem_cons_of_mem _ hpn, o :: q,
        GPath.step hq hb' hj, fun y hy hy0 => ?_⟩)
      rcases List.mem_cons.mp hy with e' | hy
      · rw [e']; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hqp y hy hy0)

/-- **The four path clauses with one block in front of the entry block.** -/
theorem gInv_front (h : FrontExt G G' e n giv giv' b) (hG : GInv (fun _ => False) G 0) :
    GInv (fun _ => False) G' 0 := by
  have g0def : ∀ r, r ∈ giv' → ∃ b1, G' 0 = some b1 ∧ r ∈ blockDefs b1 := fun r hr =>
    ⟨_, h.g0', by rw [blockDefs_fill]; exact hr⟩
  have lift : ∀ {o' : Nat} {b' : Blob} {r : Nat}, G o' = some b' → r ∈ blockDefs b' →
      (o' ≠ 0 ∧ G' o' = some b') ∨ r ∈ giv' ∨ r ∈ blockDefs b := by
    intro o' b' r hb hr
    by_cases c : o' = 0
    · subst c
      rw [h.g0] at hb
      cases hb
      rw [blockDefs_fill] at hr
      exact Or.inr (h.cover r hr)
    · refine Or.inl ⟨c, ?_⟩
      rw [h.old o' c (fun e1 => by rw [e1, h.fresh] at hb; cases hb)]
      exact hb
  have kind : ∀ r x k, GFrom G' 0 x → GDefSite G' r (x, k) →
      (x = 0 ∧ ∃ i, k = some i ∧ giv'[i]? = some r) ∨
      (x = n ∧ ∃ i op, k = some i ∧ b.body[i]? = some op ∧ aliasDst op = some r) ∨
      (x ≠ 0 ∧ x ≠ n ∧ GFrom G 0 x ∧ GDefSite G r (x, k)) := by
    intro r x k hf hs
    rcases h.cls hf (Or.inl rfl) with x0 | xn | ⟨h0, hl, hfr⟩
    · subst x0
      cases k with
      | none =>
        obtain ⟨b1, hb, hr⟩ := hs
        rw [h.g0'] at hb
        cases hb
        exact absurd hr List.not_mem_nil
      | some i =>
        obtain ⟨b1, op, hb, hop, hd⟩ := hs
        rw [h.g0'] at hb
        cases hb
        exact Or.inl ⟨rfl, i, rfl, fill_get hop hd⟩
    · subst xn
      cases k with
      | none =>
        obtain ⟨b1, hb, hr⟩ := hs
        rw [h.gn] at hb
        cases hb
        rw [h.par] at hr
        exact absurd hr List.not_mem_nil
      | some i =>
        obtain ⟨b1, op, hb, hop, hd⟩ := hs
        rw [h.gn] at hb
        cases hb
        exact Or.inr (Or.inl ⟨rfl, i, op, rfl, hop, hd⟩)
    · refine Or.inr (Or.inr ⟨h0, hl, hfr, ?_⟩)
      cases k with
      | none =>
        obtain ⟨b1, hb, hr⟩ := hs
        exact ⟨b1, by rw [← h.old x h0 hl]; exact hb, hr⟩
      | some i =>
        obtain ⟨b1, op, hb, hop, hd⟩ := hs
        exact ⟨b1, op, by rw [← h.old x h0 hl]; exact hb, hop, hd⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- down
    intro y b1 j hb hj r hr z bz hz hbz
    by_cases y0 : y = 0
    · subst y0
      rw [h.jmp0 hb hj] at hr
      exact absurd hr List.not_mem_nil
    · by_cases yn : y = n
      · subst yn
        rw [h.jmpn hb hj] at hr
        exact absurd hr List.not_mem_nil
      · have hb' := hb
        rw [h.old y y0 yn] at hb'
        obtain ⟨t0, tl⟩ := h.clos y b1 j y0 hb' hj
        obtain ⟨fz, z0, zl⟩ := h.oldFrom hz t0 tl
        rw [h.old z z0 zl] at hbz
        exact hG.down y b1 j hb' hj r hr z bz fz hbz
  · -- first
    intro o p b1 hp hb i r hr hd
    rcases h.path hp o p rfl with ⟨o0, p0⟩ | ⟨on, h0⟩ | ⟨h0, hl, hp0, hpn, q, hq, hqp⟩
    · subst o0
      rw [h.g0'] at hb
      cases hb
      exact (fill_noread hr rfl).elim
    · subst on
      rw [h.gn] at hb
      cases hb
      rcases h.reads i r hr with h1 | h1
      · exact Or.inr (Or.inl h1)
      · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
        exact Or.inr (Or.inr ⟨0, h0, b0, hb0, hr0⟩)
    · have hb' := hb
      rw [h.old o h0 hl] at hb'
      have hfr : GFrom G 0 o := gPath_from hq o q rfl
      have hdG : GDefd G r := (hG.reads o b1 i r hfr hb' hr).elim id False.elim
      rcases hG.first o q b1 hq hb' i r hr hdG with h1 | h1 | ⟨o', ho', b', hb2, hr2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · rcases lift hb2 hr2 with ⟨c, hb3⟩ | h1 | h1
        · exact Or.inr (Or.inr ⟨o', hqp o' ho' c, b', hb3, hr2⟩)
        · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
          exact Or.inr (Or.inr ⟨0, hp0, b0, hb0, hr0⟩)
        · exact Or.inr (Or.inr ⟨n, hpn, b, h.gn, h1⟩)
  · -- once
    intro r s s' hf hs hf' hs'
    obtain ⟨x, k⟩ := s
    obtain ⟨x', k'⟩ := s'
    rcases kind r x k hf hs with ⟨x0, i, ki, hi⟩ | ⟨xn, i, op, ki, hop, hd⟩ | ⟨h0, hl, hfr, hsG⟩
    · subst x0
      subst ki
      rcases kind r x' k' hf' hs' with ⟨x0', i', ki', hi'⟩ | ⟨xn', i', op', ki', hop', hd'⟩ | ⟨h0', hl', hfr', hsG'⟩
      · subst x0'
        subst ki'
        rw [nodup_idx h.nd i i' r hi hi']
      · exact absurd (List.mem_of_getElem? hi) (h.newdef r (dst_mem hop' hd')).1
      · obtain ⟨b', hb', hr'⟩ := site_defs hsG'
        exact absurd hr' (h.givdef r (List.mem_of_getElem? hi) x' b' h0' hb')
    · subst ki
      rcases kind r x' k' hf' hs' with ⟨x0', i', ki', hi'⟩ | ⟨xn', i', op', ki', hop', hd'⟩ | ⟨h0', hl', hfr', hsG'⟩
      · exact absurd (List.mem_of_getElem? hi') (h.newdef r (dst_mem hop hd)).1
      · subst ki'
        rw [xn, xn', dst_idx_nodup h.nb i i' op op' r hop hop' hd hd']
      · obtain ⟨b', hb', hr'⟩ := site_defs hsG'
        exact absurd hr' ((h.newdef r (dst_mem hop hd)).2 x' b' h0' hb')
    · rcases kind r x' k' hf' hs' with ⟨x0', i', ki', hi'⟩ | ⟨xn', i', op', ki', hop', hd'⟩ | ⟨h0', hl', hfr', hsG'⟩
      · obtain ⟨b0, hb0, hr0⟩ := site_defs hsG
        exact absurd hr0 (h.givdef r (List.mem_of_getElem? hi') x b0 h0 hb0)
      · obtain ⟨b0, hb0, hr0⟩ := site_defs hsG
        exact absurd hr0 ((h.newdef r (dst_mem hop' hd')).2 x b0 h0 hb0)
      · exact hG.once r (x, k) (x', k') hfr hsG hfr' hsG'
  · -- reads
    intro o b1 i r hf hb hr
    left
    rcases h.cls hf (Or.inl rfl) with o0 | on | ⟨h0, hl, hfr⟩
    · subst o0
      rw [h.g0'] at hb
      cases hb
      exact (fill_noread hr rfl).elim
    · subst on
      rw [h.gn] at hb
      cases hb
      rcases h.reads i r hr with h1 | h1
      · exact ⟨_, b, h.gn, take_defs h1⟩
      · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
        exact ⟨0, b0, hb0, hr0⟩
    · have hb' := hb
      rw [h.old o h0 hl] at hb'
      obtain ⟨o', b', hb2, hr2⟩ : GDefd G r := (hG.reads o b1 i r hfr hb' hr).elim id False.elim
      rcases lift hb2 hr2 with ⟨c, hb3⟩ | h1 | h1
      · exact ⟨o', b', hb3, hr2⟩
      · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
        exact ⟨0, b0, hb0, hr0⟩
      · exact ⟨n, b, h.gn, h1⟩

end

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
  rw [ite_eq_right hk]
  simp only [List.append_nil]
  rfl

theorem view_defs {c : TM (Nat × List Nat)} {b : Blob} (h : ∀ r ∈ blockDefs b, HoonMap.get c r = none) :
    blockDefs (renBlob (unproxy c) b) = blockDefs b := by
  rw [blockDefs_ren]
  exact RunSpec.map_fix (fun x hx => unp_none (h x hx))

theorem jumpOpR_regs {b : Bell} {rin : Option Ring} {rub r : Nat} (h : r ∈ finRegs (jumpOpR b rin (some rub) [])) :
    r = rub := by
  cases rin <;> simpa [jumpOpR, finRegs] using h

theorem jumpOpR_jmps (b : Bell) (rin : Option Ring) (rub : Nat) : getJmps (jumpOpR b rin (some rub) []) = [] := by
  cases rin <;> rfl

/-! ## The block of `+soft-back` -/

/-- **What the block of `+soft-back` names**: it reads what it defines before or registers of `S`, defines the
registers of `D` and new ones from `lo` to `R`, each once, and has no parameter and no jump. -/
structure FailText (bP : Blob) (S : Nat → Prop) (D : List Nat) (lo R : Nat) : Prop where
  par : bP.par = []
  jmps : getJmps bP.fin = []
  two : twoWay bP.fin = false
  read : ∀ i r, ReadAt bP i r → r ∈ (bP.body.take i).filterMap aliasDst ∨ S r
  defs : ∀ r ∈ blockDefs bP, r ∈ D ∨ (lo ≤ r ∧ r < R)
  nodup : (bP.body.filterMap aliasDst).Nodup

/-- **The block of `+soft-back` behind the ops `kon` is one `+emit`** behind the taking of new registers. -/
theorem softBack_kon {mine : Rets} {kon : List Pole} {b : Bell} {rin : Option Ring} {rub : Nat} {g gp : Comp.Gen TM}
    {pes : Nat} {S : Nat → Prop} (h : softBack mine kon b rin rub g = some (pes, gp)) (hK : KonOK S kon)
    (hn : (kon.filterMap aliasDst).Nodup) (hlt : ∀ d ∈ kon.filterMap aliasDst, d < g.re)
    (hrub : S rub ∨ rub ∈ kon.filterMap aliasDst) :
    ∃ (bP : Blob) (R : Nat), g.re ≤ R ∧ (emit bP : CM TM Nat) { g with re := R } = some (pes, gp) ∧
      FailText bP S (kon.filterMap aliasDst) g.re R := by
  unfold softBack at h
  cases mine with
  | one =>
    refine ⟨_, g.re, Nat.le_refl _, h, rfl, by cases rin <;> rfl, by cases rin <;> rfl, fun i r hr => ?_,
      fun r hr => Or.inl hr, hn⟩
    rcases readAt_inv hr with ⟨op, hop, hr⟩ | ⟨hi, hf⟩
    · exact (hK.read hop hr).symm
    · have er : r = rub := by cases rin <;> simpa [finRegs] using hf
      have hi : i = kon.length := hi
      show r ∈ (kon.take i).filterMap aliasDst ∨ S r
      rw [er, hi, List.take_length]
      exact hrub.symm
  | pair p q =>
    obtain ⟨w, ga, h1, k1⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (w, ga) := h1
    cases e1
    obtain ⟨v, gb, h2, k2⟩ := bindC_some k1
    obtain ⟨e2, ev⟩ := regsN_spec _ _ _ _ h2
    obtain ⟨y0, gc, h3, k3⟩ := bindC_some k2
    have e3 : gb = gc := by
      cases v with
      | nil => cases h3
      | cons x xs => cases h3; rfl
    rw [e3] at e2 h2
    obtain ⟨ops, gd, h4, h5⟩ := bindC_some k3
    obtain ⟨c1, c2, -⟩ := conv_regs _ _ _ _ _ _ h4
    have hbre : gc.re = g.re + 1 + (Rets.pair p q).size := by rw [e2]
    have ev' : v = List.range' (g.re + 1) (Rets.pair p q).size := ev
    have hvm : ∀ x ∈ v, g.re + 1 ≤ x ∧ x < gc.re := fun x hx => by
      rw [ev', List.mem_range'_1] at hx; rw [hbre]; exact hx
    obtain ⟨s1, s2, s3, s4⟩ := conv_static _ _ _ _ _ _ h4 (by rw [ev', List.length_range'])
      (by rw [ev']; exact List.nodup_range') (fun x hx => (hvm x hx).2)
    have e7 : gd = { g with re := gd.re } := c1.trans (by rw [e2])
    rw [e7] at h5
    have s3' : ∀ d ∈ ops.filterMap aliasDst, g.re < d ∧ d < gd.re := fun d hd => by
      rcases s3 d hd with c | c
      · have := hvm d c; omega
      · omega
    -- the call and the list as a whole
    have key : ∀ o1 : Pole, aliasDst o1 = some g.re → poleRegs o1 = [rub, g.re] →
        KonOK S (kon ++ [o1] ++ ops) ∧ (kon ++ [o1] ++ ops).filterMap aliasDst =
          kon.filterMap aliasDst ++ (g.re :: ops.filterMap aliasDst) := by
      intro o1 d1 d2
      have ed : (kon ++ [o1] ++ ops).filterMap aliasDst = kon.filterMap aliasDst ++ (g.re :: ops.filterMap aliasDst) := by
        rw [List.append_assoc, List.filterMap_append, List.singleton_append, List.filterMap_cons, d1]
      refine ⟨?_, ed⟩
      rw [List.append_assoc]
      refine KonOK.append hK ⟨fun x hx => ?_, KonOK.mono (fun x hx => Or.inr (by rw [hx]; exact d1)) s1⟩
      rw [two_reads d1 d2 hx]
      exact hrub
    have nd : (kon.filterMap aliasDst ++ (g.re :: ops.filterMap aliasDst)).Nodup := by
      refine List.nodup_append.2 ⟨hn, List.nodup_cons.2 ⟨fun hm => ?_, s2⟩, fun x hx y hy hxy => ?_⟩
      · have := s3' _ hm; omega
      · have := hlt x hx
        rcases List.mem_cons.1 hy with c | c
        · omega
        · have := s3' y c; omega
    have out : ∀ o1 : Pole, aliasDst o1 = some g.re → poleRegs o1 = [rub, g.re] →
        FailText ⟨[], kon ++ [o1] ++ ops, Termin.dox v (Rets.pair p q)⟩ S (kon.filterMap aliasDst) g.re gd.re := by
      intro o1 d1 d2
      obtain ⟨kk, ed⟩ := key o1 d1 d2
      refine ⟨rfl, rfl, rfl, fun i r hr => ?_, fun r hr => ?_, by rw [ed]; exact nd⟩
      · rcases readAt_inv hr with ⟨op, hop, hr⟩ | ⟨hi, hf⟩
        · exact (kk.read hop hr).symm
        · left
          have hf : r ∈ v := hf
          rw [hi]
          show r ∈ (List.take (kon ++ [o1] ++ ops).length (kon ++ [o1] ++ ops)).filterMap aliasDst
          rw [List.take_length, ed]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (s4 r hf))
      · have hr : r ∈ (kon ++ [o1] ++ ops).filterMap aliasDst := hr
        rw [ed] at hr
        rcases List.mem_append.1 hr with c | c
        · exact Or.inl c
        · right
          rcases List.mem_cons.1 c with c | c
          · omega
          · have := s3' r c; omega
    refine ⟨_, gd.re, by omega, h5, ?_⟩
    cases rin with
    | none => exact out _ rfl rfl
    | some u => exact out _ rfl rfl

/-! ## `PesMid` -/

/-- What the steps of `+coerce-soft` read of the graph beside `MidN`: there is no block 0, the labels are below
`bo-gen`, and every jump goes to a block. -/
structure Closed (g : Comp.Gen TM) : Prop where
  zero : HoonMap.get g.blocks 0 = none
  lab : ∀ k bl, HoonMap.get g.blocks k = some bl → k < g.bo
  tgt : ∀ k bl j, HoonMap.get g.blocks k = some bl → j ∈ getJmps bl.fin →
    (HoonMap.get g.blocks j.there).isSome = true

theorem Closed.of_straight {g : Comp.Gen TM} {o : Nat} (SP : StraightPre g o)
    (hlab : ∀ k bl, HoonMap.get g.blocks k = some bl → k < g.bo) : Closed g :=
  ⟨SP.zero, hlab, fun k bl j hk hj => SP.chase.tgt k bl hk j.there (by
    rw [RunSpec.finTargets_getJmps]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)⟩

theorem Closed.there {g : Comp.Gen TM} (h : Closed g) {k : Nat} (hk : (HoonMap.get g.blocks k).isSome = true) :
    k ≠ 0 ∧ k < g.bo := by
  obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.mp hk
  refine ⟨fun e0 => ?_, h.lab k bt hbt⟩
  rw [e0, h.zero] at hbt; cases hbt

/-- The jumps of the view of a block. -/
theorem view_jmps {c : TM (Nat × List Nat)} {bl : Blob} {j : Jmp} (h : j ∈ getJmps (renBlob (unproxy c) bl).fin) :
    ∃ j0 ∈ getJmps bl.fin, j0.there = j.there := by
  have h' : j ∈ getJmps (renFin (unproxy c) bl.fin) := h
  rw [getJmps_ren] at h'
  obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp h'
  exact ⟨j0, hj0, rfl⟩

/-- A definition of a block of the view, but block 0, is one of the block. -/
theorem view_oldD {g : Comp.Gen TM} {o : Nat} {giv : List Nat} (M : MidN g o giv (fun _ => [])) {y : Nat} {bv : Blob}
    (hy : y ≠ 0) (hbv : midView g o giv (fun _ => []) y = some bv) {r : Nat} (hr : r ∈ blockDefs bv) :
    ∃ bl, HoonMap.get g.blocks y = some bl ∧ r ∈ blockDefs bl := by
  rw [midView_pos hy] at hbv
  cases hbl : HoonMap.get g.blocks y with
  | none => rw [hbl] at hbv; cases hbv
  | some bl =>
    rw [hbl] at hbv
    have e : some (renBlob (unproxy g.cond) bl) = some bv := hbv
    cases e
    rw [view_defs (M.proxy.1 y bl hbl)] at hr
    exact ⟨bl, rfl, hr⟩

/-- **The walk and its conses keep `MidN`**, with the registers of the entry need and of the needs of the requests
given: `g1` is the state behind the walk, `gb` the one behind the block of the conses `kon`, if there is one. -/
theorem pesMid_kon {g4 g1 gb : Comp.Gen TM} {o body : Nat} {giv L : List Nat} {kon : List Pole}
    (M : MidN g4 o giv (fun _ => [])) (hc : Closed g4) (u1 : ReUp g4 g1) (c1 : g1.cond = g4.cond)
    (low : ∀ a, a < g4.re → L.count a + (kon.filterMap aliasDst).count a = giv.count a)
    (high : ∀ a, g4.re ≤ a → L.count a + (kon.filterMap aliasDst).count a ≤ 1 ∧
      ((a ∈ L ∨ a ∈ kon.filterMap aliasDst) → a < g1.re))
    (hK : KonOK (· ∈ L) kon)
    (hb : (kon = [] ∧ body = o ∧ gb = g1) ∨
      (kon ≠ [] ∧ (emit ⟨[], kon, Termin.hop (jmp0 o)⟩ : CM TM Nat) g1 = some (body, gb))) :
    MidN gb body L (fun _ => []) ∧ Closed gb := by
  have hd1 : g1.drop = false := u1.drop.trans M.live
  have hb1 : g1.blocks = g4.blocks := u1.blocks
  have hre := u1.re
  have nedc : ∀ a, giv.count a ≤ 1 := List.nodup_iff_count.1 M.given.1
  have L_nodup : L.Nodup := List.nodup_iff_count.2 fun a => by
    by_cases c : a < g4.re
    · have := low a c; have := nedc a; omega
    · have := (high a (Nat.le_of_not_lt c)).1; omega
  have D_nodup : (kon.filterMap aliasDst).Nodup := List.nodup_iff_count.2 fun a => by
    by_cases c : a < g4.re
    · have := low a c; have := nedc a; omega
    · have := (high a (Nat.le_of_not_lt c)).1; omega
  have good : ∀ r, (r ∈ L ∨ r ∈ kon.filterMap aliasDst) → (r ∈ giv ∨ g4.re ≤ r) ∧ r < g1.re := fun r hr => by
    by_cases c : r < g4.re
    · refine ⟨Or.inl (List.count_pos_iff.1 ?_), Nat.lt_of_lt_of_le c hre⟩
      have h1 := low r c
      rcases hr with hr | hr
      · have h2 := List.count_pos_iff.2 hr; omega
      · have h2 := List.count_pos_iff.2 hr; omega
    · exact ⟨Or.inr (Nat.le_of_not_lt c), (high r (Nat.le_of_not_lt c)).2 hr⟩
  have disj : ∀ r ∈ kon.filterMap aliasDst, r ∉ L := fun r hr hin => by
    have h1 := List.count_pos_iff.2 hr
    have h2 := List.count_pos_iff.2 hin
    by_cases c : r < g4.re
    · have := low r c; have := nedc r; omega
    · have := (high r (Nat.le_of_not_lt c)).1; omega
  have cn : ∀ r, (r ∈ giv ∨ g4.re ≤ r) → HoonMap.get g4.cond r = none := fun r hr => by
    rcases hr with hr | hr
    · exact (M.given.2.1 r hr).1
    · cases hc : HoonMap.get g4.cond r with
      | none => rfl
      | some e => have := (M.regs.2.2 r e hc).1; omega
  have notOld : ∀ r, (r ∈ giv ∨ g4.re ≤ r) → ∀ k bl, HoonMap.get g4.blocks k = some bl → r ∉ blockDefs bl :=
    fun r hr k bl hk hd => by
      rcases hr with c | c
      · exact M.given.2.2 r c k bl hk hd
      · have := M.regs.1 k bl hk r (List.mem_append_right _ hd); omega
  obtain ⟨be, hbe, hpe⟩ := M.ent
  rcases hb with ⟨hk0, rfl, rfl⟩ | ⟨hk0, hE⟩
  · -- no cons: the blocks of before, block 0 fills more
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hd1, (by intro _ _ _ _ _ _ _ _ h; simp at h), (by intro _ _ _ h; simp at h),
      ?_, (by intro _ _ _ _ _ h; simp at h), (by intro _ _ _ _ h; simp at h)⟩, ?_⟩
    · intro k bl hk; rw [hb1] at hk; exact M.par k bl hk
    · intro k bl j hk; rw [hb1] at hk; exact M.two k bl j hk
    · intro k bl j b2 hk hj h2; rw [hb1] at hk h2; exact M.arity k bl j b2 hk hj h2
    · rw [hb1, c1]; exact M.proxy
    · refine ⟨L_nodup, fun r hr => ⟨by rw [c1]; exact cn r (good r (Or.inl hr)).1, (good r (Or.inl hr)).2⟩,
        fun r hr k bl hk => ?_⟩
      rw [hb1] at hk; exact notOld r (good r (Or.inl hr)).1 k bl hk
    · rw [hb1]; exact M.ent
    · refine ⟨fun k bl hk x hx => ?_, fun k bl hk x hx => ?_, fun k e hk => ?_⟩
      · rw [hb1] at hk; exact Nat.lt_of_lt_of_le (M.regs.1 k bl hk x hx) hre
      · rw [hb1] at hk; exact Nat.lt_of_lt_of_le (M.regs.2.1 k bl hk x hx) hre
      · rw [c1] at hk; have := M.regs.2.2 k e hk; omega
    · refine gInv_fill (G := midView g4 body giv (fun _ => [])) (giv := giv) (e := body)
        rfl rfl ?_ ?_ L_nodup ?_ M.view
      · intro k hk
        rw [midView_pos hk, midView_pos hk, hb1, c1]
      · intro r hr
        have h1 := low r (M.given.2.1 r hr).2
        have h2 : 0 < giv.count r := List.count_pos_iff.2 hr
        have h3 : (kon.filterMap aliasDst).count r = 0 := by rw [hk0]; rfl
        exact List.count_pos_iff.1 (by omega)
      · intro r hr y bv hy hbv hd
        obtain ⟨bl, hbl, hd'⟩ := view_oldD M hy hbv hd
        exact notOld r (good r (Or.inl hr)).1 y bl hbl hd'
    · exact ⟨by rw [hb1]; exact hc.zero, fun k bl hk => by rw [hb1] at hk; rw [u1.bo]; exact hc.lab k bl hk,
        fun k bl j hk hj => by rw [hb1] at hk ⊢; exact hc.tgt k bl j hk hj⟩
  · -- the conses in a block of their own
    obtain ⟨rfl, hbob, hreb, hcb, hdb, hgetb⟩ : body = g4.bo ∧ gb.bo = g4.bo + 1 ∧ gb.re = g1.re ∧ gb.cond = g4.cond ∧
        gb.drop = false ∧ ∀ x, HoonMap.get gb.blocks x =
          if x = g4.bo then some ⟨[], kon, Termin.hop (jmp0 o)⟩ else HoonMap.get g4.blocks x := by
      have he := (emit_eqL hd1 (⟨[], kon, Termin.hop (jmp0 o)⟩ : Blob)).symm.trans hE
      cases he
      refine ⟨u1.bo, by show g1.bo + 1 = _; rw [u1.bo], rfl, c1, hd1, fun x => ?_⟩
      show HoonMap.get (HoonMap.put g1.blocks g1.bo _) x = _
      rw [HoonMap.get_put, u1.bo, hb1]
    have ho := hc.there (k := o) (by rw [hbe]; rfl)
    have old : ∀ x, x ≠ g4.bo → HoonMap.get gb.blocks x = HoonMap.get g4.blocks x := fun x hx => by
      rw [hgetb, ite_eq_right hx]
    have new : HoonMap.get gb.blocks g4.bo = some ⟨[], kon, Termin.hop (jmp0 o)⟩ := by rw [hgetb, ite_eq_left rfl]
    have tri : ∀ k bl, HoonMap.get gb.blocks k = some bl → (k < g4.bo ∧ HoonMap.get g4.blocks k = some bl) ∨
        (k = g4.bo ∧ bl = ⟨[], kon, Termin.hop (jmp0 o)⟩) := by
      intro k bl hk
      by_cases ck : k = g4.bo
      · rw [ck, new] at hk; cases hk; exact Or.inr ⟨ck, rfl⟩
      · rw [old k ck] at hk; exact Or.inl ⟨hc.lab k bl hk, hk⟩
    have rd : ∀ i r, ReadAt (⟨[], kon, Termin.hop (jmp0 o)⟩ : Blob) i r →
        r ∈ (kon.take i).filterMap aliasDst ∨ r ∈ L := by
      intro i r hr
      rcases readAt_inv hr with ⟨op, hop, hr'⟩ | ⟨_, hr'⟩
      · exact (KonOK.read hK hop hr').symm
      · exact absurd hr' List.not_mem_nil
    have ngood : ∀ r ∈ kon.flatMap poleRegs ++ finRegs (Termin.hop (jmp0 o)), (r ∈ giv ∨ g4.re ≤ r) ∧ r < g1.re := by
      intro r hr
      rcases blob_regs (b := ⟨[], kon, Termin.hop (jmp0 o)⟩) hr with ⟨i, hi⟩ | hdf
      · rcases rd i r hi with h | h
        · exact good r (Or.inr (take_defs (b := ⟨[], kon, Termin.hop (jmp0 o)⟩) h))
        · exact good r (Or.inl h)
      · exact good r (Or.inr hdf)
    have FE : FrontExt (midView g4 o giv (fun _ => [])) (midView gb g4.bo L (fun _ => [])) o g4.bo giv L
        ⟨[], kon, Termin.hop (jmp0 o)⟩ := by
      refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, ?_, ⟨by omega, ho.1, by omega⟩, ?_, rd, ?_, L_nodup, D_nodup, ?_, ?_⟩
      · rw [midView_pos (by omega), new, hcb]
        exact congrArg some (renBlob_fix rfl fun r hr => cn r (ngood r hr).1)
      · intro x hx hx'
        rw [midView_pos hx, midView_pos hx, old x hx', hcb]
      · rw [midView_pos (by omega)]
        cases hbl : HoonMap.get g4.blocks g4.bo with
        | none => rfl
        | some bl => have := hc.lab _ bl hbl; omega
      · intro x bv j hx hbv hj
        rw [midView_pos hx] at hbv
        cases hbl : HoonMap.get g4.blocks x with
        | none => rw [hbl] at hbv; cases hbv
        | some bl =>
          rw [hbl] at hbv
          have e : some (renBlob (unproxy g4.cond) bl) = some bv := hbv
          cases e
          obtain ⟨j0, hj0, e0⟩ := view_jmps hj
          have := hc.there (hc.tgt x bl j0 hbl hj0)
          rw [← e0]
          exact ⟨this.1, by omega⟩
      · intro r hr
        have h1 := low r (M.given.2.1 r hr).2
        have h2 : 0 < giv.count r := List.count_pos_iff.2 hr
        by_cases cr : r ∈ L
        · exact Or.inl cr
        · have h3 := List.count_eq_zero.2 cr
          exact Or.inr (List.count_pos_iff.1 (by show 0 < (kon.filterMap aliasDst).count r; omega))
      · intro r hr
        have hr : r ∈ kon.filterMap aliasDst := hr
        refine ⟨disj r hr, fun y b' hy hb' hd => ?_⟩
        obtain ⟨bl, hbl, hd'⟩ := view_oldD M hy hb' hd
        exact notOld r (good r (Or.inr hr)).1 y bl hbl hd'
      · intro r hr y b' hy hb' hd
        obtain ⟨bl, hbl, hd'⟩ := view_oldD M hy hb' hd
        exact notOld r (good r (Or.inl hr)).1 y bl hbl hd'
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ⟨_, new, rfl⟩, ?_, hdb, (by intro _ _ _ _ _ _ _ _ h; simp at h),
      (by intro _ _ _ h; simp at h), gInv_front FE M.view, (by intro _ _ _ _ _ h; simp at h),
      (by intro _ _ _ _ h; simp at h)⟩, ?_⟩
    · intro k bl hk
      rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩
      · exact M.par k bl h1
      · exact List.nodup_nil
    · intro k bl j hk htw hj
      rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩
      · exact M.two k bl j h1 htw hj
      · cases htw
    · intro k bl j b2 hk hj h2
      rcases tri k bl hk with ⟨hlt', h1⟩ | ⟨_, rfl⟩
      · have ht := hc.there (hc.tgt k bl j h1 hj)
        rw [old j.there (by omega)] at h2
        exact M.arity k bl j b2 h1 hj h2
      · have hj' : j ∈ [jmp0 o] := hj
        rw [List.mem_singleton.1 hj'] at h2 ⊢
        rw [old _ (by show o ≠ _; omega)] at h2
        have h2 : HoonMap.get g4.blocks o = some b2 := h2
        rw [hbe] at h2
        cases h2
        rw [hpe]
        rfl
    · refine ⟨fun k bl hk r hr => ?_, by rw [hcb]; exact M.proxy.2⟩
      rw [hcb]
      rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩
      · exact M.proxy.1 k bl h1 r hr
      · exact cn r (good r (Or.inr hr)).1
    · refine ⟨L_nodup, fun r hr => ⟨by rw [hcb]; exact cn r (good r (Or.inl hr)).1, by
        rw [hreb]; exact (good r (Or.inl hr)).2⟩, fun r hr k bl hk hd => ?_⟩
      rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩
      · exact notOld r (good r (Or.inl hr)).1 k bl h1 hd
      · exact disj r hd hr
    · refine ⟨fun k bl hk x hx => ?_, fun k bl hk x hx => ?_, fun k e hk => ?_⟩
      · rw [hreb]
        rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩
        · have := M.regs.1 k bl h1 x hx; omega
        · exact (good x (Or.inr hx)).2
      · rw [hreb]
        rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩
        · have := M.regs.2.1 k bl h1 x hx; omega
        · exact (ngood x hx).2
      · rw [hcb] at hk; have := M.regs.2.2 k e hk; omega
    · refine ⟨by rw [old 0 (by omega)]; exact hc.zero, fun k bl hk => ?_, fun k bl j hk hj => ?_⟩
      · rcases tri k bl hk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩
        · have ht := hc.tgt k bl j h1 hj
          have := hc.there ht
          rw [old j.there (by omega)]; exact ht
        · have hj' : j ∈ [jmp0 o] := hj
          rw [List.mem_singleton.1 hj', old _ (by show o ≠ _; omega)]
          show (HoonMap.get g4.blocks o).isSome = true
          rw [hbe]; rfl

/-- **The block `fail` and the chain of the tries keep `MidN`**: with the registers of the entry need and of the needs
of the requests given in front of them, behind them the registers of the entry need alone are. -/
theorem pesMid_req {mine : Rets} {b : Bell} {rin : Option Ring} {g4 g2 g3 g5 : Comp.Gen TM} {o first fail rub : Nat}
    {nd : Need} {req : List (Nat × Need)} {wal : List SoftWalk} {kon : List Pole} {giv : List Nat}
    (eg : giv = flattenNeed nd ++ reqFlat req) (M : MidN g4 o giv (fun _ => [])) (hc : Closed g4)
    (hsrc : ∀ rm ∈ req, rm.1 ∈ flattenNeed nd ∧ rm.2 ≠ Need.none) (hreq0 : req ≠ [])
    (hS : (softConsM [] nd 1 b.less : CM TM (List SoftWalk × List Pole × Nat)) g4 = some ((wal, kon, rub), g2))
    (hE : softBack mine kon b rin rub g2 = some (fail, g3))
    (hfold : (req.foldlM (fun nxt (x : Nat × Need) => match x with | (r, n) => monoTryCall n nxt r fail) o :
      CM TM Nat) g3 = some (first, g5)) :
    MidN g5 first (flattenNeed nd) (fun _ => []) := by
  subst eg
  have givlt : ∀ a ∈ flattenNeed nd, a < g4.re := fun a ha => (M.given.2.1 a (List.mem_append_left _ ha)).2
  have nd_nodup : (flattenNeed nd).Nodup := (List.nodup_append.1 M.given.1).1
  have cn : ∀ r, (r ∈ flattenNeed nd ++ reqFlat req ∨ g4.re ≤ r) → HoonMap.get g4.cond r = none := fun r hr => by
    rcases hr with hr | hr
    · exact (M.given.2.1 r hr).1
    · cases hc : HoonMap.get g4.cond r with
      | none => rfl
      | some e => have := (M.regs.2.2 r e hc).1; omega
  have hd1 : g4.drop = false := M.live
  obtain ⟨u2, c2, D, hm, hDn, hDr, hK, hrub⟩ := softCons_reg nd 1 b.less g4 wal kon rub g2 hS givlt
  have hd2 : g2.drop = false := u2.drop.trans hd1
  have fm := filterMap_of_map hm
  obtain ⟨bP, R, hR, hE', T⟩ := softBack_kon hE hK (by rw [fm]; exact hDn)
    (fun d hd => by rw [fm] at hd; exact (hDr d hd).2) (by rw [fm]; exact hrub)
  have hfail : fail = g2.bo ∧ g3.bo = g2.bo + 1 ∧ g3.re = R ∧ g3.cond = g2.cond ∧ g3.drop = g2.drop ∧
      ∀ x, HoonMap.get g3.blocks x = if x = g2.bo then some bP else HoonMap.get g2.blocks x := by
    have he := (emit_eqL (g := { g2 with re := R }) hd2 bP).symm.trans hE'
    cases he
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun x => HoonMap.get_put _ _ _ _⟩
  obtain ⟨rfl, hbo3, hre3, hc3, hd3, hget3⟩ := hfail
  have hbo2 : g2.bo = g4.bo := u2.bo
  have hb2 : g2.blocks = g4.blocks := u2.blocks
  have hre12 : g4.re ≤ g2.re := u2.re
  have hlab3 : Lab g3 := fun x bl hx => by
    rw [hget3] at hx
    by_cases cx : x = g2.bo
    · omega
    · rw [ite_eq_right cx, hb2] at hx; have := hc.lab x bl hx; omega
  have hreqne : ∃ rm ∈ req, rm.2 ≠ Need.none := by
    cases hq : req with
    | nil => exact absurd hq hreq0
    | cons rm rest => exact ⟨rm, List.mem_cons_self, by exact (hsrc rm (by rw [hq]; exact List.mem_cons_self)).2⟩
  have hsubK : ∀ x ∈ reqFlat req, x < g4.re := fun x hx => (M.given.2.1 x (List.mem_append_right _ hx)).2
  have hqn : (reqFlat req).Nodup := (List.nodup_append.1 M.given.1).2.1
  obtain ⟨S, hfirst, cov, hlt⟩ := pesFold_seg (L0 := g2.bo) (e := o) (K := g4.re)
    (f := fun nxt (x : Nat × Need) => match x with | (r, n) => monoTryCall n nxt r g2.bo)
    (fun nxt rm => by obtain ⟨r, n⟩ := rm; rfl) req o g3 first g5 hfold (hd3.trans hd2) hlab3 (by omega)
    (by rw [hbo3]; simp [prevL]) hqn hsubK (by omega)
    (fun rm hrm => by have := givlt rm.1 (hsrc rm hrm).1; omega)
  have hbo5 : g3.bo < g5.bo := hlt hreqne
  have hfirst' : first = g5.bo - 1 := by
    rw [hfirst]; unfold prevL; rw [ite_eq_right (by omega)]
  have c5 : g5.cond = g4.cond := S.cond.trans (hc3.trans c2)
  have hre35 : g3.re ≤ g5.re := S.re
  have hd5 : g5.drop = false := S.drop.trans (hd3.trans hd2)
  -- the entry block and the jumps of the old blocks
  have ho : o ≠ 0 ∧ o < g4.bo := by
    obtain ⟨be, hbe, _⟩ := M.ent
    exact hc.there (by rw [hbe]; rfl)
  have tgt_ok : ∀ x bl j0, HoonMap.get g4.blocks x = some bl → j0 ∈ getJmps bl.fin →
      j0.there ≠ 0 ∧ j0.there < g4.bo := fun x bl j0 hx hj => hc.there (hc.tgt x bl j0 hx hj)
  -- the blocks of the new state
  have K1 : ∀ x, x < g2.bo → HoonMap.get g5.blocks x = HoonMap.get g4.blocks x := fun x hx => by
    rw [S.keep x (by omega), hget3, ite_eq_right (by omega), hb2]
  have K2 : HoonMap.get g5.blocks g2.bo = some bP := by
    rw [S.keep g2.bo (by omega), hget3, ite_eq_left rfl]
  have tri : ∀ k bl, HoonMap.get g5.blocks k = some bl → (k < g2.bo ∧ HoonMap.get g4.blocks k = some bl) ∨
      (k = g2.bo ∧ bl = bP) ∨ g3.bo ≤ k := by
    intro k bl hk
    by_cases c1 : k < g2.bo
    · exact Or.inl ⟨c1, by rw [← K1 k c1]; exact hk⟩
    · by_cases c2 : k = g2.bo
      · rw [c2, K2] at hk; cases hk; exact Or.inr (Or.inl ⟨c2, rfl⟩)
      · exact Or.inr (Or.inr (by omega))
  have FD : ∀ r ∈ blockDefs bP, g4.re ≤ r ∧ r < R := fun r hr => by
    rcases T.defs r hr with h | h
    · rw [fm] at h; have := hDr r h; omega
    · omega
  have FR := T.read
  have newPar : ∀ x bl, g2.bo ≤ x → HoonMap.get g5.blocks x = some bl → bl.par = [] := by
    intro x bl hx hbl
    rcases tri x bl hbl with ⟨h1, _⟩ | ⟨_, rfl⟩ | h1
    · omega
    · exact T.par
    · exact (S.shape x bl h1 hbl).1
  have newD : ∀ x bl, g2.bo ≤ x → HoonMap.get g5.blocks x = some bl → ∀ r ∈ blockDefs bl,
      r ∈ reqFlat req ∨ (g4.re ≤ r ∧ r < g5.re) := by
    intro x bl hx hbl r hr
    rcases tri x bl hbl with ⟨h1, _⟩ | ⟨_, rfl⟩ | h1
    · omega
    · have := FD r hr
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
      · exact Or.inl (hsrc rm hrm).1
      · exact Or.inr ⟨y, b', by omega, hb', hr'⟩
  have dGood : ∀ r, (r ∈ reqFlat req ∨ (g4.re ≤ r ∧ r < g5.re)) →
      (r ∈ flattenNeed nd ++ reqFlat req ∨ g4.re ≤ r) ∧ r < g5.re := fun r hr => by
    rcases hr with h | h
    · exact ⟨Or.inl (List.mem_append_right _ h), by have := hsubK r h; omega⟩
    · exact ⟨Or.inr (by omega), h.2⟩
  have newGood : ∀ x bl, g2.bo ≤ x → HoonMap.get g5.blocks x = some bl →
      ∀ r ∈ bl.body.flatMap poleRegs ++ finRegs bl.fin, (r ∈ flattenNeed nd ++ reqFlat req ∨ g4.re ≤ r) ∧ r < g5.re := by
    intro x bl hx hbl r hr
    rcases blob_regs hr with ⟨i, hi⟩ | hdf
    · rcases newRead x bl hx hbl i r hi with h | ⟨y, b', hy, hb', hr'⟩
      · exact ⟨Or.inl (List.mem_append_left _ h), by have := givlt r h; omega⟩
      · exact dGood r (newD y b' hy hb' r hr')
    · exact dGood r (newD x bl hx hbl r hdf)
  have newNotGiv : ∀ r, (r ∈ reqFlat req ∨ (g4.re ≤ r ∧ r < g5.re)) → r ∉ flattenNeed nd := by
    intro r hr hin
    rcases hr with h | h
    · exact (List.nodup_append.1 M.given.1).2.2 r hin r h rfl
    · have := givlt r hin; omega
  have newNotOld : ∀ r, (r ∈ reqFlat req ∨ (g4.re ≤ r ∧ r < g5.re)) → ∀ y bl,
      HoonMap.get g4.blocks y = some bl → r ∉ blockDefs bl := by
    intro r hr y bl hbl hd
    rcases hr with h | h
    · exact M.given.2.2 r (List.mem_append_right _ h) y bl hbl hd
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
  have CE : ChainExt (midView g4 o (flattenNeed nd ++ reqFlat req) (fun _ => []))
      (midView g5 first (flattenNeed nd) (fun _ => [])) o first g2.bo (flattenNeed nd ++ reqFlat req) (flattenNeed nd) := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ⟨ho.1, by omega⟩, by omega, ?_, ?_, ?_, ?_, ?_, nd_nodup, ?_, ?_, ?_⟩
    · intro x hx hlt'
      rw [midView_pos hx, midView_pos hx, K1 x hlt', c5]
    · intro x hx
      rw [midView_pos (by omega)]
      cases hbl : HoonMap.get g4.blocks x with
      | none => rfl
      | some bl => have := hc.lab x bl hbl; omega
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
      exact ⟨T.par, T.jmps⟩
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
      · exact Or.inr (Or.inl (hsrc rm hrm).1)
      · exact Or.inr (Or.inr ⟨y, b', hy, by rw [vEq y (by omega)]; exact hb', hr'⟩)
    · intro r hr
      rcases List.mem_append.1 hr with cr | h4
      · exact Or.inl cr
      · obtain ⟨x, bl, hx, hbl, hrd⟩ := cov r h4
        exact Or.inr ⟨x, bl, by omega, by rw [vEq x (by omega)]; exact hbl, hrd⟩
    · intro x bv x' bv' i i' op op' r hx hx' hbv hbv' hop hop' hd hd'
      rw [vEq x hx] at hbv
      rw [vEq x' hx'] at hbv'
      have hr1 := newD x bv hx hbv r (dst_mem hop hd)
      rcases tri x bv hbv with ⟨h1, _⟩ | ⟨h1, rfl⟩ | h1
      · omega
      · rcases tri x' bv' hbv' with ⟨h2, _⟩ | ⟨h2, rfl⟩ | h2
        · omega
        · exact ⟨by rw [h1, h2], dst_idx_nodup T.nodup i i' op op' r hop hop' hd hd'⟩
        · exfalso
          have a1 := FD r (dst_mem hop hd)
          rcases S.defs x' bv' r h2 hbv' (dst_mem hop' hd') with h | h
          · have := hsubK r h; omega
          · omega
      · rcases tri x' bv' hbv' with ⟨h2, _⟩ | ⟨h2, rfl⟩ | h2
        · omega
        · exfalso
          have a1 := FD r (dst_mem hop' hd')
          rcases S.defs x bv r h1 hbv (dst_mem hop hd) with h | h
          · have := hsubK r h; omega
          · omega
        · exact S.uniq x bv x' bv' i i' op op' r h1 h2 hbv hbv' hop hop' hd hd'
    · intro x bv r hx hbv hr
      rw [vEq x hx] at hbv
      have hn := newD x bv hx hbv r hr
      refine ⟨newNotGiv r hn, fun y b' hy hb' hd => ?_⟩
      obtain ⟨bl, hbl, hd'⟩ := view_oldD M hy hb' hd
      exact newNotOld r hn y bl hbl hd'
    · intro r hr y b' hy hb' hd
      obtain ⟨bl, hbl, hd'⟩ := view_oldD M hy hb' hd
      exact M.given.2.2 r (List.mem_append_left _ hr) y bl hbl hd'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hd5, (by intro _ _ _ _ _ _ _ _ h; simp at h), (by intro _ _ _ h; simp at h), gInv_chain CE M.view,
    (by intro _ _ _ _ _ h; simp at h), (by intro _ _ _ _ h; simp at h)⟩
  · intro k bl hk
    rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩ | h1
    · exact M.par k bl h1
    · rw [T.par]; exact List.nodup_nil
    · rw [(S.shape k bl h1 hk).1]; exact List.nodup_nil
  · intro k bl j hk htw hj
    rcases tri k bl hk with ⟨_, h1⟩ | ⟨_, rfl⟩ | h1
    · exact M.two k bl j h1 htw hj
    · rw [T.jmps] at hj; exact absurd hj List.not_mem_nil
    · exact ((S.shape k bl h1 hk).2.1 j hj).1
  · intro k bl j b2 hk hj h2
    rcases tri k bl hk with ⟨hlt', h1⟩ | ⟨_, rfl⟩ | h1
    · have ht := tgt_ok k bl j h1 hj
      rw [K1 j.there (by omega)] at h2
      exact M.arity k bl j b2 h1 hj h2
    · rw [T.jmps] at hj; exact absurd hj List.not_mem_nil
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
        · exact T.par
        · exact (S.shape j.there b2 hge h2).1
      rw [ha, hp2]
      rfl
  · refine ⟨fun k bl hk r hr => ?_, by rw [c5]; exact M.proxy.2⟩
    rw [c5]
    rcases tri k bl hk with ⟨_, h1⟩ | ⟨h1, rfl⟩ | h1
    · exact M.proxy.1 k bl h1 r hr
    · exact cn r (dGood r (newD g2.bo _ (Nat.le_refl _) K2 r hr)).1
    · exact cn r (dGood r (newD k bl (by omega) hk r hr)).1
  · refine ⟨nd_nodup, fun r hr => ⟨by rw [c5]; exact cn r (Or.inl (List.mem_append_left _ hr)), by have := givlt r hr; omega⟩,
      fun r hr k bl hk hd => ?_⟩
    rcases tri k bl hk with ⟨_, h1⟩ | ⟨h1, rfl⟩ | h1
    · exact M.given.2.2 r (List.mem_append_left _ hr) k bl h1 hd
    · exact newNotGiv r (newD g2.bo _ (Nat.le_refl _) K2 r hd) hr
    · exact newNotGiv r (newD k bl (by omega) hk r hd) hr
  · have dense := S.dense (fun x h1 h2 => by
      have ex : x = g2.bo := by omega
      rw [ex, hget3, ite_eq_left rfl]; rfl)
    obtain ⟨bl, hbl⟩ := Option.isSome_iff_exists.mp (dense first (by omega) (by omega))
    exact ⟨bl, hbl, (S.shape first bl (by omega) hbl).1⟩
  · refine ⟨fun k bl hk x hx => ?_, fun k bl hk x hx => ?_, fun k e hk => ?_⟩
    · rcases tri k bl hk with ⟨_, h1⟩ | ⟨h1, rfl⟩ | h1
      · have := M.regs.1 k bl h1 x hx; omega
      · have hx' : x ∈ blockDefs bl := by
          rcases List.mem_append.mp hx with h | h
          · rw [T.par] at h; exact absurd h List.not_mem_nil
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

/-- **`+coerce-soft` at a pessimized shape keeps `MidN`**, at the first block of the tries and the pessimized
need. -/
theorem pesMid : PesMid := by
  intro mine g4 g5 o first ned nd b rin np M SP hlab hrun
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
  obtain ⟨body, gb, hb, hrun⟩ := bindO_some hrun
  have hb' : (kon = [] ∧ body = o ∧ gb = g1) ∨
      (kon ≠ [] ∧ (emit ⟨[], kon, Termin.hop (jmp0 o)⟩ : CM TM Nat) g1 = some (body, gb)) := by
    by_cases c : kon = []
    · rw [ite_eq_left (Or.inl c)] at hb
      have e2 : some (o, g1) = some (body, gb) := hb
      cases e2
      exact Or.inl ⟨c, rfl, rfl⟩
    · rw [ite_eq_right (by rw [hd1]; simpa using c)] at hb
      exact Or.inr ⟨c, hb⟩
  obtain ⟨M', hc'⟩ := pesMid_kon (L := flattenNeed nd' ++ reqFlat req1) M (Closed.of_straight SP hlab) u1 c1
    (fun a ha => by rw [List.count_append]; exact W.low a ha)
    (fun a ha => by
      rw [List.count_append]
      refine ⟨(W.high a ha).1, fun hm => (W.high a ha).2 ?_⟩
      rcases hm with hm | hm
      · exact (List.mem_append.1 hm).imp id Or.inl
      · exact Or.inr (Or.inr hm))
    (KonOK.mono (fun x hx => List.mem_append_left _ hx) hK) hb'
  by_cases c : req1 = []
  · have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', body) : CM TM (Need × Nat)) else _) gb =
        some ((nd, first), g5) := hrun
    rw [ite_eq_left (Or.inl c)] at hrun'
    have e2 : some ((nd', body), gb) = some ((nd, first), g5) := hrun'
    cases e2
    rw [c, show reqFlat [] = [] from rfl, List.append_nil] at M'
    exact M'
  · have hrun' : (if req1 = [] ∨ g1.drop = true then (pure (nd', body) : CM TM (Need × Nat)) else _) gb =
        some ((nd, first), g5) := hrun
    rw [ite_eq_right (by rw [hd1]; simpa using c)] at hrun'
    obtain ⟨⟨wal, kon2, rub⟩, g2, hS, hrun'⟩ := bindO_some hrun'
    obtain ⟨fail, g3, hE, hrun'⟩ := bindO_some hrun'
    obtain ⟨first', g5', hfold, hrun'⟩ := bindO_some hrun'
    have e5 : some ((nd', first'), g5') = some ((nd, first), g5) := hrun'
    cases e5
    exact pesMid_req rfl M' hc' (fun rm hrm => ⟨(W.src rm hrm).1, (W.src rm hrm).2.2⟩) c hS hE hfold

end Formalization.SkaModel.Total

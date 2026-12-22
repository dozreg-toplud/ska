import lemmas.Total.BakeMid

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# A chain of blocks in front of the entry block (track TOT, run twenty-two, task 1, towards `PesMid`)

`+coerce-soft` at a pessimized shape (Hoon 6673) puts its tries IN FRONT of the entry block of the function: one
block `fail` that ends in the call of the version by subject, and a chain of blocks, each of which goes on to the
next block of the chain or leaves to `fail`; the last block of the chain goes on to the old entry block.  The
blocks are emitted against the direction of the jumps, so the chain is the labels from `first` DOWN to `L0 + 1`,
and `fail` is the label `L0`.

`ChainExt G G' e first L0 giv giv'` says this of two block graphs: `G`, whose block 0 fills `giv` and hops to
`e`, and `G'`, whose block 0 fills `giv'` and hops to `first`; and it says where the registers are defined: a
register that the chain or `fail` reads is filled by block 0, or defined by a block ABOVE on the chain (`fail`:
by block 0 or by itself), every register of `giv` is filled by block 0 of `G'` or defined on the chain, and the
new definitions are at one place each and new to the old blocks.

`gInv_chain`: the four path clauses of `G` (`GInv`) are those of `G'`.  The point is `ChainExt.path`: a path
from block 0 of `G'` to a block of the chain has passed every block above it, and a path to an old block has
passed the whole chain and is, behind it, a path of `G`.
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

/-- The block behind `x` on the chain in front of `e`: the lowest block of the chain, `L0 + 1`, goes on to `e`. -/
def prevL (L0 e x : Nat) : Nat := if x = L0 + 1 then e else x - 1

/-- **`G'` is `G` with a chain of blocks in front of its entry block `e`** (see the head of the file). -/
structure ChainExt (G G' : BG) (e first L0 : Nat) (giv giv' : List Nat) : Prop where
  g0 : G 0 = some ⟨[], fillOps giv, Termin.hop ⟨[], e⟩⟩
  g0' : G' 0 = some ⟨[], fillOps giv', Termin.hop ⟨[], first⟩⟩
  /-- the old blocks are kept -/
  old : ∀ x, x ≠ 0 → x < L0 → G' x = G x
  /-- the old graph has no block from `L0` up -/
  fresh : ∀ x, L0 ≤ x → G x = none
  /-- an old block jumps to old labels -/
  clos : ∀ x b j, x ≠ 0 → G x = some b → j ∈ getJmps b.fin → j.there ≠ 0 ∧ j.there < L0
  ex : e ≠ 0 ∧ e < L0
  lt : L0 < first
  /-- the block `fail` has no parameter and no jump -/
  fail : ∀ b, G' L0 = some b → b.par = [] ∧ getJmps b.fin = []
  /-- a block of the chain has no parameter; its jumps pass nothing and go to `fail` or to the next block -/
  shape : ∀ x b, L0 < x → G' x = some b → b.par = [] ∧ x ≤ first ∧
    ∀ j ∈ getJmps b.fin, j.args = [] ∧ (j.there = L0 ∨ j.there = prevL L0 e x)
  /-- `fail` reads what it defined before, or what block 0 fills -/
  readsF : ∀ b i r, G' L0 = some b → ReadAt b i r → r ∈ (b.body.take i).filterMap aliasDst ∨ r ∈ giv'
  /-- a block of the chain reads what it defined before, what block 0 fills, or what a block above defines -/
  reads : ∀ x b i r, L0 < x → G' x = some b → ReadAt b i r →
    r ∈ (b.body.take i).filterMap aliasDst ∨ r ∈ giv' ∨ ∃ y b', x < y ∧ G' y = some b' ∧ r ∈ blockDefs b'
  /-- a register that block 0 of `G` fills is filled by block 0 of `G'` or defined on the chain -/
  cover : ∀ r ∈ giv, r ∈ giv' ∨ ∃ y b', L0 < y ∧ G' y = some b' ∧ r ∈ blockDefs b'
  nd : giv'.Nodup
  /-- the new blocks define a register at one place -/
  uniq : ∀ (x : Nat) (b : Blob) (x' : Nat) (b' : Blob) (i i' : Nat) (op op' : Pole) (r : Nat), L0 ≤ x → L0 ≤ x' → G' x = some b → G' x' = some b' →
    b.body[i]? = some op → b'.body[i']? = some op' → aliasDst op = some r → aliasDst op' = some r → x = x' ∧ i = i'
  /-- what a new block defines is not filled by block 0 and not defined by an old block -/
  newdef : ∀ x b r, L0 ≤ x → G' x = some b → r ∈ blockDefs b →
    r ∉ giv' ∧ ∀ y b', y ≠ 0 → G y = some b' → r ∉ blockDefs b'
  /-- what block 0 fills is not defined by an old block -/
  givdef : ∀ r ∈ giv', ∀ y b', y ≠ 0 → G y = some b' → r ∉ blockDefs b'

section
variable {G G' : BG} {e first L0 : Nat} {giv giv' : List Nat}

theorem dst_mem {b : Blob} {i r : Nat} {op : Pole} (hop : b.body[i]? = some op) (hd : aliasDst op = some r) :
    r ∈ blockDefs b := by
  show r ∈ b.par ++ b.body.filterMap aliasDst
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hop, hd⟩)

theorem take_defs {b : Blob} {i r : Nat} (h : r ∈ (b.body.take i).filterMap aliasDst) : r ∈ blockDefs b := by
  obtain ⟨op, hop, hd⟩ := List.mem_filterMap.mp h
  show r ∈ b.par ++ b.body.filterMap aliasDst
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨op, List.mem_of_mem_take hop, hd⟩)

theorem site_defs {G0 : BG} {r : Nat} {x : Nat} {k : Option Nat} (h : GDefSite G0 r (x, k)) :
    ∃ b, G0 x = some b ∧ r ∈ blockDefs b := by
  cases k with
  | none =>
    obtain ⟨b, hb, hr⟩ := h
    exact ⟨b, hb, by show r ∈ b.par ++ b.body.filterMap aliasDst; exact List.mem_append_left _ hr⟩
  | some i =>
    obtain ⟨b, op, hb, hop, hd⟩ := h
    exact ⟨b, hb, dst_mem hop hd⟩

/-- From an old block, `G'` reaches what `G` reaches: old blocks. -/
theorem ChainExt.oldFrom (h : ChainExt G G' e first L0 giv giv') {x z : Nat} (hf : GFrom G' x z) :
    x ≠ 0 → x < L0 → GFrom G x z ∧ z ≠ 0 ∧ z < L0 := by
  induction hf with
  | refl x => exact fun h0 hl => ⟨GFrom.refl x, h0, hl⟩
  | @step x z b j hb hj hfr ih =>
    intro h0 hl
    rw [h.old x h0 hl] at hb
    obtain ⟨t0, tl⟩ := h.clos x b j h0 hb hj
    obtain ⟨f, z0, zl⟩ := ih t0 tl
    exact ⟨GFrom.step hb hj f, z0, zl⟩

/-- The three kinds of a block that `G'` reaches from its block 0: block 0, a new block, an old block that `G`
reaches. -/
def ChainCls (G : BG) (first L0 x : Nat) : Prop :=
  x = 0 ∨ (L0 ≤ x ∧ x ≤ first) ∨ (x ≠ 0 ∧ x < L0 ∧ GFrom G 0 x)

theorem ChainExt.cls (h : ChainExt G G' e first L0 giv giv') {x z : Nat} (hf : GFrom G' x z) :
    ChainCls G first L0 x → ChainCls G first L0 z := by
  induction hf with
  | refl x => exact id
  | @step x z b j hb hj hfr ih =>
    intro hc
    apply ih
    rcases hc with x0 | ⟨hl, hx⟩ | ⟨h0, hl, hfr'⟩
    · subst x0
      rw [h.g0'] at hb
      cases hb
      have hj' : j = ⟨[], first⟩ := by simpa [getJmps] using hj
      subst hj'
      exact Or.inr (Or.inl ⟨Nat.le_of_lt h.lt, Nat.le_refl _⟩)
    · rcases Nat.eq_or_lt_of_le hl with e' | hl'
      · subst e'
        rw [(h.fail b hb).2] at hj
        exact absurd hj List.not_mem_nil
      · obtain ⟨_, _, hs⟩ := h.shape x b hl' hb
        rcases (hs j hj).2 with ht | ht
        · rw [ht]
          exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_of_lt h.lt⟩)
        · rw [ht]
          unfold prevL
          by_cases c : x = L0 + 1
          · rw [if_pos c]
            exact Or.inr (Or.inr ⟨h.ex.1, h.ex.2, GFrom.step h.g0 (hop_mem_jmps _) (GFrom.refl _)⟩)
          · rw [if_neg c]
            exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · rw [h.old x h0 hl] at hb
      obtain ⟨t0, tl⟩ := h.clos x b j h0 hb hj
      exact Or.inr (Or.inr ⟨t0, tl, hfr'.snoc hb hj⟩)

/-- **The paths of `G'` from its block 0.**  A path to a block of the chain has passed block 0 and every block
of the chain above; a path to `fail` has passed block 0; a path to an old block has passed block 0 and the whole
chain, and there is a path of `G` to it whose blocks (but block 0) are on it. -/
theorem ChainExt.path (h : ChainExt G G' e first L0 giv giv') {l : List Nat} (hp : GPath G' 0 l) :
    ∀ z p, l = z :: p →
      (z = 0 ∧ p = []) ∨
      (L0 < z ∧ z ≤ first ∧ 0 ∈ p ∧ ∀ y, z < y → y ≤ first → y ∈ p) ∨
      (z = L0 ∧ 0 ∈ p) ∨
      (z ≠ 0 ∧ z < L0 ∧ 0 ∈ p ∧ (∀ y, L0 < y → y ≤ first → y ∈ p) ∧
        ∃ q, GPath G 0 (z :: q) ∧ ∀ y ∈ q, y ≠ 0 → y ∈ p) := by
  induction hp with
  | start => intro z p e'; cases e'; exact Or.inl ⟨rfl, rfl⟩
  | @step p o b j hp hb hj ih =>
    intro z p' e'
    cases e'
    rcases ih o p rfl with ⟨o0, p0⟩ | ⟨hl, hx, h0, hall⟩ | ⟨oL, h0⟩ | ⟨h0, hl, hp0, hall, q, hq, hqp⟩
    · subst o0
      subst p0
      rw [h.g0'] at hb
      cases hb
      have hj' : j = ⟨[], first⟩ := by simpa [getJmps] using hj
      subst hj'
      exact Or.inr (Or.inl ⟨h.lt, Nat.le_refl _, List.mem_cons_self,
        fun y hy hy' => absurd hy' (Nat.not_le.mpr hy)⟩)
    · obtain ⟨_, _, hs⟩ := h.shape o b hl hb
      rcases (hs j hj).2 with ht | ht
      · exact Or.inr (Or.inr (Or.inl ⟨ht, List.mem_cons_of_mem _ h0⟩))
      · unfold prevL at ht
        by_cases c : o = L0 + 1
        · rw [if_pos c] at ht
          refine Or.inr (Or.inr (Or.inr ⟨by rw [ht]; exact h.ex.1, by rw [ht]; exact h.ex.2,
            List.mem_cons_of_mem _ h0, fun y hy hy' => ?_, [0], ?_, ?_⟩))
          · by_cases c' : y = o
            · rw [c']; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hall y (by omega) hy')
          · rw [ht]
            exact GPath.step GPath.start h.g0 (hop_mem_jmps _)
          · intro y hy hy0
            exact absurd (List.mem_singleton.mp hy) hy0
        · rw [if_neg c] at ht
          refine Or.inr (Or.inl ⟨by omega, by omega, List.mem_cons_of_mem _ h0, fun y hy hy' => ?_⟩)
          by_cases c' : y = o
          · rw [c']; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hall y (by omega) hy')
    · subst oL
      rw [(h.fail b hb).2] at hj
      exact absurd hj List.not_mem_nil
    · have hb' := hb
      rw [h.old o h0 hl] at hb'
      obtain ⟨t0, tl⟩ := h.clos o b j h0 hb' hj
      refine Or.inr (Or.inr (Or.inr ⟨t0, tl, List.mem_cons_of_mem _ hp0,
        fun y hy hy' => List.mem_cons_of_mem _ (hall y hy hy'), o :: q, GPath.step hq hb' hj, fun y hy hy0 => ?_⟩))
      rcases List.mem_cons.mp hy with e' | hy
      · rw [e']; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hqp y hy hy0)

/-- A definition of `G` is a definition of `G'`: at the same old block, or (a register that block 0 of `G`
fills) at block 0 of `G'` or on the chain. -/
theorem ChainExt.def_lift (h : ChainExt G G' e first L0 giv giv') {o' : Nat} {b' : Blob} {r : Nat}
    (hb : G o' = some b') (hr : r ∈ blockDefs b') :
    (o' ≠ 0 ∧ G' o' = some b') ∨ r ∈ giv' ∨
      ∃ y b'', L0 < y ∧ y ≤ first ∧ G' y = some b'' ∧ r ∈ blockDefs b'' := by
  by_cases c : o' = 0
  · subst c
    rw [h.g0] at hb
    cases hb
    rw [blockDefs_fill] at hr
    rcases h.cover r hr with h1 | ⟨y, b'', hy, hb'', hr''⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨y, b'', hy, (h.shape y b'' hy hb'').2.1, hb'', hr''⟩)
  · have hl : o' < L0 := by
      rcases Nat.lt_or_ge o' L0 with h1 | h1
      · exact h1
      · rw [h.fresh o' h1] at hb; cases hb
    exact Or.inl ⟨c, by rw [h.old o' c hl]; exact hb⟩

/-- **The four path clauses with a chain in front of the entry block.** -/
theorem gInv_chain (h : ChainExt G G' e first L0 giv giv') (hG : GInv (fun _ => False) G 0) :
    GInv (fun _ => False) G' 0 := by
  have g0def : ∀ r, r ∈ giv' → ∃ b, G' 0 = some b ∧ r ∈ blockDefs b := fun r hr =>
    ⟨_, h.g0', by rw [blockDefs_fill]; exact hr⟩
  -- the three kinds of a definition site that `G'` reaches
  have kind : ∀ r x k, GFrom G' 0 x → GDefSite G' r (x, k) →
      (x = 0 ∧ ∃ i, k = some i ∧ giv'[i]? = some r) ∨
      (L0 ≤ x ∧ ∃ i b op, k = some i ∧ G' x = some b ∧ b.body[i]? = some op ∧ aliasDst op = some r) ∨
      (x ≠ 0 ∧ x < L0 ∧ GFrom G 0 x ∧ GDefSite G r (x, k)) := by
    intro r x k hf hs
    have hc : ChainCls G first L0 x := h.cls hf (Or.inl rfl)
    rcases hc with x0 | ⟨hl, hx⟩ | ⟨h0, hl, hfr⟩
    · subst x0
      cases k with
      | none =>
        obtain ⟨b, hb, hr⟩ := hs
        rw [h.g0'] at hb
        cases hb
        exact absurd hr List.not_mem_nil
      | some i =>
        obtain ⟨b, op, hb, hop, hd⟩ := hs
        rw [h.g0'] at hb
        cases hb
        exact Or.inl ⟨rfl, i, rfl, fill_get hop hd⟩
    · cases k with
      | none =>
        obtain ⟨b, hb, hr⟩ := hs
        have hp : b.par = [] := by
          rcases Nat.eq_or_lt_of_le hl with e' | hl'
          · subst e'; exact (h.fail b hb).1
          · exact (h.shape x b hl' hb).1
        rw [hp] at hr
        exact absurd hr List.not_mem_nil
      | some i =>
        obtain ⟨b, op, hb, hop, hd⟩ := hs
        exact Or.inr (Or.inl ⟨hl, i, b, op, rfl, hb, hop, hd⟩)
    · refine Or.inr (Or.inr ⟨h0, hl, hfr, ?_⟩)
      cases k with
      | none =>
        obtain ⟨b, hb, hr⟩ := hs
        exact ⟨b, by rw [← h.old x h0 hl]; exact hb, hr⟩
      | some i =>
        obtain ⟨b, op, hb, hop, hd⟩ := hs
        exact ⟨b, op, by rw [← h.old x h0 hl]; exact hb, hop, hd⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- down
    intro y b j hb hj r hr z bz hz hbz
    by_cases y0 : y = 0
    · subst y0
      rw [h.g0'] at hb
      cases hb
      have hj' : j = ⟨[], first⟩ := by simpa [getJmps] using hj
      subst hj'
      exact absurd hr List.not_mem_nil
    · by_cases yl : y < L0
      · have hb' := hb
        rw [h.old y y0 yl] at hb'
        obtain ⟨t0, tl⟩ := h.clos y b j y0 hb' hj
        obtain ⟨fz, z0, zl⟩ := h.oldFrom hz t0 tl
        rw [h.old z z0 zl] at hbz
        exact hG.down y b j hb' hj r hr z bz fz hbz
      · rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp yl) with e' | yl'
        · subst e'
          rw [(h.fail b hb).2] at hj
          exact absurd hj List.not_mem_nil
        · have ha := ((h.shape y b yl' hb).2.2 j hj).1
          rw [ha] at hr
          exact absurd hr List.not_mem_nil
  · -- first
    intro o p b hp hb i r hr hd
    rcases h.path hp o p rfl with ⟨o0, p0⟩ | ⟨hl, hx, h0, hall⟩ | ⟨oL, h0⟩ | ⟨h0, hl, hp0, hall, q, hq, hqp⟩
    · subst o0
      rw [h.g0'] at hb
      cases hb
      exact (fill_noread hr rfl).elim
    · rcases h.reads o b i r hl hb hr with h1 | h1 | ⟨y, b', hy, hb', hr'⟩
      · exact Or.inr (Or.inl h1)
      · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
        exact Or.inr (Or.inr ⟨0, h0, b0, hb0, hr0⟩)
      · exact Or.inr (Or.inr ⟨y, hall y hy (h.shape y b' (by omega) hb').2.1, b', hb', hr'⟩)
    · subst oL
      rcases h.readsF b i r hb hr with h1 | h1
      · exact Or.inr (Or.inl h1)
      · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
        exact Or.inr (Or.inr ⟨0, h0, b0, hb0, hr0⟩)
    · have hb' := hb
      rw [h.old o h0 hl] at hb'
      have hfr : GFrom G 0 o := gPath_from hq o q rfl
      have hdG : GDefd G r := (hG.reads o b i r hfr hb' hr).elim id False.elim
      rcases hG.first o q b hq hb' i r hr hdG with h1 | h1 | ⟨o', ho', b', hb2, hr2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · rcases h.def_lift hb2 hr2 with ⟨c, hb3⟩ | h1 | ⟨y, b'', hy, hy', hb'', hr''⟩
        · exact Or.inr (Or.inr ⟨o', hqp o' ho' c, b', hb3, hr2⟩)
        · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
          exact Or.inr (Or.inr ⟨0, hp0, b0, hb0, hr0⟩)
        · exact Or.inr (Or.inr ⟨y, hall y hy hy', b'', hb'', hr''⟩)
  · -- once
    intro r s s' hf hs hf' hs'
    obtain ⟨x, k⟩ := s
    obtain ⟨x', k'⟩ := s'
    rcases kind r x k hf hs with ⟨x0, i, ki, hi⟩ | ⟨hl, i, b, op, ki, hb, hop, hd⟩ | ⟨h0, hl, hfr, hsG⟩
    · subst x0
      subst ki
      rcases kind r x' k' hf' hs' with ⟨x0', i', ki', hi'⟩ | ⟨hl', i', b', op', ki', hb', hop', hd'⟩ |
        ⟨h0', hl', hfr', hsG'⟩
      · subst x0'
        subst ki'
        rw [nodup_idx h.nd i i' r hi hi']
      · exact absurd (List.mem_of_getElem? hi) (h.newdef x' b' r hl' hb' (dst_mem hop' hd')).1
      · obtain ⟨b', hb', hr'⟩ := site_defs hsG'
        exact absurd hr' (h.givdef r (List.mem_of_getElem? hi) x' b' h0' hb')
    · subst ki
      rcases kind r x' k' hf' hs' with ⟨x0', i', ki', hi'⟩ | ⟨hl', i', b', op', ki', hb', hop', hd'⟩ |
        ⟨h0', hl', hfr', hsG'⟩
      · exact absurd (List.mem_of_getElem? hi') (h.newdef x b r hl hb (dst_mem hop hd)).1
      · subst ki'
        obtain ⟨e1, e2⟩ := h.uniq x b x' b' i i' op op' r hl hl' hb hb' hop hop' hd hd'
        subst e1
        subst e2
        rfl
      · obtain ⟨b', hb', hr'⟩ := site_defs hsG'
        exact absurd hr' ((h.newdef x b r hl hb (dst_mem hop hd)).2 x' b' h0' hb')
    · rcases kind r x' k' hf' hs' with ⟨x0', i', ki', hi'⟩ | ⟨hl', i', b', op', ki', hb', hop', hd'⟩ |
        ⟨h0', hl', hfr', hsG'⟩
      · obtain ⟨b0, hb0, hr0⟩ := site_defs hsG
        exact absurd hr0 (h.givdef r (List.mem_of_getElem? hi') x b0 h0 hb0)
      · obtain ⟨b0, hb0, hr0⟩ := site_defs hsG
        exact absurd hr0 ((h.newdef x' b' r hl' hb' (dst_mem hop' hd')).2 x b0 h0 hb0)
      · exact hG.once r (x, k) (x', k') hfr hsG hfr' hsG'
  · -- reads
    intro o b i r hf hb hr
    left
    have hc : ChainCls G first L0 o := h.cls hf (Or.inl rfl)
    rcases hc with o0 | ⟨hl, hx⟩ | ⟨h0, hl, hfr⟩
    · subst o0
      rw [h.g0'] at hb
      cases hb
      exact (fill_noread hr rfl).elim
    · rcases Nat.eq_or_lt_of_le hl with e' | hl'
      · subst e'
        rcases h.readsF b i r hb hr with h1 | h1
        · exact ⟨_, b, hb, take_defs h1⟩
        · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
          exact ⟨0, b0, hb0, hr0⟩
      · rcases h.reads o b i r hl' hb hr with h1 | h1 | ⟨y, b', hy, hb', hr'⟩
        · exact ⟨o, b, hb, take_defs h1⟩
        · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
          exact ⟨0, b0, hb0, hr0⟩
        · exact ⟨y, b', hb', hr'⟩
    · have hb' := hb
      rw [h.old o h0 hl] at hb'
      obtain ⟨o', b', hb2, hr2⟩ : GDefd G r := (hG.reads o b i r hfr hb' hr).elim id False.elim
      rcases h.def_lift hb2 hr2 with ⟨c, hb3⟩ | h1 | ⟨y, b'', hy, hy', hb'', hr''⟩
      · exact ⟨o', b', hb3, hr2⟩
      · obtain ⟨b0, hb0, hr0⟩ := g0def r h1
        exact ⟨0, b0, hb0, hr0⟩
      · exact ⟨y, b'', hb'', hr''⟩

end

end Formalization.SkaModel.Total

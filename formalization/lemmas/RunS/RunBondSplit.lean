import lemmas.RunS.RunBondPos

/-!
# (BOND-POS) at the gate of `+soft-split` (track RN1, Fable 5.2, thirty-third run, 2026-12-21)

The first gate that pays `BondPos.step` of `RunBondPos.lean`: `+soft-split` puts the ops of `+split-need`
(`SplitN`: nothing for a pair, `con h t r` with two new registers for a `%this r`, `con hr tr r` with the
registers that `+must` gives the halves for a `%both`) in front of the block of the bond, retires the label of
the entry and makes a label for each half.

**`softSplit_bondPos`**: (BOND-POS) is kept, from `StOK`, (REQ-NODES) with (LAB-REQ) (`ReqN`) and three facts
of the entry `hE` against the need of its callee:

* at a node 0 (no part of the callee's subject) no register of the entry is a register of the callee's need
  (row `uGEntZero` / `uNEntZero` of the harness H67);
* at a prefix that is not 1 the need of the entry is a pair, nothing, or a `%this` whose register is no
  register of the callee's need (from the rows `uGEntPath` / `uNEntPath` of H67: along the prefix the need is
  pairs whose other half is `%none`, a leaf may end the way; and `uGEntOff` / `uNEntOff`: a register of the
  entry outside its part at the prefix is no register of the callee's need);
* at the prefix 1, (ENT-SHAPE) (`ShapeAt`, which the class of the round gives: `ShapeQ`), and the register at
  the top of the entry is the register at the top of the callee's need at the node or no register of the
  callee's need (row `uGEntDecor` / `uNEntDecor` of H66).

The first two and the second half of the third are ROWS, not clauses of the class yet.  The theorem is used by no
law yet: the carrier of (BOND-POS) through the law is not built (section 4.89 of the report).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

theorem TopReg.topAt_self {h : Need} {y : Nat} (ht : TopReg h y) (b : Nat) : TopAt h b b y := by
  rcases ht with rfl | ⟨a, c, rfl⟩
  · rw [TopAt]; exact ⟨rfl, rfl⟩
  · rw [TopAt]; exact Or.inl ⟨rfl, rfl⟩

theorem TopReg.mem {h : Need} {y : Nat} (ht : TopReg h y) : y ∈ flattenNeed h := by
  rcases ht with rfl | ⟨a, c, rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_self

/-- The register that `+must` gives a need is new or the register at its top. -/
theorem MustN.regTop {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) : N ≤ hr ∨ TopReg h hr := by
  cases M with
  | both r a b => exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  | this r => exact Or.inr (Or.inl rfl)
  | pair p q r hr => exact Or.inl hr
  | none r hr => exact Or.inl hr

/-- **The registers at the tops of the halves of a `%both` of (ENT-SHAPE) at a node are the registers at the
tops of the callee's need at the halves of the node.** -/
theorem ShapeAt.topAt_half : ∀ (cn : Need) (a node r : Nat) (h t : Need), 1 ≤ a →
    ShapeAt cn a node (Need.both r h t) →
    (∀ y, TopReg h y → TopAt cn a (2 * node) y) ∧ (∀ y, TopReg t y → TopAt cn a (2 * node + 1) y)
  | Need.pair h' t', a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    rcases hs with ⟨hna, hr⟩ | ⟨hna, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hr with he | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, he⟩
      · cases he
      · cases hn
      · cases hn; cases he; subst hna
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · rw [TopAt]; exact ⟨by omega, Or.inl ⟨under_refl _, hy.topAt_self _⟩⟩
        · rw [TopAt]; exact ⟨by omega, Or.inr ⟨under_refl _, hy.topAt_self _⟩⟩
    · have hle := under_le hu
      have ih := ShapeAt.topAt_half h' (2 * a) node r h t (by omega) h1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [TopAt]
        exact ⟨by omega, Or.inl ⟨under_trans hu (under_child (by omega) (i := 0) (by omega)), ih.1 y hy⟩⟩
      · rw [TopAt]
        exact ⟨by omega, Or.inl ⟨under_trans hu (under_child (by omega) (i := 1) (by omega)), ih.2 y hy⟩⟩
    · have hle := under_le hu
      have ih := ShapeAt.topAt_half t' (2 * a + 1) node r h t (by omega) h1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [TopAt]
        exact ⟨by omega, Or.inr ⟨under_trans hu (under_child (by omega) (i := 0) (by omega)), ih.1 y hy⟩⟩
      · rw [TopAt]
        exact ⟨by omega, Or.inr ⟨under_trans hu (under_child (by omega) (i := 1) (by omega)), ih.2 y hy⟩⟩
  | Need.both r' h' t', a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    rcases hs with ⟨hna, hr⟩ | ⟨hna, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hr with he | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he; subst hna
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · rw [TopAt]; exact Or.inr ⟨by omega, Or.inl ⟨under_refl _, hy.topAt_self _⟩⟩
        · rw [TopAt]; exact Or.inr ⟨by omega, Or.inr ⟨under_refl _, hy.topAt_self _⟩⟩
      · cases hn
      · cases hn
    · have hle := under_le hu
      have ih := ShapeAt.topAt_half h' (2 * a) node r h t (by omega) h1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [TopAt]
        exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu (under_child (by omega) (i := 0) (by omega)), ih.1 y hy⟩⟩
      · rw [TopAt]
        exact Or.inr ⟨by omega, Or.inl ⟨under_trans hu (under_child (by omega) (i := 1) (by omega)), ih.2 y hy⟩⟩
    · have hle := under_le hu
      have ih := ShapeAt.topAt_half t' (2 * a + 1) node r h t (by omega) h1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [TopAt]
        exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu (under_child (by omega) (i := 0) (by omega)), ih.1 y hy⟩⟩
      · rw [TopAt]
        exact Or.inr ⟨by omega, Or.inr ⟨under_trans hu (under_child (by omega) (i := 1) (by omega)), ih.2 y hy⟩⟩
  | Need.none, a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    have hr : RootR Need.none (Need.both r h t) := by rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact hr
    rcases hr with he | ⟨_, r2, he⟩ | ⟨h2, t2, r2, hn, _⟩
    · cases he
    · cases he
    · cases hn
  | Need.this r', a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩
    · rcases hr with he | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he
      · cases hn
      · cases hn
    · rcases hr with he | ⟨_, r2, he⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he
      · cases he
      · cases hn
  | Need.lax g r' h' t', a, node, r, h, t, ha, hs => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩
    · rcases hr with he | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he
      · cases hn
      · cases hn
    · rcases hr with he | ⟨_, r2, he⟩ | ⟨h2, t2, r2, hn, _⟩
      · cases he
      · cases he
      · cases hn

/-- `mkPiece` keeps the open calls and the blocks. -/
theorem mkPiece_same {j : Nat} {d : Nat × Nat} {way : LazyWay} {sur : Sure LS} {s s1 : GenSf TM}
    {b : List (LazyEnt LS)} (h : (b, s1) = mkPiece j d way sur s) :
    s1.soft = s.soft ∧ s1.g.blocks = s.g.blocks := by
  unfold mkPiece at h
  by_cases he : sureEmpty sur = true
  · rw [if_pos he] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [if_neg he] at h; cases h; exact ⟨rfl, rfl⟩

/-- **(BOND-POS) IS KEPT BY `+soft-split`** (Hoon line 5356), from the three facts `hE` of the entry against the
need of its callee (see the head of the file). -/
theorem softSplit_bondPos {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hB : BondPos s) (hR : ReqN s)
    (hE : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      (p.node = 0 → ∀ y ∈ flattenNeed e.sure.ned, y ∉ flattenNeed c.ned) ∧
      (p.node ≠ 0 → p.pre ≠ 1 → (∃ a b, e.sure.ned = Need.pair a b) ∨ e.sure.ned = Need.none ∨
        ∃ r, e.sure.ned = Need.this r ∧ r ∉ flattenNeed c.ned) ∧
      (p.node ≠ 0 → p.pre = 1 → ShapeAt c.ned 1 p.node e.sure.ned ∧
        ∀ y, TopReg e.sure.ned y → TopAt c.ned 1 p.node y ∨ y ∉ flattenNeed c.ned)) :
    BondPos s' := by
  obtain ⟨p, sh, st, g1, K, hg, _, _, ⟨s3, e3, e4⟩, hSN, hPrep, _, _, _, _, _, _⟩ :=
    softSplit_gate h hok.nodrop hnl hnd hreg
  have m3 := mkPiece_same e3
  have m4 := mkPiece_same e4
  have hsoft : s'.soft = s.soft := by rw [m4.1, m3.1]
  have hblk : s'.g.blocks = g1.blocks := by rw [m4.2, m3.2]
  have labs : ∀ l q, HoonMap.get s'.sofp l = some q →
      (HoonMap.get s.sofp l = some q ∧ l ≠ e.o) ∨
        (q.o = p.o ∧ (q.node = (descend (p.node, p.pre) 0).1 ∨ q.node = (descend (p.node, p.pre) 1).1)) := by
    intro l q hl
    have old : HoonMap.get (HoonMap.del s.sofp e.o) l = some q → HoonMap.get s.sofp l = some q ∧ l ≠ e.o := by
      intro h1
      rw [HoonMap.get_del] at h1
      by_cases hle : l = e.o
      · rw [if_pos hle] at h1; cases h1
      · rw [if_neg hle] at h1; exact ⟨h1, hle⟩
    rcases mkPiece_labs e4 hl with h1 | ⟨_, h1⟩
    · rcases mkPiece_labs e3 h1 with h2 | ⟨_, h2⟩
      · exact Or.inl (old h2)
      · rw [h2]; exact Or.inr ⟨rfl, Or.inl rfl⟩
    · rw [h1]; exact Or.inr ⟨rfl, Or.inr rfl⟩
  refine hB.step (fun o c' hc' => ⟨c', by rw [hsoft] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩) ?_ ?_
  · intro l q hl
    rcases labs l q hl with ⟨h1, _⟩ | ⟨ho, hn | hn⟩
    · exact ⟨l, q, h1, rfl, Sub.refl _⟩
    · exact ⟨e.o, p, hg, ho, by rw [hn]; exact descend_sub (p.node, p.pre) 0⟩
    · exact ⟨e.o, p, hg, ho, by rw [hn]; exact descend_sub (p.node, p.pre) 1⟩
  · intro o c' hc' b' hb'
    rw [hsoft] at hc'
    rw [hblk, hPrep.blocks o] at hb'
    cases hb0 : HoonMap.get s.g.blocks o with
    | none => rw [hb0] at hb'; cases hb'
    | some b =>
      rw [hb0] at hb'
      cases hb'
      refine ⟨b, if o = p.o then K else [], rfl, rfl, ?_⟩
      intro op hop y hy
      by_cases ho' : o ≠ p.o
      · rw [if_neg ho'] at hop; cases hop
      have ho : o = p.o := by omega
      rw [if_pos ho] at hop
      subst ho
      obtain ⟨hz, hpath, hat⟩ := hE p c' hg hc'
      have hndc := (hok.dom.shape p.o c' hc').nodup
      have hregc := (hok.soft.regs p.o c' hc').1
      have fresh : ∀ z, s.g.re ≤ z → z ∉ flattenNeed c'.ned := fun z hz' hm => by
        have := hregc z hm; omega
      have live : ∀ k, ((∃ q ∈ c'.req, q.2.2.1 = k) ∨
          ∃ l q, HoonMap.get s'.sofp l = some q ∧ q.o = p.o ∧ q.node = k) →
          NApart p.node k ∨ k = (descend (p.node, p.pre) 0).1 ∨ k = (descend (p.node, p.pre) 1).1 := by
        intro k hk
        rcases hk with ⟨q, hq, rfl⟩ | ⟨l, q, hl, hqo, rfl⟩
        · exact Or.inl (hR.2 e.o p hg c' hc' q hq)
        · rcases labs l q hl with ⟨h1, hne⟩ | ⟨_, hn | hn⟩
          · exact Or.inl (hok.dom.nodes e.o l p q hg h1 (fun e' => hne e'.symm) hqo.symm)
          · exact Or.inr (Or.inl hn)
          · exact Or.inr (Or.inr hn)
      suffices good : ∀ k, k ≠ 0 → (NApart p.node k ∨ k = (descend (p.node, p.pre) 0).1 ∨
          k = (descend (p.node, p.pre) 1).1) → ¬ BelowAt c'.ned 1 k y from
        ⟨fun q hq hq0 => good _ hq0 (live _ (Or.inl ⟨q, hq, rfl⟩)),
         fun l q hl hqo hq0 => good _ hq0 (live _ (Or.inr ⟨l, q, hl, hqo, rfl⟩))⟩
      intro k hk0 hk hbel
      have nb : ∀ z, z = y → z ∉ flattenNeed c'.ned → False := fun z hzy hz' => by
        subst hzy; exact not_belowAt_of_not_mem hz' hbel
      have e0 : Hoon.pegF p.node (2 + 0) = 2 * p.node + 0 := peg_child p.node (show 0 < 2 by omega)
      have e1 : Hoon.pegF p.node (2 + 1) = 2 * p.node + 1 := peg_child p.node (show 1 < 2 by omega)
      have d0 : p.node ≠ 0 → p.pre = 1 → (descend (p.node, p.pre) 0).1 = 2 * p.node := by
        intro hn0 hp1
        rw [hp1, descend_one hn0 (show 0 < 2 by omega)]
        exact e0.trans (by omega)
      have d1 : p.node ≠ 0 → p.pre = 1 → (descend (p.node, p.pre) 1).1 = 2 * p.node + 1 := by
        intro hn0 hp1
        rw [hp1, descend_one hn0 (show 1 < 2 by omega)]
        exact e1
      -- the register at the top of the entry, at the prefix 1
      have topOK : p.node ≠ 0 → p.pre = 1 → TopAt c'.ned 1 p.node y → False := by
        intro hn0 hp1 hz1
        obtain ⟨hu, _⟩ := TopAt.below_strict c'.ned 1 p.node k y hndc (Nat.le_refl 1) hz1 hbel
        have hle := under_le hu
        rcases hk with hk | hk | hk
        · rcases hk with hk | hk | ⟨_, hk⟩
          · exact hn0 hk
          · exact hk0 hk
          · exact hk hu
        · rw [d0 hn0 hp1] at hk; omega
        · rw [d1 hn0 hp1] at hk; omega
      -- the register at the top of a half, at the prefix 1
      have halfOK : ∀ i, i < 2 → p.node ≠ 0 → p.pre = 1 → TopAt c'.ned 1 (2 * p.node + i) y → False := by
        intro i hi hn0 hp1 hz1
        obtain ⟨hu, hne⟩ := TopAt.below_strict c'.ned 1 (2 * p.node + i) k y hndc (Nat.le_refl 1) hz1 hbel
        have hle := under_le hu
        rcases hk with hk | hk | hk
        · rcases hk with hk | hk | ⟨hk1, hk2⟩
          · exact hn0 hk
          · exact hk0 hk
          · rcases under_comp (a := k) (b := p.node) (by omega) (by omega) (2 * p.node + i) hu
              (under_child (by omega) hi) with h' | h'
            · exact hk2 h'
            · exact hk1 h'
        · rw [d0 hn0 hp1] at hk
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · exact hne hk
          · rw [hk] at hu; exact not_under_sib (by omega) hu
        · rw [d1 hn0 hp1] at hk
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · omega
          · exact hne hk
      generalize hen : e.sure.ned = en at hSN hz hpath hat
      generalize sh.ned = a1 at hSN
      generalize st.ned = a2 at hSN
      cases hSN with
      | pair p1 q1 => cases hop
      | none => cases hop
      | this r hh tt h1 h2 _ =>
        rw [List.mem_singleton] at hop; subst hop
        have hy' : y = hh ∨ y = tt ∨ y = r := by simpa [Opt.poleRegs] using hy
        rcases hy' with hy' | hy' | hy'
        · exact nb hh hy'.symm (fresh _ h1)
        · exact nb tt hy'.symm (fresh _ h2)
        · by_cases hn0 : p.node = 0
          · exact nb r hy'.symm (hz hn0 _ List.mem_cons_self)
          · by_cases hp1 : p.pre = 1
            · rcases (hat hn0 hp1).2 r (Or.inl rfl) with htop | hno
              · exact topOK hn0 hp1 (hy' ▸ htop)
              · exact nb r hy'.symm hno
            · rcases hpath hn0 hp1 with ⟨a, b, he⟩ | he | ⟨r', he, hno⟩
              · cases he
              · cases he
              · cases he; exact nb _ hy'.symm hno
      | both r h0 t0 hr tr nh nt Mh Mt =>
        rw [List.mem_singleton] at hop; subst hop
        have hy' : y = hr ∨ y = tr ∨ y = r := by simpa [Opt.poleRegs] using hy
        by_cases hn0 : p.node = 0
        · have hin : y ∈ flattenNeed (Need.both r h0 t0) ∨ s.g.re ≤ y := by
            rcases hy' with hy' | hy' | hy'
            · rcases Mh.regTop with hm | hm
              · exact Or.inr (hy' ▸ hm)
              · exact Or.inl (hy' ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hm.mem))
            · rcases Mt.regTop with hm | hm
              · exact Or.inr (hy' ▸ hm)
              · exact Or.inl (hy' ▸ List.mem_cons_of_mem _ (List.mem_append_right _ hm.mem))
            · exact Or.inl (hy' ▸ List.mem_cons_self)
          rcases hin with hin | hin
          · exact nb y rfl (hz hn0 _ hin)
          · exact nb y rfl (fresh _ hin)
        · by_cases hp1' : p.pre ≠ 1
          · rcases hpath hn0 hp1' with ⟨a, b, he⟩ | he | ⟨r', he, _⟩ <;> cases he
          have hp1 : p.pre = 1 := by omega
          obtain ⟨hsA, hdec⟩ := hat hn0 hp1
          have halves := ShapeAt.topAt_half c'.ned 1 p.node r h0 t0 (Nat.le_refl 1) hsA
          rcases hy' with hy' | hy' | hy'
          · rcases Mh.regTop with hm | hm
            · exact nb hr hy'.symm (fresh _ hm)
            · exact halfOK 0 (by omega) hn0 hp1 (hy' ▸ halves.1 hr hm)
          · rcases Mt.regTop with hm | hm
            · exact nb tr hy'.symm (fresh _ hm)
            · exact halfOK 1 (by omega) hn0 hp1 (hy' ▸ halves.2 tr hm)
          · rcases hdec r (Or.inr ⟨_, _, rfl⟩) with htop | hno
            · exact topOK hn0 hp1 (hy' ▸ htop)
            · exact nb r hy'.symm hno

/-- **(ENT-DECOR) from (ENT-SHAPE) and (ENT-REG)**: the register at the top of a need of (ENT-SHAPE) that
names no register twice, when it is a register of the callee's part at the node, is the register at the top of
that part (a decoration is no register of the part: it would stand twice in the need). -/
theorem ShapeAt.decor : ∀ (cn : Need) (a node : Nat) (e : Need) (y : Nat), 1 ≤ a → ShapeAt cn a node e →
    (flattenNeed e).Nodup → TopReg e y → RegAt cn a node y → TopAt cn a node y
  | Need.pair h t, a, node, e, y, ha, hs, hnd, ht, hr => by
    rw [ShapeAt] at hs; rw [RegAt] at hr; rw [TopAt]
    rcases hs with ⟨hna, hrr⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hrr with rfl | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, rfl⟩
      · rcases ht with he | ⟨_, _, he⟩ <;> cases he
      · cases hn
      · cases hn
        rcases ht with he | ⟨_, _, he⟩
        · cases he
        · cases he
          have hnd' : (y :: (flattenNeed h ++ flattenNeed t)).Nodup := hnd
          rcases hr with ⟨_, hy⟩ | ⟨hne, _⟩
          · exact absurd hy (List.nodup_cons.1 hnd').1
          · exact absurd hna hne
    · rcases hr with ⟨hna, _⟩ | ⟨_, ⟨_, r1⟩ | ⟨hu', _⟩⟩
      · exact absurd hna hne
      · exact ⟨hne, Or.inl ⟨hu, ShapeAt.decor h _ _ _ _ (by omega) h1 hnd ht r1⟩⟩
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu hu') (by omega)
    · rcases hr with ⟨hna, _⟩ | ⟨_, ⟨hu', _⟩ | ⟨_, r1⟩⟩
      · exact absurd hna hne
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu' hu) (by omega)
      · exact ⟨hne, Or.inr ⟨hu, ShapeAt.decor t _ _ _ _ (by omega) h1 hnd ht r1⟩⟩
  | Need.both r h t, a, node, e, y, ha, hs, hnd, ht, hr => by
    rw [ShapeAt] at hs; rw [RegAt] at hr; rw [TopAt]
    rcases hs with ⟨hna, hrr⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · rcases hrr with rfl | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · rcases ht with he | ⟨_, _, he⟩
        · cases he
        · cases he; exact Or.inl ⟨hna, rfl⟩
      · cases hn
      · cases hn
    · rcases hr with ⟨hna, _⟩ | ⟨_, ⟨_, r1⟩ | ⟨hu', _⟩⟩
      · exact absurd hna hne
      · exact Or.inr ⟨hne, Or.inl ⟨hu, ShapeAt.decor h _ _ _ _ (by omega) h1 hnd ht r1⟩⟩
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu hu') (by omega)
    · rcases hr with ⟨hna, _⟩ | ⟨_, ⟨hu', _⟩ | ⟨_, r1⟩⟩
      · exact absurd hna hne
      · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu' hu) (by omega)
      · exact Or.inr ⟨hne, Or.inr ⟨hu, ShapeAt.decor t _ _ _ _ (by omega) h1 hnd ht r1⟩⟩
  | Need.this r, a, node, e, y, ha, hs, hnd, ht, hr => by
    rw [ShapeAt] at hs; rw [RegAt] at hr; rw [TopAt]
    exact hr
  | Need.none, a, node, e, y, ha, hs, hnd, ht, hr => by rw [RegAt] at hr; cases hr
  | Need.lax g r h t, a, node, e, y, ha, hs, hnd, ht, hr => by
    rw [ShapeAt] at hs; rw [RegAt] at hr
    rcases hs with ⟨_, hrr⟩ | ⟨hne, _⟩
    · rcases hrr with rfl | ⟨hn, _⟩ | ⟨h2, t2, r2, hn, _⟩
      · rcases ht with he | ⟨_, _, he⟩ <;> cases he
      · cases hn
      · cases hn
    · exact absurd hr.1 hne

/-- **(BOND-POS) is kept by `+soft-split`, from the clauses of the entry**: (ENT-REG) (`RegsE`), (ENT-SHAPE) at
the prefix 1 (`ShapeAt`, which the class gives), and at another prefix the need is a pair, nothing, or a `%this`
whose register is none of the callee's ((ENT-PATH) with (ENT-OFF)).  (ENT-DECOR) and (ENT-ZERO) are not asked:
they follow from (ENT-REG). -/
theorem softSplit_bondPos' {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hB : BondPos s) (hR : ReqN s)
    (hE : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      RegsE c.ned p.node e.sure.ned ∧
      (p.node ≠ 0 → p.pre ≠ 1 → (∃ a b, e.sure.ned = Need.pair a b) ∨ e.sure.ned = Need.none ∨
        ∃ r, e.sure.ned = Need.this r ∧ r ∉ flattenNeed c.ned) ∧
      (p.node ≠ 0 → p.pre = 1 → ShapeAt c.ned 1 p.node e.sure.ned)) :
    BondPos s' := by
  refine softSplit_bondPos h hok hnl hnd hreg hB hR (fun p c hp hc => ?_)
  obtain ⟨hrg, hpath, hsh⟩ := hE p c hp hc
  refine ⟨fun hn0 y hy => ?_, hpath, fun hn0 hp1 => ⟨hsh hn0 hp1, fun y ht => ?_⟩⟩
  · rcases hrg y hy with hr | hno
    · have := RegAt.ge c.ned 1 p.node y hr; omega
    · exact hno
  · rcases hrg y ht.mem with hr | hno
    · exact Or.inl (ShapeAt.decor c.ned 1 p.node e.sure.ned y (Nat.le_refl 1) (hsh hn0 hp1) hnd ht hr)
    · exact Or.inr hno

end Formalization.SkaModel.RunSpec

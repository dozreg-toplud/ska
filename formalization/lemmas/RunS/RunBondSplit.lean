import lemmas.RunS.RunBondAlg
import lemmas.RunS.RunSplitSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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
Since the thirty-fourth run the pure theory that was written here (`BelowAt`, `TopAt`, `RegAt` and their algebra,
`EntR.split`, `softSplit_entR`, `softInto_entR`) is in `RunEntStep.lean`, upstream of the gate specs, and the clauses
`EntR` are in the class of entries (`EntQ` of `RunNext.lean`; `run_entR` of `RunSoftShape.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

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
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hB : BondPos s) (hR : ReqN s)
    (hE : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      (p.node = 0 → ∀ y ∈ flattenNeed e.sure.ned, y ∉ flattenNeed c.ned) ∧
      (p.node ≠ 0 → p.pre ≠ 1 → (∃ a b, e.sure.ned = Need.pair a b) ∨ e.sure.ned = Need.none ∨
        ∃ r, e.sure.ned = Need.this r ∧ r ∉ flattenNeed c.ned) ∧
      (p.node ≠ 0 → p.pre = 1 → ShapeAt c.ned 1 p.node e.sure.ned ∧
        ∀ y, TopReg e.sure.ned y → TopAt c.ned 1 p.node y ∨ y ∉ flattenNeed c.ned)) :
    BondPos s' := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨p, sh, st, g1, K, hg, _, _, ⟨s3, e3, e4⟩, hSN, hPrep, _, hrg, _, _, _, _⟩ :=
    softSplit_gate h hok.nodrop hnl hnd hreg
  have hcond : s'.g.cond = s.g.cond := by rw [(mkPiece_st e4).2.1, (mkPiece_st e3).2.1, hPrep.rest]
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
  refine hB.stepRaw bAlg hok (fun k _ => by rw [hcond])
    (fun o c' hc' => ⟨c', by rw [hsoft] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩) ?_ ?_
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
      refine ⟨?_, ?_⟩
      · rw [hcond]
        rcases hSN.opRegs op hop y hy with h1 | h1
        · exact hnc y h1
        · rcases (hrg y h1).2 with h2 | h2
          · exact hnc y h2
          · exact cond_none_of_ge hok h2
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

/-- **(BOND-POS) is kept by `+soft-split`, from the clauses of the entry**: (ENT-REG) (`RegsE`), (ENT-SHAPE) at
the prefix 1 (`ShapeAt`, which the class gives), and at another prefix the need is a pair, nothing, or a `%this`
whose register is none of the callee's ((ENT-PATH) with (ENT-OFF)).  (ENT-DECOR) and (ENT-ZERO) are not asked:
they follow from (ENT-REG). -/
theorem softSplit_bondPos' {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hB : BondPos s) (hR : ReqN s)
    (hE : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      RegsE c.ned p.node e.sure.ned ∧
      (p.node ≠ 0 → p.pre ≠ 1 → (∃ a b, e.sure.ned = Need.pair a b) ∨ e.sure.ned = Need.none ∨
        ∃ r, e.sure.ned = Need.this r ∧ r ∉ flattenNeed c.ned) ∧
      (p.node ≠ 0 → p.pre = 1 → ShapeAt c.ned 1 p.node e.sure.ned)) :
    BondPos s' := by
  refine softSplit_bondPos h hok hnl hnd hreg hnc hB hR (fun p c hp hc => ?_)
  obtain ⟨hrg, hpath, hsh⟩ := hE p c hp hc
  refine ⟨fun hn0 y hy => ?_, hpath, fun hn0 hp1 => ⟨hsh hn0 hp1, fun y ht => ?_⟩⟩
  · rcases hrg y hy with hr | hno
    · have := RegAt.ge c.ned 1 p.node y hr; omega
    · exact hno
  · rcases hrg y ht.mem with hr | hno
    · exact Or.inl (ShapeAt.decor c.ned 1 p.node e.sure.ned y (Nat.le_refl 1) (hsh hn0 hp1) hnd ht hr)
    · exact Or.inr hno

end Formalization.SkaModel.RunSpec

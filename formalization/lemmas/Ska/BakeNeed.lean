import lemmas.Ska.CompRunLCEq
import lemmas.Ska.Sock

/-!
# `+bake-need`, `+need-fits`, `+bake-need-ord`: a model

From the Hoon text (`desk/lib/nock-compilation.hoon`, `++  bake-need` line
3724, `++  need-fits` 3769, `++  known-sock` 3787, `++  bake-need-ord` 3794;
README Gaps 9, the MAP of 2026-11-27).

* `needFits`: `+need-fits` on a need (`%none` and `%this` fit anything; a
  cell and a `%both` ask for a cell and fit by halves).
* `bakeAll`: the trap `all` of `+bake-need`, which bakes a whole part: a
  `%this r` puts `[r data]` on the front of `imm`, a `%both r` puts its own
  pair first, then its halves, the head before the tail.  `+known-sock`
  crashes on `~`; the trap is entered on a cell sock only and `hed:so`,
  `tel:so` of a cell sock are cell socks, so `sockData` never meets `~`.
* `bakeGo`: the loop.  At a node whose sock is a cell with a wholly known
  cape and data that fit the need, the node is `%none` and `bakeAll` runs;
  else `%none` and `%this` stay, a cell is rebuilt with `+cons-need`, and a
  `%both` keeps its register: `[%both r x]` when `x` is a cell, `[%this r]`
  when both halves were baked away.
* `bakeNeed ned know`: the gate, `imm` starting at `~`.
* `bakeNeedOrd`: `+bake-need-ord`, the same walk on a shape.

`finishLFB env nm ord less` is the n-ary final pass with the real bake:
`finishLFC` with `bake := fun n => bakeNeed n less` and the cape of
`less`.
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- `+need-fits` on a need.  On a `%lax` the Hoon gives no or crashes (the tag is read as the head of a
cell need), and `+bake-need` crashes on the `%lax` right after a no (`%lax-in-a-shape`): the model gives no,
and `bakeGo` keeps the `%lax`, on which `+to-straight` crashes (`rewriteInputGo`).  No need of a function
holds a `%lax` (`+lax-out`). -/
def needFits : Need → Noun → Bool
  | Need.lax _ _ _ _, _ => false
  | Need.pair p q, Noun.cell a b => needFits p a && needFits q b
  | Need.pair _ _, Noun.atom _ => false
  | Need.both _ h t, Noun.cell a b => needFits h a && needFits t b
  | Need.both _ _ _, Noun.atom _ => false
  | Need.none, _ => true
  | Need.this _, _ => true

/-- `+need-fits` on a shape (a `%lax`: as `needFits`). -/
def ordFits : NeedOrd → Noun → Bool
  | NeedOrd.lax _ _, _ => false
  | NeedOrd.pair p q, Noun.cell a b => ordFits p a && ordFits q b
  | NeedOrd.pair _ _, Noun.atom _ => false
  | NeedOrd.both h t, Noun.cell a b => ordFits h a && ordFits t b
  | NeedOrd.both _ _, Noun.atom _ => false
  | NeedOrd.none, _ => true
  | NeedOrd.this, _ => true

/-- `data:(known-sock j)` on a cell sock. -/
def sockData : Sock → Noun
  | Sock.mk _ d => d
  | Sock.void => A 0

/-- The test of a node: a cell sock, wholly known, whose data fits. -/
def bakeTest (fits : Noun → Bool) : Sock → Bool
  | Sock.mk c d => Ca.all c && fits d
  | Sock.void => false

/-- The trap `all` of `+bake-need`. -/
def bakeAll : Need → Sock → List (Nat × Noun) → List (Nat × Noun)
  | Need.none, _, imm => imm
  | Need.lax _ _ _ _, _, imm => imm
  | Need.this r, j, imm => (r, sockData j) :: imm
  | Need.pair p q, j, imm => bakeAll q (So.tel j) (bakeAll p (So.hed j) imm)
  | Need.both r h t, j, imm => bakeAll t (So.tel j) (bakeAll h (So.hed j) ((r, sockData j) :: imm))

/-- The loop of `+bake-need`.  On a `%lax` the Hoon crashes (`%lax-in-a-shape`); the model, which is total,
keeps the `%lax` (see `needFits`). -/
def bakeGo : Need → Sock → List (Nat × Noun) → Need × List (Nat × Noun)
  | Need.none, _, imm => (Need.none, imm)
  | Need.lax g r h t, _, imm => (Need.lax g r h t, imm)
  | Need.this r, k, imm =>
    if bakeTest (needFits (Need.this r)) k then (Need.none, (r, sockData k) :: imm) else (Need.this r, imm)
  | Need.pair p q, k, imm =>
    if bakeTest (needFits (Need.pair p q)) k then (Need.none, bakeAll (Need.pair p q) k imm) else
    let l := bakeGo p (So.hed k) imm
    let r := bakeGo q (So.tel k) l.2
    (consNeed l.1 r.1, r.2)
  | Need.both r h t, k, imm =>
    if bakeTest (needFits (Need.both r h t)) k then (Need.none, bakeAll (Need.both r h t) k imm) else
    let a := bakeGo h (So.hed k) imm
    let b := bakeGo t (So.tel k) a.2
    match consNeed a.1 b.1 with
    | Need.pair x y => (Need.both r x y, b.2)
    | _ => (Need.this r, b.2)

/-- **`+bake-need`**: the residual need and the baked registers with their
values, in the Hoon's order (each put on the front). -/
def bakeNeed (ned : Need) (know : Sock) : Need × List (Nat × Noun) := bakeGo ned know []

/-- `+cons-need` on shapes. -/
def consOrdB (a b : NeedOrd) : NeedOrd :=
  if a = NeedOrd.none ∧ b = NeedOrd.none then NeedOrd.none else NeedOrd.pair a b

/-- **`+bake-need-ord`**.  On a `%lax` the Hoon crashes (`%lax-in-a-shape`); the model, which is total, keeps
the `%lax`: its callers give it a shape after `+lax-out`. -/
def bakeNeedOrd : NeedOrd → Sock → NeedOrd
  | NeedOrd.none, _ => NeedOrd.none
  | NeedOrd.lax h t, _ => NeedOrd.lax h t
  | NeedOrd.this, k => if bakeTest (ordFits NeedOrd.this) k then NeedOrd.none else NeedOrd.this
  | NeedOrd.pair p q, k =>
    if bakeTest (ordFits (NeedOrd.pair p q)) k then NeedOrd.none else
    consOrdB (bakeNeedOrd p (So.hed k)) (bakeNeedOrd q (So.tel k))
  | NeedOrd.both h t, k =>
    if bakeTest (ordFits (NeedOrd.both h t)) k then NeedOrd.none else
    match consOrdB (bakeNeedOrd h (So.hed k)) (bakeNeedOrd t (So.tel k)) with
    | NeedOrd.pair x y => NeedOrd.both x y
    | _ => NeedOrd.this

/-- The cape of a sock (`cape.less.b`; `|` on `~`). -/
def sockCape : Sock → Cape
  | Sock.mk c _ => c
  | Sock.void => Cape.no

/-- **The n-ary final pass with the real bake** of `less.b`. -/
def finishLFB {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]
    (env : CallEnv) (nm : Nomm) (ord : NeedOrd) (less : Sock) : Option (Straight Map) :=
  finishLFC (S := S) env nm ord (sockCape less) (fun n => bakeNeed n less)

/-- `$baked` as a noun. -/
def bakedNoun (b : Need × List (Nat × Noun)) : Noun :=
  C b.1.toNoun (listNoun (fun p : Nat × Noun => C (A p.1) p.2) b.2)

/-! ## Facts -/

/-- On a sock that is not wholly known, the test of a node fails. -/
theorem bakeTest_quiet (fits : Noun → Bool) (c : Cape) (d : Noun) (h : Ca.all c = false) :
    bakeTest fits (Sock.mk c d) = false := by
  simp [bakeTest, h]

/-- `So.hed` and `So.tel` of a cell sock are cell socks. -/
theorem so_hed_mk (c : Cape) (d : Noun) : ∃ c' d', So.hed (Sock.mk c d) = Sock.mk c' d' := by
  cases c <;> cases d <;> simp [So.hed, Sock.dunno]

theorem so_tel_mk (c : Cape) (d : Noun) : ∃ c' d', So.tel (Sock.mk c d) = Sock.mk c' d' := by
  cases c <;> cases d <;> simp [So.tel, Sock.dunno]

/-! ## The baked registers are registers of the need (track O46) -/

/-- **`bakeAll` puts registers of the need on the front of `imm`**: a sublist of the reversed
`+flatten-need`. -/
theorem bakeAll_regs : ∀ (n : Need) (k : Sock) (imm : List (Nat × Noun)),
    ∃ L, L.Sublist (flattenNeed n).reverse ∧ (bakeAll n k imm).map Prod.fst = L ++ imm.map Prod.fst
  | Need.none, _, imm => ⟨[], List.nil_sublist _, rfl⟩
  | Need.this r, k, imm => ⟨[r], by simp [flattenNeed], rfl⟩
  | Need.pair p q, k, imm => by
    obtain ⟨L1, s1, e1⟩ := bakeAll_regs p (So.hed k) imm
    obtain ⟨L2, s2, e2⟩ := bakeAll_regs q (So.tel k) (bakeAll p (So.hed k) imm)
    refine ⟨L2 ++ L1, ?_, ?_⟩
    · simp only [flattenNeed, List.reverse_append]; exact s2.append s1
    · simp only [bakeAll, e2, e1, List.append_assoc]
  | Need.both r h t, k, imm => by
    obtain ⟨L1, s1, e1⟩ := bakeAll_regs h (So.hed k) ((r, sockData k) :: imm)
    obtain ⟨L2, s2, e2⟩ := bakeAll_regs t (So.tel k) (bakeAll h (So.hed k) ((r, sockData k) :: imm))
    refine ⟨L2 ++ L1 ++ [r], ?_, ?_⟩
    · simp only [flattenNeed, List.reverse_cons, List.reverse_append]
      exact (s2.append s1).append (List.Sublist.refl _)
    · simp only [bakeAll, e2, e1, List.map_cons, List.append_assoc, List.singleton_append]

/-- `+cons-need` keeps no register its halves do not have. -/
theorem flattenNeed_consNeed_count (a b : Need) (y : Nat) :
    (flattenNeed (consNeed a b)).count y ≤ (flattenNeed a).count y + (flattenNeed b).count y := by
  unfold consNeed
  split
  · simp [flattenNeed]
  · simp only [flattenNeed, List.count_append]; omega

/-- **`+bake-need`'s loop puts registers of the need on the front of `imm`**; with the registers of
the residual need, at most as often as the need has them (track K1b). -/
theorem bakeGo_regs : ∀ (n : Need) (k : Sock) (imm : List (Nat × Noun)),
    ∃ L, L.Sublist (flattenNeed n).reverse ∧ (bakeGo n k imm).2.map Prod.fst = L ++ imm.map Prod.fst ∧
      ∀ y, L.count y + (flattenNeed (bakeGo n k imm).1).count y ≤ (flattenNeed n).count y
  | Need.none, _, imm => ⟨[], List.nil_sublist _, rfl, fun y => by simp [bakeGo, flattenNeed]⟩
  | Need.this r, k, imm => by
    simp only [bakeGo]
    split
    · exact ⟨[r], by simp [flattenNeed], rfl, fun y => by simp [flattenNeed]⟩
    · exact ⟨[], List.nil_sublist _, rfl, fun y => by simp [flattenNeed]⟩
  | Need.pair p q, k, imm => by
    simp only [bakeGo]
    split
    · obtain ⟨L, s, e⟩ := bakeAll_regs (Need.pair p q) k imm
      exact ⟨L, s, e, fun y => by
        have := s.count_le y; rw [List.count_reverse] at this; simp only [flattenNeed, List.count_nil] at this ⊢; omega⟩
    · obtain ⟨L1, s1, e1, c1⟩ := bakeGo_regs p (So.hed k) imm
      obtain ⟨L2, s2, e2, c2⟩ := bakeGo_regs q (So.tel k) (bakeGo p (So.hed k) imm).2
      refine ⟨L2 ++ L1, ?_, ?_, fun y => ?_⟩
      · simp only [flattenNeed, List.reverse_append]; exact s2.append s1
      · simp only [e2, e1, List.append_assoc]
      · have := c1 y; have := c2 y
        have := flattenNeed_consNeed_count (bakeGo p (So.hed k) imm).1 (bakeGo q (So.tel k) (bakeGo p (So.hed k) imm).2).1 y
        simp only [flattenNeed, List.count_append] at *
        omega
  | Need.both r h t, k, imm => by
    have fb : ∀ a b, flattenNeed (Need.both r a b) = [r] ++ (flattenNeed a ++ flattenNeed b) := fun _ _ => rfl
    simp only [bakeGo]
    split
    · obtain ⟨L, s, e⟩ := bakeAll_regs (Need.both r h t) k imm
      exact ⟨L, s, e, fun y => by
        have := s.count_le y; rw [List.count_reverse] at this; simp only [flattenNeed, List.count_nil] at this ⊢; omega⟩
    · obtain ⟨L1, s1, e1, c1⟩ := bakeGo_regs h (So.hed k) imm
      obtain ⟨L2, s2, e2, c2⟩ := bakeGo_regs t (So.tel k) (bakeGo h (So.hed k) imm).2
      have hs : (L2 ++ L1).Sublist (flattenNeed (Need.both r h t)).reverse := by
        simp only [flattenNeed, List.reverse_cons, List.reverse_append]
        exact ((s2.append s1)).trans (List.sublist_append_left _ _)
      have cn := flattenNeed_consNeed_count (bakeGo h (So.hed k) imm).1 (bakeGo t (So.tel k) (bakeGo h (So.hed k) imm).2).1
      split
      · rename_i x z heq
        refine ⟨L2 ++ L1, hs, by simp only [e2, e1, List.append_assoc], fun y => ?_⟩
        have := c1 y; have := c2 y; have := cn y
        rw [heq] at this
        simp only [fb]
        simp only [flattenNeed, List.count_append] at *
        omega
      · refine ⟨L2 ++ L1, hs, by simp only [e2, e1, List.append_assoc], fun y => ?_⟩
        have := c1 y; have := c2 y
        rw [fb]
        simp only [flattenNeed, List.count_append] at *
        omega

/-- **The registers `+bake-need` bakes are registers of the need**, a sublist of the reversed
`+flatten-need` (so distinct when the need's are). -/
theorem bakeNeed_regs (n : Need) (k : Sock) : ((bakeNeed n k).2.map Prod.fst).Sublist (flattenNeed n).reverse := by
  obtain ⟨L, s, e, -⟩ := bakeGo_regs n k []
  simp only [bakeNeed, e, List.map_nil, List.append_nil]
  exact s

/-- **The premise on the `bake` of the final pass that the immediates' definitions read** (track O46):
each baked register is a register of the need; track K1b: so is each register of the residual need
(`+coerce-soft` of a pessimized finish defines those), the two at most as often as the need has it. -/
def BakeRegs (bake : Need → Need × List (Nat × Noun)) : Prop :=
  ∀ n y, ((bake n).2.map Prod.fst).count y + (flattenNeed (bake n).1).count y ≤ (flattenNeed n).count y

/-- **`+bake-need` meets it**, at every sock. -/
theorem bakeRegs_bakeNeed (k : Sock) : BakeRegs (fun n => bakeNeed n k) := fun n y => by
  obtain ⟨L, -, e, c⟩ := bakeGo_regs n k []
  simp only [bakeNeed, e, List.map_nil, List.append_nil]
  exact c y

#check @bakeAll_regs
#check @flattenNeed_consNeed_count
#check @bakeGo_regs
#check @bakeNeed_regs
#check @BakeRegs
#check @bakeRegs_bakeNeed
#print axioms bakeRegs_bakeNeed

end Comp
end SkaModel
end Formalization

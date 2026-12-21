import lemmas.RunS.RunBondSplit
import lemmas.RunS.RunShapeInto

/-!
# The clauses of an entry at a soft label, and (BOND-POS) at `+soft-split` and `+soft-into`
(track RN1, Fable 5.2, thirty-third run, 2026-12-21)

(BOND-POS) (`BondPos` of `RunBondPos.lean`) is the candidate state clause behind `S1Rest.rfree`.  A gate that
puts ops in front of the block of a bond keeps it when the entry at the soft label meets three clauses against
the need `cn` of its callee, `EntR cn node e pre`:

* (ENT-SHAPE), `ShapeE`, which the class of the round has (`ShapeQ` of `RunNext.lean`);
* (ENT-REG), `RegsE`: every register of the entry is a register of the callee's part at the node, or none of
  the callee's;
* (ENT-PATH) with (ENT-OFF), `PathE`: along a prefix that is not 1 the need is pairs whose half beside the way
  has no register of the callee's; nothing, or a `%this` with a register that is none of the callee's, may end
  the way.

`RegsE` and `PathE` are ROWS of the harness H70 (exactly these definitions), not clauses of the class yet.

What is proved here:

1. THE MAKERS OF AN ENTRY AT A SOFT LABEL HAND `EntR` ON: the born entry (`EntR.born`), `+soft-split`
   (`EntR.split`, `softSplit_entR`), `+soft-from` (`EntR.from`, `EntR.grow`, `entR_from`), `+soft-into`
   (`IntoN.wayEntR`, `IntoN.sibEntR`, `softInto_entR`).
2. THE RULES OF THE CLASS AS LEMMAS: `EntQ` (the clauses of one entry of a state), the transfer `EntTr`, and
   `EntQ.blk`, `EntQ.mono`, `EntQ.tr`, `EntQ.grow`; the makers meet `EntTr` (`softSplit_entTr`,
   `softInto_entTr`, `entTr_from`).  `EntClass0` itself is not changed: its files are upstream of this one.
3. (BOND-POS) ACROSS THE TWO GATES, FROM `EntR` ALONE: `softSplit_bondPos_entR` and `softInto_bondPos`, the
   second by `IntoN.opTopsP` (the ops of `+into-need` name only tops of the callee's need under the node of the
   label, of which no node of a piece is a strict ancestor) and the generic gate step `BondPos.gate`.

Used by no law yet: the clauses are not in the class and (BOND-POS) is not in the frame of (OWN) (section 4.89
of the report says what is left).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- (ENT-SHAPE) at the prefix 1 and a node that is not 0 is `ShapeAt`. -/
theorem ShapeE.at_one {cn : Need} {node : Nat} {e : Need} (hn : node ≠ 0) (hs : ShapeE cn node e 1) :
    ShapeAt cn 1 node e := by
  cases e with
  | pair h t =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact absurd h0 hn
    · omega
    · exact h1
    · exact absurd rfl h1
  | both r h t =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact absurd h0 hn
    · omega
    · exact h1
    · exact absurd rfl h1
  | none =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | h1
    · exact absurd h0 hn
    · omega
    · exact h1
  | this r =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact absurd h0 hn
    · omega
    · exact h1
    · exact absurd rfl h1
  | lax g r h t =>
    rw [ShapeE] at hs
    rcases hs with h0 | h0 | ⟨_, h1⟩ | ⟨h1, _⟩
    · exact absurd h0 hn
    · omega
    · exact h1
    · exact absurd rfl h1

/-- The register at the top of the need that `+must` gives is new or the register at the top of the need. -/
theorem MustN.topReg {N : Nat} {h nh : Need} {hr y : Nat} (M : MustN N h hr nh) (ht : TopReg nh y) :
    N ≤ y ∨ TopReg h y := by
  cases M with
  | both r a b => exact Or.inr ht
  | this r => exact Or.inr ht
  | pair p q r hr =>
    rcases ht with he | ⟨_, _, he⟩
    · cases he
    · cases he; exact Or.inl hr
  | none r hr =>
    rcases ht with he | ⟨_, _, he⟩
    · cases he; exact Or.inl hr
    · cases he

/-- **(ENT-DECOR) at the halves of `+split-need`**: the register at the top of a half of a need of (ENT-SHAPE)
at a node is the register at the top of the callee's need at the child, or a new register. -/
theorem SplitN.decor {cn : Need} {node N : Nat} {e nh nt : Need} {K : List Pole} (hs : ShapeAt cn 1 node e)
    (S : SplitN N e nh nt K) (hN : ∀ r ∈ flattenNeed cn, r < N) :
    (∀ y, TopReg nh y → TopAt cn 1 (2 * node) y ∨ y ∉ flattenNeed cn) ∧
    (∀ y, TopReg nt y → TopAt cn 1 (2 * node + 1) y ∨ y ∉ flattenNeed cn) := by
  have hnew : ∀ y, N ≤ y → y ∉ flattenNeed cn := fun y hy hin => by have := hN y hin; omega
  cases S with
  | pair p q =>
    have key := ShapeAt.topAt_half cn 1 node 0 nh nt (Nat.le_refl 1)
      (ShapeAt.root cn 1 node _ _ hs (Or.inr (Or.inr ⟨nh, nt, 0, rfl, rfl⟩)))
    exact ⟨fun y hy => Or.inl (key.1 y hy), fun y hy => Or.inl (key.2 y hy)⟩
  | none =>
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> (rcases hy with he | ⟨_, _, he⟩ <;> cases he)
  | this r h t hh ht hne =>
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases hy with he | ⟨_, _, he⟩
      · cases he; exact Or.inr (hnew _ hh)
      · cases he
    · rcases hy with he | ⟨_, _, he⟩
      · cases he; exact Or.inr (hnew _ ht)
      · cases he
  | both r h t hr tr nh nt M1 M2 =>
    have key := ShapeAt.topAt_half cn 1 node r h t (Nat.le_refl 1) hs
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases M1.topReg hy with h1 | h1
      · exact Or.inr (hnew y h1)
      · exact Or.inl (key.1 y h1)
    · rcases M2.topReg hy with h1 | h1
      · exact Or.inr (hnew y h1)
      · exact Or.inl (key.2 y h1)

/-- At a prefix that is not 1 a half keeps the node or goes to the node 0. -/
theorem descend_path {node pre : Nat} (hn : node ≠ 0) (h1 : pre ≠ 1) (i : Nat) :
    (descend (node, pre) i).1 = 0 ∨ (descend (node, pre) i).1 = node := by
  unfold descend softHalves
  by_cases h0 : pre = 0
  · by_cases hi : i = 0 <;> simp [hn, h0, hi]
  · by_cases hc : cap pre = 2 <;> by_cases hi : i = 0 <;> simp [hn, h1, h0, hc, hi]

/-- **`+split-need` hands (ENT-REG) on to both halves**, at the parts that `+soft-split` names them at.  `hP` is
(ENT-PATH) with (ENT-OFF) at the entry: at a prefix that is not 1 the need is a pair whose half beside the way
has no register of the callee's need, nothing, or a `%this` whose register is none of the callee's. -/
theorem RegsE.split {cn : Need} {node : Nat} {e nh nt : Need} {pre N : Nat} {K : List Pole}
    (hR : RegsE cn node e) (hS : ShapeE cn node e pre) (S : SplitN N e nh nt K)
    (hN : ∀ r ∈ flattenNeed cn, r < N)
    (hreg : ∀ r ∈ flattenNeed nh ++ flattenNeed nt, r ∈ flattenNeed e ∨ N ≤ r)
    (hP : node ≠ 0 → pre ≠ 1 →
      (∃ a b, e = Need.pair a b ∧
        ((descend (node, pre) 0).1 = 0 → ∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧
        ((descend (node, pre) 1).1 = 0 → ∀ y ∈ flattenNeed b, y ∉ flattenNeed cn)) ∨
      e = Need.none ∨ ∃ r, e = Need.this r ∧ r ∉ flattenNeed cn) :
    RegsE cn (descend (node, pre) 0).1 nh ∧ RegsE cn (descend (node, pre) 1).1 nt := by
  obtain ⟨S0, S1⟩ := ShapeE.split hS S
  have hnew : ∀ y, N ≤ y → y ∉ flattenNeed cn := fun y hy hin => by have := hN y hin; omega
  by_cases hn : node = 0
  · subst hn
    have h0 : ∀ y ∈ flattenNeed nh ++ flattenNeed nt, y ∉ flattenNeed cn := by
      intro y hy
      rcases hreg y hy with h | h
      · rcases hR y h with hr | hno
        · have := RegAt.ge cn 1 0 y hr; omega
        · exact hno
      · exact hnew y h
    exact ⟨fun y hy => Or.inr (h0 y (List.mem_append_left _ hy)),
      fun y hy => Or.inr (h0 y (List.mem_append_right _ hy))⟩
  by_cases h1 : pre = 1
  · subst h1
    obtain ⟨d0, d1⟩ := descend_one' hn
    rw [d0] at S0 ⊢; rw [d1] at S1 ⊢
    obtain ⟨c0, c1⟩ := SplitN.decor (ShapeE.at_one hn hS) S hN
    exact ⟨ShapeAt.regsE (ShapeE.at_one (by omega) S0) c0, ShapeAt.regsE (ShapeE.at_one (by omega) S1) c1⟩
  · have hoff : ((descend (node, pre) 0).1 = 0 → ∀ y ∈ flattenNeed nh, y ∈ flattenNeed e → y ∉ flattenNeed cn) ∧
        ((descend (node, pre) 1).1 = 0 → ∀ y ∈ flattenNeed nt, y ∈ flattenNeed e → y ∉ flattenNeed cn) := by
      rcases hP hn h1 with ⟨a, b, rfl, ha, hb⟩ | rfl | ⟨r, rfl, hr⟩
      · cases S; exact ⟨fun h y hy _ => ha h y hy, fun h y hy _ => hb h y hy⟩
      · refine ⟨fun _ y _ hy => ?_, fun _ y _ hy => ?_⟩ <;> simp [flattenNeed] at hy
      · refine ⟨fun _ y _ hy => ?_, fun _ y _ hy => ?_⟩ <;>
          (have hyr : y = r := by simpa [flattenNeed] using hy) <;> (subst hyr; exact hr)
    have key : ∀ (i : Nat) (x : Need), (∀ y ∈ flattenNeed x, y ∈ flattenNeed e ∨ N ≤ y) →
        ((descend (node, pre) i).1 = 0 → ∀ y ∈ flattenNeed x, y ∈ flattenNeed e → y ∉ flattenNeed cn) →
        RegsE cn (descend (node, pre) i).1 x := by
      intro i x hx ho y hy
      rcases descend_path hn h1 i with h0 | hs
      · rcases hx y hy with h | h
        · exact Or.inr (ho h0 y hy h)
        · exact Or.inr (hnew y h)
      · rw [hs]
        rcases hx y hy with h | h
        · exact hR y h
        · exact Or.inr (hnew y h)
    exact ⟨key 0 nh (fun y hy => hreg y (List.mem_append_left _ hy)) hoff.1,
      key 1 nt (fun y hy => hreg y (List.mem_append_right _ hy)) hoff.2⟩

/-- **The pieces of `+soft-split`** (Hoon line 5356) are of (ENT-REG) at their labels, when the entry is of
(ENT-REG), (ENT-SHAPE) and (ENT-PATH) with (ENT-OFF) at its label, for a need `cn` whose registers are old. -/
theorem softSplit_regsE {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (cn : Need) (hcn : ∀ r ∈ flattenNeed cn, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → RegsE cn p.node e.sure.ned → ShapeE cn p.node e.sure.ned p.pre →
      (p.node ≠ 0 → p.pre ≠ 1 →
        (∃ a b, e.sure.ned = Need.pair a b ∧
          ((descend (p.node, p.pre) 0).1 = 0 → ∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧
          ((descend (p.node, p.pre) 1).1 = 0 → ∀ y ∈ flattenNeed b, y ∉ flattenNeed cn)) ∨
        e.sure.ned = Need.none ∨ ∃ r, e.sure.ned = Need.this r ∧ r ∉ flattenNeed cn) →
      ∀ b ∈ bh ++ bt, ∀ q, HoonMap.get s'.sofp b.o = some q → RegsE cn q.node b.sure.ned := by
  obtain ⟨p1, sh, st, g1, K, hg, _, _, ⟨s3, e3, e4⟩, S, _, _, hrg, _⟩ := softSplit_gate h hd hnl hnd hreg
  intro p hp hR hS hP b hb q hq
  rw [hg] at hp; cases hp
  obtain ⟨_, _, _, _, c3⟩ := mkPiece_st e3
  obtain ⟨_, _, _, f4, c4⟩ := mkPiece_st e4
  obtain ⟨S0, S1⟩ := RegsE.split hR hS S hcn (fun r hr => (hrg r hr).2) hP
  rcases List.mem_append.1 hb with hb | hb
  · rcases c3 with ⟨ea, _⟩ | ⟨ea, eb, ec⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb
      have hbe := List.mem_singleton.1 hb
      subst hbe
      have h4 := f4 g1.bo (by rw [eb]; show g1.bo ≠ g1.bo + 1; omega)
      have hq' : HoonMap.get s'.sofp g1.bo = some q := hq
      rw [h4] at hq'
      have ec' : HoonMap.get s3.sofp g1.bo = some ⟨p1.o, (descend (p1.node, p1.pre) 0).1,
          (descend (p1.node, p1.pre) 0).2⟩ := ec
      rw [ec'] at hq'; cases hq'
      exact S0
  · rcases c4 with ⟨ea, _⟩ | ⟨ea, eb, ec⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb
      have hbe := List.mem_singleton.1 hb
      subst hbe
      have hq' : HoonMap.get s'.sofp s3.g.bo = some q := hq
      rw [ec] at hq'; cases hq'
      exact S1

/-! ## (ENT-PATH) with (ENT-OFF) as a clause, and the three clauses together -/

/-- **(ENT-PATH) with (ENT-OFF)**: `PathE cn e pre`.  Along a prefix that is not 1 the need of the entry is
pairs whose half beside the way has no register of the callee's need `cn`; nothing or a `%this` whose register
is none of the callee's may end the way.  (The rows `uGEntPath` / `uNEntPath` of H67 say more: the half beside
the way is `%none`.  At a prefix 0, which no row is known to meet, both halves are asked to be free.) -/
def PathE (cn : Need) : Need → Nat → Prop
  | Need.pair a b, pre => pre = 1 ∨
      (pre = 0 ∧ (∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧ ∀ y ∈ flattenNeed b, y ∉ flattenNeed cn) ∨
      (pre ≠ 0 ∧ pre ≠ 1 ∧
        ((cap pre = 2 ∧ (∀ y ∈ flattenNeed b, y ∉ flattenNeed cn) ∧ PathE cn a (mas pre)) ∨
         (cap pre ≠ 2 ∧ (∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧ PathE cn b (mas pre))))
  | Need.none, _ => True
  | Need.this r, pre => pre = 1 ∨ r ∉ flattenNeed cn
  | Need.both _ _ _, pre => pre = 1
  | Need.lax _ _ _ _, pre => pre = 1

theorem PathE.one (cn e : Need) : PathE cn e 1 := by
  cases e <;> simp [PathE]

/-- At a prefix that is neither 0 nor 1 the half on the way keeps the node with the rest of the prefix, and the
half beside the way goes to the node 0. -/
theorem descend_way {node pre : Nat} (hn : node ≠ 0) (h1 : pre ≠ 1) (h0 : pre ≠ 0) :
    (cap pre = 2 → descend (node, pre) 0 = (node, mas pre) ∧ descend (node, pre) 1 = (0, 1)) ∧
    (cap pre ≠ 2 → descend (node, pre) 0 = (0, 1) ∧ descend (node, pre) 1 = (node, mas pre)) := by
  unfold descend softHalves
  refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> simp [hn, h1, h0, hc]

/-- (ENT-PATH) with (ENT-OFF) in the form that `RegsE.split` and `softSplit_bondPos'` ask. -/
theorem PathE.off {cn e : Need} {pre node : Nat} (hP : PathE cn e pre) (hn : node ≠ 0) (h1 : pre ≠ 1) :
    (∃ a b, e = Need.pair a b ∧
      ((descend (node, pre) 0).1 = 0 → ∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧
      ((descend (node, pre) 1).1 = 0 → ∀ y ∈ flattenNeed b, y ∉ flattenNeed cn)) ∨
    e = Need.none ∨ ∃ r, e = Need.this r ∧ r ∉ flattenNeed cn := by
  cases e with
  | pair a b =>
    rw [PathE] at hP
    rcases hP with hp | ⟨hp, ha, hb⟩ | ⟨h0, _, ⟨hc, hb, _⟩ | ⟨hc, ha, _⟩⟩
    · exact absurd hp h1
    · exact Or.inl ⟨a, b, rfl, fun _ => ha, fun _ => hb⟩
    · refine Or.inl ⟨a, b, rfl, fun hd => ?_, fun _ => hb⟩
      rw [((descend_way hn h1 h0).1 hc).1] at hd; exact absurd hd hn
    · refine Or.inl ⟨a, b, rfl, fun _ => ha, fun hd => ?_⟩
      rw [((descend_way hn h1 h0).2 hc).2] at hd; exact absurd hd hn
  | none => exact Or.inr (Or.inl rfl)
  | this r =>
    rw [PathE] at hP
    rcases hP with hp | hp
    · exact absurd hp h1
    · exact Or.inr (Or.inr ⟨r, rfl, hp⟩)
  | both r h t => rw [PathE] at hP; exact absurd hP h1
  | lax g r h t => rw [PathE] at hP; exact absurd hP h1

/-- **`+split-need` hands (ENT-PATH) with (ENT-OFF) on to both halves**, at the parts that `+soft-split` names
them at. -/
theorem PathE.split {cn : Need} {node : Nat} {e nh nt : Need} {pre N : Nat} {K : List Pole}
    (hP : PathE cn e pre) (S : SplitN N e nh nt K) (hN : ∀ r ∈ flattenNeed cn, r < N) :
    PathE cn nh (descend (node, pre) 0).2 ∧ PathE cn nt (descend (node, pre) 1).2 := by
  have hnew : ∀ y, N ≤ y → y ∉ flattenNeed cn := fun y hy hin => by have := hN y hin; omega
  by_cases hn : node = 0
  · subst hn; rw [descend_zero, descend_zero]; exact ⟨PathE.one _ _, PathE.one _ _⟩
  by_cases h1 : pre = 1
  · subst h1
    obtain ⟨d0, d1⟩ := descend_one' hn
    rw [d0, d1]; exact ⟨PathE.one _ _, PathE.one _ _⟩
  by_cases h0 : pre = 0
  · subst h0; rw [descend_pre0 hn, descend_pre0 hn]; exact ⟨PathE.one _ _, PathE.one _ _⟩
  obtain ⟨w2, w3⟩ := descend_way hn h1 h0
  cases S with
  | pair _ _ =>
    rw [PathE] at hP
    rcases hP with hp | ⟨hp, _⟩ | ⟨_, _, ⟨hc, _, hp⟩ | ⟨hc, _, hp⟩⟩
    · exact absurd hp h1
    · exact absurd hp h0
    · rw [(w2 hc).1, (w2 hc).2]; exact ⟨hp, PathE.one _ _⟩
    · rw [(w3 hc).1, (w3 hc).2]; exact ⟨PathE.one _ _, hp⟩
  | none => exact ⟨by simp [PathE], by simp [PathE]⟩
  | this r h t hh ht hne =>
    exact ⟨by rw [PathE]; exact Or.inr (hnew _ hh), by rw [PathE]; exact Or.inr (hnew _ ht)⟩
  | both r h t hr tr nh nt M1 M2 => rw [PathE] at hP; exact absurd hP h1

/-- **The clauses of an entry at a soft label against the need of its callee**: (ENT-SHAPE), which the class of
the round has (`ShapeQ`), (ENT-REG) and (ENT-PATH) with (ENT-OFF), which are rows of the harness. -/
structure EntR (cn : Need) (node : Nat) (e : Need) (pre : Nat) : Prop where
  shape : ShapeE cn node e pre
  regs : RegsE cn node e
  path : PathE cn e pre

/-- **`+split-need` hands the three clauses on to both halves.** -/
theorem EntR.split {cn : Need} {node : Nat} {e nh nt : Need} {pre N : Nat} {K : List Pole}
    (hE : EntR cn node e pre) (S : SplitN N e nh nt K) (hN : ∀ r ∈ flattenNeed cn, r < N)
    (hreg : ∀ r ∈ flattenNeed nh ++ flattenNeed nt, r ∈ flattenNeed e ∨ N ≤ r) :
    EntR cn (descend (node, pre) 0).1 nh (descend (node, pre) 0).2 ∧
    EntR cn (descend (node, pre) 1).1 nt (descend (node, pre) 1).2 := by
  obtain ⟨s0, s1⟩ := ShapeE.split hE.shape S
  obtain ⟨r0, r1⟩ := RegsE.split hE.regs hE.shape S hN hreg (fun hn h1 => hE.path.off hn h1)
  obtain ⟨p0, p1⟩ := PathE.split (node := node) hE.path S hN
  exact ⟨⟨s0, r0, p0⟩, ⟨s1, r1, p1⟩⟩

/-- **The pieces of `+soft-split`** (Hoon line 5356) meet the three clauses at their labels when the entry does
at its label, for a need `cn` whose registers are old. -/
theorem softSplit_entR {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (cn : Need) (hcn : ∀ r ∈ flattenNeed cn, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → EntR cn p.node e.sure.ned p.pre →
      ∀ b ∈ bh ++ bt, ∀ q, HoonMap.get s'.sofp b.o = some q → EntR cn q.node b.sure.ned q.pre := by
  obtain ⟨p1, sh, st, g1, K, hg, _, _, ⟨s3, e3, e4⟩, S, _, _, hrg, _⟩ := softSplit_gate h hd hnl hnd hreg
  intro p hp hE b hb q hq
  rw [hg] at hp; cases hp
  obtain ⟨_, _, _, _, c3⟩ := mkPiece_st e3
  obtain ⟨_, _, _, f4, c4⟩ := mkPiece_st e4
  obtain ⟨S0, S1⟩ := EntR.split hE S hcn (fun r hr => (hrg r hr).2)
  rcases List.mem_append.1 hb with hb | hb
  · rcases c3 with ⟨ea, _⟩ | ⟨ea, eb, ec⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb
      have hbe := List.mem_singleton.1 hb
      subst hbe
      have h4 := f4 g1.bo (by rw [eb]; show g1.bo ≠ g1.bo + 1; omega)
      have hq' : HoonMap.get s'.sofp g1.bo = some q := hq
      rw [h4] at hq'
      have ec' : HoonMap.get s3.sofp g1.bo = some ⟨p1.o, (descend (p1.node, p1.pre) 0).1,
          (descend (p1.node, p1.pre) 0).2⟩ := ec
      rw [ec'] at hq'; cases hq'
      exact S0
  · rcases c4 with ⟨ea, _⟩ | ⟨ea, eb, ec⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb
      have hbe := List.mem_singleton.1 hb
      subst hbe
      have hq' : HoonMap.get s'.sofp s3.g.bo = some q := hq
      rw [ec] at hq'; cases hq'
      exact S1

/-- **(BOND-POS) is kept by `+soft-split` when the entry meets the three clauses** against the need of its
callee. -/
theorem softSplit_bondPos_entR {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hB : BondPos s) (hR : ReqN s)
    (hE : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      EntR c.ned p.node e.sure.ned p.pre) : BondPos s' := by
  refine softSplit_bondPos' h hok hnl hnd hreg hB hR (fun p c hp hc => ?_)
  obtain ⟨hs, hr, hp'⟩ := hE p c hp hc
  refine ⟨hr, fun hn h1 => ?_, fun hn h1 => ?_⟩
  · rcases hp'.off hn h1 with ⟨a, b, he, _⟩ | he | he
    · exact Or.inl ⟨a, b, he⟩
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  · rw [h1] at hs; exact ShapeE.at_one hn hs

/-- A register of a need is a register of its part at its own node. -/
theorem RegAt.self (n : Need) (a y : Nat) (hy : y ∈ flattenNeed n) : RegAt n a a y := by
  cases n with
  | pair h t => rw [RegAt]; exact Or.inl ⟨rfl, hy⟩
  | both r h t => rw [RegAt]; exact Or.inl ⟨rfl, hy⟩
  | this r =>
    rw [RegAt]
    exact ⟨rfl, by simpa [flattenNeed] using hy⟩
  | none => simp [flattenNeed] at hy
  | lax g r h t => rw [RegAt]; exact ⟨rfl, hy⟩

/-- **The born entry meets the three clauses**: the callee's need itself, at the node 1 and the prefix 1. -/
theorem EntR.born (cn : Need) : EntR cn 1 cn 1 :=
  ⟨ShapeE.of_at (ShapeAt.self cn 1), fun y hy => Or.inl (RegAt.self cn 1 y hy), PathE.one cn cn⟩

/-! ## `+soft-from`: the need of the noun that holds the noun at an axis -/

/-- At a prefix 0 (ENT-PATH) with (ENT-OFF) says that no register of the entry is a register of the callee's
need. -/
theorem PathE.zero_off {cn e : Need} (hP : PathE cn e 0) : ∀ y ∈ flattenNeed e, y ∉ flattenNeed cn := by
  cases e with
  | pair a b =>
    rw [PathE] at hP
    rcases hP with h | ⟨_, ha, hb⟩ | ⟨h, _⟩
    · omega
    · intro y hy
      rcases List.mem_append.1 (show y ∈ flattenNeed a ++ flattenNeed b from hy) with h | h
      · exact ha y h
      · exact hb y h
    · exact absurd rfl h
  | none => intro y hy; simp [flattenNeed] at hy
  | this r =>
    rw [PathE] at hP
    rcases hP with h | h
    · omega
    · intro y hy
      have hyr : y = r := by simpa [flattenNeed] using hy
      subst hyr; exact h
  | both r h t => rw [PathE] at hP; omega
  | lax g r h t => rw [PathE] at hP; omega

/-- **(ENT-PATH) with (ENT-OFF) of the need of the noun that holds the noun at `ax`** (`+from-sure`,
`+need-from`), at the prefix grown by `ax`: the new pairs have `%none` beside the way. -/
theorem PathE.from {cn e : Need} {pre : Nat} (hpre : 1 ≤ pre) (hP : PathE cn e pre) :
    ∀ (ax : Nat), 1 ≤ ax → PathE cn (fromPath e ax) (Hoon.pegF ax pre) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ha
    by_cases h1 : ax = 1
    · subst h1
      rw [zfromPath_one, zpeg_left pre hpre]; exact hP
    · have h2 : 2 ≤ ax := by omega
      obtain ⟨c1, c2⟩ := capmas_zpeg ax h2 pre hpre
      have hge := zpeg_ge ax pre hpre
      have IH := ih (mas ax) (mas_lt ax h2) (mas_pos ax h2)
      have hno : ∀ y ∈ flattenNeed Need.none, y ∉ flattenNeed cn := fun y hy => by simp [flattenNeed] at hy
      rw [zfromPath_step e h2]
      by_cases hc : cap ax = 2
      · rw [if_pos hc, PathE]
        exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨by rw [c1]; exact hc, hno, by rw [c2]; exact IH⟩⟩)
      · rw [if_neg hc, PathE]
        exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr ⟨by rw [c1]; exact hc, hno, by rw [c2]; exact IH⟩⟩)

/-- (ENT-REG) of the need of the noun that holds the noun at `ax`: it has the same registers. -/
theorem RegsE.from {cn : Need} {node : Nat} {e : Need} (hR : RegsE cn node e) (ax : Nat) (ha : 1 ≤ ax) :
    RegsE cn node (fromPath e ax) := by
  intro y hy
  rw [flatten_fromPath e ax ha] at hy
  exact hR y hy

/-- The three clauses of the need of the noun that holds the noun at `ax`, at the prefix grown by `ax`. -/
theorem EntR.from {cn : Need} {node : Nat} {e : Need} {pre : Nat} (hpre : 1 ≤ pre) (hE : EntR cn node e pre)
    (ax : Nat) (ha : 1 ≤ ax) : EntR cn node (fromPath e ax) (Hoon.pegF ax pre) :=
  ⟨ShapeE.from hpre hE.shape ax ha, RegsE.from hE.regs ax ha, PathE.from hpre hE.path ax ha⟩

/-- **`+soft-from` hands the three clauses on**: the need that `+from-sure` gives, at the label whose prefix is
grown by the axis (`fromPart`), meets `EntR` against every callee's need that the need of the entry does. -/
theorem entR_from {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur')
    (p : SoftPart) (cn : Need) (hE : EntR cn p.node sur.ned p.pre) :
    EntR cn (fromPart ax p).node sur'.ned (fromPart ax p).pre := by
  have hsh : ShapeE cn (fromPart ax p).node sur'.ned (fromPart ax p).pre := shapeTr_from hax h p cn hE.shape
  refine ⟨hsh, ?_, ?_⟩
  · show RegsE cn p.node sur'.ned
    rcases fromSure_cases hax h with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · rw [h2]; intro y hy; simp [flattenNeed] at hy
    · rw [h2]; exact RegsE.from hE.regs ax (by omega)
  · show PathE cn sur'.ned (if p.node = 0 then 1 else Hoon.pegF ax p.pre)
    rcases fromSure_cases hax h with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · rw [h2]; simp [PathE]
    · rw [h2]
      by_cases hn : p.node = 0
      · rw [if_pos hn]; exact PathE.one _ _
      rw [if_neg hn]
      by_cases h0 : p.pre = 0
      · have hp0 : PathE cn sur.ned 0 := by rw [← h0]; exact hE.path
        have hoff := PathE.zero_off hp0
        rw [h0, zpeg_zero, zfromPath_step _ hax]
        have hfl := flatten_fromPath sur.ned (mas ax) (mas_pos ax hax)
        have hno : ∀ y ∈ flattenNeed Need.none, y ∉ flattenNeed cn := fun y hy => by simp [flattenNeed] at hy
        have hof : ∀ y ∈ flattenNeed (fromPath sur.ned (mas ax)), y ∉ flattenNeed cn := by
          intro y hy
          rw [hfl] at hy
          exact hoff y hy
        by_cases hc : cap ax = 2
        · rw [if_pos hc, PathE]; exact Or.inr (Or.inl ⟨rfl, hof, hno⟩)
        · rw [if_neg hc, PathE]; exact Or.inr (Or.inl ⟨rfl, hno, hof⟩)
      · exact PathE.from (by omega) hE.path ax (by omega)

/-! ## `+soft-into`: the new part and the siblings of the way -/

theorem PathE.from0 {cn e : Need} (hP : PathE cn e 0) (ax : Nat) (hax : 2 ≤ ax) : PathE cn (fromPath e ax) 0 := by
  have hoff := PathE.zero_off hP
  rw [zfromPath_step _ hax]
  have hfl := flatten_fromPath e (mas ax) (mas_pos ax hax)
  have hno : ∀ y ∈ flattenNeed Need.none, y ∉ flattenNeed cn := fun y hy => by simp [flattenNeed] at hy
  have hof : ∀ y ∈ flattenNeed (fromPath e (mas ax)), y ∉ flattenNeed cn := by
    intro y hy
    rw [hfl] at hy
    exact hoff y hy
  by_cases hc : cap ax = 2
  · rw [if_pos hc, PathE]; exact Or.inr (Or.inl ⟨rfl, hof, hno⟩)
  · rw [if_neg hc, PathE]; exact Or.inr (Or.inl ⟨rfl, hno, hof⟩)

/-- The three clauses of the need of the noun that holds the noun at `ax`, at the place that `+soft-from` and
`+soft-make` give: the node kept, the prefix grown by `ax` (1 at the node 0). -/
theorem EntR.grow {cn : Need} {node : Nat} {e : Need} {pre : Nat} (hE : EntR cn node e pre) (ax : Nat)
    (hax : 2 ≤ ax) : EntR cn node (fromPath e ax) (if node = 0 then 1 else Hoon.pegF ax pre) := by
  by_cases hn : node = 0
  · subst hn
    rw [if_pos rfl]
    exact ⟨ShapeE.zero _ _ _, RegsE.from hE.regs ax (by omega), PathE.one _ _⟩
  rw [if_neg hn]
  by_cases h0 : pre = 0
  · subst h0
    rw [zpeg_zero]
    exact ⟨ShapeE.pre0 _ _ _, RegsE.from hE.regs ax (by omega), PathE.from0 hE.path ax hax⟩
  · exact EntR.from (by omega) hE ax (by omega)

theorem EntR.none0 (cn : Need) (pre : Nat) : EntR cn 0 Need.none pre :=
  ⟨ShapeE.zero _ _ _, fun y hy => by simp [flattenNeed] at hy, by simp [PathE]⟩

/-- **The need of the new part of `+soft-into` meets the three clauses at the place down the way.** -/
theorem IntoN.wayEntR {cn : Need} : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (∀ r ∈ flattenNeed cn, r < N) → ∀ np : Nat × Nat, EntR cn np.1 ned np.2 →
    EntR cn (wayPl np sibs).1 nd (wayPl np sibs).2 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro _ np hs; unfold wayPl; exact hs
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hcn np hs
    obtain ⟨S0, S1⟩ := EntR.split (node := np.1) (pre := np.2) hs S hcn (fun r hr => (hregs r hr).2)
    rw [wayPl]
    apply ih (fun r hr => by have := hcn r hr; omega)
    cases h
    · exact S1
    · exact S0

/-- **The pieces of the siblings of the way meet the three clauses**: the need of a sibling at its half of the
place (`EntR.split`), then asked of the whole edited noun at the prefix grown by its axis (`EntR.grow`). -/
theorem IntoN.sibEntR {cn : Need} {p : SoftPart} :
    ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (∀ r ∈ flattenNeed cn, r < N) →
    ∀ (s : Nat) (np : Nat × Nat) (L : PieceL), 1 ≤ s → Jp p.node p.pre s np →
    SibL p s sibs L → EntR cn np.1 ned np.2 →
    ∀ x ∈ L, sureEmpty x.2.1 = false → EntR cn x.1.1 x.2.1.ned x.1.2 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 =>
    intro _ s np L _ _ hL _ x hx
    cases hL
    cases hx
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hcn s np L hs hJ hL hsh x hx he
    obtain ⟨S0, S1⟩ := EntR.split (node := np.1) (pre := np.2) hsh S hcn (fun r hr => (hregs r hr).2)
    cases hL with
    | cons _ _ _ _ L' pl b hpl hrest =>
      rcases List.mem_cons.1 hx with rfl | hx
      · have hoff : (if h then nt else nh) ≠ Need.none := by
          intro e0
          have he' : sureEmpty (⟨if (if h then nt else nh) = Need.none then Need.none
              else fromPath (if h then nt else nh) (2 * s + (if h then 1 else 0)), HoonSet.empty⟩ : Sure LS) =
              false := he
          rw [if_pos e0, sureEmpty_none] at he'
          cases he'
        obtain ⟨node, pre, hr, epl⟩ := hpl hoff
        show EntR cn pl.1 (if (if h then nt else nh) = Need.none then Need.none
          else fromPath (if h then nt else nh) (2 * s + (if h then 1 else 0))) pl.2
        rw [if_neg hoff, epl]
        show EntR cn node _ (if node = 0 then 1 else Hoon.pegF (2 * s + (if h then 1 else 0)) pre)
        have hd := hJ (if h then 1 else 0) (by cases h <;> decide) (node, pre) hr
        have hoffS : EntR cn node (if h then nt else nh) pre := by
          cases h
          · have e1 : (node, pre) = descend np 0 := hd
            have a1 : node = (descend np 0).1 := congrArg Prod.fst e1
            have a2 : pre = (descend np 0).2 := congrArg Prod.snd e1
            show EntR cn node nh pre
            rw [a1, a2]; exact S0
          · have e1 : (node, pre) = descend np 1 := hd
            have a1 : node = (descend np 1).1 := congrArg Prod.fst e1
            have a2 : pre = (descend np 1).2 := congrArg Prod.snd e1
            show EntR cn node nt pre
            rw [a1, a2]; exact S1
        exact EntR.grow hoffS _ (by cases h <;> simp <;> omega)
      · refine ih (fun r hr => by have := hcn r hr; omega) (2 * s + (if h then 0 else 1))
          (descend np (if h then 0 else 1)) L' (by omega)
          (Jp.step hJ hs (by cases h <;> decide)) hrest ?_ x hx he
        cases h
        · exact S1
        · exact S0

set_option maxHeartbeats 800000 in
/-- **The pieces of `+soft-into`** (Hoon line 5368) meet the three clauses at their labels when the entry does
at its label, for a need `cn` whose registers are old. -/
theorem softInto_entR {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (cn : Need) (hcn : ∀ r ∈ flattenNeed cn, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → EntR cn p.node e.sure.ned p.pre →
      ∀ b ∈ bd ++ out, ∀ q, HoonMap.get s'.sofp b.o = some q → EntR cn q.node b.sure.ned q.pre := by
  obtain ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, hg, hl, hs, e3, hdd, e4, hdl, hloop⟩ := softInto_eq h
  unfold intoSure at hs
  cases hk : intoLok axe e.sure.lok with
  | none => rw [hk] at hs; cases hs
  | some ll =>
    obtain ⟨ld, lr⟩ := ll
    rw [hk] at hs
    simp only [Option.bind_some] at hs
    cases hn : intoNeed axe e.sure.ned p.o s.g with
    | none => rw [hn] at hs; cases hs
    | some rr =>
      obtain ⟨⟨nd, nr⟩, g2⟩ := rr
      rw [hn] at hs
      simp only [Option.map_some] at hs
      cases hs
      obtain ⟨ha, sibs, K, I, enr, hprep⟩ := intoNeed_spec hn hok.nodrop hnl hnd hreg
      have hloop' : softIntoLoop p e.way bd' (rollSibs sibs) 1 axe bl sl = some ((bd, out), s') := by
        rw [← enr]; exact hloop
      obtain ⟨L, eres, mL, sL⟩ := softIntoLoop_spec p e.way bd' I 1 bl sl s' (bd, out) (Nat.le_refl 1) hloop'
      cases eres
      have hbo1 : g1.bo = s.g.bo := by rw [hprep.rest]
      have hlabB : ∀ l q, HoonMap.get (HoonMap.del s.sofp e.o) l = some q → l < g1.bo := by
        intro l q hq
        rw [HoonMap.get_del] at hq
        by_cases hl' : l = e.o
        · rw [if_pos hl'] at hq; cases hq
        · rw [if_neg hl'] at hq; rw [hbo1]; exact (hok.soft.lab l q hq).1
      have hmk : Mk p.o e.way ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩
          ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L) s' :=
        Mk.cons e3 (Mk.cons e4 mL)
      obtain ⟨_, _, _, _, _, hP, _⟩ := hmk.st hlabB
      have hNE := hmk.nonempty
      intro p0 hp0 hE b hb q hq
      rw [hg] at hp0; cases hp0
      -- a piece with an entry: the entry is at the label of the piece, with the need of the piece
      have key : ∀ x ∈ ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L), b ∈ x.2.2 →
          (sureEmpty x.2.1 = false → EntR cn x.1.1 x.2.1.ned x.1.2) →
          EntR cn q.node b.sure.ned q.pre := by
        intro x hx hbx hX
        have hX' := hX (hNE x hx b hbx)
        rcases hP x hx with ⟨e0, _⟩ | ⟨l, e1, _, _, hl1⟩
        · rw [e0] at hbx; cases hbx
        · rw [e1] at hbx
          have hbe := List.mem_singleton.1 hbx
          subst hbe
          have hq' : HoonMap.get s'.sofp l = some q := hq
          rw [hl1] at hq'
          cases hq'
          exact hX'
      rcases List.mem_append.1 hb with hb | hb
      · -- the new part
        refine key _ List.mem_cons_self hb (fun he => ?_)
        obtain ⟨node, pre, hr, edd⟩ := hdd he
        show EntR cn dd.1 nd dd.2
        rw [edd]
        show EntR cn node nd (if node = 0 then 1 else Hoon.pegF 1 pre)
        have W : EntR cn node nd pre := by
          by_cases h1 : axe = 1
          · subst h1
            obtain ⟨end', _⟩ := I.stop_nd (Nat.le_refl 1)
            rw [end']
            rcases softRel_one hr with ⟨a0, h0, h1'⟩ | ⟨_, a1, a2⟩
            · have hr0 : RegsE cn 0 e.sure.ned := by rw [← a0]; exact hE.regs
              rw [h0, h1']
              exact ⟨ShapeE.zero _ _ _, hr0, PathE.one _ _⟩
            · rw [a1, a2]; exact hE
          · obtain ⟨e1, _⟩ := wayPl_rel I (by omega) 1 (p.node, p.pre) (Nat.le_refl 1) (Jp.base _ _) (node, pre)
              (by rw [zpeg_one_left]; exact hr)
            have W := I.wayEntR (cn := cn) hcn (p.node, p.pre) hE
            rw [← e1] at W
            exact W
        by_cases hn0 : node = 0
        · subst hn0
          rw [if_pos rfl]
          exact ⟨ShapeE.zero _ _ _, W.regs, PathE.one _ _⟩
        · rw [if_neg hn0, zpeg_one_left]; exact W
      · rcases List.mem_append.1 hb with hb | hb
        · -- a sibling of the way
          obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.1 hb
          have hxL : x ∈ L := List.mem_reverse.1 hx
          exact key x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxL)) hbx
            (I.sibEntR (cn := cn) hcn 1 (p.node, p.pre) L (Nat.le_refl 1) (Jp.base _ _) sL hE x hxL)
        · -- the looks of the edited noun
          refine key _ (List.mem_cons_of_mem _ List.mem_cons_self) hb (fun he => ?_)
          rw [hdl he]
          exact EntR.none0 _ _

/-! ## The clauses as a predicate of entries, and its transfer (for the class of `RunNext.lean`)

`EntClass0` carries (ENT-SHAPE) by the rules `relab` and `part`, which take `ShapeTr`.  `EntTr` is what the
same rules would take for the three clauses; the rules themselves are below as lemmas of `EntQ`, and the three
makers of an entry at a soft label meet `EntTr`.  The class itself is not changed here. -/

/-- A step from an entry with the need `n` at the label `p` to an entry with the need `n'` at the label `p'`
keeps the three clauses, against every callee's need whose registers are below `N`. -/
def EntTr (N : Nat) (p : SoftPart) (n : Need) (p' : SoftPart) (n' : Need) : Prop :=
  ∀ cn, (∀ r ∈ flattenNeed cn, r < N) → EntR cn p.node n p.pre → EntR cn p'.node n' p'.pre

/-- **The three clauses of one entry**: at a soft label, against the need in the record of its call. -/
def EntQ (s : GenSf TM) (q : Req) : Prop :=
  ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    EntR c.ned p.node q.sur.ned p.pre

theorem EntQ.shapeQ {s : GenSf TM} {q : Req} (h : EntQ s q) : ShapeQ s q := fun p hp c hc => (h p hp c hc).shape

theorem EntQ.blk (s : GenSf TM) (q : Req) (h : HoonMap.get s.sofp q.o = none) : EntQ s q :=
  fun p hp => by rw [h] at hp; cases hp

theorem EntQ.mono (s s' : GenSf TM) (q : Req) (h : EntQ s q)
    (e : HoonMap.get s'.sofp q.o = HoonMap.get s.sofp q.o)
    (hs : ∀ p, HoonMap.get s.sofp q.o = some p → HoonMap.get s'.soft p.o = HoonMap.get s.soft p.o) :
    EntQ s' q := fun p hp c hc => by
  rw [e] at hp; rw [hs p hp] at hc; exact h p hp c hc

/-- The rule of `relab` and of `part`: an entry at another label of the same call, with the same record, stays
in the class across a step that meets `EntTr`, when the registers of the callee's need are below `N`. -/
theorem EntQ.tr (N : Nat) (s s' : GenSf TM) (q q' : Req) (p p' : SoftPart) (h : EntQ s q)
    (hp : HoonMap.get s.sofp q.o = some p) (hp' : HoonMap.get s'.sofp q'.o = some p') (hpo : p'.o = p.o)
    (hso : HoonMap.get s'.soft p.o = HoonMap.get s.soft p.o)
    (hN : ∀ c, HoonMap.get s.soft p.o = some c → ∀ r ∈ flattenNeed c.ned, r < N)
    (hT : EntTr N p q.sur.ned p' q'.sur.ned) : EntQ s' q' := fun p0 hp0 c hc => by
  rw [hp'] at hp0; cases hp0
  rw [hpo, hso] at hc
  exact hT c.ned (hN c hc) (h p hp c hc)

theorem EntQ.grow (s s' : GenSf TM) (q : Req) (h : EntQ s q)
    (e : HoonMap.get s'.sofp q.o = HoonMap.get s.sofp q.o)
    (hg : ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c', HoonMap.get s'.soft p.o = some c' →
      ∃ c, HoonMap.get s.soft p.o = some c ∧ c'.ned = c.ned) : EntQ s' q := fun p hp c' hc' => by
  rw [e] at hp
  obtain ⟨c, hc, n1⟩ := hg p hp c' hc'
  rw [n1]; exact h p hp c hc

/-- The pieces of `+soft-split` meet `EntTr`. -/
theorem softSplit_entTr {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → ∀ b ∈ bh ++ bt, ∀ q, HoonMap.get s'.sofp b.o = some q →
      EntTr s.g.re p e.sure.ned q b.sure.ned :=
  fun p hp b hb q hq cn hcn hE => softSplit_entR h hd hnl hnd hreg cn hcn p hp hE b hb q hq

/-- The pieces of `+soft-into` meet `EntTr`. -/
theorem softInto_entTr {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → ∀ b ∈ bd ++ out, ∀ q, HoonMap.get s'.sofp b.o = some q →
      EntTr s.g.re p e.sure.ned q b.sure.ned :=
  fun p hp b hb q hq cn hcn hE => softInto_entR h hok hnl hnd hreg cn hcn p hp hE b hb q hq

/-- `+soft-from` meets `EntTr`. -/
theorem entTr_from {ax : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur')
    (p : SoftPart) (N : Nat) : EntTr N p sur.ned (fromPart ax p) sur'.ned :=
  fun cn _ hE => entR_from hax h p cn hE

/-! ## The registers that the ops of `+split-need` and of `+into-need` name (toward (BOND-POS) at `+soft-into`) -/

/-- The register at the top of a need of the three clauses is the register at the top of the callee's need at
the node, at the prefix 1, or no register of the callee's need. -/
theorem EntR.top {cn : Need} {node : Nat} {e : Need} {pre y : Nat} (hE : EntR cn node e pre)
    (hnd : (flattenNeed e).Nodup) (ht : TopReg e y) :
    y ∉ flattenNeed cn ∨ (node ≠ 0 ∧ pre = 1 ∧ TopAt cn 1 node y) := by
  rcases hE.regs y ht.mem with hr | hno
  · have hn : node ≠ 0 := by have := RegAt.ge cn 1 node y hr; omega
    by_cases h1 : pre = 1
    · subst h1
      exact Or.inr ⟨hn, rfl, ShapeAt.decor cn 1 node e y (Nat.le_refl 1) (ShapeE.at_one hn hE.shape) hnd ht hr⟩
    · rcases ht with rfl | ⟨a, b, rfl⟩
      · have hp := hE.path
        rw [PathE] at hp
        rcases hp with hp | hp
        · exact absurd hp h1
        · exact Or.inl hp
      · have hp := hE.path
        rw [PathE] at hp
        exact absurd hp h1
  · exact Or.inl hno

/-- The registers at the tops of the halves of a `%both` of the three clauses are the registers at the tops of
the callee's need at the children of the node, or no registers of the callee's need. -/
theorem EntR.halfTops {cn : Need} {node pre r : Nat} {h t : Need} (hE : EntR cn node (Need.both r h t) pre) :
    (∀ z, TopReg h z → z ∉ flattenNeed cn ∨ (node ≠ 0 ∧ pre = 1 ∧ TopAt cn 1 (2 * node) z)) ∧
    (∀ z, TopReg t z → z ∉ flattenNeed cn ∨ (node ≠ 0 ∧ pre = 1 ∧ TopAt cn 1 (2 * node + 1) z)) := by
  have hp := hE.path
  rw [PathE] at hp
  subst hp
  have key : ∀ z, z ∈ flattenNeed (Need.both r h t) → z ∉ flattenNeed cn ∨ node ≠ 0 := by
    intro z hz
    rcases hE.regs z hz with hr | hno
    · exact Or.inr (by have := RegAt.ge cn 1 node z hr; omega)
    · exact Or.inl hno
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rcases key z (List.mem_cons_of_mem _ (List.mem_append_left _ hz.mem)) with h0 | hn
    · exact Or.inl h0
    · exact Or.inr ⟨hn, rfl,
        (ShapeAt.topAt_half cn 1 node r h t (Nat.le_refl 1) (ShapeE.at_one hn hE.shape)).1 z hz⟩
  · rcases key z (List.mem_cons_of_mem _ (List.mem_append_right _ hz.mem)) with h0 | hn
    · exact Or.inl h0
    · exact Or.inr ⟨hn, rfl,
        (ShapeAt.topAt_half cn 1 node r h t (Nat.le_refl 1) (ShapeE.at_one hn hE.shape)).2 z hz⟩

/-- **The ops of `+split-need` on a need of the three clauses name only tops**: every register of an op is no
register of the callee's need, or the register at the top of the callee's need at the node or at one of its
children (and then the prefix is 1). -/
theorem SplitN.opTops {cn : Need} {node pre N : Nat} {e nh nt : Need} {K : List Pole}
    (hE : EntR cn node e pre) (S : SplitN N e nh nt K) (hN : ∀ r ∈ flattenNeed cn, r < N)
    (hnd : (flattenNeed e).Nodup) :
    ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed cn ∨
      (node ≠ 0 ∧ pre = 1 ∧
        (TopAt cn 1 node y ∨ TopAt cn 1 (2 * node) y ∨ TopAt cn 1 (2 * node + 1) y)) := by
  intro op hop y hy
  have hnew : ∀ y, N ≤ y → y ∉ flattenNeed cn := fun y hy hin => by have := hN y hin; omega
  have htop : ∀ y, TopReg e y → y ∉ flattenNeed cn ∨ (node ≠ 0 ∧ pre = 1 ∧
      (TopAt cn 1 node y ∨ TopAt cn 1 (2 * node) y ∨ TopAt cn 1 (2 * node + 1) y)) := by
    intro y ht
    rcases hE.top hnd ht with h | ⟨a, b, c⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, Or.inl c⟩
  cases S with
  | pair _ _ => cases hop
  | none => cases hop
  | this r h t hh ht hne =>
    rw [List.mem_singleton.1 hop] at hy
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl (hnew _ hh)
    · exact Or.inl (hnew _ ht)
    · exact htop _ (Or.inl rfl)
  | both r h t hr tr nh nt M1 M2 =>
    rw [List.mem_singleton.1 hop] at hy
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨t0, t1⟩ := hE.halfTops
    rcases hy with rfl | rfl | rfl
    · rcases M1.regTop with h1 | h1
      · exact Or.inl (hnew _ h1)
      · rcases t0 _ h1 with h2 | ⟨a, b, c⟩
        · exact Or.inl h2
        · exact Or.inr ⟨a, b, Or.inr (Or.inl c)⟩
    · rcases M2.regTop with h1 | h1
      · exact Or.inl (hnew _ h1)
      · rcases t1 _ h1 with h2 | ⟨a, b, c⟩
        · exact Or.inl h2
        · exact Or.inr ⟨a, b, Or.inr (Or.inr c)⟩
    · exact htop _ (Or.inr ⟨_, _, rfl⟩)

/-- **The ops of `+into-need` on a need of the three clauses name only tops under the node**: every register
of an op is no register of the callee's need, or the register at the top of the callee's need at a node at or
under the node of the entry. -/
theorem IntoN.opTops {cn : Need} : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (∀ r ∈ flattenNeed cn, r < N) → ∀ np : Nat × Nat, EntR cn np.1 ned np.2 →
    (flattenNeed ned).Nodup →
    ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed cn ∨ ∃ m, np.1 ≠ 0 ∧ under np.1 m ∧ TopAt cn 1 m y := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro _ np _ _ op hop; cases hop
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hcn np hE hnd op hop y hy
    obtain ⟨S0, S1⟩ := EntR.split (node := np.1) (pre := np.2) hE S hcn (fun r hr => (hregs r hr).2)
    rcases List.mem_append.1 hop with hop | hop
    · have hE' : EntR cn (descend np (if h then 0 else 1)).1 (if h then nh else nt)
          (descend np (if h then 0 else 1)).2 := by
        cases h
        · exact S1
        · exact S0
      have hnd2 : (flattenNeed (if h then nh else nt)).Nodup := by
        cases h
        · exact (List.nodup_append.1 hnd').2.1
        · exact (List.nodup_append.1 hnd').1
      rcases ih (fun r hr => by have := hcn r hr; omega) (descend np (if h then 0 else 1)) hE' hnd2 op hop y hy
        with h0 | ⟨m, hm0, hmu, hmt⟩
      · exact Or.inl h0
      · rcases descend_sub np (if h then 0 else 1) with hz | ⟨hn, hu⟩
        · exact absurd hz hm0
        · exact Or.inr ⟨m, hn, under_trans hu hmu, hmt⟩
    · rcases S.opTops hE hcn hnd op hop y hy with h0 | ⟨hn, _, h1 | h1 | h1⟩
      · exact Or.inl h0
      · exact Or.inr ⟨np.1, hn, under_refl _, h1⟩
      · exact Or.inr ⟨2 * np.1, hn, under_child (by omega) (i := 0) (by omega), h1⟩
      · exact Or.inr ⟨2 * np.1 + 1, hn, under_child (by omega) (i := 1) (by omega), h1⟩

/-- **(BOND-POS) across a gate that retires a soft label, puts ops in front of its bond and makes pieces**
(the shape of `+soft-split` and of `+soft-into`): the ops name only registers that are none of the callee's, or
tops of the callee's need at nodes at or under the node of the label of which no piece's node is a strict
ancestor (`Piece` is the set of the nodes of the pieces).  From `StOK` ((NODES): the other labels of the call
are apart) and `ReqN` ((LAB-REQ): the recorded requests are apart from the label). -/
theorem BondPos.gate {s s' : GenSf TM} (hB : BondPos s) (hok : StOK s) (hR : ReqN s) {x : Nat} {sp : SoftPart}
    {c : SoftCall} (Piece : Nat → Prop) (hx : HoonMap.get s.sofp x = some sp)
    (hc : HoonMap.get s.soft sp.o = some c) (hso : s'.soft = s.soft)
    (hsp : ∀ l p, HoonMap.get s'.sofp l = some p → (HoonMap.get s.sofp l = some p ∧ l ≠ x) ∨
      (p.o = sp.o ∧ Sub sp.node p.node ∧ Piece p.node))
    (hbl : ∀ o b', HoonMap.get s'.g.blocks o = some b' → ∃ b K, HoonMap.get s.g.blocks o = some b ∧
      b'.body = K ++ b.body ∧ (o ≠ sp.o → K = []) ∧
      ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed c.ned ∨
        ∃ m, sp.node ≠ 0 ∧ under sp.node m ∧ TopAt c.ned 1 m y ∧
          ∀ k, k ≠ 0 → Piece k → ¬ (under k m ∧ k ≠ m)) :
    BondPos s' := by
  refine hB.step (fun o c' hc' => ⟨c', by rw [hso] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩)
    (fun l p hl => ?_) ?_
  · rcases hsp l p hl with ⟨h1, _⟩ | ⟨h1, h2, _⟩
    · exact ⟨l, p, h1, rfl, Sub.refl _⟩
    · exact ⟨x, sp, hx, h1, h2⟩
  intro o c' hc' b' hb'
  rw [hso] at hc'
  obtain ⟨b, K, hb, hbody, hK0, hK⟩ := hbl o b' hb'
  refine ⟨b, K, hb, hbody, fun op hop y hy => ?_⟩
  by_cases ho : o = sp.o
  · subst ho
    rw [hc] at hc'; cases hc'
    have hnd := (hok.dom.shape sp.o c hc).nodup
    rcases hK op hop y hy with hno | ⟨m, hn0, hum, htop, hpc⟩
    · exact ⟨fun q hq hq0 => not_belowAt_of_not_mem hno, fun l p hl hpo hp0 => not_belowAt_of_not_mem hno⟩
    · have cmp : ∀ k, k ≠ 0 → BelowAt c.ned 1 k y → (under k m ∧ k ≠ m) ∧ ¬ NApart sp.node k := by
        intro k hk0 hb
        have h1 := TopAt.below_strict c.ned 1 m k y hnd (Nat.le_refl 1) htop hb
        refine ⟨h1, fun hap => ?_⟩
        rcases hap with h | h | ⟨h2, h3⟩
        · exact hn0 h
        · exact hk0 h
        · rcases under_comp (by omega) (by omega) m hum h1.1 with h4 | h4
          · exact h2 h4
          · exact h3 h4
      refine ⟨fun q hq hq0 hb => (cmp _ hq0 hb).2 (hR.2 x sp hx c hc q hq), fun l p hl hpo hp0 hb => ?_⟩
      rcases hsp l p hl with ⟨hl', hne⟩ | ⟨_, _, hpiece⟩
      · exact (cmp _ hp0 hb).2 (hok.dom.nodes x l sp p hx hl' (fun e' => hne e'.symm) hpo.symm)
      · exact hpc _ hp0 hpiece (cmp _ hp0 hb).1
  · rw [hK0 ho] at hop; cases hop

/-! ## The nodes of the pieces of `+soft-into` against the tops that its ops name -/

/-- The nodes of the places of the pieces along the way: the half beside the way at every step, and the place
at the end of the way. -/
def WayP : Nat × Nat → List (Bool × Need) → Nat → Prop
  | np, [], k => k = np.1
  | np, (h, _) :: rest, k =>
    k = (descend np (if h then 1 else 0)).1 ∨ WayP (descend np (if h then 0 else 1)) rest k

theorem WayP.sub : ∀ (sibs : List (Bool × Need)) (np : Nat × Nat) (k : Nat), WayP np sibs k → Sub np.1 k
  | [], np, k, h => by rw [WayP] at h; rw [h]; exact Sub.refl _
  | (b, _) :: rest, np, k, h => by
    rw [WayP] at h
    rcases h with h | h
    · rw [h]; exact descend_sub np _
    · exact Sub.trans (descend_sub np _) (WayP.sub rest _ k h)

/-- **The ops of `+into-need` name only tops of which no piece's node is a strict ancestor**: `IntoN.opTops`
with the nodes of the pieces (`WayP`). -/
theorem IntoN.opTopsP {cn : Need} : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → (∀ r ∈ flattenNeed cn, r < N) → ∀ np : Nat × Nat, EntR cn np.1 ned np.2 →
    (flattenNeed ned).Nodup →
    ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed cn ∨ ∃ m, np.1 ≠ 0 ∧ under np.1 m ∧ TopAt cn 1 m y ∧
      ∀ k, k ≠ 0 → WayP np sibs k → ¬ (under k m ∧ k ≠ m) := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro _ np _ _ op hop; cases hop
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro hcn np hE hnd op hop y hy
    obtain ⟨n, pr⟩ := np
    obtain ⟨S0, S1⟩ := EntR.split (node := n) (pre := pr) hE S hcn (fun r hr => (hregs r hr).2)
    rcases List.mem_append.1 hop with hop | hop
    · have hE' : EntR cn (descend (n, pr) (if h then 0 else 1)).1 (if h then nh else nt)
          (descend (n, pr) (if h then 0 else 1)).2 := by
        cases h
        · exact S1
        · exact S0
      have hnd2 : (flattenNeed (if h then nh else nt)).Nodup := by
        cases h
        · exact (List.nodup_append.1 hnd').2.1
        · exact (List.nodup_append.1 hnd').1
      rcases ih (fun r hr => by have := hcn r hr; omega) (descend (n, pr) (if h then 0 else 1)) hE' hnd2 op hop y hy
        with h0 | ⟨m, hm0, hmu, hmt, hmp⟩
      · exact Or.inl h0
      · rcases descend_sub (n, pr) (if h then 0 else 1) with hz | ⟨hn, hu⟩
        · exact absurd hz hm0
        · refine Or.inr ⟨m, hn, under_trans hu hmu, hmt, fun k hk0 hw hkm => ?_⟩
          rw [WayP] at hw
          rcases hw with hw | hw
          · exfalso
            rcases descend_nodes n pr with (h0 | h0) | ⟨hn0, e0, e1⟩
            · cases h
              · exact hk0 (by have hk : k = (descend (n, pr) 0).1 := hw
                              rw [hk]; exact h0)
              · exact (show (descend (n, pr) 0).1 ≠ 0 from hm0) h0
            · cases h
              · exact (show (descend (n, pr) 1).1 ≠ 0 from hm0) h0
              · exact hk0 (by have hk : k = (descend (n, pr) 1).1 := hw
                              rw [hk]; exact h0)
            · cases h
              · have hk : k = 2 * n := by
                  have hk : k = (descend (n, pr) 0).1 := hw
                  rw [hk]; exact e0
                have hu' : under (2 * n + 1) m := by
                  have hx : under (descend (n, pr) 1).1 m := hmu
                  rw [e1] at hx; exact hx
                have hkm1 := hkm.1
                rw [hk] at hkm1
                have := under_sib (by omega : 1 ≤ n) m (i := 0) (j := 1) (by omega) (by omega) hkm1 hu'
                omega
              · have hk : k = 2 * n + 1 := by
                  have hk : k = (descend (n, pr) 1).1 := hw
                  rw [hk]; exact e1
                have hu' : under (2 * n) m := by
                  have hx : under (descend (n, pr) 0).1 m := hmu
                  rw [e0] at hx; exact hx
                have hkm1 := hkm.1
                rw [hk] at hkm1
                have := under_sib (by omega : 1 ≤ n) m (i := 0) (j := 1) (by omega) (by omega) hu' hkm1
                omega
          · exact hmp k hk0 hw hkm
    · rcases S.opTops hE hcn hnd op hop y hy with h0 | ⟨hn, hp1, htops⟩
      · exact Or.inl h0
      · have hn' : n ≠ 0 := hn
        have hp1' : pr = 1 := hp1
        subst hp1'
        obtain ⟨d0, d1⟩ := descend_one' hn'
        have hall : ∀ k, k ≠ 0 → WayP (n, 1) ((h, if h then nt else nh) :: sibs) k → 2 * n ≤ k := by
          intro k hk0 hw
          rw [WayP] at hw
          rcases hw with hw | hw
          · cases h
            · have hk : k = (descend (n, 1) 0).1 := hw
              rw [d0] at hk
              have hk' : k = 2 * n := hk
              omega
            · have hk : k = (descend (n, 1) 1).1 := hw
              rw [d1] at hk
              have hk' : k = 2 * n + 1 := hk
              omega
          · have hs := WayP.sub sibs _ k hw
            cases h
            · have hs' : Sub (descend (n, 1) 1).1 k := hs
              rw [d1] at hs'
              rcases hs' with h0 | ⟨_, hu⟩
              · exact absurd h0 hk0
              · have hle : 2 * n + 1 ≤ k := under_le hu
                omega
            · have hs' : Sub (descend (n, 1) 0).1 k := hs
              rw [d0] at hs'
              rcases hs' with h0 | ⟨_, hu⟩
              · exact absurd h0 hk0
              · have hle : 2 * n ≤ k := under_le hu
                omega
        rcases htops with h1 | h1 | h1
        · refine Or.inr ⟨n, hn, under_refl _, h1, fun k hk0 hw hkm => ?_⟩
          have h2 := hall k hk0 hw
          have h3 := under_le hkm.1
          omega
        · refine Or.inr ⟨2 * n, hn, under_child (by omega) (i := 0) (by omega), h1, fun k hk0 hw hkm => ?_⟩
          have h2 := hall k hk0 hw
          have h3 := under_le hkm.1
          have h4 := hkm.2
          omega
        · refine Or.inr ⟨2 * n + 1, hn, under_child (by omega) (i := 1) (by omega), h1, fun k hk0 hw hkm => ?_⟩
          have h2 := hall k hk0 hw
          have h3 := under_le hkm.1
          have h4 := hkm.2
          have hk : k = 2 * n := by omega
          have hu := hkm.1
          rw [hk] at hu
          exact not_under_sib (by omega) hu

theorem WayP.way : ∀ (sibs : List (Bool × Need)) (np : Nat × Nat), WayP np sibs (wayPl np sibs).1
  | [], np => by rw [WayP, wayPl]
  | (b, _) :: rest, np => by rw [WayP, wayPl]; exact Or.inr (WayP.way rest _)

/-- The pieces of the siblings of the way are at nodes of `WayP`. -/
theorem IntoN.sibWayP {p : SoftPart} :
    ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → ∀ (s : Nat) (np : Nat × Nat) (L : PieceL), 1 ≤ s → Jp p.node p.pre s np →
    SibL p s sibs L → ∀ x ∈ L, sureEmpty x.2.1 = false → WayP np sibs x.1.1 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 =>
    intro s np L _ _ hL x hx
    cases hL
    cases hx
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro s np L hs hJ hL x hx he
    cases hL with
    | cons _ _ _ _ L' pl b hpl hrest =>
      rw [WayP]
      rcases List.mem_cons.1 hx with rfl | hx
      · have hoff : (if h then nt else nh) ≠ Need.none := by
          intro e0
          have he' : sureEmpty (⟨if (if h then nt else nh) = Need.none then Need.none
              else fromPath (if h then nt else nh) (2 * s + (if h then 1 else 0)), HoonSet.empty⟩ : Sure LS) =
              false := he
          rw [if_pos e0, sureEmpty_none] at he'
          cases he'
        obtain ⟨node, pre, hr, epl⟩ := hpl hoff
        have hd := hJ (if h then 1 else 0) (by cases h <;> decide) (node, pre) hr
        refine Or.inl ?_
        show pl.1 = (descend np (if h then 1 else 0)).1
        rw [epl]
        show node = (descend np (if h then 1 else 0)).1
        exact congrArg Prod.fst hd
      · exact Or.inr (ih (2 * s + (if h then 0 else 1)) (descend np (if h then 0 else 1)) L' (by omega)
          (Jp.step hJ hs (by cases h <;> decide)) hrest x hx he)

set_option maxHeartbeats 1600000 in
/-- **(BOND-POS) is kept by `+soft-into`** (Hoon line 5368) when the entry meets the three clauses against the
need of its callee: the ops of `+into-need` name tops under the node of the label (`IntoN.opTopsP`), the label
is retired, the pieces are at the nodes of `WayP` or at no node (`BondPos.gate`). -/
theorem softInto_bondPos {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hB : BondPos s) (hR : ReqN s)
    (hE : ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
      EntR c.ned p.node e.sure.ned p.pre) : BondPos s' := by
  obtain ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, hg, hl, hs, e3, hdd, e4, hdl, hloop⟩ := softInto_eq h
  unfold intoSure at hs
  cases hk : intoLok axe e.sure.lok with
  | none => rw [hk] at hs; cases hs
  | some ll =>
    obtain ⟨ld, lr⟩ := ll
    rw [hk] at hs
    simp only [Option.bind_some] at hs
    cases hn : intoNeed axe e.sure.ned p.o s.g with
    | none => rw [hn] at hs; cases hs
    | some rr =>
      obtain ⟨⟨nd, nr⟩, g2⟩ := rr
      rw [hn] at hs
      simp only [Option.map_some] at hs
      cases hs
      obtain ⟨ha, sibs, K, I, enr, hprep⟩ := intoNeed_spec hn hok.nodrop hnl hnd hreg
      have hloop' : softIntoLoop p e.way bd' (rollSibs sibs) 1 axe bl sl = some ((bd, out), s') := by
        rw [← enr]; exact hloop
      obtain ⟨L, eres, mL, sL⟩ := softIntoLoop_spec p e.way bd' I 1 bl sl s' (bd, out) (Nat.le_refl 1) hloop'
      cases eres
      have hbo1 : g1.bo = s.g.bo := by rw [hprep.rest]
      have hlabB : ∀ l q, HoonMap.get (HoonMap.del s.sofp e.o) l = some q → l < g1.bo := by
        intro l q hq
        rw [HoonMap.get_del] at hq
        by_cases hl' : l = e.o
        · rw [if_pos hl'] at hq; cases hq
        · rw [if_neg hl'] at hq; rw [hbo1]; exact (hok.soft.lab l q hq).1
      have hmk : Mk p.o e.way ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩
          ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L) s' :=
        Mk.cons e3 (Mk.cons e4 mL)
      obtain ⟨hsoft, hgeq, _, hold, hnew, hP, _⟩ := hmk.st hlabB
      have hNE := hmk.nonempty
      have hsoft' : s'.soft = s.soft := hsoft
      have hblk : s'.g.blocks = g1.blocks := congrArg (fun g => g.blocks) hgeq
      have labs : ∀ l q, HoonMap.get s'.sofp l = some q →
          (HoonMap.get s.sofp l = some q ∧ l ≠ e.o) ∨
            (q.o = p.o ∧ Sub p.node q.node ∧ (q.node = 0 ∨ WayP (p.node, p.pre) sibs q.node)) := by
        intro l q hlq
        by_cases hlt : l < g1.bo
        · have h1 : HoonMap.get (HoonMap.del s.sofp e.o) l = some q := by
            have h0 := hold l hlt
            rw [← h0]; exact hlq
          rw [HoonMap.get_del] at h1
          by_cases hle : l = e.o
          · rw [if_pos hle] at h1; cases h1
          · rw [if_neg hle] at h1; exact Or.inl ⟨h1, hle⟩
        · obtain ⟨hqo, _, x, hx, b, hb, hbo⟩ := hnew l q (Nat.le_of_not_lt hlt) hlq
          rcases hP x hx with ⟨e0, _⟩ | ⟨l', e1, _, _, hl1⟩
          · rw [e0] at hb; cases hb
          · have hne : sureEmpty x.2.1 = false := hNE x hx b hb
            rw [e1] at hb
            have hbe := List.mem_singleton.1 hb
            subst hbe
            have hll : l' = l := hbo
            subst hll
            have hq' : HoonMap.get s'.sofp l' = some q := hlq
            rw [hl1] at hq'
            cases hq'
            have hw : x.1.1 = 0 ∨ WayP (p.node, p.pre) sibs x.1.1 := by
              rcases List.mem_cons.1 hx with rfl | hx
              · obtain ⟨node, pre, hr, edd⟩ := hdd hne
                show dd.1 = 0 ∨ WayP (p.node, p.pre) sibs dd.1
                rw [edd]
                show node = 0 ∨ WayP (p.node, p.pre) sibs node
                by_cases h1 : axe = 1
                · subst h1
                  obtain ⟨_, esib⟩ := I.stop_nd (Nat.le_refl 1)
                  rw [esib, WayP]
                  rcases softRel_one hr with ⟨_, h0, _⟩ | ⟨_, a1, _⟩
                  · exact Or.inl h0
                  · exact Or.inr a1
                · obtain ⟨e1', _⟩ := wayPl_rel I (by omega) 1 (p.node, p.pre) (Nat.le_refl 1) (Jp.base _ _)
                    (node, pre) (by rw [zpeg_one_left]; exact hr)
                  refine Or.inr ?_
                  rw [show node = (wayPl (p.node, p.pre) sibs).1 from congrArg Prod.fst e1']
                  exact WayP.way sibs _
              · rcases List.mem_cons.1 hx with rfl | hx
                · refine Or.inl ?_
                  show dl.1 = 0
                  rw [hdl hne]
                · exact Or.inr (I.sibWayP 1 (p.node, p.pre) L (Nat.le_refl 1) (Jp.base _ _) sL x hx hne)
            refine Or.inr ⟨rfl, ?_, hw⟩
            rcases hw with h0 | hw
            · exact Or.inl h0
            · exact WayP.sub sibs _ _ hw
      have hbody : ∀ o b', HoonMap.get s'.g.blocks o = some b' → ∃ b, HoonMap.get s.g.blocks o = some b ∧
          b'.body = (if o = p.o then K else []) ++ b.body := by
        intro o b' hb'
        rw [hblk, hprep.blocks o] at hb'
        cases hb0 : HoonMap.get s.g.blocks o with
        | none => rw [hb0] at hb'; cases hb'
        | some b =>
          rw [hb0] at hb'
          cases hb'
          exact ⟨b, rfl, rfl⟩
      cases hc : HoonMap.get s.soft p.o with
      | none =>
        refine hB.step (fun o c' hc' => ⟨c', by rw [hsoft'] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩)
          (fun l q hlq => ?_) ?_
        · rcases labs l q hlq with ⟨h1, _⟩ | ⟨h1, h2, _⟩
          · exact ⟨l, q, h1, rfl, Sub.refl _⟩
          · exact ⟨e.o, p, hg, h1, h2⟩
        · intro o c' hc' b' hb'
          rw [hsoft'] at hc'
          obtain ⟨b, hb, hbd⟩ := hbody o b' hb'
          have ho : o ≠ p.o := fun e0 => by rw [e0, hc] at hc'; cases hc'
          rw [if_neg ho] at hbd
          exact ⟨b, [], hb, hbd, fun op hop => by cases hop⟩
      | some c =>
        have hcn : ∀ r ∈ flattenNeed c.ned, r < s.g.re := (hok.soft.regs p.o c hc).1
        refine hB.gate hok hR (fun k => k = 0 ∨ WayP (p.node, p.pre) sibs k) hg hc hsoft'
          (fun l q hlq => ?_) ?_
        · rcases labs l q hlq with h1 | ⟨h1, h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, h2, h3⟩
        · intro o b' hb'
          obtain ⟨b, hb, hbd⟩ := hbody o b' hb'
          refine ⟨b, if o = p.o then K else [], hb, hbd, fun ho => if_neg ho, fun op hop y hy => ?_⟩
          by_cases ho : o = p.o
          · rw [if_pos ho] at hop
            rcases I.opTopsP hcn (p.node, p.pre) (hE p c hg hc) hnd op hop y hy with h0 | ⟨m, a1, a2, a3, a4⟩
            · exact Or.inl h0
            · refine Or.inr ⟨m, a1, a2, a3, fun k hk0 hpk => ?_⟩
              rcases hpk with h0 | hpk
              · exact absurd h0 hk0
              · exact a4 k hk0 hpk
          · rw [if_neg ho] at hop; cases hop

end Formalization.SkaModel.RunSpec

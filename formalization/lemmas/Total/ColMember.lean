import lemmas.Total.ColTree

/-! # `+coerce-lazy` of `finish` returns at the state of `member` (track TOT, run eight, 2026-12-20)

`coerceLazy_member`: after the run of the body toward `%done` (`RunPost`) and `+collapse-shape`, the first step of
`finish` (`coerceLazyLS` of `finishS`, Hoon 3590) returns, under ONE clause that is not proved:

* (LAX-LOOK), `LaxLookOK`: no look of a sure need of the lazy need, that the bell's cape does not know and
  that `+coerce-lazy` keeps (the collapsed shape does not take the noun above it apart), goes through a `%lax`
  of that need at a place down to which the collapsed shape is cells (the clause C3 of `cover_of`; row
  `tailC3`).  The clause is sharp: where it fails, the target of `sure-loop` is a `%both` at a place where the
  shape is a cell with no whole register above, and `?>  ?=(^ up)` of `+coerce-sure` fails.

Everything else is from the state: `GateOK` at the block of the `next` from `ThOK` (a block, no soft label) and
`GoalOK`; at the entries from `GoalOK.ents`; the registers of the collapsed shape are new (`collapseShapeS_ret`)
and those of the needs old (`NeedOK`); the shape has no `%lax` (`noLax_of_allocB`); the shape is above every sure
need and answers its looks (`shapeCol_cover`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **(LAX-LOOK)**, the clause C3 of `cover_of` at a lazy need and a shape: no look that the cape does not know
and that `+coerce-lazy` keeps goes through a `%lax` of its sure need at a place down to which the shape is cells.
NOT proved; row `tailC3`. -/
def LaxLookOK (less : Cape) (laz : Lazy LS) (P : NeedOrd) : Prop :=
  ∀ sur : Sure LS, (sur = laz.sure ∨ ∃ e ∈ laz.ents, sur = e.sure) →
    ∀ a ∈ HoonSet.toList sur.lok, a ≠ 0 → axeInCape a less = false → axIn P a = false →
      ¬ LaxOn P (needToOrd sur.ned) a

/-- The shape that `+collapse-shape` allocates is the product of `+shape-collapse`. -/
theorem collapseShapeS_shape {nex : NextL LS} {cape : Cape} {g g2 : Gen TM} {nedF : Need} {laz : Lazy LS} {o : Nat}
    (hn : NormO (needToOrd nex.laz.sure.ned)) (hl : 0 ∉ HoonSet.toList nex.laz.sure.lok)
    (he : ∀ e ∈ nex.laz.ents, NormO (needToOrd e.sure.ned) ∧ 0 ∉ HoonSet.toList e.sure.lok)
    (h : collapseShapeS nex cape g = some ((nedF, laz, o), g2)) :
    shapeColT nex.laz cape = some (needToOrd nedF) := by
  obtain ⟨p, hp, ap⟩ := shapeColT_ret cape hn hl he
  obtain ⟨n', g', e, q⟩ := allocRegsB_ret p g ap
  unfold collapseShapeS at h
  split at h
  · cases h
  · rw [hp] at h
    simp only [Option.bind_some, e, Option.map_some] at h
    cases h
    rw [hp, q.2.2.2.2]

/-- The state after `+collapse-shape` keeps the state of the run. -/
theorem keepsL_onlyRe {s : GenSf TM} {g2 : Gen TM} (h : OnlyRe s.g g2) : KeepsL s { s with g := g2 } :=
  ⟨h.keepsR, rfl, SoftHeads.of_eq rfl⟩

/-- **`+coerce-lazy` of `finish` returns** at the state after the run of the body and `+collapse-shape`, under
(LAX-LOOK). -/
theorem coerceLazy_member {s0 s1 : GenSf TM} {nex : NextL LS} {cape : Cape} {nedF : Need} {g2 : Gen TM}
    (P : RunPost s0 CGoalL.done nex s1)
    (hcol : collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (ho : OnlyRe s1.g g2) (hr : ∀ x ∈ flattenNeed nedF, s1.g.re ≤ x ∧ x < g2.re)
    (ab : AllocB (needToOrd nedF)) (hlx : LaxLookOK cape nex.laz (needToOrd nedF)) :
    Ret (coerceLazyLS nedF cape nex.th.there nex.laz : CMS TM Unit) { s1 with g := g2 }
      (fun _ s' => KeepsL { s1 with g := g2 } s') := by
  obtain ⟨hn, hl, hents⟩ := P.need.colPre
  have hP := collapseShapeS_shape hn hl hents hcol
  have hcv := shapeCol_cover hn hl hents hP
  have k : KeepsL s1 { s1 with g := g2 } := keepsL_onlyRe ho
  have hnl : noLax nedF = true := noLax_of_allocB nedF ab
  -- the gates
  have gate0 : GateOK s1 nex.th.there nex.laz.sure :=
    ⟨P.need.look, P.need.regs,
      ⟨fun _ => P.th.blk, fun sp hs => by rw [P.th.plain] at hs; cases hs⟩,
      fun sp hs => by rw [P.th.plain] at hs; cases hs⟩
  -- the shape
  have shape : ∀ sur : Sure LS, (sur = nex.laz.sure ∨ ∃ e ∈ nex.laz.ents, sur = e.sure) →
      NeedOK s1.g.re sur.ned → CoShape { s1 with g := g2 } cape nedF sur := by
    intro sur hs hreg
    refine ⟨hnl, fun r hr' => ⟨(hr r hr').2, fun hin => ?_⟩, ?_⟩
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hreg.2 r hin) (hr r hr').1)
    · exact cover_of hnl (hcv sur hs).1 (hcv sur hs).2 (hlx sur hs)
  exact coerceLazyLS_ret (gate0.keep k.keepsM fun h => h) (shape _ (Or.inl rfl) P.need.regs)
    (fun e he => (P.need.ents.1 e he).keep k.keepsM fun h => h)
    (fun e he => shape _ (Or.inr ⟨e, he, rfl⟩) (P.need.ents.1 e he).regs)

/-! ## (LOOK-FLAT) gives (LAX-LOOK) -/

/-- The look at the axis goes two or more cells below a place where the need holds a `%lax` (the first one on its
way). -/
def LaxDeep : NeedOrd → Nat → Prop
  | NeedOrd.lax _ _, a => 3 < a
  | NeedOrd.pair p q, a => 1 < a ∧ (if cap a = 2 then LaxDeep p (mas a) else LaxDeep q (mas a))
  | NeedOrd.both p q, a => 1 < a ∧ (if cap a = 2 then LaxDeep p (mas a) else LaxDeep q (mas a))
  | _, _ => False

/-- **(LOOK-FLAT)** at a lazy need: no look of a sure need goes two or more cells below a place where its own
need holds a `%lax`.  A clause on the need that `+run` hands back; NOT proved; rows `totLookFlat2` (at every
sub-run) and `tailLookFlat2`. -/
def LookFlat (laz : Lazy LS) : Prop :=
  ∀ sur : Sure LS, (sur = laz.sure ∨ ∃ e ∈ laz.ents, sur = e.sure) →
    ∀ a ∈ HoonSet.toList sur.lok, ¬ LaxDeep (needToOrd sur.ned) a

theorem axIn_le_one (P : NeedOrd) {a : Nat} (h : a ≤ 1) : axIn P a = true := by
  cases P <;> simp [axIn, h]

theorem mas_le_one : ∀ a : Nat, a ≤ 3 → mas a ≤ 1
  | 0, _ => by simp [mas]
  | 1, _ => by simp [mas]
  | 2, _ => by simp [mas]
  | 3, _ => by simp [mas]
  | a + 4, h => by omega

/-- A look that the shape does not take apart down to, and that goes through a `%lax` of the need at a place down
to which the shape is cells, goes two or more cells below that `%lax`: one cell below it the shape, a cell at
the place, has it "in need". -/
theorem laxDeep_of_laxOn : ∀ (P n : NeedOrd) (a : Nat), LaxOn P n a → axIn P a = false → LaxDeep n a
  | NeedOrd.pair pp pq, NeedOrd.lax h t, a, _, hx => by
    rw [LaxDeep]
    rw [axIn] at hx
    by_cases c : a ≤ 3
    · have hm := mas_le_one a c
      simp only [Bool.or_eq_false_iff] at hx
      have h2 := hx.2
      split at h2
      · rw [axIn_le_one pp hm] at h2; cases h2
      · rw [axIn_le_one pq hm] at h2; cases h2
    · omega
  | NeedOrd.pair pp pq, NeedOrd.pair p q, a, hl, hx => by
    rw [LaxOn] at hl
    rw [LaxDeep]
    rw [axIn] at hx
    simp only [Bool.or_eq_false_iff] at hx
    refine ⟨hl.1, ?_⟩
    have h1 := hl.2
    have h2 := hx.2
    split
    · rename_i c; rw [if_pos c] at h1 h2; exact laxDeep_of_laxOn pp p (mas a) h1 h2
    · rename_i c; rw [if_neg c] at h1 h2; exact laxDeep_of_laxOn pq q (mas a) h1 h2
  | NeedOrd.pair _ _, NeedOrd.none, _, hl, _ => by simp [LaxOn] at hl
  | NeedOrd.pair _ _, NeedOrd.this, _, hl, _ => by simp [LaxOn] at hl
  | NeedOrd.pair _ _, NeedOrd.both _ _, _, hl, _ => by simp [LaxOn] at hl
  | NeedOrd.none, _, _, hl, _ => by simp [LaxOn] at hl
  | NeedOrd.this, _, _, hl, _ => by simp [LaxOn] at hl
  | NeedOrd.both _ _, _, _, hl, _ => by simp [LaxOn] at hl
  | NeedOrd.lax _ _, _, _, hl, _ => by simp [LaxOn] at hl

/-- **(LAX-LOOK) from (LOOK-FLAT)**, at every cape and every shape. -/
theorem laxLookOK_of_flat {laz : Lazy LS} (h : LookFlat laz) (less : Cape) (P : NeedOrd) : LaxLookOK less laz P :=
  fun sur hs a ha _ _ hx hl => h sur hs a ha (laxDeep_of_laxOn P _ a hl hx)

/-- **`+coerce-lazy` of `finish` returns** at the state after the run of the body and `+collapse-shape`, under
(LOOK-FLAT) of the need that the run hands back. -/
theorem coerceLazy_member_flat {s0 s1 : GenSf TM} {nex : NextL LS} {cape : Cape} {nedF : Need} {g2 : Gen TM}
    (P : RunPost s0 CGoalL.done nex s1)
    (hcol : collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (ho : OnlyRe s1.g g2) (hr : ∀ x ∈ flattenNeed nedF, s1.g.re ≤ x ∧ x < g2.re)
    (ab : AllocB (needToOrd nedF)) (hf : LookFlat nex.laz) :
    Ret (coerceLazyLS nedF cape nex.th.there nex.laz : CMS TM Unit) { s1 with g := g2 }
      (fun _ s' => KeepsL { s1 with g := g2 } s') :=
  coerceLazy_member P hcol ho hr ab (laxLookOK_of_flat hf cape _)

end Formalization.SkaModel.Total

import proofs.Total.ColTree
import proofs.Total.CoHeld

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+coerce-lazy` of `finish` returns at the state of `member`

`coerceLazy_member`: after the run of the body toward `%done` (`RunPost`) and `+collapse-shape`, the first step of
`finish` (`coerceLazyLS` of `finishS`, Hoon 4248) returns, with no clause left open.

This was under (LAX-LOOK): no look of a sure need of the lazy need, that the bell's cape does not know and that
`+coerce-lazy` keeps, goes through a `%lax` of that need at a place down to which the collapsed shape is cells (where
it failed, `?> ?=(^ up)` of `+coerce-sure` failed).  Since the round `+lax-open` opens those `%lax` needs first, and
the clause is a theorem of the opened need (`laxOn_laxOpen`, `ColLook.lean`).  (LAX-LOOK), (LOOK-FLAT) and their
definitions are gone.

Everything is from the state: `GateOK` at the block of the `next` from `ThOK` (a block, no soft label) and
`GoalOK`; at the entries from `GoalOK.ents`; the registers of the collapsed shape are new (`collapseShapeS_ret`)
and those of the needs old (`NeedOK`); the shape has no `%lax` (`noLax_of_allocB`); the shape is above every sure
need and answers its looks (`shapeCol_cover`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The shape that `+collapse-shape` allocates is `+held-out` of the product of `+shape-collapse` before its
`+held-out` (`shapeColT`, the shape that is above every node of the tree, `shapeCol_cover`). -/
theorem collapseShapeS_shape {nex : NextL LS} {cape hel fre : Cape} {g g2 : Gen TM} {nedF : Need} {laz : Lazy LS}
    {o : Nat} (hn : NormO (needToOrd nex.laz.sure.ned)) (hl : 0 ∉ HoonSet.toList nex.laz.sure.lok)
    (he : ∀ e ∈ nex.laz.ents, NormO (needToOrd e.sure.ned) ∧ 0 ∉ HoonSet.toList e.sure.lok)
    (h : collapseShapeS nex ⟨cape, hel⟩ fre g = some ((nedF, laz, o), g2)) :
    ∃ p, shapeColT nex.laz ⟨cape, hel⟩ = some p ∧ heldOut p fre = some (needToOrd nedF) := by
  obtain ⟨p, hp, ap⟩ := shapeColT_ret ⟨cape, hel⟩ hn hl he
  obtain ⟨m, hm, am⟩ := heldOut_alloc p fre ap
  obtain ⟨n', g', e, q⟩ := allocRegsB_ret m g am
  unfold collapseShapeS at h
  split at h
  · cases h
  · unfold shapeColH at h
    rw [hp] at h
    simp only [Option.bind_some, hm, e, Option.map_some] at h
    cases h
    exact ⟨p, hp, by rw [hm, q.2.2.2.2]⟩

/-- The state after `+collapse-shape` keeps the state of the run. -/
theorem keepsL_onlyRe {s : GenSf TM} {g2 : Gen TM} (h : OnlyRe s.g g2) : KeepsL s { s with g := g2 } :=
  ⟨h.keepsR, rfl, SoftHeads.of_eq rfl⟩

/-- **`+coerce-lazy` of `finish` returns** at the state after the run of the body and `+collapse-shape`. -/
theorem coerceLazy_member {s0 s1 : GenSf TM} {nex : NextL LS} {cape : Cape} {nedF : Need} {g2 : Gen TM}
    (P : RunPost s0 CGoalL.done nex s1)
    (hcol : collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (ho : OnlyRe s1.g g2) (hr : ∀ x ∈ flattenNeed nedF, s1.g.re ≤ x ∧ x < g2.re)
    (ab : AllocB (needToOrd nedF)) :
    Ret (coerceLazyLS nedF cape nex.th.there nex.laz : CMS TM Unit) { s1 with g := g2 }
      (fun _ s' => KeepsL { s1 with g := g2 } s') := by
  obtain ⟨hn, hl, hents⟩ := P.need.colPre
  obtain ⟨p, hP, hho⟩ := collapseShapeS_shape hn hl hents hcol
  have hcv := shapeCol_cover hn hl hents hP
  have k : KeepsL s1 { s1 with g := g2 } := keepsL_onlyRe ho
  have hnl : noLax nedF = true := noLax_of_allocB nedF ab
  -- the gates
  have gate0 : GateOK s1 nex.th.there nex.laz.sure :=
    ⟨P.need.look, P.need.regs,
      ⟨fun _ => P.th.blk, fun sp hs => by rw [P.th.plain] at hs; cases hs⟩,
      fun sp hs => by rw [P.th.plain] at hs; cases hs⟩
  -- the shape: the registers of the collapse, or those with the cells that the block of the sure need consed
  have shape : ∀ sur : Sure LS, (sur = nex.laz.sure ∨ ∃ e ∈ nex.laz.ents, sur = e.sure) →
      NeedOK s1.g.re sur.ned → ∀ (s' : GenSf TM) (ned' : Need), KeepsL { s1 with g := g2 } s' →
      noLax ned' = true → (∀ r ∈ flattenNeed ned', r ∈ flattenNeed nedF ∨ (g2.re ≤ r ∧ r < s'.g.re)) →
      BothUp (needToOrd nedF) (needToOrd ned') → CoShape s' cape ned' sur := by
    intro sur hs hreg s' ned' k' hnl' hr' hup
    refine ⟨hnl', fun r hrr => ?_, ?_⟩
    · rcases hr' r hrr with c | c
      · exact ⟨Nat.lt_of_lt_of_le (hr r c).2 k'.g.re, fun hin =>
          Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hreg.2 r hin) (hr r c).1)⟩
      · exact ⟨c.2, fun hin =>
          Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hreg.2 r hin) (Nat.le_trans ho.le c.1))⟩
    · exact cover_of hnl' (hup.leH _ (leH_heldOut _ _ _ _ hho (hcv sur hs).1))
        (fun a ha h0 hc => hup.inO a (inO_heldOut _ _ _ a hho ((hcv sur hs).2 a ha h0 hc)))
  exact coerceLazyLS_ret (gate0.keep k.keepsM fun h => h)
    (shape _ (Or.inl rfl) P.need.regs _ nedF (KeepsL.refl _) hnl (fun r hr => Or.inl hr) (BothUp.refl _))
    (fun e he => (P.need.ents.1 e he).keep k.keepsM fun h => h)
    (fun e he s' ned' k' hnl' hr' hup =>
      shape _ (Or.inr ⟨e, he, rfl⟩) (P.need.ents.1 e he).regs s' ned' k' hnl' hr' hup)

end Formalization.SkaModel.Total

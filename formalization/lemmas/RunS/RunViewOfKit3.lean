import lemmas.RunS.RunViewOfKit2
import lemmas.RunS.RunNext

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The kit of (ARG-ND) and (ARG-NS) on any graph, and the reach among old blocks (track V, run three, 2026-12-23)

`ArgND.step` of run two is the general step.  This file has its instances by the kind of the step, each on any
graph, and the one fact of the walk that the attacks (X-3) and (F-3) on the field `ArgField` showed to be needed:

* **`postN1_reachOld`** (THEOREM, from the law as it is: `PostN1.edges` (the frame of the edges with homes, `EJ`),
  `PostN0.front`, `GoalN.ent`, `StOK`): **a call does not grow the reach from an old block to an old block** in the
  open code.  An old block that jumps to a new block behind the call holds an entry of the goal's need (`front`
  keeps every other terminator), so it is no block of a bond, and the new blocks with that home go on where the
  home jumped (`EJh.home`): through jumps, since the home has no soft call.  `gFrom_viewE`, `gFrom_ofViewE`: the
  reach of a view is the reach of the open code.

On any graph:

* `gFrom_home`, `DefB.home`: a step with a home function (`hm`: every edge behind goes, between the homes, along a
  way before; a new block's home is the old block it was cut out of): reach and "defined at or below" behind are
  those of the homes before, but for new definitions `N`.
* **`ArgND.home`**, **`ArgNS.home`**: (ARG-ND) and (ARG-NS) of such a step: the old jumps pass nothing of `N`; the
  new jumps are paid at the site (new registers; a register of the own block, `argND_own`; a jump that moved from
  a cut block, by (ARG-ND) before and `DefB.home`).  The cut of an entry's block, the blocks of a call.
* **`ArgND.of_defs`**, **`ArgNS.of_jumps`**: a step that keeps the labels and the jumps (ops in front, a `cond`
  write, a change of the entry list, a recorded request): a block defines what it defined, or registers `N k` that
  no jump toward the block `k` passes.
* `gFrom_pred1`: a way into a block that one block alone jumps to passes that block (`SoftDom.pred`: the head is the
  one block that jumps to the block of the bond): the step of (ARG-ND) at a soft label, where the definition moves
  from the end of the head block to the front of the block of the bond.
* **`ArgND.emit`**, **`ArgNS.emit_new`**, **`ArgNS.emit_old`**: a new block that nothing jumps to.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. A step with homes -/

/-- Reach behind a step with homes is reach before between the homes. -/
theorem gFrom_home {G G' : BG} (hm : Nat → Nat)
    (hedge : ∀ x b' j, G' x = some b' → j ∈ getJmps b'.fin → GFrom G (hm x) (hm j.there))
    {x z : Nat} (h : GFrom G' x z) : GFrom G (hm x) (hm z) := by
  induction h with
  | refl x => exact GFrom.refl _
  | step hb hj _ ih => exact GFrom.trans (hedge _ _ _ hb hj) ih

/-- "Defined at or below" behind a step with homes: at or below the home before, or a new definition. -/
theorem DefB.home {G G' : BG} (hm : Nat → Nat) (N : Nat → Prop)
    (hedge : ∀ x b' j, G' x = some b' → j ∈ getJmps b'.fin → GFrom G (hm x) (hm j.there))
    (hdefs : ∀ z bz r, G' z = some bz → r ∈ blockDefs bz → DefB G (hm z) r ∨ N r)
    {x r : Nat} (h : DefB G' x r) : DefB G (hm x) r ∨ N r := by
  obtain ⟨z, bz, hg, hz, hr⟩ := h
  rcases hdefs z bz r hz hr with ⟨w, bw, hgw, hw, hrw⟩ | hn
  · exact Or.inl ⟨w, bw, GFrom.trans (gFrom_home hm hedge hg) hgw, hw, hrw⟩
  · exact Or.inr hn

/-- **(ARG-ND) of a step with homes.**  `Old`: the blocks whose jumps with arguments are jumps of the same block
before, to targets that are their own homes, passing nothing of `N`. -/
theorem ArgND.home {G G' : BG} (h0 : ArgND G) (hm : Nat → Nat) (N : Nat → Prop) (Old : Nat → Prop)
    (hedge : ∀ x b' j, G' x = some b' → j ∈ getJmps b'.fin → GFrom G (hm x) (hm j.there))
    (hdefs : ∀ z bz r, G' z = some bz → r ∈ blockDefs bz → DefB G (hm z) r ∨ N r)
    (hold : ∀ y b' j r, Old y → G' y = some b' → j ∈ getJmps b'.fin → some r ∈ j.args →
      (∃ b, G y = some b ∧ j ∈ getJmps b.fin) ∧ hm j.there = j.there ∧ ¬ N r)
    (hnew : ∀ y b' j r, ¬ Old y → G' y = some b' → j ∈ getJmps b'.fin → some r ∈ j.args → ¬ DefB G' j.there r) :
    ArgND G' := by
  intro y b' j hb' hj r hr hd
  by_cases hy : Old y
  · obtain ⟨⟨b, hb, hj0⟩, hmt, hn⟩ := hold y b' j r hy hb' hj hr
    rcases DefB.home hm N hedge hdefs hd with h1 | h1
    · rw [hmt] at h1
      exact h0 y b j hb hj0 r hr h1
    · exact hn h1
  · exact hnew y b' j r hy hb' hj hr hd

/-- **(ARG-NS) of a step with homes**, toward a target `t'` whose home is the target `t` before. -/
theorem ArgNS.home {G G' : BG} {t t' : Nat} {s s' : List Nat} (h0 : ArgNS G t s) (hm : Nat → Nat)
    (Old : Nat → Prop)
    (hedge : ∀ x b' j, G' x = some b' → j ∈ getJmps b'.fin → GFrom G (hm x) (hm j.there))
    (ht : hm t' = t)
    (hold : ∀ y b' j r, Old y → G' y = some b' → j ∈ getJmps b'.fin → some r ∈ j.args → r ∈ s' →
      (∃ b, G y = some b ∧ j ∈ getJmps b.fin) ∧ hm j.there = j.there ∧ r ∈ s)
    (hnew : ∀ y b' j r, ¬ Old y → G' y = some b' → j ∈ getJmps b'.fin → some r ∈ j.args →
      GFrom G' j.there t' → r ∉ s') :
    ArgNS G' t' s' := by
  intro y b' j hb' hj r hr hg hrs
  by_cases hy : Old y
  · obtain ⟨⟨b, hb, hj0⟩, hmt, hs⟩ := hold y b' j r hy hb' hj hr hrs
    have h1 := gFrom_home hm hedge hg
    rw [hmt, ht] at h1
    exact h0 y b j hb hj0 r hr h1 hs
  · exact hnew y b' j r hy hb' hj hr hg hrs

/-! ## 2. A step that keeps the labels and the jumps -/

/-- **(ARG-ND) of a step that keeps the labels and the jumps**: a block defines what it defined, or registers
`N k` that no jump toward the block `k` passes. -/
theorem ArgND.of_defs {G G' : BG} (h0 : ArgND G) (N : Nat → Nat → Prop)
    (hb : ∀ k b', G' k = some b' → ∃ b, G k = some b ∧ (∀ j, j ∈ getJmps b'.fin → j ∈ getJmps b.fin) ∧
      ∀ r ∈ blockDefs b', r ∈ blockDefs b ∨ N k r)
    (hN : ∀ y b j r k, G y = some b → j ∈ getJmps b.fin → some r ∈ j.args → GFrom G j.there k → ¬ N k r) :
    ArgND G' := by
  intro y b' j hb' hj r hr hd
  obtain ⟨z, bz, hg, hz, hrz⟩ := hd
  obtain ⟨b, hbG, hjj, _⟩ := hb y b' hb'
  have hg0 : GFrom G j.there z := gFrom_congr (fun k bk hk => by
    obtain ⟨b0, h1, h2, _⟩ := hb k bk hk
    exact ⟨b0, h1, fun j hj => ⟨j, h2 j hj, rfl⟩⟩) hg
  obtain ⟨bz0, hz0, _, hd⟩ := hb z bz hz
  rcases hd r hrz with h1 | h1
  · exact h0 y b j hbG (hjj j hj) r hr ⟨z, bz0, hg0, hz0, h1⟩
  · exact hN y b j r z hbG (hjj j hj) hr hg0 h1

/-- **(ARG-NS) of a step that keeps the labels and the jumps**: the sure registers behind are sure registers
before, or registers that no jump passes. -/
theorem ArgNS.of_jumps {G G' : BG} {t : Nat} {s s' : List Nat} (h0 : ArgNS G t s)
    (hb : ∀ k b', G' k = some b' → ∃ b, G k = some b ∧ ∀ j, j ∈ getJmps b'.fin → j ∈ getJmps b.fin)
    (hs : ∀ r ∈ s', r ∈ s ∨ ∀ y b j, G y = some b → j ∈ getJmps b.fin → some r ∉ j.args) :
    ArgNS G' t s' := by
  intro y b' j hb' hj r hr hg hrs
  obtain ⟨b, hbG, hjj⟩ := hb y b' hb'
  have hg0 : GFrom G j.there t := gFrom_congr (fun k bk hk => by
    obtain ⟨b0, h1, h2⟩ := hb k bk hk
    exact ⟨b0, h1, fun j hj => ⟨j, h2 j hj, rfl⟩⟩) hg
  rcases hs r hrs with h1 | h1
  · exact h0 y b j hbG (hjj j hj) r hr hg0 h1
  · exact h1 y b j hbG (hjj j hj) hr

/-- A way into a block `o` that the block `k` alone jumps to starts at `o` or passes `k`. -/
theorem gFrom_pred1 {G : BG} {o k : Nat}
    (hp : ∀ y b j, G y = some b → j ∈ getJmps b.fin → j.there = o → y = k) {x : Nat} (h : GFrom G x o) :
    x = o ∨ GFrom G x k := by
  have key : ∀ x z, GFrom G x z → z = o → x = o ∨ GFrom G x k := by
    intro x z hg
    induction hg with
    | refl x => intro e; exact Or.inl e
    | @step x z b j hb hj _ ih =>
      intro e
      rcases ih e with h1 | h1
      · have hx : x = k := hp x b j hb hj h1
        exact Or.inr (by rw [hx]; exact GFrom.refl _)
      · exact Or.inr (GFrom.step hb hj h1)
  exact key x o h rfl

/-! ## 3. A new block that nothing jumps to -/

/-- From a block that is not the new block, the ways behind are ways before and do not end at the new block. -/
theorem gFrom_emit {G G' : BG} {n : Nat} {b : Blob} (hG' : ∀ k, G' k = if k = n then some b else G k)
    (hno : ∀ y b0 j, G y = some b0 → j ∈ getJmps b0.fin → j.there ≠ n) {x z : Nat} (h : GFrom G' x z)
    (hx : x ≠ n) : GFrom G x z ∧ z ≠ n := by
  induction h with
  | refl x => exact ⟨GFrom.refl x, hx⟩
  | @step x z bx j hbx hj _ ih =>
    have hb0 : G x = some bx := by rw [hG' x, if_neg hx] at hbx; exact hbx
    obtain ⟨h1, h2⟩ := ih (hno x bx j hb0 hj)
    exact ⟨GFrom.step hb0 hj h1, h2⟩

/-- **(ARG-ND) of a new block that nothing jumps to**: its jumps pass nothing that is defined at or below their
targets before. -/
theorem ArgND.emit {G G' : BG} {n : Nat} {b : Blob} (h0 : ArgND G)
    (hG' : ∀ k, G' k = if k = n then some b else G k)
    (hno : ∀ y b0 j, G y = some b0 → j ∈ getJmps b0.fin → j.there ≠ n)
    (hself : ∀ j ∈ getJmps b.fin, j.there ≠ n)
    (hnew : ∀ j ∈ getJmps b.fin, ∀ r, some r ∈ j.args → ¬ DefB G j.there r) : ArgND G' := by
  intro y b' j hb' hj r hr hd
  obtain ⟨z, bz, hg, hz, hrz⟩ := hd
  by_cases hy : y = n
  · rw [hG' y, if_pos hy] at hb'
    cases hb'
    obtain ⟨h1, h2⟩ := gFrom_emit hG' hno hg (hself j hj)
    rw [hG' z, if_neg h2] at hz
    exact hnew j hj r hr ⟨z, bz, h1, hz, hrz⟩
  · rw [hG' y, if_neg hy] at hb'
    obtain ⟨h1, h2⟩ := gFrom_emit hG' hno hg (hno y b' j hb' hj)
    rw [hG' z, if_neg h2] at hz
    exact h0 y b' j hb' hj r hr ⟨z, bz, h1, hz, hrz⟩

/-- **(ARG-NS) toward a new block that nothing jumps to**: no jump's target reaches it. -/
theorem ArgNS.emit_new {G G' : BG} {n : Nat} {b : Blob} (hG' : ∀ k, G' k = if k = n then some b else G k)
    (hno : ∀ y b0 j, G y = some b0 → j ∈ getJmps b0.fin → j.there ≠ n)
    (hself : ∀ j ∈ getJmps b.fin, j.there ≠ n) (s : List Nat) : ArgNS G' n s := by
  intro y b' j hb' hj r hr hg _
  have hne : j.there ≠ n := by
    by_cases hy : y = n
    · rw [hG' y, if_pos hy] at hb'
      cases hb'
      exact hself j hj
    · rw [hG' y, if_neg hy] at hb'
      exact hno y b' j hb' hj
  exact (gFrom_emit hG' hno hg hne).2 rfl

/-- **(ARG-NS) toward an old block behind a new block**: the jumps of the new block pass no sure register. -/
theorem ArgNS.emit_old {G G' : BG} {n t : Nat} {b : Blob} {s : List Nat} (h0 : ArgNS G t s)
    (hG' : ∀ k, G' k = if k = n then some b else G k)
    (hno : ∀ y b0 j, G y = some b0 → j ∈ getJmps b0.fin → j.there ≠ n)
    (hself : ∀ j ∈ getJmps b.fin, j.there ≠ n)
    (hnew : ∀ j ∈ getJmps b.fin, ∀ r, some r ∈ j.args → r ∉ s) : ArgNS G' t s := by
  intro y b' j hb' hj r hr hg hrs
  by_cases hy : y = n
  · rw [hG' y, if_pos hy] at hb'
    cases hb'
    exact hnew j hj r hr hrs
  · rw [hG' y, if_neg hy] at hb'
    exact h0 y b' j hb' hj r hr (gFrom_emit hG' hno hg (hno y b' j hb' hj)).1 hrs

/-! ## 4. The reach among old blocks, from the law -/

/-- The open code of a state as a graph. -/
abbrev opG (s : GenSf TM) : BG := fun k => HoonMap.get (unpM s.g) k

/-- **A call does not grow the reach from an old block to an old block** (in the open code): from the frame of
the edges with homes (`PostN1.edges`), (FRONT) and the places of the entries of the goal's need. -/
theorem postN1_reachOld {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (hok : StOK sa) (G : GoalN sa laz th) (P : PostN1 sa sb laz th region nex) {a b : Nat}
    (ha : a < sa.g.bo) (hb : b < sa.g.bo) (h : GFrom (opG sb) a b) : GFrom (opG sa) a b := by
  obtain ⟨f, H⟩ := P.edges hok.elt
  -- an old block of a bond keeps its terminator: a jump of it behind is a jump of it before
  have hfr : ∀ x c bx j, HoonMap.get sa.soft x = some c → opG sb x = some bx → j ∈ getJmps bx.fin →
      ∃ b0, opG sa x = some b0 ∧ j ∈ getJmps b0.fin := by
    intro x c bx j hc hbx hj
    have hk := hok.soft.key x c hc
    cases hraw : HoonMap.get sa.g.blocks x with
    | none => rw [hraw] at hk; cases hk
    | some b0 =>
      have hu : HoonMap.get (unpM sa.g) x = some (renBlob (unproxy sa.g.cond) b0) := by rw [get_unpM, hraw]; rfl
      obtain ⟨K, hK⟩ := P.front x _ (hok.lab x b0 hraw).1 hu (fun q hq e => by
        have h1 := (G.ent q hq).soft_none hok
        rw [e, hc] at h1
        cases h1)
      have e : bx = _ := Option.some.inj (hbx.symm.trans hK)
      subst e
      exact ⟨_, hu, hj⟩
  have key : ∀ x z, GFrom (opG sb) x z → z < sa.g.bo →
      (x < sa.g.bo → GFrom (opG sa) x z) ∧
      (∀ c, sa.g.bo ≤ x → f x = some c → HoonMap.get sa.soft c = none → GFrom (opG sa) c z) := by
    intro x z hg
    induction hg with
    | refl x => intro hz; exact ⟨fun _ => GFrom.refl x, fun c hx _ _ => absurd hz (Nat.not_lt.2 hx)⟩
    | @step x z bx j hbx hj _ ih =>
      intro hz
      obtain ⟨ih1, ih2⟩ := ih hz
      have he : Edge sb x j.there := Or.inl ⟨bx, j, hbx, hj, rfl⟩
      refine ⟨fun hx => ?_, fun c hx hc hsc => ?_⟩
      · rcases H.old x j.there hx he with ⟨hy, he0⟩ | ⟨hy, hh⟩
        · obtain ⟨b0, j0, hb0, hj0, e⟩ : ∃ b0 j0, opG sa x = some b0 ∧ j0 ∈ getJmps b0.fin ∧
              j0.there = j.there := by
            rcases he0 with h1 | ⟨c, hc, _⟩
            · exact h1
            · obtain ⟨b0, hb0, hjb⟩ := hfr x c bx j hc hbx hj
              exact ⟨b0, j, hb0, hjb, rfl⟩
          exact GFrom.step hb0 hj0 (by rw [e]; exact ih1 hy)
        · have hs : HoonMap.get sa.soft x = none := by
            cases hsx : HoonMap.get sa.soft x with
            | none => rfl
            | some c =>
              obtain ⟨b0, hb0, hjb⟩ := hfr x c bx j hsx hbx hj
              exact absurd (Edge.lt hok (Or.inl ⟨b0, j, hb0, hjb, rfl⟩)).2 (Nat.not_lt.2 hy)
          exact ih2 x hy hh hs
      · rcases H.home x j.there c hx hc he with ⟨hy, hh⟩ | ⟨hy, he0⟩
        · exact ih2 c hy hh hsc
        · rcases he0 with ⟨b0, j0, hb0, hj0, e⟩ | ⟨c', hc', _⟩
          · exact GFrom.step hb0 hj0 (by rw [e]; exact ih1 hy)
          · rw [hsc] at hc'; cases hc'
  exact (key a b h hb).1 ha

/-- The reach of a view is reach in the open code. -/
theorem gFrom_viewE {ents : List (LazyEnt LS)} {s : GenSf TM} {x z : Nat} (h : GFrom (viewE ents s) x z) :
    GFrom (opG s) x z :=
  gFrom_congr (fun k b' hk => by
    by_cases h0 : k = 0
    · rw [h0, viewE_zero] at hk; cases hk
    · rw [viewE_ne ents s h0] at hk
      cases hraw : HoonMap.get s.g.blocks k with
      | none => rw [hraw] at hk; cases hk
      | some b =>
        rw [hraw] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        exact ⟨renBlob (unproxy s.g.cond) b, by show HoonMap.get (unpM s.g) k = _; rw [get_unpM, hraw]; rfl,
          fun j hj => ⟨j, hj, rfl⟩⟩) h

/-- Reach in the open code is the reach of a view, when the label 0 is no block. -/
theorem gFrom_ofViewE {ents : List (LazyEnt LS)} {s : GenSf TM} (h0 : HoonMap.get s.g.blocks 0 = none)
    {x z : Nat} (h : GFrom (opG s) x z) : GFrom (viewE ents s) x z :=
  gFrom_congr (fun k b' hk => by
    have hk' : HoonMap.get (unpM s.g) k = some b' := hk
    rw [get_unpM] at hk'
    cases hraw : HoonMap.get s.g.blocks k with
    | none => rw [hraw] at hk'; cases hk'
    | some b =>
      rw [hraw] at hk'
      simp only [Option.map_some, Option.some.injEq] at hk'
      subst hk'
      have hk0 : k ≠ 0 := fun e => by rw [e, h0] at hraw; cases hraw
      exact ⟨⟨b.par.map (unproxy s.g.cond),
        fillOps (entOwnL ents s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
          fillOps (entSoftL ents s k), renFin (unproxy s.g.cond) b.fin⟩,
        by rw [viewE_ne ents s hk0, hraw]; rfl, fun j hj => ⟨j, hj, rfl⟩⟩) h

/-- **(X-3) / (F-3) closed**: behind a call, an old block reaches an old block in the view only if it did in the
view before. -/
theorem postN1_reachOldView {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (hok : StOK sa) (G : GoalN sa laz th) (P : PostN1 sa sb laz th region nex)
    (h0 : HoonMap.get sa.g.blocks 0 = none) (E E' : List (LazyEnt LS)) {a b : Nat}
    (ha : a < sa.g.bo) (hb : b < sa.g.bo) (h : GFrom (viewE E' sb) a b) : GFrom (viewE E sa) a b :=
  gFrom_ofViewE h0 (postN1_reachOld hok G P ha hb (gFrom_viewE h))

/-! ## 4b. A region put anew, with new registers: the form for the cut

`Live.region` of `RunViewOfKit2.lean` leaves, outside the region, "certified at a region block that the block
reaches".  The form below closes that: `N` is a set of registers that may be live anywhere behind (the new
registers of the step: the site shows apart that the head handed back defines them or hands them back), the
certificate `Av` of a region block that a block outside jumps to gives "live there before, or of `N`", and what is
live behind outside the region is live before or of `N`.  No reach is named.

THE CERTIFICATE OF THE CUT of `+meet-lax` (by reading `meetLax`, `forkNeed`, `insertHop`, `CompLazyRun.lean` 364,
249, 210; not a theorem here).  Before: `o ↦ ⟨[], P ++ B, fin⟩` (`P`: the fills of the entries at `o`, among them
the registers `T` of the need that is met).  Behind: `o ↦ ⟨[], P', hop oif⟩` (`P'`: the fills that stay, those of
the entries in flight), `oif ↦ ⟨[], [], brz g o0 o1⟩`, `o0, o1 ↦ ⟨[], [], hop ⟨new registers, barg⟩⟩`,
`barg ↦ ⟨T, [], hop oin⟩`, `oin ↦ ⟨[], B, fin⟩`.  Region: the five new labels and `o`.  With `D` the registers
that `P` defines:
`Av oin r := Live G o r ∨ r ∈ D ∨ N r`; `Av barg r`, `Av o0 r`, `Av o1 r`, `Av oif r := Live G o r ∨ (r ∈ D ∧ r ∉ T)
∨ N r`; `Av o r := Live G o r ∨ N r`; `N`: the new registers (the flag and the registers of the need `l`, the
registers of `+fork-need`).  The one region block that a block outside jumps to is `o`.  A cut of `o0` or `o1`
again (the recursion of `+meet`) is one more step of the same kind on the graph behind. -/

/-- **(K-REGION-N)**: the blocks at the labels of `C` are put anew; `Av` certifies them; `N`: registers that may be
live anywhere behind.  What is live behind outside the region is live before, or of `N`. -/
theorem Live.regionN {G G' : BG} (C : Nat → Prop) (Av : Nat → Nat → Prop) (N : Nat → Prop)
    (hout : ∀ k, ¬ C k → G' k = G k)
    (hentry : ∀ x b j, ¬ C x → G x = some b → j ∈ getJmps b.fin → C j.there → ∀ r, Av j.there r →
      Live G j.there r ∨ N r)
    (hread : ∀ k b', C k → G' k = some b' → ∀ i r, ReadAt b' i r →
      Av k r ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst)
    (hin : ∀ k b' j, C k → G' k = some b' → j ∈ getJmps b'.fin → C j.there → ∀ r, Av j.there r →
      Av k r ∨ r ∈ blockDefs b')
    (hexit : ∀ k b' j, C k → G' k = some b' → j ∈ getJmps b'.fin → ¬ C j.there →
      ∀ r, Live G j.there r ∨ N r → Av k r ∨ r ∈ blockDefs b')
    {k r : Nat} (h : Live G' k r) : (C k → Av k r) ∧ (¬ C k → Live G k r ∨ N r) := by
  classical
  have hS : Scope G' (fun k r => (C k ∧ Av k r) ∨ (¬ C k ∧ (Live G k r ∨ N r))) := by
    refine ⟨fun o b j hb hj r hr => ?_, fun o b i r hb hr => ?_⟩
    · by_cases hC : C o
      · rcases hr with ⟨hCj, ha⟩ | ⟨hnCj, hl⟩
        · rcases hin o b j hC hb hj hCj r ha with h1 | h1
          · exact Or.inl (Or.inl ⟨hC, h1⟩)
          · exact Or.inr h1
        · rcases hexit o b j hC hb hj hnCj r hl with h1 | h1
          · exact Or.inl (Or.inl ⟨hC, h1⟩)
          · exact Or.inr h1
      · have hb0 : G o = some b := by rw [← hout o hC]; exact hb
        have hlive : Live G j.there r ∨ N r := by
          rcases hr with ⟨hCj, ha⟩ | ⟨_, hl⟩
          · exact hentry o b j hC hb0 hj hCj r ha
          · exact hl
        rcases hlive with hl | hn
        · rcases (Live.scope G).edge o b j hb0 hj r hl with h1 | h1
          · exact Or.inl (Or.inr ⟨hC, Or.inl h1⟩)
          · exact Or.inr h1
        · exact Or.inl (Or.inr ⟨hC, Or.inr hn⟩)
    · by_cases hC : C o
      · rcases hread o b hC hb i r hr with h1 | h1
        · exact Or.inl (Or.inl ⟨hC, h1⟩)
        · exact Or.inr h1
      · have hb0 : G o = some b := by rw [← hout o hC]; exact hb
        rcases (Live.scope G).read o b i r hb0 hr with h1 | h1
        · exact Or.inl (Or.inr ⟨hC, Or.inl h1⟩)
        · exact Or.inr h1
  have key := Live.le hS h
  exact ⟨fun hC => key.elim (fun x => x.2) (fun x => absurd hC x.1),
    fun hC => key.elim (fun x => absurd x.1 hC) (fun x => x.2)⟩

/-! ## 4c. (RAW-ONCE) of a region put anew (the cut: the body of the cut block moves to a new label) -/

/-- **(RAW-ONCE) of a step that puts the blocks at the labels of `C` anew** and leaves the others: every region
block defines a register at one place, two region blocks define no register in common, and a region block
defines no register that a block outside defines.  (`RawOnce.put` is the case of one label.) -/
theorem RawOnce.region {s s' : GenSf TM} (h : RawOnce s) (C : Nat → Prop)
    (hout : ∀ k, ¬ C k → HoonMap.get s'.g.blocks k = HoonMap.get s.g.blocks k)
    (h1 : ∀ k b', C k → HoonMap.get s'.g.blocks k = some b' → BlkOnce b')
    (h2 : ∀ k k' b b', C k → C k' → k ≠ k' → HoonMap.get s'.g.blocks k = some b →
      HoonMap.get s'.g.blocks k' = some b' → ∀ r ∈ blockDefs b, r ∉ blockDefs b')
    (h3 : ∀ k b', C k → HoonMap.get s'.g.blocks k = some b' → ∀ r ∈ blockDefs b', ∀ k0 b0, ¬ C k0 →
      HoonMap.get s.g.blocks k0 = some b0 → r ∉ blockDefs b0) : RawOnce s' := by
  classical
  unfold RawOnce at h ⊢
  refine onceAll_of_blocks (fun k b hb => ?_) (fun k k' b bk hne hb hbk r hr hrk => ?_)
  · by_cases hk : C k
    · exact h1 k b hk hb
    · rw [hout k hk] at hb
      exact OnceAll.blk h hb
  · by_cases hk : C k
    · by_cases hk' : C k'
      · exact h2 k k' b bk hk hk' hne hb hbk r hr hrk
      · rw [hout k' hk'] at hbk
        exact h3 k b hk hb r hr k' bk hk' hbk hrk
    · rw [hout k hk] at hb
      by_cases hk' : C k'
      · exact h3 k' bk hk' hbk r hrk k b hk hb hr
      · rw [hout k' hk'] at hbk
        exact OnceAll.apart h hne hb hbk r hr hrk

/-! ## 5. (SRC-ND): the step form

(SRC-ND) is no consequence of (FAM-HOME) or of `rsrc`: those speak of the registers of the family of a call, and
the source of a request is none of them (`Home.src`); (SRC-BOND) of the walk's law (`eSrcBond`) covers the body of
the block of the bond only.  The source of a request stands for a register of a need in flight (the atom of
`+collapse-lazy-atom` or of `+crash-need` at a soft label), which the code ABOVE the head defines later; what must
not happen is a definition of it at or below the block of the bond: an op in front of a block there, a parameter of
a `barg` there, or the fill of an entry there.  So it is a field in the shape of `ArgField`, over the entries in
flight.

The written refutation attempt by a hand-built `F`: `F := [⟨o', [], this r⟩]` with `o'` a block below the block of
a bond and `r` the goal's sure register, toward a goal whose entry at a soft label of that call
`+collapse-lazy-atom` collapses into `r`: before no request has the source `r`; behind one has, and the fill of `r`
at `o'` defines it below the bond.  It refutes the field without the last hypothesis on `F` (the registers of the
entries in flight are none of the goal's need: true of the walk's riders, `RidersApart`), which is therefore in
the text.  A register at `re-gen` in `F` is refused as in `ArgField`. -/

/-- (SRC-ND) on a graph `G` beside the state `s`: the source of a recorded request of an open soft call, read
through the proxies, is defined by nothing at or below the block of the bond. -/
def SrcNDv (G : BG) (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, ¬ DefB G o (unproxy s.g.cond q.1)

/-- (SRC-ND) of the view of `(nex, s)` is `SrcNDv` at that view. -/
theorem srcND_iff (nex : NextL LS) (s : GenSf TM) : SrcND nex s ↔ SrcNDv (preViewN nex s) s := Iff.rfl

/-- **The step of (SRC-ND).**  `N`: the new definitions.  At or below the block of a bond that is open behind,
what is defined behind was defined before or is of `N`; a request behind is a request before with the same source
that is none of `N`, or its source is defined by nothing at or below the block of its bond (a request that the
step records). -/
theorem SrcNDv.step {G G' : BG} {s s' : GenSf TM} (h0 : SrcNDv G s) (N : Nat → Prop)
    (hdef : ∀ o x, (HoonMap.get s'.soft o).isSome = true → DefB G' o x → DefB G o x ∨ N x)
    (hreq : ∀ o c' q, HoonMap.get s'.soft o = some c' → q ∈ c'.req →
      (∃ c, HoonMap.get s.soft o = some c ∧ q ∈ c.req ∧
        unproxy s'.g.cond q.1 = unproxy s.g.cond q.1 ∧ ¬ N (unproxy s.g.cond q.1)) ∨
      ¬ DefB G' o (unproxy s'.g.cond q.1)) : SrcNDv G' s' := by
  intro o c' hc' q hq hd
  rcases hreq o c' q hc' hq with ⟨c, hc, hqc, e, hn⟩ | h1
  · rw [e] at hd
    rcases hdef o _ (by rw [hc']; rfl) hd with h2 | h2
    · exact h0 o c hc q hqc h2
    · exact hn h2
  · exact h1 hd

/-- **(SRC-ND) as the field of `PostN0 sa sb laz th region nex`** (the proposed text, in the shape of `ArgField`). -/
def SrcField (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (nex : NextL LS) : Prop :=
  ∀ F : List (LazyEnt LS), FlightOK sa F → FlightApart sa laz F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re ∧ r ∉ lazyRegs laz) →
    SrcNDv (viewE (laz.ents ++ F) sa) sa → SrcNDv (viewE (nex.laz.ents ++ F) sb) sb

/-- **(SRC-ND) as the field of `Post sa sb goal region nex`** for a flat goal. -/
def SrcFieldFlat (sa sb : GenSf TM) (nex : NextL LS) : Prop :=
  ∀ F : List (LazyEnt LS), FlightOK sa F → (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) →
    SrcNDv (viewE F sa) sa → SrcNDv (viewE (nex.laz.ents ++ F) sb) sb

/-- The flat field of a top run from a state with no soft call gives `SrcNDv` at the end view. -/
theorem SrcFieldFlat.srcND {sa sb : GenSf TM} {nex : NextL LS} (h : SrcFieldFlat sa sb nex)
    (h0 : ∀ o, HoonMap.get sa.soft o = none) : SrcNDv (viewE nex.laz.ents sb) sb := by
  have h1 := h [] (fun e he => by cases he) (fun e he => by cases he)
    (fun o c hc => by rw [h0 o] at hc; cases hc)
  rwa [List.append_nil] at h1

/-- **(SRC-ND) of the view from `SrcNDv` of the view without its block 0** (the twin of `argND_preViewN`): no jump
goes to the label 0 and the block of a bond is not at the label 0.  With `preViewN_psrcA` this is the field `psrc`
from `SrcFieldFlat` of a top run. -/
theorem srcND_preViewN {nex : NextL LS} {s : GenSf TM} (h : SrcNDv (viewE nex.laz.ents s) s)
    (h0 : ∀ o b j, preViewN nex s o = some b → j ∈ getJmps b.fin → j.there ≠ 0)
    (hk : ∀ o c, HoonMap.get s.soft o = some c → o ≠ 0) : SrcND nex s := by
  intro o c hc q hq hd
  obtain ⟨z, bz, hz, hbz, hdz⟩ := hd
  obtain ⟨hz', hz0⟩ := gFrom_noZero h0 hz (hk o c hc)
  rw [noZero_preViewN] at hz'
  have hbzV : viewE nex.laz.ents s z = some bz := by rw [← noZero_preViewN, noZero_ne _ hz0]; exact hbz
  exact h o c hc q hq ⟨z, bz, hz', hbzV, hdz⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.Live.regionN
#print axioms Formalization.SkaModel.Total.RawOnce.region
#print axioms Formalization.SkaModel.Total.SrcNDv.step
#print axioms Formalization.SkaModel.Total.srcND_preViewN
#print axioms Formalization.SkaModel.Total.SrcFieldFlat.srcND
#print axioms Formalization.SkaModel.Total.gFrom_home
#print axioms Formalization.SkaModel.Total.ArgND.home
#print axioms Formalization.SkaModel.Total.ArgNS.home
#print axioms Formalization.SkaModel.Total.ArgND.of_defs
#print axioms Formalization.SkaModel.Total.ArgNS.of_jumps
#print axioms Formalization.SkaModel.Total.gFrom_pred1
#print axioms Formalization.SkaModel.Total.ArgND.emit
#print axioms Formalization.SkaModel.Total.ArgNS.emit_new
#print axioms Formalization.SkaModel.Total.ArgNS.emit_old
#print axioms Formalization.SkaModel.Total.postN1_reachOld
#print axioms Formalization.SkaModel.Total.postN1_reachOldView

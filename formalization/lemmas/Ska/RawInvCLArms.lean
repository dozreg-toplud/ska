import lemmas.Ska.RawInvCLCollapse
import lemmas.Ska.CompCollapsePre

/-!
# The run-level liveness with calls: the arms that emit a local block

README Gaps 14 (b), track D.  The cases `%3`, `%4`, `%5` under `%done` and
`%pick` emit one block after fresh registers, with the goal of the sub-run at
it, and run the operand for that goal: no walk.

* **`liveC_emitG`**: the liveness spec of such a block, from what it reads
  and where it jumps.
* `liveRun_then`: the local block's `IL` and `LiveC`, then the sub-run's
  `LiveRun`, compose.
* **`liveRun_n4_done`**, **`liveRun_n4_pick`**: `%4` under `%done` and
  `%pick`, both halves, from `LiveRun` of the operand.
* `CollapseSpecL`: what `+collapse-lazy-atom` must give under `%next` (the
  goal "`r` at `there`" with `IL`, and its `LiveC` against `%next laz th`);
  `collapseL_none` (its `~` branch), `lazK_none`, `il_emitGoal'` (old
  definitions that are no key); **`liveRun_n4`**: `%4` under every goal
  from `CollapseSpecL`.
* `liveRun_clq` (the `%clq` block for a `%pick` goal), `doneBlocks_spec`,
  `il_regoal`, `liveK_dead`; `ForlSpecL`: what `+forl` must give;
  **`liveRun_n3`**: `%3` under every goal from `CollapseSpecL` and
  `ForlSpecL`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The liveness spec of a fresh block with the goal `ofSure s` at it**: a
register it reads first that the need does not define, and a register live
past one of its jumps (each below `bo`) that it does not define, are ones the
outer goal may leave live. -/
theorem liveC_emitG {K : Nat → Nat → Prop} {goal : CGoalL S} {g0 : Comp.Gen Map} (hI : IL K goal g0) (R : Nat)
    (b : Blob) (s : Sure S)
    (hb : ∀ r, BlockRF (renBlob (unproxy g0.cond) b) r → ¬ NMem s.ned r → GLiveKL (unpM g0) K goal r)
    (hj : ∀ j ∈ getJmps (renBlob (unproxy g0.cond) b).fin, j.there < g0.bo ∧
      ∀ r, LiveK (unpM g0) K j.there r → r ∉ blockDefs (renBlob (unproxy g0.cond) b) → ¬ NMem s.ned r →
        GLiveKL (unpM g0) K goal r) :
    LiveC K goal g0 (({ g0 with re := R } : Comp.Gen Map).emitted b) ⟨ofSure s, jmp0 g0.bo⟩ := by
  have hd : g0.drop = false := hI.ats.1
  have hget := unpM_emitted_self (g := { g0 with re := R }) hd b
  intro y hl
  cases hl with
  | here hb' hr hk' =>
    have hb2 := hget.symm.trans hb'
    cases hb2
    exact hb y hr (fun hm => hk' (Or.inr (lazK_ofSure.mpr ⟨rfl, hm⟩)))
  | next hb' hjj hl hdf hk' =>
    have hb2 := hget.symm.trans hb'
    cases hb2
    obtain ⟨hlt, hJ⟩ := hj _ hjj
    refine hJ y ?_ hdf (fun hm => hk' (Or.inr (lazK_ofSure.mpr ⟨rfl, hm⟩)))
    exact (liveK_frameP hI.downU (fun x hx => (unpM_emitted_ne (g := { g0 with re := R }) hd _
      (Nat.ne_of_lt hx)).trans rfl) hlt).mp (hl.mono fun _ _ hk => Or.inl hk)

/-- No key of `cond` at or above `re` under `IL`. -/
theorem IL.cond_ge {K : Nat → Nat → Prop} {goal : CGoalL S} {g : Comp.Gen Map} (h : IL K goal g) {x : Nat}
    (hx : g.re ≤ x) : HoonMap.get g.cond x = Option.none := by
  cases e : HoonMap.get g.cond x with
  | none => rfl
  | some v => have := (h.cond _ v e).1; omega

/-! ## `%4` under `%done` and `%pick` -/

/-! ## `%4` under `%next` -/

/-- **`il_emitGoal` with old definitions**: the block may define registers
below `re` that are no key of `cond`. -/
theorem il_emitGoal' {K : Nat → Nat → Prop} {goal : CGoalL S} {g : Comp.Gen Map} (hI : IL K goal g) {R : Nat}
    (hR : g.re ≤ R) {b : Blob} {s : Sure S} (hp : b.par = []) (hbat : BATC g.blocks b) (hin : BlobIn (· < R) b)
    (hdef : ∀ r ∈ blockDefs b, HoonMap.get g.cond r = Option.none)
    (hs : ∀ r, NMem s.ned r → g.re ≤ r ∧ r < R ∧ r ∉ blockDefs b)
    (hds : Distinct s.ned) :
    IL K (CGoalL.next (ofSure s) (jmp0 g.bo)) (({ g with re := R } : Comp.Gen Map).emitted b) := by
  have hd : g.drop = false := hI.ats.1
  have A : ATS ({ g with re := R } : Comp.Gen Map) := hI.ats
  obtain ⟨A1, -, hget⟩ := ats_emit A hbat
  have hfree : HoonMap.get g.blocks g.bo = Option.none := hI.ats.free
  have hD : ∀ r, Defd (({ g with re := R } : Comp.Gen Map).emitted b).blocks r ↔ Defd g.blocks r ∨ r ∈ blockDefs b :=
    fun r => by
      show Defd (if g.drop then g.blocks else HoonMap.put g.blocks g.bo b) r ↔ _
      simp only [hd, Bool.false_eq_true, if_false]
      exact defd_put hfree
  refine ⟨A1, fun k b' hb' => ?_, fun k v hk => ?_, hI.kvan.mono (Nat.le_succ _), ?_⟩
  · rw [em_get (g := ({ g with re := R } : Comp.Gen Map)) hd] at hb'
    split at hb'
    · cases hb'; exact hin
    · exact (hI.regs k b' hb').mono fun x hx => Nat.lt_of_lt_of_le hx hR
  · obtain ⟨k1, k2, k3, k4, k5⟩ := hI.cond k v hk
    refine ⟨Nat.lt_of_lt_of_le k1 hR, fun hdk => ?_, fun hg => ?_, Nat.lt_of_lt_of_le k4 hR, k5⟩
    · rcases (hD k).mp hdk with h | h
      · exact k2 h
      · have e := hdef k h
        have hk' : HoonMap.get g.cond k = some v := hk
        rw [e] at hk'; cases hk'
    · have := (hs k (gregL_ofSure.mp hg)).1; omega
  · refine ⟨⟨b, hget, hp, rfl⟩, ?_, fun e he => ?_⟩
    · rw [entries_ofSure]; exact List.pairwise_singleton _ _
    · rw [entries_ofSure, List.mem_singleton] at he
      subst he
      refine ⟨⟨b, hget, hp⟩, hds, fun r hr => ⟨(hs r hr).2.1, fun hdr => ?_⟩⟩
      rcases (hD r).mp hdr with h | h
      · have := defd_lt hI.regs h; have := (hs r hr).1; omega
      · exact (hs r hr).2.2 h

/-- **A none-equivalent lazy need kills nothing.** -/
theorem lazK_none {o : Nat} {laz : Lazy S} (h : noneEquivalentL laz = true) {x r : Nat} : ¬ lazK o laz x r := by
  rintro ⟨e, he, -, hm⟩
  rcases List.mem_cons.mp he with rfl | he
  · rw [(noneEq_sure h).1] at hm; exact hm
  · rw [(noneEq_sure (noneEq_entries laz h e he)).1] at hm; exact hm

/-- **What `+collapse-lazy-atom` must give** (the spec that the arms `%3`,
`%4`, `%5` use under `%next`): when it returns `(r, there)`, the goal "`r`
at `there`" holds `IL`, and a register live at `there` with `r` killed there
is one the goal `%next laz th` may leave live. -/
def CollapseSpecL (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop :=
  ∀ (K : Nat → Nat → Prop) (laz : Lazy S) (th : Jmp) (g0 g1 : Comp.Gen Map) (r there : Nat),
    IL K (CGoalL.next laz th) g0 →
    (collapseLazyAtomL ⟨laz, th⟩ : CM Map (Option (Nat × Nat))) g0 = some (some (r, there), g1) →
    IL K (CGoalL.next (ofSure (lazyReg (S := S) r)) (jmp0 there)) g1 ∧
      LiveC K (CGoalL.next laz th) g0 g1 ⟨ofSure (lazyReg (S := S) r), jmp0 there⟩

/-- `+collapse-lazy-atom` that returns `~`: the need is none-equivalent, the
continuation takes no argument, the state is unchanged. -/
theorem collapseL_none {laz : Lazy S} {th : Jmp} {g0 g1 : Comp.Gen Map}
    (h : (collapseLazyAtomL ⟨laz, th⟩ : CM Map (Option (Nat × Nat))) g0 = some (Option.none, g1)) :
    noneEquivalentL laz = true ∧ th.args = [] ∧ g1 = g0 := by
  simp only [collapseLazyAtomL] at h
  by_cases ha : th.args ≠ []
  · rw [if_pos ha] at h; cases h
  · rw [if_neg ha] at h
    simp only [ne_eq, Decidable.not_not] at ha
    by_cases hn : noneEquivalentL laz = true
    · rw [if_pos hn] at h
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨hn, ha, h.2.symm⟩
    · exfalso
      rw [if_neg hn] at h
      obtain ⟨ned, ga, -, h⟩ := bind_some h
      obtain ⟨⟨r, o⟩, gb, -, h⟩ := bind_some h
      obtain ⟨g, gc, hc, h⟩ := bind_some h
      simp only [get_apply, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      split at h
      · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
      · obtain ⟨u, gd, -, h⟩ := bind_some h
        simp only [pure_apply, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h

/-- **The `~` branch of `%4` under `%next`**: a fresh `pro` at the
continuation, which the none-equivalent need does not kill. -/
theorem il_live_none {K : Nat → Nat → Prop} {laz : Lazy S} {th : Jmp} {g0 : Comp.Gen Map}
    (hI : IL K (CGoalL.next laz th) g0) (hn : noneEquivalentL laz = true) (_ha : th.args = []) :
    IL K (CGoalL.next (ofSure (lazyReg (S := S) g0.re)) (jmp0 th.there)) ({ g0 with re := g0.re + 1 } : Comp.Gen Map) ∧
      LiveC K (CGoalL.next laz th) g0 ({ g0 with re := g0.re + 1 } : Comp.Gen Map)
        ⟨ofSure (lazyReg (S := S) g0.re), jmp0 th.there⟩ := by
  obtain ⟨hF, -, -⟩ := (hI.goal : GoalL g0 (CGoalL.next laz th))
  obtain ⟨b, hb, hp, -⟩ := hF
  refine ⟨⟨hI.ats, fun k b' hb' => (hI.regs k b' hb').mono fun x hx => Nat.lt_succ_of_lt hx,
    fun k v hk => ?_, hI.kvan, ⟨b, hb, hp, rfl⟩, ?_, fun e he => ?_⟩, fun y hl => ?_⟩
  · obtain ⟨k1, k2, -, k4, k5⟩ := hI.cond k v hk
    refine ⟨Nat.lt_succ_of_lt k1, k2, fun hg => ?_, Nat.lt_succ_of_lt k4, k5⟩
    have e : k = g0.re := gregL_ofSure.mp hg
    omega
  · rw [entries_ofSure]; exact List.pairwise_singleton _ _
  · rw [entries_ofSure, List.mem_singleton] at he
    subst he
    refine ⟨⟨b, hb, hp⟩, trivial, fun r hr => ?_⟩
    have e : r = g0.re := hr
    subst e
    exact ⟨Nat.lt_succ_self _, fun hdr => by have := defd_lt hI.regs hdr; omega⟩
  · exact hl.mono fun x z hk => hk.imp id fun hz => (lazK_none hn hz).elim

/-! ## `%3` -/

/-- **`IL` under another goal** that asks no register. -/
theorem il_regoal {K : Nat → Nat → Prop} {goal goal' : CGoalL S} {g : Comp.Gen Map} (hI : IL K goal g)
    (hg : GoalL g goal') (hr : ∀ k, ¬ GRegL goal' k) : IL K goal' g :=
  ⟨hI.ats, hI.regs, fun k v hk => let ⟨a, b, _, d, e⟩ := hI.cond k v hk; ⟨a, b, hr k, d, e⟩, hI.kvan, hg⟩

/-- A fresh block that reads nothing first and does not jump: nothing is
live at it. -/
theorem liveK_dead {bl : Map Blob} {K : Nat → Nat → Prop} {k : Nat} {b : Blob} (hb : HoonMap.get bl k = some b)
    (hr : ∀ r, ¬ BlockRF b r) (hj : getJmps b.fin = []) (r : Nat) : ¬ LiveK bl K k r := by
  intro hl
  cases hl with
  | here hb' hr' _ => rw [hb] at hb'; cases hb'; exact hr r hr'
  | next hb' hj' _ _ _ => rw [hb] at hb'; cases hb'; rw [hj] at hj'; exact absurd hj' List.not_mem_nil

/-- **`+done-blocks`**: the goal `%pick` into its two blocks holds `IL`, and
nothing is live at either. -/
theorem doneBlocks_spec {K : Nat → Nat → Prop} {g0 g1 : Comp.Gen Map} {o0 o1 : Nat}
    (hI : IL K (CGoalL.done : CGoalL S) g0)
    (h : (doneBlocks : CM Map (Nat × Nat)) g0 = some ((o0, o1), g1)) :
    IL K (CGoalL.pick (jmp0 o0) (jmp0 o1) : CGoalL S) g1 ∧
      ∀ r, ¬ GLiveKL (unpM g1) K (CGoalL.pick (jmp0 o0) (jmp0 o1) : CGoalL S) r := by
  have hd : g0.drop = false := hI.ats.1
  simp only [doneBlocks] at h
  obtain ⟨r0, ga, ha, h⟩ := bind_some h
  rw [re_apply] at ha
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  obtain ⟨r1, gb, hb, h⟩ := bind_some h
  rw [re_apply] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨a0, gc, hc, h⟩ := bind_some h
  rw [emit_apply] at hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨a1, ge, he, h⟩ := bind_some h
  rw [emit_apply] at he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  have hblk : ∀ (g : Comp.Gen Map) (k r : Nat), r < g.re → BlobIn (· < g.re)
      (⟨[], [Pole.imm (A k) r], Termin.don r⟩ : Blob) := fun g k r hr =>
    ⟨fun x hx => by simp at hx, by
      intro q hq x hx
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [Comp.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact hr, hr⟩
  have I1 := il_emitGoal' (s := (Sure.bunt : Sure S)) (R := g0.re + 1 + 1) hI (by omega) rfl
    (b := ⟨[], [Pole.imm (A 0) g0.re], Termin.don g0.re⟩)
    (batc_fresh fun j hj => by simp [finJumps] at hj) (hblk { g0 with re := g0.re + 1 + 1 } 0 g0.re (by
      show g0.re < g0.re + 1 + 1; omega))
    (fun r hr => by
      simp [blockDefs, aliasDst] at hr
      subst hr; exact hI.cond_ge (Nat.le_refl _)) (fun r hr => hr.elim) trivial
  have I1' := il_regoal (goal' := (CGoalL.done : CGoalL S)) I1 trivial fun _ h => h
  have I2 := il_emitGoal' (s := (Sure.bunt : Sure S)) (R := g0.re + 1 + 1) I1' (Nat.le_refl _) rfl
    (b := ⟨[], [Pole.imm (A 1) (g0.re + 1)], Termin.don (g0.re + 1)⟩)
    (batc_fresh fun j hj => by simp [finJumps] at hj) (hblk { g0 with re := g0.re + 1 + 1 } 1 (g0.re + 1) (by
      show g0.re + 1 < g0.re + 1 + 1; omega))
    (fun r hr => by
      simp [blockDefs, aliasDst] at hr
      subst hr; exact hI.cond_ge (Nat.le_succ _)) (fun r hr => hr.elim) trivial
  have hd1 : (({ g0 with re := g0.re + 1 + 1 } : Comp.Gen Map).emitted
      ⟨[], [Pole.imm (A 0) g0.re], Termin.don g0.re⟩).drop = false := hd
  have F0 : Fresh ((({ g0 with re := g0.re + 1 + 1 } : Comp.Gen Map).emitted
      ⟨[], [Pole.imm (A 0) g0.re], Termin.don g0.re⟩).emitted
      ⟨[], [Pole.imm (A 1) (g0.re + 1)], Termin.don (g0.re + 1)⟩) (jmp0 g0.bo) := by
    obtain ⟨b, hb, hp, ha⟩ := (I1.goal : GoalL _ (CGoalL.next (ofSure (Sure.bunt : Sure S)) (jmp0 g0.bo))).1
    refine ⟨b, ?_, hp, ha⟩
    rw [em_get hd1]
    have : (jmp0 g0.bo).there ≠ g0.bo + 1 := by simp [jmp0]
    simp only [emitted_bo, this, if_false]
    exact hb
  refine ⟨il_regoal I2 ⟨F0, (I2.goal : GoalL _ (CGoalL.next (ofSure (Sure.bunt : Sure S)) _)).1⟩
    fun _ h => h, fun r hl => ?_⟩
  have hd2 : ∀ (g : Comp.Gen Map) (k x : Nat), HoonMap.get g.cond x = Option.none → ∀ y,
      ¬ BlockRF (renBlob (unproxy g.cond) (⟨[], [Pole.imm (A k) x], Termin.don x⟩ : Blob)) y := by
    intro g k x hx y hy
    have u : unproxy g.cond x = x := unproxy_none hx
    obtain ⟨-, hy | ⟨hnd, hy⟩⟩ := hy
    · simp [renBlob, renPole, OpsRF, aliasReads, aliasDst, Opt.poleRegs, u] at hy
    · have e : y = x := by simpa [renBlob, renFin, finRegs, u] using hy
      exact hnd (by simp [renBlob, renPole, defsOf, aliasDst, u, e])
  have hd0 : ∀ y, ¬ LiveK (unpM ((({ g0 with re := g0.re + 1 + 1 } : Comp.Gen Map).emitted
      ⟨[], [Pole.imm (A 0) g0.re], Termin.don g0.re⟩).emitted
      ⟨[], [Pole.imm (A 1) (g0.re + 1)], Termin.don (g0.re + 1)⟩)) K (jmp0 g0.bo).there y := by
    intro y
    refine liveK_dead ?_ (hd2 g0 0 g0.re (hI.cond_ge (Nat.le_refl _))) rfl y
    rw [unpM_emitted_ne hd1 _ (by simp [jmp0, emitted_bo])]
    exact unpM_emitted_self (g := { g0 with re := g0.re + 1 + 1 }) hd _
  have hd1' : ∀ y, ¬ LiveK (unpM ((({ g0 with re := g0.re + 1 + 1 } : Comp.Gen Map).emitted
      ⟨[], [Pole.imm (A 0) g0.re], Termin.don g0.re⟩).emitted
      ⟨[], [Pole.imm (A 1) (g0.re + 1)], Termin.don (g0.re + 1)⟩)) K (jmp0 (g0.bo + 1)).there y := by
    intro y
    exact liveK_dead (unpM_emitted_self hd1 _) (hd2 g0 1 (g0.re + 1) (hI.cond_ge (Nat.le_succ _))) rfl y
  rcases hl with hl | hl
  · exact hd0 r hl
  · exact hd1' r hl

/-- **What `+forl` must give** (used by `%3` and `%5` under `%next`): the
goal `%pick` into its two blocks holds `IL`, and a register live at either is
one the goal "`r` at `there`" may leave live. -/
def ForlSpecL (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop :=
  ∀ (K : Nat → Nat → Prop) (r there : Nat) (g1 g2 : Comp.Gen Map) (z o : Nat),
    IL K (CGoalL.next (ofSure (lazyReg (S := S) r)) (jmp0 there)) g1 →
    (forl r there : CM Map (Nat × Nat)) g1 = some ((z, o), g2) →
    IL K (CGoalL.pick (jmp0 z) (jmp0 o) : CGoalL S) g2 ∧
      ∀ y, GLiveKL (unpM g2) K (CGoalL.pick (jmp0 z) (jmp0 o) : CGoalL S) y →
        GLiveKL (unpM g1) K (CGoalL.next (ofSure (lazyReg (S := S) r)) (jmp0 there)) y

end Raw
end SkaModel
end Formalization

import lemmas.Ska.RawInvCLArms
import lemmas.Ska.ForlSpec

/-!
# The run-level liveness with calls: `+forl`

README Gaps 14 (b), track D.

* `il_emitDone`: a block emitted after fresh registers, defining only
  registers that are no key of `cond`, keeps `IL` under `%done`.
* `unpM_emitted_lt`: the unproxied blocks below `bo` do not change on an
  emit.
* **`forlSpecL`**: the spec `ForlSpecL` of `+forl` (the block `barg` with
  the parameter `[r]` hopping to `there`, and the blocks `if0` / `if1`
  hopping to it with `[some r0]` / `[some r1]`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A block emitted after fresh registers keeps `IL` under `%done`**, when
it defines only registers that are no key of `cond`. -/
theorem il_emitDone {K : Nat → Nat → Prop} {goal : CGoalL S} {g : Comp.Gen Map} (hI : IL K goal g) {R : Nat}
    (hR : g.re ≤ R) {b : Blob} (hbat : BATC g.blocks b) (hin : BlobIn (· < R) b)
    (hdef : ∀ r ∈ blockDefs b, HoonMap.get g.cond r = Option.none) :
    IL K (CGoalL.done : CGoalL S) (({ g with re := R } : Comp.Gen Map).emitted b) := by
  have hd : g.drop = false := hI.ats.1
  have A : ATS ({ g with re := R } : Comp.Gen Map) := hI.ats
  obtain ⟨A1, -, -⟩ := ats_emit A hbat
  have hfree : HoonMap.get g.blocks g.bo = Option.none := hI.ats.free
  have hD : ∀ r, Defd (({ g with re := R } : Comp.Gen Map).emitted b).blocks r ↔ Defd g.blocks r ∨ r ∈ blockDefs b :=
    fun r => by
      show Defd (if g.drop then g.blocks else HoonMap.put g.blocks g.bo b) r ↔ _
      simp only [hd, Bool.false_eq_true, if_false]
      exact defd_put hfree
  refine ⟨A1, fun k b' hb' => ?_, fun k v hk => ?_, hI.kvan.mono (Nat.le_succ _), trivial⟩
  · rw [em_get (g := ({ g with re := R } : Comp.Gen Map)) hd] at hb'
    split at hb'
    · cases hb'; exact hin
    · exact (hI.regs k b' hb').mono fun x hx => Nat.lt_of_lt_of_le hx hR
  · obtain ⟨k1, k2, -, k4, k5⟩ := hI.cond k v hk
    refine ⟨Nat.lt_of_lt_of_le k1 hR, fun hdk => ?_, fun hg => hg, Nat.lt_of_lt_of_le k4 hR, k5⟩
    rcases (hD k).mp hdk with h | h
    · exact k2 h
    · have e := hdef k h
      have hk' : HoonMap.get g.cond k = some v := hk
      rw [e] at hk'; cases hk'

/-- The unproxied blocks below `bo` do not change on an emit. -/
theorem unpM_emitted_lt {g : Comp.Gen Map} (hd : g.drop = false) (b : Blob) {x : Nat} (hx : x < g.bo) :
    HoonMap.get (unpM (g.emitted b)) x = HoonMap.get (unpM g) x :=
  unpM_emitted_ne hd b (Nat.ne_of_lt hx)

/-- **The spec of `+forl`** (read off `forl_spec`). -/
theorem forlSpecL : ForlSpecL S Map := by
  intro K r there g1 g2 z o hI h
  have hd : g1.drop = false := hI.ats.1
  obtain ⟨⟨bt, hbt, hpt, -⟩, -, hE⟩ := (hI.goal : GoalL g1 (CGoalL.next (ofSure (lazyReg (S := S) r)) (jmp0 there)))
  have hr : r < g1.re := (hE _ (List.mem_cons_self ..)).2.2 r (show r = r from rfl) |>.1
  have hkey : HoonMap.get g1.cond r = Option.none := by
    cases e : HoonMap.get g1.cond r with
    | none => rfl
    | some v => exact ((hI.cond _ v e).2.2.1 (gregL_ofSure.mpr rfl)).elim
  have hthere : there < g1.bo := hI.lab hbt
  obtain ⟨hx, rfl⟩ := forl_eq h
  cases hx
  have u0 : unproxy g1.cond g1.re = g1.re := unproxy_none (hI.cond_ge (Nat.le_refl _))
  have u1 : unproxy g1.cond (g1.re + 1) = g1.re + 1 := unproxy_none (hI.cond_ge (Nat.le_succ _))
  have ur : unproxy g1.cond r = r := unproxy_none hkey
  -- `IL` under `%done` through the three emits, then the goal `%pick`
  have hside : ∀ (k x : Nat) (bl : Map Blob), x < g1.re + 2 → HoonMap.get g1.cond x = Option.none →
      HoonMap.get bl g1.bo = some (forlJoin r there) →
      BATC bl (forlSide k x g1.bo) ∧ BlobIn (· < g1.re + 2) (forlSide k x g1.bo) ∧
        ∀ y ∈ blockDefs (forlSide k x g1.bo), HoonMap.get g1.cond y = Option.none := fun k x bl hx hc hb =>
    ⟨⟨fun j hj => by simp only [forlSide, finJumps, List.mem_singleton] at hj; subst hj; exact ⟨_, hb, rfl⟩,
      fun ht => by cases ht⟩,
     ⟨fun y hy => by simp [forlSide] at hy, fun q hq y hy => by
        simp only [forlSide, List.mem_singleton] at hq; subst hq
        simp only [Comp.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact hx,
      fun y hy => by simp only [List.mem_singleton, Option.some.injEq] at hy; subst hy; exact hx⟩,
     fun y hy => by
       simp only [forlSide, blockDefs, aliasDst, List.nil_append, List.filterMap_cons, List.filterMap_nil,
         List.mem_singleton] at hy
       subst hy; exact hc⟩
  have I1 := il_emitDone (R := g1.re + 2) hI (by omega) (b := forlJoin r there)
    (batc_fresh fun j hj => by
      simp only [forlJoin, finJumps, List.mem_singleton] at hj; subst hj; exact ⟨bt, hbt, hpt, rfl⟩)
    ⟨fun x hx => by simp only [forlJoin, List.mem_singleton] at hx; show x < g1.re + 2; omega, RegsIn.nil _,
      jmpIn_nil rfl⟩
    (fun x hx => by
      simp only [forlJoin, blockDefs, List.filterMap_nil, List.append_nil, List.mem_singleton] at hx
      subst hx; exact hkey)
  have hb3 := emitted_get ({ g1 with re := g1.re + 2 } : Comp.Gen Map) (forlJoin r there) hd
  obtain ⟨c0, b0, d0⟩ := hside 0 g1.re _ (by omega) (hI.cond_ge (Nat.le_refl _)) hb3
  obtain ⟨c1, b1, d1⟩ := hside 1 (g1.re + 1) _ (by omega) (hI.cond_ge (Nat.le_succ _))
    (by rw [em_get (g := ({ g1 with re := g1.re + 2 } : Comp.Gen Map).emitted (forlJoin r there))
      (b := forlSide 0 g1.re g1.bo) hd, if_neg (by simp [Gen.emitted])]; exact hb3)
  have I3 : IL K (CGoalL.done : CGoalL S) (forlEnd r there g1) := by
    rw [forlEnd_emitted]
    exact il_emitDone (R := g1.re + 2) (il_emitDone (R := g1.re + 2) I1 (Nat.le_refl _) c0 b0 d0) (Nat.le_refl _) c1 b1 d1
  refine ⟨il_regoal I3 ⟨⟨forlSide 0 g1.re g1.bo, by rw [forlEnd_blocks hd]; exact forlBlocks_side0 .., rfl, rfl⟩,
    ⟨forlSide 1 (g1.re + 1) g1.bo, by rw [forlEnd_blocks hd]; exact forlBlocks_side1 .., rfl, rfl⟩⟩ fun _ h => h, ?_⟩
  -- the liveness: `if0` / `if1` → `barg` → `there`
  have gU : ∀ k, HoonMap.get (unpM (forlEnd r there g1)) k =
      (HoonMap.get (forlBlocks r there g1) k).map (renBlob (unproxy g1.cond)) := fun k => by
    unfold unpM; rw [get_mapVals, forlEnd_blocks hd]; rfl
  have hframe : ∀ x, x < g1.bo → HoonMap.get (unpM (forlEnd r there g1)) x = HoonMap.get (unpM g1) x :=
    fun x hx => by rw [gU, forlBlocks_lt hx]; unfold unpM; rw [get_mapVals]
  have hB : ∀ y, LiveK (unpM (forlEnd r there g1)) K g1.bo y →
      LiveK (unpM g1) (fun x y => K x y ∨ lazK there (ofSure (lazyReg (S := S) r)) x y) there y := by
    intro y hl
    have hbarg : HoonMap.get (unpM (forlEnd r there g1)) g1.bo = some (renBlob (unproxy g1.cond) (forlJoin r there)) := by
      rw [gU, forlBlocks_join]; rfl
    cases hl with
    | here hb' hr' _ =>
      rw [hbarg] at hb'; cases hb'
      obtain ⟨-, hr' | ⟨-, hr'⟩⟩ := hr'
      · simp [forlJoin, renBlob, OpsRF] at hr'
      · simp [forlJoin, renBlob, renFin, finRegs, jmpRegs, jmp0, renJmp] at hr'
    | next hb' hj hl' hdf _ =>
      rw [hbarg] at hb'; cases hb'
      simp only [forlJoin, renBlob, renFin, getJmps, List.mem_singleton] at hj
      subst hj
      have hyr : y ≠ r := fun e => hdf (by subst e; simp [forlJoin, blockDefs, renBlob, ur])
      have hl2 := (liveK_frameP hI.downU hframe hthere).mp hl'
      exact hl2.mono_r fun x hk => hk.elim id fun hz => (hyr ((lazK_ofSure.mp hz).2)).elim
  have hI01 : ∀ (k x lab : Nat), x = g1.re ∨ x = g1.re + 1 →
      HoonMap.get (forlBlocks r there g1) lab = some (forlSide k x g1.bo) → ∀ y,
      LiveK (unpM (forlEnd r there g1)) K lab y →
      LiveK (unpM g1) (fun x y => K x y ∨ lazK there (ofSure (lazyReg (S := S) r)) x y) there y := by
    intro k x lab hx hget y hl
    replace hget : HoonMap.get (unpM (forlEnd r there g1)) lab =
        some (renBlob (unproxy g1.cond) (forlSide k x g1.bo)) := by rw [gU, hget]; rfl
    have ux : unproxy g1.cond x = x := by rcases hx with rfl | rfl <;> assumption
    cases hl with
    | here hb' hr' _ =>
      rw [hget] at hb'; cases hb'
      obtain ⟨-, hr' | ⟨hnd, hr'⟩⟩ := hr'
      · simp [forlSide, renBlob, renPole, OpsRF, aliasReads, aliasDst, Opt.poleRegs, ux] at hr'
      · have e : y = x := by simpa [forlSide, renBlob, renFin, finRegs, jmpRegs, renJmp, ux] using hr'
        exact (hnd (by simp [forlSide, renBlob, renPole, defsOf, aliasDst, ux, e])).elim
    | next hb' hj hl' _ _ =>
      rw [hget] at hb'; cases hb'
      simp only [forlSide, renBlob, renFin, getJmps, List.mem_singleton] at hj
      subst hj
      exact hB y hl'
  rintro y (hl | hl)
  · exact hI01 0 g1.re _ (Or.inl rfl) (forlBlocks_side0 ..) y hl
  · exact hI01 1 (g1.re + 1) _ (Or.inr rfl) (forlBlocks_side1 ..) y hl

end Raw
end SkaModel
end Formalization

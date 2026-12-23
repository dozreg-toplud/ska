import lemmas.RunS.RunVwRide
import lemmas.RunS.RunVwLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view clauses of the hint brackets: registers in flight through the bracket (track VL, 2026-12-23)

The bracket of a hint (`bracket_core` of `RunHintStat.lean`, `bracket_pre` of `RunMeanSoft.lean`) emits two
blocks of one op each, `[~ [opE]~ %hop ..]` and `[~ [opP]~ %hop ..]`.  For a dynamic hint the ops are
`[%hde tag x body]` / `[%hdp tag x body]` and read the token `x`; for a deferred `%mean` they are `%hme` / `%hmp`
and read the registers of `sub-ned`.  Those registers are of no need that the bracket hands back, so (LIVE-REL)
of the bracket as a call is FALSE (the instance: `laz = ofSure bunt`, the block of `th` is `[~ ~ %bom ~]`, the
op `[%hde tag x body]`: `x` is live at the new block, is in no need and was live nowhere).  Ruled 2026-12-23
20:41 / 20:49: the bracket is a half, and its view clauses are V's form between two sides (`VwG` of
`RunVwDef.lean`) with the registers `X` of the ops on BOTH sides, as registers in flight through the bracket.

* `VwG.emitOp`: the block `[~ [op]~ %hop th]` of an op whose registers are of `X`.
* `VwN.ride`: a whole call with the old registers `X` in flight (`VwG.frame` with no entry).
* `PostN0.vwgThen`: a call with `X` in flight, then a step from what the call handed back (the premises of
  `VwG.then` from the law of the call).
* `VwG.thenEmit`: the block of one op, then a step from the new block.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-- What an op reads is among the registers it names. -/
theorem aliasReads_sub {op : Pole} {r : Nat} (h : r ∈ aliasReads op) : r ∈ Opt.poleRegs op := by
  unfold aliasReads at h
  split at h
  · exact List.mem_of_mem_erase h
  · exact h

/-- **The block `[~ [op]~ %hop th]` of an op whose registers, read through the proxies, are of `X`**: `X` is on
both sides, so what the op reads is handed back, and what the side before asks is handed back unchanged. -/
theorem VwG.emitOp {s1 s0 : GenSf TM} {op : Pole} {E : List (LazyEnt LS)} {th : Jmp} {g X : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (ha : th.args = [])
    (ht : th.there < s0.g.bo) (hE : ∀ e ∈ E, e.o < s1.g.bo)
    (hrd : ∀ r ∈ Opt.poleRegs (renPole (unproxy s0.g.cond) op), r ∈ X) :
    VwG s1 (emitS s0 ⟨[], [op], Termin.hop th⟩) E th.there (g ++ X) E s0.g.bo (g ++ X) := by
  have hbl' : renBlob (unproxy s0.g.cond) ⟨[], [op], Termin.hop th⟩ =
      ⟨[], [renPole (unproxy s0.g.cond) op], Termin.hop (renJmp (unproxy s0.g.cond) th)⟩ := rfl
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
    vw_emit (b := ⟨[], [op], Termin.hop th⟩) (H := [th.there]) (gs := g ++ X) (sr := g ++ X)
      (F := E ++ F) hbl hc hso hsp hbo hok0 (by omega)
      (fun e he => (List.mem_append.1 he).elim (hE e) (hF e))
      (by intro t ht'; simp [finTargets] at ht'; rw [ht']; exact ht)
      (by intro j hj; simp [getJmps] at hj; rw [hj]; exact ha)
      (by
        rw [hbl']
        intro i r hr _ _
        rcases readAt_iff.1 hr with ⟨op', hop, h⟩ | ⟨-, h⟩
        · rcases i with _ | i
          · simp at hop
            subst hop
            exact List.mem_append_right _ (hrd r (aliasReads_sub h))
          · simp at hop
        · simp [finRegs, Opt.jmpRegs, renJmp, ha] at h)
      (by intro t ht'; simp [finTargets] at ht'; exact List.mem_singleton.2 ht')
      (fun r hr _ => hr)
  exact ⟨fun F hF _ => (K F hF).1, fun F X' hF _ _ _ hND _ => ⟨(K F hF).2.1 hND, (K F hF).2.2.1 _⟩,
    fun F X' hF _ _ _ hS => ⟨(K F hF).2.2.2.1 hS.1, (K F hF).2.2.2.2 _ _⟩⟩

/-- **A whole call with the registers `X` in flight**: old registers that are none of the goal's need. -/
theorem VwN.ride {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS} (h : VwN sa sb laz th nex)
    (X : List Nat) (hX : ∀ r ∈ X, r < sa.g.re ∧ r ∉ lazyRegs laz) :
    VwG sa sb laz.ents th.there (flattenNeed laz.sure.ned ++ X) nex.laz.ents nex.th.there
      (flattenNeed nex.laz.sure.ned ++ X) := by
  have a := h.toG.frame [] X (fun e he => by cases he) (fun q _ _ e he => by cases he)
    (fun e he => by cases he)
    (fun r hr => ⟨(hX r hr).1, fun hm => (hX r hr).2 (mem_sideRegs_lazy.1 hm)⟩)
    (fun _ _ => EntFar.nil _ _ _)
  simpa only [List.append_nil] using a

theorem sideRegs_wide {E : List (LazyEnt LS)} {g X : List Nat} {r : Nat} (h : r ∈ sideRegs E g) :
    r ∈ sideRegs E (g ++ X) := by
  rcases mem_sideRegs.1 h with a | a
  · exact mem_sideRegs.2 (Or.inl (List.mem_append_left _ a))
  · exact mem_sideRegs.2 (Or.inr a)

/-- **A call with `X` in flight, then a step from what the call handed back** (`VwG.then` with its premises
from the law of the call). -/
theorem _root_.Formalization.SkaModel.RunSpec.PostN0.vwgThen {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nq : NextL LS}
    {X : List Nat} {Eb : List (LazyEnt LS)} {tb : Nat} {gb : List Nat}
    {W : Prop} (Pq : PostN0 sa s1 laz th region nq W) (hG : GoalN sa laz th)
    (h1 : VwG sa s1 laz.ents th.there (flattenNeed laz.sure.ned ++ X) nq.laz.ents nq.th.there
      (flattenNeed nq.laz.sure.ned ++ X))
    (h2 : VwG s1 sb nq.laz.ents nq.th.there (flattenNeed nq.laz.sure.ned ++ X) Eb tb gb) :
    VwG sa sb laz.ents th.there (flattenNeed laz.sure.ned ++ X) Eb tb gb := by
  have key : ∀ r, r ∈ lazyRegs nq.laz →
      sa.g.re ≤ r ∨ r ∈ sideRegs laz.ents (flattenNeed laz.sure.ned ++ X) := fun r hr =>
    (Pq.regs r hr).1.imp id (fun h' => sideRegs_wide (mem_sideRegs_lazy.2 h'))
  refine h1.then h2 Pq.bo_le Pq.re_le Pq.entL (Pq.softWas hG) (fun r hr => ?_)
  rcases mem_sideRegs.1 hr with h | ⟨e, he, h⟩
  · rcases List.mem_append.1 h with h | h
    · exact key r (mem_sideRegs_lazy.1 (mem_sideRegs.2 (Or.inl h)))
    · exact Or.inr (mem_sideRegs.2 (Or.inl (List.mem_append_right _ h)))
  · exact key r (mem_sideRegs_lazy.1 (mem_sideRegs.2 (Or.inr ⟨e, he, h⟩)))

/-- **The block of one op, then a step from the new block.** -/
theorem VwG.thenEmit {s1 sb : GenSf TM} {b : Blob} {E Eb : List (LazyEnt LS)} {t tb : Nat} {g gb : List Nat}
    (h1 : VwG s1 (emitS s1 b) E t g E s1.g.bo g) (h2 : VwG (emitS s1 b) sb E s1.g.bo g Eb tb gb) :
    VwG s1 sb E t g Eb tb gb :=
  h1.then h2 (Nat.le_succ _) (Nat.le_refl _) (fun q hq => Or.inr ⟨q, hq, rfl⟩) (fun l _ h => h)
    (fun r hr => Or.inr hr)

/-! ## The registers that the jumps of the view pass, and the step that makes the registers of a hint -/

/-- A register that a jump of an end passes is a register of the end (the text of `jmp_arg_fin` of
`RunViewOf.lean`, which is above the site files and not imported here). -/
theorem jmpArg_fin {f : Termin} {j : Jmp} (hj : j ∈ getJmps f) {r : Nat} (hr : some r ∈ j.args) :
    r ∈ finRegs f := by
  have h1 : r ∈ Opt.jmpRegs j := List.mem_filterMap.2 ⟨some r, hr, rfl⟩
  cases f <;> simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
  all_goals first
    | (rcases hj with rfl | rfl <;> simp [finRegs, h1])
    | (subst hj; simpa [finRegs] using h1)
    | exact hj.elim

/-- A register that a jump of the view passes is a register of the end of the raw block, read through the
proxies. -/
theorem viewE_args_raw {ents : List (LazyEnt LS)} {s : GenSf TM} {y : Nat} {b : Blob} {j : Jmp}
    (hb : viewE ents s y = some b) (hj : j ∈ getJmps b.fin) {r : Nat} (hr : some r ∈ j.args) :
    ∃ b0, HoonMap.get s.g.blocks y = some b0 ∧ r ∈ finRegs (renFin (unproxy s.g.cond) b0.fin) := by
  by_cases hy : y = 0
  · rw [hy, viewE_zero] at hb; cases hb
  · rw [viewE_ne ents s hy] at hb
    cases hraw : HoonMap.get s.g.blocks y with
    | none => rw [hraw] at hb; cases hb
    | some b0 =>
      rw [hraw] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      exact ⟨b0, rfl, jmpArg_fin hj hr⟩

/-- A register that a jump of the view passes is below `re-gen`. -/
theorem viewE_args_lt {ents : List (LazyEnt LS)} {s : GenSf TM} (hok : StOK s) {y : Nat} {b : Blob} {j : Jmp}
    (hb : viewE ents s y = some b) (hj : j ∈ getJmps b.fin) {r : Nat} (hr : some r ∈ j.args) : r < s.g.re := by
  obtain ⟨b0, hb0, hm⟩ := viewE_args_raw hb hj hr
  rw [finRegs_renFin] at hm
  obtain ⟨r0, hr0, e⟩ := List.mem_map.1 hm
  rw [← e]
  exact unproxy_lt hok (hok.uses y b0 hb0 r0 (List.mem_append_right _ hr0))

/-- A register that a jump of the view passes is a register of the end of a block of the open code. -/
theorem viewE_args_open {ents : List (LazyEnt LS)} {s : GenSf TM} {y : Nat} {b : Blob} {j : Jmp}
    (hb : viewE ents s y = some b) (hj : j ∈ getJmps b.fin) {r : Nat} (hr : some r ∈ j.args) :
    ∃ b', HoonMap.get (unpM s.g) y = some b' ∧ r ∈ finRegs b'.fin := by
  obtain ⟨b0, hb0, hm⟩ := viewE_args_raw hb hj hr
  exact ⟨renBlob (unproxy s.g.cond) b0, by rw [get_unpM, hb0]; rfl, hm⟩

/-- **The whole bracket from the state in front of its registers**: a step that keeps the view and makes the
registers `Y` (`re-gen` set forward: the token of a dynamic hint; or the state behind `+simple-next`, where the
registers of `sub-ned` are in use nowhere), which no jump of the view passes, then the bracket with `Y` on both
sides.  The registers `Y` are on the side handed back only: they ride into the pair's tail as the need of the
second sub-call. -/
theorem VwG.freshThen {s s' sb : GenSf TM} {E Eb : List (LazyEnt LS)} {t tb : Nat} {g gb Y : List Nat}
    (hbl : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp)
    (hbo : s.g.bo ≤ s'.g.bo) (hre : s.g.re ≤ s'.g.re)
    (hY : ∀ ents y b j, viewE ents s y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args → r ∉ Y)
    (hYr : ∀ r ∈ Y, s.g.re ≤ r)
    (h2 : VwG s' sb E t (g ++ Y) Eb tb gb)
    (hYs : ∀ F, SrcNS (viewE (E ++ F) s) s t Y) : VwG s sb E t g Eb tb gb :=
  (VwG.fresh hbl hc hso hsp hY hYs).then h2 hbo hre (fun q hq => Or.inr ⟨q, hq, rfl⟩)
    (fun l _ h => by rw [hsp] at h; exact h)
    (fun r hr => by
      rcases mem_sideRegs.1 hr with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inr (mem_sideRegs.2 (Or.inl h))
        · exact Or.inl (hYr r h)
      · exact Or.inr (mem_sideRegs.2 (Or.inr h)))

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.viewE_args_lt
#print axioms Formalization.SkaModel.Total.viewE_args_open
#print axioms Formalization.SkaModel.Total.VwG.freshThen

#print axioms Formalization.SkaModel.Total.VwG.emitOp
#print axioms Formalization.SkaModel.Total.VwN.ride
#print axioms Formalization.SkaModel.RunSpec.PostN0.vwgThen
#print axioms Formalization.SkaModel.Total.VwG.thenEmit

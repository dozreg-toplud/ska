import lemmas.Ska.CompEntryGoal

/-!
# Runs for a goal whose need has entries: `%0` and `[7 p q]`

`RunOKE` (`CompEntryGoal.lean`) pairs each entry of the goal with the entry
of the result at the same label.  Here:

* `runOKE_n0`: the run of `[0 axe]` (`2 ≤ axe`) for such a goal is `+from`,
  which puts no op anywhere and moves each entry's need under `axe`
  (`FromEnt`), so every goal entry is paired with its moved self and `F = []`.
* `runOKG_sevenE`: `[7 p q]` from `RunOKG` of `q` (any fork-free goal) and
  `RunOKE` of `p` for the goal that the run of `q` returns, when `p` puts no
  op at the goal entries that stay in its result (`nf`).  The entries that
  `p` consumes may get ops (`F` alone fills them).
* `runOKG_from'`: `runOKG_from` of `CompFromRun.lean`, again, as the
  composition of the two.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`[0 axe]` for a goal with entries** (`2 ≤ axe`): `+from`, no op. -/
theorem runOKE_n0 (lib : Lib) {axe : Nat} {laz laz' : Lazy S} {th : Jmp} {g : Gen Map}
    (hf : fromL axe laz = some laz') (h1 : 1 ≤ th.there) (h2 : th.there < g.bo) (hd : Distinct laz.sure.ned)
    (hed : ∀ e ∈ entries laz, Distinct e.2.sure.ned) (hnd : ((entries laz).map Prod.fst).Nodup) :
    RunOKE (Map := Map) lib (Nomm.n0 axe) laz th g g ⟨laz', th⟩ := by
  have hs := fromL_sure hf
  have E := fromL_ent axe _ _ hf
  obtain ⟨_, hhold, hfit, hmem⟩ := fromSure_spec (Map := Map) hs
  refine ⟨Nat.le_refl _, Nat.le_refl _, rfl, fun _ _ _ => rfl, GrowU.refl g, rfl, h1, h2, Nat.le_refl _,
    Or.inr rfl, fun r hr => Or.inl (hmem r hr), fromSure_dist hs hd, fun e he => ?_, fun e he => ?_, ?_, ?_,
    fun e he => ?_, fun s hs' => ?_, fun c ned σ O st t gul s0 s _ _ regs hh _ => ?_⟩
  · obtain ⟨l, hl, hm⟩ := E.mem_right he
    have hls := fromL_sure hl
    obtain ⟨_, _, _, hmem'⟩ := fromSure_spec (Map := Map) hls
    exact ⟨fromSure_dist hls (hed _ hm), fun r hr => Or.inl ⟨_, hm, hmem' r hr⟩⟩
  · obtain ⟨l, _, hm⟩ := E.mem_right he
    exact Or.inl (List.mem_map.mpr ⟨_, hm, rfl⟩)
  · show ((entries laz').map Prod.fst).Nodup
    rw [E.map_fst]; exact hnd
  · show (entries laz').length ≤ (entries laz).length + 2 * sixCount (Nomm.n0 axe)
    rw [E.length_eq]; omega
  · obtain ⟨l', hl', hm'⟩ := E.mem_left he
    refine ⟨[], fun B fin hb => by simpa using hb, Or.inl ⟨l', hm', ?_⟩⟩
    intro lib σ O c gul st t ned A s0 s v _ hev hfill
    simp only [pureEval] at hev
    rw [List.append_nil]
    exact fillSem_from (fromL_sure hl') hev hfill
  · show pureEval (Nomm.n0 axe) s = none ∨ ∃ p, pureEval (Nomm.n0 axe) s = some p ∧ ¬ FitsS laz.sure p
    simp only [pureEval]
    cases e : slot? axe s with
    | none => exact Or.inl rfl
    | some s' => exact Or.inr ⟨s', rfl, fun f => hs' (hfit s s' e f)⟩
  · obtain ⟨s', hs1, hh'⟩ := hhold regs s hh
    show GoalSem lib O c gul st _ regs t th (CGoal.next laz.sure th) (pureEval (Nomm.n0 axe) s)
    simp only [pureEval, hs1]
    exact ⟨fun _ => ⟨regs, hh'.1, fun _ _ => rfl, rfl⟩, fun nf => absurd (fitsS_of_holdsS hh') nf⟩

/-- The empty fill of the bunt. -/
theorem fillSem_bunt_nil {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun} {st : σ}
    {t : Trace} {ned : Need} {lo : Nat} {s0 s : Noun} :
    FillSem (Map := Map) lib O c gul st t ned lo (Sure.bunt : Sure S) [] s0 s := fun R _ =>
  ⟨fun _ => ⟨R, Runs.nil R, holdsS_bunt R s, fun _ _ _ => rfl⟩, fun nf => absurd (fitsS_bunt s) nf⟩

end Comp
end SkaModel
end Formalization

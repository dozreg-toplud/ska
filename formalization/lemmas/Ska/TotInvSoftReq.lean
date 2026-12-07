import lemmas.Ska.TotInvSoftDone
import lemmas.Ska.RawInvCLKUDefs
import lemmas.Ska.RawInvCLSACountSplit
import lemmas.Ska.RawInvCLSACountInto
import lemmas.Ska.RawInvCLSACountK
import lemmas.Ska.RawInvCLSACountCopy

/-!
# The req fact through every run of `runLCS2` (track O32)

`kurs_run` (`RawInvCLKURunCases.lean`) is proved once at every state invariant `I` of the soft run
(`I` reads the soft map since track O32) from the bundle `KUStepsIS S Map I`.  Here is the bundle at
the req fact `SoftReqLt` (`TotInvSoftDone.lean`: every need of every soft entry's `req` has distinct
registers below `re`): the steps of `CM` only grow `re` and leave the soft map; `+soft-ask` puts a
need whose registers are distinct and below `re` (the field `ask`: the run hands the asked need's
registers counted in the goal's tree, `kurs_softAsk`); `+soft-new` puts an entry with no `req`;
`+soft-bond` moves an entry with its `req`.

* `keepI_req`, `rb_sect`, **`kuStepsIS_req`**;
* **`softReqEnd_of`**: `SoftReqEnd` (the run fact `totInv_finishLFCS2_treap` asked) is a theorem
  (`RawStRunCheck` mode 2048 executed it).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **A lifted step of `CM` that grows `re` keeps the req fact.** -/
theorem keepI_req {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}
    (h : ∀ g x g', P g → m g = some (x, g') → g.re ≤ g'.re) :
    KeepI GenSf.g (fun s => SoftReqLt s.g s.soft) (fun s => P s.g) ri (liftS m) :=
  fun s x s' p e i _ => by
    obtain ⟨e1, e2⟩ := liftS_run e
    show SoftReqLt s'.g s'.soft
    rw [e2]; exact softReqLt_up i (h s.g x s'.g p e1)

theorem rb_sect (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) :
    RB (Map := Map) (sect nex0 nex1 o0 o1 rb cb cw) := by
  unfold sect
  split
  · exact rb_fail
  · refine rb_bind (rb_emit _) fun _ => rb_bind (rb_emit _) fun _ => rb_bind (rb_setTag _ _) fun _ =>
      rb_bind (rb_setTag _ _) fun _ => rb_bind rb_get fun _ => ?_
    dsimp only
    refine rb_ite _ ?_ (rb_bind (rb_sectThread _ _ _ _ _) fun _ => ?_)
    all_goals exact rb_ite _ rb_fail (rb_ite _ rb_fail (rb_pure _))

/-- **The bundle at the req fact.** -/
theorem kuStepsIS_req : KUStepsIS S Map (fun s => SoftReqLt s.g s.soft) where
  neutral := fun hb h => keepI_req fun g x g' p e => (h g x g' p e).1
  forl := fun _ r o => keepI_req (P := fun _ => True) fun g x g' _ e => (rb_ofKur ((kuSteps (S := S)).forl r o) g x g' e).1
  ask := fun _ s o src ned c hc i gx k e he => by
    rw [HoonMap.get_put] at he
    by_cases hk : k = o
    · rw [if_pos hk] at he
      cases he
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact gx
      · rw [hk] at *; exact i o c hc p hp
    · rw [if_neg hk] at he; exact i k e he
  new := fun s o c hr _ i k e he => by
    rw [HoonMap.get_put] at he
    by_cases hk : k = o
    · rw [if_pos hk] at he; cases he; intro p hp; rw [hr] at hp; cases hp
    · rw [if_neg hk] at he; exact i k e he
  move := fun _ s call o h l c hc i k e he => by
    rw [HoonMap.get_put] at he
    by_cases hk : k = o
    · rw [if_pos hk] at he; cases he; exact i call c hc
    · rw [if_neg hk, HoonMap.get_del] at he
      by_cases hc' : k = call
      · rw [if_pos hc'] at he; cases he
      · rw [if_neg hc'] at he; exact i k e he
  pot := softPot_nil

/-- **`+fork`, `+fork-sure` and `+sect` keep the req fact** (split off `kuStepsIS_req` by track G1c,
`KUForkI`). -/
theorem kuForkI_req : KUForkI S Map GenSf.g (fun m => liftS m) (fun s => SoftReqLt s.g s.soft) where
  fork := fun nex rc => keepI_req (P := fun g => LL nex.laz g) fun g x g' p e =>
    ((kuStepsS (S := S) dAx_noD).fork nex rc g x g' p e).1
  forkSure := fun sur o o0 o1 => keepI_req (P := fun _ => True) (m := forkSure sur o o0 o1) fun g x g' _ e =>
    (kus_forkSure sur o o0 o1 g x g' e).1
  sect := fun nex0 nex1 o0 o1 rb cb cw => keepI_req (P := fun _ => True) fun g x g' _ e =>
    (rb_sect nex0 nex1 o0 o1 rb cb cw g x g' e).1

/-- **`SoftReqEnd` is a theorem**: from the empty soft map, `kurs_run` at `kuStepsIS_req`. -/
theorem softReqEnd_of (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    SoftReqEnd (S := S) (Map := Map) env snd nm := fun nex g1 h =>
  (kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps) (fun _ => kuStepsS dAx_noD) (gFam_const _) (KUStepsIS.toG kuStepsIS_req kuForkI_req) env snd (fun _ => false) nm Option.none [] () []
    CGoalL.done [] goalJ_done _ nex g1 trivial h).2.2.2.2
    (fun k e he => by simp only [GenSf.ofGen, HoonMap.get_empty] at he; cases he) (gxd_of_gxl (gxl_nil _))

/-- **The run's local steps at `defD`** (track O39): track D's walk counts (`scsp_split`, `scit_into`,
`sccp_copy`, `sar_mede`, `sccl_collapse`, `sckf_kerf`) at the state clause `True` (they are proved at
every `St` with `SCSt St`; the soft run does not keep `SarSt`), read at `defD` by `kurD_ofSCR` with
`re` and `bo` from the plain steps (`kuSteps`); `+past`, `+forl` and done's blocks from `dAx_defD`. -/
theorem kuSteps_defD [MapKeys Map] : KUSteps S Map defD where
  split := fun nex => kurD_ofSCR (St := fun _ => True) (scsp_split nex fun _ _ _ _ _ => trivial)
    (rb_ofKur (kuSteps.split nex))
  into := fun nex axe => kurD_ofSCR (St := fun _ => True) (scit_into nex axe fun _ _ _ _ _ => trivial)
    (rb_ofKur (kuSteps.into nex axe))
  copy := fun first second h1 h2 => kurD_ofSCR (St := fun _ => True)
    (sccp_copy first second (fun _ _ _ _ _ => trivial) h1 h2) (rb_ofKur (kuSteps.copy first second h1 h2))
  past := fun cod nex nom region => dAx_defD.past cod nex nom region
  mede := fun th k laz => kurD_ofSCR (St := fun _ => True) (sar_mede th k laz fun _ _ _ _ _ => trivial)
    (rb_ofKur (kuSteps.mede th k laz))
  collapse := fun nex => kur_conseq (kurD_ofSCR (St := fun _ => True) (sccl_collapse nex)
    (rb_ofKur (kuSteps.collapse nex))) (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.le_refl _) fun _ y => by simp
  kerf := fun nex => kur_conseq (kurD_ofSCR (St := fun _ => True) (sckf_kerf nex fun _ _ _ _ _ => trivial)
    (rb_ofKur (kuSteps.kerf nex))) (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.le_refl _) fun _ y => by simp
  forl := fun r o => dAx_defD.forl r o
  doneBlocks := dAx_defD.doneBlocks

/-- **`DefUniq` at the end of every run of `runLCS2`** from `gen0` with the goal `%done` (track O37):
`kurs_run` at the measure `defD` (`dAx_defD`) and `du_of_kurT` from `gxd_gen0`; every definition is
below `re`, and the result's tree is undefined.  No premise since track O39: the run's local steps
at `defD` are `kuSteps_defD` and `kuStepsS dAx_defD`. -/
theorem du_runLCS2 [MapKeys Map] (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) {nex : NextL S} {g1 : GenSf Map}
    (h : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1)) :
    DefUniq g1.g.blocks ∧ (∀ y, Defd g1.g.blocks y → y < g1.g.re) ∧ ∀ y ∈ sarR nex.laz, ¬ Defd g1.g.blocks y := by
  obtain ⟨d1, d2, d3⟩ := du_of_kurT (kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_defD) (fun _ => kuSteps_defD) (fun _ => kuStepsS dAx_defD) (gFam_const _)
    (KUStepsIS.toG kuStepsIS_true kuForkI_true) env snd (fun _ => false) nm Option.none [] () [] CGoalL.done [] goalJ_done) trivial h (by show GXD defD gen0 ([] ++ []); exact gxd_gen0)
  exact ⟨d1, d2, fun y hy => d3 y (List.mem_append_right _ hy)⟩

#check @kuSteps_defD
#check @du_runLCS2
#print axioms kuSteps_defD
#print axioms du_runLCS2
#check @keepI_req
#check @rb_sect
#check @kuStepsIS_req
#check @kuForkI_req
#check @softReqEnd_of
#print axioms kuStepsIS_req
#print axioms softReqEnd_of

end Raw
end SkaModel
end Formalization

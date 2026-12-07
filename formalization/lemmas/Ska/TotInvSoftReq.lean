import lemmas.Ska.TotInvSoftDone
import lemmas.Ska.RawInvCLKUDefs

/-!
# The req fact through every run of `runLCS2` (track O32)

`kurs_run` (`RawInvCLKURunCases.lean`) is proved once at every state invariant `I` of the soft run
(`I` reads the soft map since track O32) from the bundle `KUStepsIS S Map I`.  Here is the bundle at
the req fact `SoftReqLt` (`TotInvSoftDone.lean`: every need of every soft entry's `req` has distinct
registers below `re`): the steps of `CM` only grow `re` and leave the soft map; `+soft-ask` puts a
need whose registers are distinct and below `re` (the field `ask`: the run hands the asked need's
registers counted in the goal's tree, `kurs_softAsk`); `+soft-new` puts an entry with no `req`;
`+soft-bond` moves an entry with its `req`.

* `softReqLt_up`, `keepI_req`, `rb_sect`, **`kuStepsIS_req`**;
* **`softReqEnd_of`**: `SoftReqEnd` (the run fact `totInv_finishLFCS2_treap` asked) is a theorem
  (`RawStRunCheck` mode 2048 executed it).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

theorem softReqLt_up {g g' : Comp.Gen Map} {sm : Map SoftCall} (k : g.re ≤ g'.re) (h : SoftReqLt g sm) :
    SoftReqLt g' sm :=
  fun k' e he p hp => ndLt_mono (h k' e he p hp) k

/-- **A lifted step of `CM` that grows `re` keeps the req fact.** -/
theorem keepI_req {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}
    (h : ∀ g x g', P g → m g = some (x, g') → g.re ≤ g'.re) :
    KeepI GenSf.g (fun s => SoftReqLt s.g s.soft) (fun s => P s.g) ri (liftS m) :=
  fun s x s' p e i _ => by
    obtain ⟨e1, e2⟩ := liftS_run e
    show SoftReqLt s'.g s'.soft
    rw [e2]; exact softReqLt_up (h s.g x s'.g p e1) i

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
  forl := fun r o => keepI_req (P := fun _ => True) fun g x g' _ e => (rb_ofKur ((kuSteps (S := S)).forl r o) g x g' e).1
  fork := fun nex rc => keepI_req (P := fun g => LL nex.laz g) fun g x g' p e =>
    ((kuStepsS (S := S)).fork nex rc g x g' p e).1
  forkSure := fun sur o o0 o1 => keepI_req (P := fun _ => True) (m := forkSure sur o o0 o1) fun g x g' _ e =>
    (kus_forkSure sur o o0 o1 g x g' e).1
  sect := fun nex0 nex1 o0 o1 rb cb cw => keepI_req (P := fun _ => True) fun g x g' _ e =>
    (rb_sect nex0 nex1 o0 o1 rb cb cw g x g' e).1
  ask := fun s o src ned c hc i gx k e he => by
    rw [HoonMap.get_put] at he
    by_cases hk : k = o
    · rw [if_pos hk] at he
      cases he
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact gx
      · rw [hk] at *; exact i o c hc p hp
    · rw [if_neg hk] at he; exact i k e he
  new := fun s o c hr i k e he => by
    rw [HoonMap.get_put] at he
    by_cases hk : k = o
    · rw [if_pos hk] at he; cases he; intro p hp; rw [hr] at hp; cases hp
    · rw [if_neg hk] at he; exact i k e he
  move := fun s call o h l c hc i k e he => by
    rw [HoonMap.get_put] at he
    by_cases hk : k = o
    · rw [if_pos hk] at he; cases he; exact i call c hc
    · rw [if_neg hk, HoonMap.get_del] at he
      by_cases hc' : k = call
      · rw [if_pos hc'] at he; cases he
      · rw [if_neg hc'] at he; exact i k e he

/-- **`SoftReqEnd` is a theorem**: from the empty soft map, `kurs_run` at `kuStepsIS_req`. -/
theorem softReqEnd_of (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    SoftReqEnd (S := S) (Map := Map) env snd nm := fun nex g1 h =>
  (kurs_run dAx_noD kuSteps kuStepsS kuStepsIS_req env snd nm Option.none CGoalL.done [] _ nex g1 trivial h).2.2.2.2
    (fun k e he => by simp only [GenSf.ofGen, HoonMap.get_empty] at he; cases he) (gxd_of_gxl (gxl_nil _))

/-- **`DefUniq` at the end of every run of `runLCS2`** from `gen0` with the goal `%done` (track O37):
`kurs_run` at the measure `defD` (`dAx_defD`) and `du_of_kurT` from `gxd_gen0`; every definition is
below `re`, and the result's tree is undefined.  The premises are the run's local steps at `defD`
(`KUSteps defD`, `KUStepsS defD`; track D's leaves, at `SarSt`, are the next step). -/
theorem du_runLCS2 [MapKeys Map] (St : KUSteps S Map defD) (Ss : KUStepsS S Map defD) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) {nex : NextL S} {g1 : GenSf Map}
    (h : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1)) :
    DefUniq g1.g.blocks ∧ (∀ y, Defd g1.g.blocks y → y < g1.g.re) ∧ ∀ y ∈ sarR nex.laz, ¬ Defd g1.g.blocks y :=
  du_of_kurT (kurs_run dAx_defD St Ss kuStepsIS_true env snd nm Option.none CGoalL.done []) trivial h gxd_gen0

#check @du_runLCS2
#print axioms du_runLCS2
#check @softReqLt_up
#check @keepI_req
#check @rb_sect
#check @kuStepsIS_req
#check @softReqEnd_of
#print axioms kuStepsIS_req
#print axioms softReqEnd_of

end Raw
end SkaModel
end Formalization

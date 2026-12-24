import lemmas.Run.SoftRingPrim
import lemmas.Run.Model.Ska.CoerceLazy

/-! # Every definition of `CMS` under the soft walk keeps the rings of the soft calls (track DRV, run nine)

One lemma `ok_foo : Ok.ok rg foo` per definition of `CMS` in the closure of `runLCS2` and of `coerceLazyLS`, in
the order of dependency (the list of `lemmas/Run/DropDefs.lean`, without the definitions of `CM`: a step of `CM`
is reached through `liftS` only, and `ok_liftS` asks nothing of it).  `sr_def foo` is the generic tactic on the
text of a definition that is not recursive, `sr_rec foo` the same under the induction of the definition.

The four sites of `+soft-new` are the side goals of `ok_keyBlockS`, `ok_callLS` (here) and of the `%mean` case
of `ok_runLCS2` (`SoftRingWalk.lean`). -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.SR

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {rg : Bell → Option Noun}

/-- `+spin-split` with a gate that keeps the predicate. -/
theorem ok_spinSplit {σ α β γ : Type} {I : σ → Prop} {f : α → StateT σ Option (β × γ)}
    (hf : ∀ a, Keeps I (f a)) {l : List α} : Keeps I (Lazy.spinSplit f l) := by
  induction l with
  | nil => unfold Lazy.spinSplit; sr_run
  | cons a rest ih => unfold Lazy.spinSplit; sr_run

/-- The walk of the text; the raw step in it moves an entry of `soft.gen` to another key. -/
theorem ok_softBond : Ok.ok rg (@Comp.softBond S _ Map _) := by
  sr_def Comp.softBond
  exact Keeps.of_move

theorem ok_softLookA : Ok.ok rg (@Comp.softLookA S _ Map) := by sr_def Comp.softLookA

theorem ok_kernGateS : Ok.ok rg (@Comp.kernGateS S _ Map _) := by sr_def Comp.kernGateS

theorem ok_walkEntsS : Ok.ok rg (@Comp.walkEntsS S Map) := by sr_rec Comp.walkEntsS

theorem ok_walkLazyS : Ok.ok rg (@Comp.walkLazyS S Map) := by sr_def Comp.walkLazyS

theorem ok_kernS : Ok.ok rg (@Comp.kernS S _ Map _) := by sr_def Comp.kernS

theorem ok_kerfS : Ok.ok rg (@Comp.kerfS S _ Map _) := by sr_def Comp.kerfS

theorem ok_mergeEntS : Ok.ok rg (@Comp.mergeEntS S _ Map _) := by sr_def Comp.mergeEntS

theorem ok_mergeEntsS : Ok.ok rg (@Comp.mergeEntsS S _ Map _) := by sr_rec Comp.mergeEntsS

theorem ok_copyLazyLS : Ok.ok rg (@Comp.copyLazyLS S _ Map _) := by sr_def Comp.copyLazyLS

theorem ok_copyLS : Ok.ok rg (@Comp.copyLS S _ Map _) := by sr_def Comp.copyLS

/-- **The first site of `+soft-new`** (a call with a memo key): kind 0 with `env.ring b` of the entry's bell. -/
theorem ok_keyBlockS : Ok.ok rg (@Comp.keyBlockS S _ Map _) := by
  intro env henv sof _ b _ k _ subNed _ goal _
  unfold Comp.keyBlockS
  sr_run
  all_goals exact Or.inr (congrFun (show env.ring = rg from henv) b)

/-- **The second and the third site of `+soft-new`** (a direct call with no key, under the goal `%done` and
under the other goals): kinds 1 and 0 with `env.ring b` of the entry's bell. -/
theorem ok_callLS : Ok.ok rg (@Comp.callLS S _ Map _) := by
  intro env henv rp hrp rq hrq p _ q _ info _ sup _ goal _ region _
  unfold Comp.callLS
  sr_run
  all_goals exact Or.inr (congrFun (show env.ring = rg from henv) _)

theorem ok_crashNeedS : Ok.ok rg (@Comp.crashNeedS Map _) := by sr_def Comp.crashNeedS

theorem ok_collapseGateS : Ok.ok rg (@Comp.collapseGateS S _ Map _) := by sr_def Comp.collapseGateS

theorem ok_collapseLazyAtomLS : Ok.ok rg (@Comp.collapseLazyAtomLS S _ Map _) := by sr_def Comp.collapseLazyAtomLS

theorem ok_softMake : Ok.ok rg (@Comp.softMake S _ Map _) := by sr_def Comp.softMake

theorem ok_softIntoLoop : Ok.ok rg (@Comp.softIntoLoop S _ Map _) := by sr_rec Comp.softIntoLoop

theorem ok_softInto : Ok.ok rg (@Comp.softInto S _ Map _) := by sr_def Comp.softInto

theorem ok_intoEntS : Ok.ok rg (@Comp.intoEntS S _ Map _) := by sr_def Comp.intoEntS

theorem ok_intoLoopLS : Ok.ok rg (@Comp.intoLoopLS S _ Map _) := by sr_def Comp.intoLoopLS

theorem ok_intoLS : Ok.ok rg (@Comp.intoLS S _ Map _) := by sr_def Comp.intoLS

theorem ok_softOkEnt : Ok.ok rg (@Comp.softOkEnt S _ Map _) := by sr_def Comp.softOkEnt

theorem ok_lazySoftOk : Ok.ok rg (@Comp.lazySoftOk S _ Map _) := by sr_rec Comp.lazySoftOk

theorem ok_lerfGateS : Ok.ok rg (@Comp.lerfGateS S _ Map _) := by sr_def Comp.lerfGateS

theorem ok_lerfS : Ok.ok rg (@Comp.lerfS S _ Map _) := by sr_def Comp.lerfS

theorem ok_medeLoopS : Ok.ok rg (@Comp.medeLoopS Map _) := by sr_rec Comp.medeLoopS

theorem ok_medeGateS : Ok.ok rg (@Comp.medeGateS S _ Map _) := by sr_def Comp.medeGateS

theorem ok_medeLS : Ok.ok rg (@Comp.medeLS S _ Map _) := by sr_def Comp.medeLS

theorem ok_softFromEnt : Ok.ok rg (@Comp.softFromEnt S _ Map _) := by sr_def Comp.softFromEnt

theorem ok_softFromEnts : Ok.ok rg (@Comp.softFromEnts S _ Map _) := by sr_rec Comp.softFromEnts

/-- A raw step: the state is read, then `softFromEnts` runs. -/
theorem ok_softFrom : Ok.ok rg (@Comp.softFrom S _ Map _) := fun axe _ laz _ => ⟨fun s a s' e hi => by
  unfold softFrom at e
  split at e
  · cases e; exact hi
  · split at e
    · cases e; exact hi
    · exact (ok_map (ok_softFromEnts axe trivial laz.ents (OkTriv.triv _ _))).keep s a s' e hi⟩

theorem ok_sixNextSimpleCS [HoonMapKeys Map] : Ok.ok rg (@Comp.sixNextSimpleCS S _ Map _ _) := by
  sr_def Comp.sixNextSimpleCS

theorem ok_sixNextLCS [HoonMapKeys Map] : Ok.ok rg (@Comp.sixNextLCS S _ Map _ _) := by sr_def Comp.sixNextLCS

theorem ok_softSplit : Ok.ok rg (@Comp.softSplit S _ Map _) := by sr_def Comp.softSplit

theorem ok_splitEntS : Ok.ok rg (@Comp.splitEntS S _ Map _) := by sr_def Comp.splitEntS

theorem ok_splitLoopS : Ok.ok rg (@Comp.splitLoopS S _ Map _) := by sr_def Comp.splitLoopS

theorem ok_splitLS : Ok.ok rg (@Comp.splitLS S _ Map _) := by sr_def Comp.splitLS

/-! ## `+coerce-lazy` -/

theorem ok_sureNoneS : Ok.ok rg (@Comp.sureNoneS Map _) := by sr_def Comp.sureNoneS

/-- By the induction on the need (the definition is by cases of it). -/
theorem ok_sureLoopS : Ok.ok rg (@Comp.sureLoopS Map _) := by
  intro o ho blk hblk sof hsof up hup x hx ned hned
  induction ned generalizing up x with
  | _ => (repeat intro _); unfold Comp.sureLoopS; (try dsimp only); sr_run

theorem ok_coerceLazyS : Ok.ok rg (@Comp.coerceLazyS S _ Map _) := by sr_def Comp.coerceLazyS

theorem ok_coerceLazyLS : Ok.ok rg (@Comp.coerceLazyLS S _ Map _) := by sr_def Comp.coerceLazyLS

end Formalization.SkaModel.SR

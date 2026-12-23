import lemmas.Run.NoSubDefs

/-! # The soft walk writes no call by subject (track NS, 2026-12-23)

`walkNoSub`: `+run` in the soft mode (`mono` `|`, the model `runLCS2`) keeps `¬ BySub`: it writes no terminator
`%jsp` / `%jsf`, no op `%csl` / `%csf`, and every `%csm` it writes has a CELL memo key (the persistently
memoized call, `keyBlockS`).  No hypothesis on the environment, the formula, the goal or the state.

The proof is the lemma `ok_runLCS2` (the walk is ok in the sense of the class `Ok`, `lemmas/Run/NoSubCore.lean`),
by the induction on the formula with the generic tactic in each case; the callees are the lemmas of
`lemmas/Run/NoSubPrim.lean` and `lemmas/Run/NoSubDefs.lean`.

For the sites of other tracks, in the plain form: `emit_noSubB`, `emir_noSubB`, `addOps_noSubB` (a block or ops
that pass `blobOK` / `opOK` keep `NoSubB`), their `liftS` forms on `¬ BySub`, and `not_bySub_of_ok` (any step of
`CMS` with a lemma `NS.ok_foo` keeps `¬ BySub`). -/

namespace Formalization.SkaModel.NS

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

set_option maxHeartbeats 3200000 in
/-- **The soft walk is ok**: by the induction on the formula; each case is the walk of its text, the recursive
calls (also those handed to `sixNextLCS` and `callLS` as runs) are the induction hypotheses. -/
theorem ok_runLCS2 [HoonMapKeys Map] : Ok.ok (@Comp.runLCS2 S _ Map _ _) := by
  intro env _ snd _ sup _ nm _
  induction nm generalizing sup <;> intro goal _ region _ <;> simp only [runLCS2] <;> ns_run

/-- The soft walk keeps `NoSubB`, for any look set and any map. -/
theorem walkNoSubB [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL S) (region : List Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runLCS2 env snd sup nm goal region s = some (nex, s')) (h : NoSubB s.g.blocks) : NoSubB s'.g.blocks :=
  ((ok_runLCS2 env (OkTriv.triv _) snd (OkTriv.triv _) sup (OkTriv.triv _) nm (OkTriv.triv _) goal
    (OkTriv.triv _) region (OkTriv.triv _)).keep s nex s' e h).1

/-! ## The writers, in the plain form -/

/-- `+emir` of a block with no call by subject keeps `NoSubB`. -/
theorem emir_noSubB (o : Nat) (b : Blob) (g g' : Gen Map) (e : emir o b g = some ((), g'))
    (hb : blobOK b = true) (h : NoSubB g.blocks) : NoSubB g'.blocks :=
  ((ok_emir o trivial b hb).keep g () g' e h).1

/-- `+emit` of a block with no call by subject keeps `NoSubB`. -/
theorem emit_noSubB (b : Blob) (g g' : Gen Map) (o : Nat) (e : emit b g = some (o, g'))
    (hb : blobOK b = true) (h : NoSubB g.blocks) : NoSubB g'.blocks :=
  ((ok_emit b hb).keep g o g' e h).1

/-- `+add-ops` of ops that are no calls by subject keeps `NoSubB`. -/
theorem addOps_noSubB (o : Nat) (ops : List Pole) (g g' : Gen Map) (e : addOps o ops g = some ((), g'))
    (hops : ∀ p ∈ ops, opOK p = true) (h : NoSubB g.blocks) : NoSubB g'.blocks :=
  ((ok_addOps o trivial ops hops).keep g () g' e h).1

end Formalization.SkaModel.NS

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **The soft walk writes no call by subject.** -/
theorem walkNoSub (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS)
    (region : List Nat) (s s' : GenSf TM) (nex : NextL LS) :
    runLCS2 env snd sup nm goal region s = some (nex, s') → ¬ BySub s → ¬ BySub s' :=
  fun e h => (not_bySub_iff s').2 (NS.walkNoSubB env snd sup nm goal region s s' nex e ((not_bySub_iff s).1 h))

/-- Any step of `CMS` that is ok (a lemma `NS.ok_foo`, applied to its arguments) keeps `¬ BySub`. -/
theorem not_bySub_of_ok {α : Type} [NS.Ok α] {m : CMS TM α}
    (hm : NS.Keeps (fun s : GenSf TM => NS.NoSubB s.g.blocks) m) (s s' : GenSf TM) (a : α)
    (e : m s = some (a, s')) (h : ¬ BySub s) : ¬ BySub s' :=
  (not_bySub_iff s').2 (hm.keep s a s' e ((not_bySub_iff s).1 h)).1

/-- `+emit` (lifted to `CMS`) of a block with no call by subject keeps `¬ BySub`. -/
theorem liftS_emit_not_bySub (b : Blob) (s s' : GenSf TM) (o : Nat) (e : liftS (emit b) s = some (o, s'))
    (hb : NS.blobOK b = true) (h : ¬ BySub s) : ¬ BySub s' :=
  not_bySub_of_ok (NS.ok_liftS (NS.ok_emit b hb)) s s' o e h

/-- `+add-ops` (lifted to `CMS`) of ops that are no calls by subject keeps `¬ BySub`. -/
theorem liftS_addOps_not_bySub (o : Nat) (ops : List Pole) (s s' : GenSf TM)
    (e : liftS (addOps o ops) s = some ((), s')) (hops : ∀ p ∈ ops, NS.opOK p = true) (h : ¬ BySub s) :
    ¬ BySub s' :=
  not_bySub_of_ok (NS.ok_liftS (NS.ok_addOps o trivial ops hops)) s s' () e h

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.NS.ok_runLCS2
#print axioms Formalization.SkaModel.RunSpec.walkNoSub
#print axioms Formalization.SkaModel.RunSpec.liftS_emit_not_bySub
#print axioms Formalization.SkaModel.RunSpec.liftS_addOps_not_bySub

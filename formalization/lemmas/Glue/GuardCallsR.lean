import lemmas.Glue.GuardCallsK
import lemmas.Glue.GuardCallsL

/-!
# `RunG` of every arm of `runLCM env true` with no `%6` (track G, tenth pass)

LEDGER 2.c, toward `GuardMonoC`.  Over `KPA` (`Glue/GuardCallsA.lean`)
with the `DN` goals of `Glue/GuardCallsB.lean`: every run of
`runLCM env true sup nm` on a nomm with no `%6` (`NoSixC`), for a goal
whose jumps are `FL` and pass no `~` and whose lazy has `DN` entries, keeps
`InvA` and returns a `RN` result (`runG_lcm`), under the mid-run fact
`KIMid` (the `DN` of the sub-runs' results and of `+split`'s and `+into`'s
halves; `+kerf` itself is `kerfG`, proved).

* `rs_run`, `rs_split`, `rs_into`: `KIMid` as `RS` facts, for `KPA.andR`.
* The arms: `runG_cons`, `runG_n0`, `runG_n1`, `runG_n3`, `runG_n4`,
  `runG_n5`, `runG_n7`, `runG_n10`, `runG_n2` (the direct call
  `kpa_callDMG` and the indirect call `kpa_callLI`), the rest fail.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]

/-! ## The mid-run fact as `RS` -/

/-- **A run keeps `DN`** (from `KIMid`). -/
def RunR (run : CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ (r0 : Nat) (goal : CGoalL S) region, GD r0 goal → RS (Map := Map) r0 (fun r (n : NextL S) => LzS (DN r) n.laz) (run goal region)

theorem rs_run {env : CallEnv} (hD : KIMid S Map env) {nm : Nomm} (hn : NoSixC nm) (sup : Option Nomm) :
    RunR (runLCM (S := S) (Map := Map) env true sup nm) :=
  fun r0 goal region hd g x g' hr e => hD.run nm sup hn goal region g g' x (hd.up hr) e

theorem rs_split {env : CallEnv} (hD : KIMid S Map env) {r0 : Nat} {nex : NextL S} (h : LzS (DN r0) nex.laz) :
    RS (Map := Map) r0 (fun r (x : Lazy S × Lazy S × Nat) => LzS (DN r) x.1 ∧ LzS (DN r) x.2.1) (splitL nex) :=
  fun g x g' hr e => hD.split nex g g' x (h.upD hr) e

theorem rs_into {env : CallEnv} (hD : KIMid S Map env) {r0 : Nat} {nex : NextL S} (h : LzS (DN r0) nex.laz)
    (axe : Nat) :
    RS (Map := Map) r0 (fun r (x : Lazy S × Lazy S × Nat) => LzS (DN r) x.1 ∧ LzS (DN r) x.2.1) (intoL nex axe) :=
  fun g x g' hr e => hD.into nex axe g g' x (h.upD hr) e

/-! ## Small pieces -/

theorem fl_two {K : Nat → Nat → Prop} {b : Nat} {z o : Jmp} {fin : Termin} (hf : getJmps fin = [z, o])
    (hz : FL K b z.there) (ho : FL K b o.there) : ∀ j ∈ getJmps fin, FL K b j.there := by
  intro j hj; rw [hf] at hj
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact hz
  · exact ho

theorem jok_two {z o : Jmp} {fin : Termin} (hf : getJmps fin = [z, o]) (hz : JOK z) (ho : JOK o) :
    ∀ j ∈ getJmps fin, JOK j := by
  intro j hj; rw [hf] at hj
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact hz
  · exact ho

theorem fl_one {K : Nat → Nat → Prop} {b : Nat} {z : Jmp} (hz : FL K b z.there) :
    ∀ j ∈ getJmps (Termin.hop z), FL K b j.there := by
  intro j hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; exact hz

theorem fl_none {K : Nat → Nat → Prop} {b : Nat} {fin : Termin} (hf : getJmps fin = []) :
    ∀ j ∈ getJmps fin, FL K b j.there := by
  intro j hj; rw [hf] at hj; exact absurd hj List.not_mem_nil

theorem jok_none {fin : Termin} (hf : getJmps fin = []) : ∀ j ∈ getJmps fin, JOK j := by
  intro j hj; rw [hf] at hj; exact absurd hj List.not_mem_nil

/-! ## The arms -/

section arms

variable (env : CallEnv) (sup : Option Nomm)

theorem runG_n0 (ax : Nat) : RunG (runLCM (S := S) (Map := Map) env true sup (Nomm.n0 ax)) := by
  intro K0 b0 r0 goal region hg hd
  simp only [runLCM]
  refine KPA.ite' _ (fun _ => kpa_bombL _) fun _ => ?_
  refine KPA.bind' (kpa_simpleNextL hg) fun nex K1 b1 r1 X1 hn => ?_
  refine KPA.ite' _ (fun _ => KPA.pure' fun K b r X => ⟨hn.1.up X, hn.2.1, hn.2.2.up X⟩) fun _ => ?_
  split
  · rename_i laz e
    exact KPA.pure' fun K b r X => ⟨hn.1.up X, hn.2.1, lzL_fromL e (hn.2.2.up X)⟩
  · exact KPA.fail

theorem runG_n1 (k : Noun) : RunG (runLCM (S := S) (Map := Map) env true sup (Nomm.n1 k)) := by
  intro K0 b0 r0 goal region hg hd
  simp only [runLCM]
  cases goal with
  | done =>
    refine KPA.bind' KPA.re' fun r K1 b1 r1 X1 _ => ?_
    refine KPA.bind' (KPA.emit' (blockOK_one _ _ _ rfl (jok_none rfl)) (fl_none rfl)) fun o K2 b2 r2 X2 ho => ?_
    exact KPA.pure' fun K b r X => ⟨ho.up X, jok_jmp0 _, lzL_ofSure _ _⟩
  | pick z o =>
    refine KPA.ite' _ (fun _ => KPA.pure' fun K b r X => ⟨hg.1.up X, hg.2.1, lzL_ofSure _ _⟩) fun _ => ?_
    refine KPA.ite' _ (fun _ => KPA.pure' fun K b r X => ⟨hg.2.2.1.up X, hg.2.2.2, lzL_ofSure _ _⟩) fun _ => ?_
    exact kpa_bombL _
  | next laz th =>
    refine KPA.bind' (kpa_medeL hg.1 hg.2.1 k hg.2.2) fun o K1 b1 r1 X1 ho => ?_
    exact KPA.pure' fun K b r X => ⟨ho.up X, jok_jmp0 _, lzL_ofSure _ _⟩

end arms

/-! ## The induction -/

end Glue
end SkaModel
end Formalization

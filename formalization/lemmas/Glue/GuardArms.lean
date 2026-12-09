import lemmas.Glue.GuardStep
import lemmas.Ska.ArmWalkPost

/-!
# `KP` of the arms of `run` (track G, step 1 of `GuardMonoX`)

The arms of `+comp` that `run` (`CompModel.lean`, the first fragment) calls,
each keeping `BlocksOK` (`Glue/GuardStep.lean`): the needs (`+must`,
`+split-need`, `+into-need`, `+copy-need-make-ops`, `+sure-require-look`,
`+crash-need`, `+mede`'s loop), and the arms that emit (`+bomb`,
`+simple-next`, `+split`, `+into`, `+copy`, `+mede`,
`+collapse-lazy-atom`, `+forl`, the blocks of `%done`).  The proofs follow
track D's `QM` proofs of `RawInvCQ.lean` with `KP` for `QM`; the ops of each
`+add-ops` have no split (the table of `GuardStep.lean`), and the jumps of
each emitted block are `jmp0 _`, `[some r0]` or jumps of the arm's input,
which pass no `~` (`JOK`).  Since track M27 the needs are instances (`kp_goodSteps`) of the walks with a post
of `Ska/ArmWalkPost.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Raw

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## The needs -/

/-- **`KP` has the laws of the need loops with a post** at `G = NoSplit` (`Ska/ArmWalkPost.lean`, track M27). -/
theorem kp_goodSteps : GoodSteps (Map := Map) (fun _ _ m R => KP R m) NoSplit :=
  ⟨fun _ => KP.pure', KP.bind', KP.fail, KP.re', fun _ h _ => KP.addOps' _ h, noSplit_nil, noSplit_cons rfl,
    noSplit_cons rfl, noSplit_cons rfl, noSplit_cons rfl⟩

theorem kp_splitSure (sur : Sure S) (o : Nat) : KB (splitSure sur o : CM Map (Sure S × Sure S)) :=
  gs_splitSure kp_goodSteps (E := fun _ => True) sur trivial

theorem kp_intoSure (axe : Nat) (sur : Sure S) (o : Nat) : KB (intoSure axe sur o : CM Map (Sure S × Sure S)) :=
  gs_intoSure kp_goodSteps (E := fun _ => True) axe sur trivial

/-- **The ops of `+copy-need-make-ops` have no split** (moves only). -/
theorem kp_copyNeed : ∀ (a b : Need) (ops : List Pole), NoSplit ops →
    KP (fun x : Need × List Pole => NoSplit x.2) (copyNeed a b ops : CM Map (Need × List Pole)) :=
  gs_copyNeed kp_goodSteps (E := fun _ => True)

theorem kp_sureRequireLook (sur : Sure S) : KB (sureRequireLook sur : CM Map Need) :=
  gs_sureRequireLook kp_goodSteps (E := fun _ => True) sur

theorem kp_crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) : KB (crashNeed o atom ned : CM Map Unit) :=
  gs_crashNeed kp_goodSteps (E := fun _ => True) atom ned trivial

theorem kp_medeLoop (o : Nat) : ∀ (som : Noun) (ned : Need), KB (medeLoop o som ned : CM Map Unit) :=
  gs_medeLoop kp_goodSteps (E := fun _ => True) trivial

/-! ## The arms that emit -/

theorem kp_bomb (miss : Option Nat) : KP (fun n : Next S => JOK n.th) (bomb miss : CM Map (Next S)) := by
  unfold bomb; kpb

theorem kp_simpleNext {goal : CGoal S} (hg : GJK goal) :
    KP (fun n : Next S => JOK n.th) (simpleNext goal : CM Map (Next S)) := by
  cases goal with
  | next laz th => exact KP.pure' hg
  | done => unfold simpleNext; kpb
  | pick z o => simp only [GJK] at hg; obtain ⟨hz, ho⟩ := hg; unfold simpleNext; kpb

theorem kp_mede {th : Jmp} (hth : JOK th) (som : Noun) (laz : Sure S) : KB (mede th som laz : CM Map Nat) := by
  unfold mede
  refine KP.bind' (KP.emit' (blockOK_of (by simpa [getJmps] using hth) noSplit_nil)) fun o _ => ?_
  refine KP.bind' KP.get' fun g _ => KP.ite' _ (KP.pure' trivial) ?_
  exact KP.bind' (kp_sureRequireLook _) fun ned _ => KP.bind' (kp_medeLoop _ _ _) fun _ _ => KP.pure' trivial

theorem kp_collapseLazyAtom {nex : Next S} (hth : JOK nex.th) :
    KB (collapseLazyAtom nex : CM Map (Option (Nat × Nat))) := by
  unfold collapseLazyAtom
  refine KP.ite' _ KP.fail (KP.ite' _ (KP.pure' trivial) ?_)
  refine KP.bind' (kp_sureRequireLook _) fun ned _ => ?_
  refine KP.bind' (m := (match ned with
    | Need.this r => pure (r, nex.th.there)
    | Need.none => do let r ← re; pure (r, nex.th.there)
    | Need.pair _ _ => do
        let r ← re
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        pure (r, o)
    | Need.both r _ _ => do
        let o ← emit ⟨[], [], Termin.bom Option.none⟩
        pure (r, o) : CM Map (Nat × Nat))) (P := fun _ => True) (by split <;> kpb) fun x _ => ?_
  obtain ⟨r, there⟩ := x
  refine KP.bind' KP.get' fun g _ => KP.ite' _ (KP.pure' trivial) ?_
  refine KP.bind' (kp_sureRequireLook _) fun ned' _ => ?_
  split
  · exact KP.pure' trivial
  · exact KP.ite' _ (KP.pure' trivial) (KP.bind' (KP.addOps' _ (noSplit_cons rfl noSplit_nil)) fun _ _ =>
      KP.pure' trivial)
  · exact KP.bind' (kp_crashNeed _ _ _) fun _ _ => KP.pure' trivial

theorem kp_forl (r o : Nat) : KB (forl r o : CM Map (Nat × Nat)) := by
  unfold forl; kpb

theorem kp_doneBlocks : KB (doneBlocks : CM Map (Nat × Nat)) := by
  unfold doneBlocks; kpb

theorem kp_split {nex : Next S} (hth : JOK nex.th) : KB (Comp.split nex : CM Map (Sure S × Sure S × Nat)) := by
  unfold Comp.split
  refine KP.bind' (KP.emit' (blockOK_of (by simpa [getJmps] using hth) noSplit_nil)) fun o _ => ?_
  exact KP.bind' (kp_splitSure _ _) fun x _ => by obtain ⟨h, t⟩ := x; exact KP.pure' trivial

theorem kp_into {nex : Next S} (hth : JOK nex.th) (axe : Nat) : KB (into nex axe : CM Map (Sure S × Sure S × Nat)) := by
  unfold into
  refine KP.bind' (KP.emit' (blockOK_of (by simpa [getJmps] using hth) noSplit_nil)) fun o _ => ?_
  exact KP.bind' (kp_intoSure _ _ _) fun x _ => by obtain ⟨h, t⟩ := x; exact KP.pure' trivial

theorem kp_copyLazy (o : Nat) (first second : Sure S) : KB (copyLazy o first second : CM Map (Sure S)) := by
  unfold copyLazy
  refine KP.bind' (kp_copyNeed _ _ _ noSplit_nil) fun x hx => ?_
  obtain ⟨ned, ops⟩ := x
  exact KP.bind' (KP.addOps' _ hx) fun _ _ => KP.pure' trivial

theorem kp_copy {first : Next S} (hth : JOK first.th) (second : Sure S) :
    KP (fun n : Next S => JOK n.th) (copy first second : CM Map (Next S)) := by
  unfold copy
  refine KP.bind' (KP.emit' (blockOK_of (by simpa [getJmps] using hth) noSplit_nil)) fun o _ => ?_
  exact KP.bind' (kp_copyLazy _ _ _) fun _ _ => KP.pure' (jok_jmp0 _)

/-- `+past` returns its `next`. -/
theorem kp_past (cod : Bell → Option Bool) (nex : Next S) (nom : Nomm) :
    KP (fun x : Next S => x = nex) (past cod nex nom : CM Map (Next S)) := by
  constructor
  intro g x g' hb h
  obtain ⟨rfl, rfl⟩ := past_some h
  exact ⟨hb, rfl⟩

end Glue
end SkaModel
end Formalization

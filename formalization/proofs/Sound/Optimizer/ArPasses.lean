import proofs.Sound.Optimizer.ArPure
import proofs.Total.OptPasses

/-! # `+optimize` keeps the counts of the calls

Every pass of `+optimize` (`+remove-hops`, `+remove-useless-branching`, `+remove-empty-middle`,
`+remove-dead-code`, and the three of `passesH`: `+alias`, `+trim-trace-hints` behind its check, `+switch-chains`)
moves, drops or renames ops and terminators and writes new ones that are no calls: when every call by arguments and
every `%hmp` of the blocks before has its count in `P`, so has every one of the blocks behind.  `+alias` renames
the registers of a call and keeps their number.  One lemma `ok_foo` per definition, by the tactic of
`proofs/Sound/Optimizer/ArPure.lean` (the text of `proofs/Sound/Optimizer/BellsPasses.lean`); then the driver
`Opt.optimizeF` and `optArm passesH`. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.AR

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Opt
open Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map] {P : Bell → Nat → Prop}

/-! ## `+remove-hops` -/

theorem ok_hopSeg : Ok.ok P hopSeg := by ap_rec hopSeg

theorem ok_hopDone : Ok.ok P hopDone := by ap_def hopDone

/-- (By induction on the fuel and not by `fun_induction`: see `ok_coerceSoftW`, `proofs/Sound/Run/BellsFinish.lean`.) -/
theorem ok_hopChain : Ok.ok P (@hopChain Map _) := by
  intro bl hbl rev hrev n hn
  induction n with
  | _ => ap_intro; unfold hopChain; (try dsimp only); ap_run

theorem ok_hopsStep : Ok.ok P (@hopsStep Map _) := by ap_def hopsStep

theorem ok_removeHops : Ok.ok P (@removeHops Map _) := by ap_def removeHops

/-! ## `+remove-empty-middle` -/

theorem ok_middleFin : Ok.ok P (@middleFin Map _) := by ap_def middleFin

theorem ok_removeEmptyMiddle : Ok.ok P (@removeEmptyMiddle Map _ _) := by ap_def removeEmptyMiddle

/-! ## `+remove-useless-branching` -/

theorem ok_rubTwo : Ok.ok P (@rubTwo Map _) := by ap_def rubTwo

theorem ok_rubFin : Ok.ok P (@rubFin Map _) := by ap_def rubFin

theorem ok_rubBlob : Ok.ok P rubBlob := by ap_def rubBlob

theorem ok_rubStep : Ok.ok P (@rubStep Map _) := by ap_def rubStep

theorem ok_removeUselessBranching : Ok.ok P (@removeUselessBranching Map _ _) := by ap_def removeUselessBranching

/-! ## `+remove-dead-code` -/

theorem ok_deadBody : Ok.ok P deadBody := by ap_rec deadBody

theorem ok_removeDeadCode : Ok.ok P (@removeDeadCode Map _) := by ap_def removeDeadCode

/-! ## `+alias` -/

/-- The state of the walk of `+alias` is ok when its new blocks are. -/
instance okAGen : Ok (AGen Map) := ⟨fun P g => SitesB P g.new⟩

theorem ok_AGen_mk {new : Map Blob} {old : Nat → Nat} {info : Nat → Option AInfo} {imms : Nat → Option AImms}
    {rev : Nat → List Nat} {folded : Bool} (h : Ok.ok P new) : Ok.ok P (AGen.mk new old info imms rev folded) := h

theorem ok_aliasFold : Ok.ok P aliasFold := by ap_def aliasFold

theorem ok_aliasFin : Ok.ok P aliasFin := by ap_def aliasFin

theorem ok_aliasOp : Ok.ok P aliasOp := by ap_def aliasOp

theorem ok_aliasBody : Ok.ok P aliasBody := by ap_rec aliasBody

theorem ok_aliasBlock : Ok.ok P (@aliasBlock Map _) := by ap_def aliasBlock

theorem ok_aliasWalk : Ok.ok P (@aliasWalk Map _) := by ap_rec aliasWalk

theorem ok_aliasM : Ok.ok P (@aliasM Map _) := by ap_def aliasM

/-! ## `+trim-trace-hints` behind its check -/

/-- `+urn:by`: every block with some ops of its body dropped. -/
theorem ok_trimRun (s : TSt Map) {bl : Map Blob} (hbl : Ok.ok P bl) : Ok.ok P (trimRun bl s) := by
  unfold trimRun
  refine ok_List_foldl hbl (OkTriv.triv _ _) (fun acc hacc o _ => ?_)
  split
  · rename_i b hg
    exact SitesB.put hacc ⟨by rw [trimBlob_fin]; exact (hbl o b hg).1, fun p hp => (hbl o b hg).2 p (trimBlob_mem s o b hp)⟩
  · exact hacc

theorem ok_trimGuard : Ok.ok P (@trimGuard Map _ _) := fun bl hbl topo _ rev _ bl' h => by
  unfold trimGuard trimTraceHints at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | none => exact hbl
  | some s => exact ok_trimRun s hbl

/-! ## `+switch-chains` -/

theorem ok_stree : Ok.ok P (@Opt.stree Map _) := by
  intro d hd mis hmis n hn
  induction n with
  | zero => ap_intro; unfold Opt.stree; ap_run
  | succ n ih =>
    intro l hl
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> (ap_intro; unfold Opt.stree; (try dsimp only); ap_run)

theorem ok_switchPlain : Ok.ok P (@Opt.switchPlain Map _) := by ap_def Opt.switchPlain

theorem ok_switchTag : Ok.ok P (@Opt.switchTag Map _) := by ap_def Opt.switchTag

theorem ok_switchWalk : Ok.ok P (@Opt.switchWalk Map _ _) := by ap_rec Opt.switchWalk

theorem ok_switchChains : Ok.ok P (@Opt.switchChains Map _ _) := by ap_def Opt.switchChains

/-! ## The driver -/

/-- The three passes the driver takes as parameters are ok when each is. -/
instance okPasses : Ok (Passes Map) := ⟨fun P Ps => Ok.ok P Ps.alias ∧ Ok.ok P Ps.trim ∧ Ok.ok P Ps.switch⟩

theorem ok_Passes_alias {Ps : Passes Map} (h : Ok.ok P Ps) : Ok.ok P Ps.alias := h.1
theorem ok_Passes_trim {Ps : Passes Map} (h : Ok.ok P Ps) : Ok.ok P Ps.trim := h.2.1
theorem ok_Passes_switch {Ps : Passes Map} (h : Ok.ok P Ps) : Ok.ok P Ps.switch := h.2.2

theorem ok_structLoop : Ok.ok P (@structLoop Map _ _) := by ap_rec structLoop

theorem ok_optimizeOnce : Ok.ok P (@optimizeOnce Map _ _) := by ap_def optimizeOnce

theorem ok_optLoop : Ok.ok P (@optLoop Map _ _) := by ap_rec optLoop

/-- **`+optimize` keeps the counts**, with passes that do. -/
theorem ok_optimizeF : Ok.ok P (@optimizeF Map _ _) := by ap_def optimizeF

/-- The passes of the Hoon's `+optimize` keep the counts. -/
theorem ok_passesH (sfuel : Nat) : Ok.ok P (passesH sfuel) :=
  ⟨ok_aliasM pickH (OkTriv.triv _ _), ok_trimGuard, ok_switchChains sfuel trivial⟩

/-- **`+optimize` of the instance keeps the counts**: every call by arguments and every `%hmp` of the optimized
straight passes as many registers as `P` says of its bell, when those of the straight do. -/
theorem optArm_sites {s s' : Straight TM} (h : SitesB P s.blocks) (e : optArm passesH s = some s') :
    SitesB P s'.blocks := by
  unfold optArm at e
  split at e
  · exact ok_optimizeF _ trivial _ (ok_passesH _) s h s' e
  · cases e

end Formalization.SkaModel.AR

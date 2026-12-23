import lemmas.Opt.BellsPure
import lemmas.Total.OptPasses

/-! # `+optimize` keeps the bells (track SC, 2026-12-23)

Every pass of `+optimize` (`+remove-hops`, `+remove-useless-branching`, `+remove-empty-middle`,
`+remove-dead-code`, and the three of `passesH`: `+alias`, `+trim-trace-hints` behind its check, `+switch-chains`)
moves, drops or renames ops and terminators and writes new ones without a bell (`%imm`, `%mov`, `%equ`, `%lob`,
`%hed`; `%hop`, `%clq`, `%eqq`, `%lti`): when every bell of the blocks before is in `P`, so is every bell of the
blocks behind.  One lemma `ok_foo` per definition, by the tactic of `lemmas/Opt/BellsPure.lean`; then the driver
`Opt.optimizeF` and `optArm passesH`. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.BL

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Opt
open Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map] {P : Bell → Prop}

/-! ## `+remove-hops` -/

theorem ok_hopSeg : Ok.ok P hopSeg := by bp_rec hopSeg

theorem ok_hopDone : Ok.ok P hopDone := by bp_def hopDone

/-- (By induction on the fuel and not by `fun_induction`: see `ok_coerceSoftW`, `lemmas/Run/BellsFinish.lean`.) -/
theorem ok_hopChain : Ok.ok P (@hopChain Map _) := by
  intro bl hbl rev hrev n hn
  induction n with
  | _ => bp_intro; unfold hopChain; (try dsimp only); bp_run

theorem ok_hopsStep : Ok.ok P (@hopsStep Map _) := by bp_def hopsStep

theorem ok_removeHops : Ok.ok P (@removeHops Map _) := by bp_def removeHops

/-! ## `+remove-empty-middle` -/

theorem ok_middleFin : Ok.ok P (@middleFin Map _) := by bp_def middleFin

theorem ok_removeEmptyMiddle : Ok.ok P (@removeEmptyMiddle Map _ _) := by bp_def removeEmptyMiddle

/-! ## `+remove-useless-branching` -/

theorem ok_rubTwo : Ok.ok P (@rubTwo Map _) := by bp_def rubTwo

theorem ok_rubFin : Ok.ok P (@rubFin Map _) := by bp_def rubFin

theorem ok_rubBlob : Ok.ok P rubBlob := by bp_def rubBlob

theorem ok_rubStep : Ok.ok P (@rubStep Map _) := by bp_def rubStep

theorem ok_removeUselessBranching : Ok.ok P (@removeUselessBranching Map _ _) := by bp_def removeUselessBranching

/-! ## `+remove-dead-code` -/

theorem ok_deadBody : Ok.ok P deadBody := by bp_rec deadBody

theorem ok_removeDeadCode : Ok.ok P (@removeDeadCode Map _) := by bp_def removeDeadCode

/-! ## `+alias` -/

/-- The state of the walk of `+alias` is ok when its new blocks are. -/
instance okAGen : Ok (AGen Map) := ⟨fun P g => BellsB P g.new⟩

theorem ok_AGen_new {g : AGen Map} (h : Ok.ok P g) : Ok.ok P g.new := h
theorem ok_AGen_mk {new : Map Blob} {old : Nat → Nat} {info : Nat → Option AInfo} {imms : Nat → Option AImms}
    {rev : Nat → List Nat} {folded : Bool} (h : Ok.ok P new) : Ok.ok P (AGen.mk new old info imms rev folded) := h

theorem ok_aliasFold : Ok.ok P aliasFold := by bp_def aliasFold

theorem ok_aliasFin : Ok.ok P aliasFin := by bp_def aliasFin

theorem ok_aliasOp : Ok.ok P aliasOp := by bp_def aliasOp

theorem ok_aliasBody : Ok.ok P aliasBody := by bp_rec aliasBody

theorem ok_aliasBlock : Ok.ok P (@aliasBlock Map _) := by bp_def aliasBlock

theorem ok_aliasWalk : Ok.ok P (@aliasWalk Map _) := by bp_rec aliasWalk

theorem ok_aliasM : Ok.ok P (@aliasM Map _) := by bp_def aliasM

/-! ## `+trim-trace-hints` behind its check -/

/-- `+run:by`: every block with some ops of its body dropped. -/
theorem ok_trimRun : Ok.ok P (@trimRun Map _ _) := fun bl hbl uns _ opened _ => by
  unfold trimRun
  refine ok_List_foldl hbl (OkTriv.triv _ _) (fun acc hacc o _ => ?_)
  split
  · rename_i b hg
    exact BellsB.put hacc ⟨(hbl o b hg).1, fun p hp => (hbl o b hg).2 p (List.mem_filter.1 hp).1⟩
  · exact hacc

theorem ok_trimGuard : Ok.ok P (@trimGuard Map _ _) := by bp_def trimGuard

/-! ## `+switch-chains` -/

theorem ok_stree : Ok.ok P (@TotOpt.Opt.stree Map _) := by
  intro d hd mis hmis n hn
  induction n with
  | zero => bp_intro; unfold TotOpt.Opt.stree; bp_run
  | succ n ih =>
    intro l hl
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> (bp_intro; unfold TotOpt.Opt.stree; (try dsimp only); bp_run)

theorem ok_switchPlain : Ok.ok P (@TotOpt.Opt.switchPlain Map _) := by bp_def TotOpt.Opt.switchPlain

theorem ok_switchTag : Ok.ok P (@TotOpt.Opt.switchTag Map _) := by bp_def TotOpt.Opt.switchTag

theorem ok_switchWalk : Ok.ok P (@TotOpt.Opt.switchWalk Map _ _) := by bp_rec TotOpt.Opt.switchWalk

theorem ok_switchChains : Ok.ok P (@TotOpt.Opt.switchChains Map _ _) := by bp_def TotOpt.Opt.switchChains

/-! ## The driver -/

/-- The three passes the driver takes as parameters are ok when each is. -/
instance okPasses : Ok (Passes Map) := ⟨fun P Ps => Ok.ok P Ps.alias ∧ Ok.ok P Ps.trim ∧ Ok.ok P Ps.switch⟩

theorem ok_Passes_alias {Ps : Passes Map} (h : Ok.ok P Ps) : Ok.ok P Ps.alias := h.1
theorem ok_Passes_trim {Ps : Passes Map} (h : Ok.ok P Ps) : Ok.ok P Ps.trim := h.2.1
theorem ok_Passes_switch {Ps : Passes Map} (h : Ok.ok P Ps) : Ok.ok P Ps.switch := h.2.2

theorem ok_structLoop : Ok.ok P (@structLoop Map _ _) := by bp_rec structLoop

theorem ok_optimizeOnce : Ok.ok P (@optimizeOnce Map _ _) := by bp_def optimizeOnce

theorem ok_optLoop : Ok.ok P (@optLoop Map _ _) := by bp_rec optLoop

/-- **`+optimize` keeps the bells**, with passes that do. -/
theorem ok_optimizeF : Ok.ok P (@optimizeF Map _ _) := by bp_def optimizeF

/-- The passes of the Hoon's `+optimize` keep the bells. -/
theorem ok_passesH (sfuel : Nat) : Ok.ok P (passesH sfuel) :=
  ⟨ok_aliasM pickH (OkTriv.triv _ _), ok_trimGuard, ok_switchChains sfuel trivial⟩

/-- **`+optimize` of the instance keeps the bells**: every bell of the optimized straight is a bell of the
straight. -/
theorem optArm_bells {s s' : Straight TM} (h : BellsB P s.blocks) (e : optArm passesH s = some s') :
    BellsB P s'.blocks := by
  unfold optArm at e
  split at e
  · exact ok_optimizeF _ trivial _ (ok_passesH _) s h s' e
  · cases e

end Formalization.SkaModel.BL

#print axioms Formalization.SkaModel.BL.ok_optimizeF
#print axioms Formalization.SkaModel.BL.optArm_bells

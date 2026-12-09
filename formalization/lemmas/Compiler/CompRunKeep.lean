import lemmas.Compiler.CompRunCopyRegs
import lemmas.Ska.GenUp

/-!
# The helpers of `+run` on lazy needs go up the order

`UpM m` (`Ska/GenUp.lean`): every run of `m` goes up the order `GUp`, so the register counter `re`
and the label counter `bo` do not fall, `drop` stays and every tag stays (the field `tags`: only
`+set-tag` writes `tags`, and it puts).  The helpers of `+run` on lazy needs meet it: `+walk-lazy`
(with a gate that meets it), `+kern`, `+collapse-gate`, `+split`, `+into` and their loops,
`+merge-forks` (instances of the walks of `Ska/ArmWalk*.lean`), `+past` and `+bomb` (the tactic
`gen_up`); the rest are in `GenUp.lean`.  `GRes` asks the counters to grow; this file gives it for
every step between the runs of the parts.  Track M46: these were the calculus `KM` (the counters,
the mode and the tags), the order read at four of its clauses, and its users read the order now.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## The arms on sure needs -/

theorem up_must (ned : Need) : UpM (must ned : CM Map (Nat × Need)) := qs_must up_quietSteps (E := fun _ => True) ned

theorem up_splitNeed (ned : Need) (o : Nat) : UpM (splitNeed ned o : CM Map (Need × Need)) :=
  qs_splitNeed up_quietSteps (E := fun _ => True) ned trivial

theorem up_intoLoop (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole),
    UpM (intoLoop o axe ned tack ops : CM Map (Need × Need)) := qs_intoLoop up_quietSteps (E := fun _ => True) (o := o) trivial

theorem up_intoNeed (axe : Nat) (ned : Need) (o : Nat) : UpM (intoNeed axe ned o : CM Map (Need × Need)) :=
  qs_intoNeed up_quietSteps (E := fun _ => True) axe ned trivial

theorem up_lookPath : ∀ (axe : Nat) (ned : Need), UpM (lookPath ned axe : CM Map Need) := qs_lookPath up_quietSteps (E := fun _ => True)

theorem up_kernBoth (r d : Nat) {kh kt : Nat → List Pole → CM Map (List Pole)}
    (hh : ∀ x a, UpM (kh x a)) (ht : ∀ x a, UpM (kt x a)) (ops : List Pole) :
    UpM (kernBoth r d kh kt ops : CM Map (List Pole)) := qs_kernBoth up_quietSteps (E := fun _ => True) r d hh ht ops

/-! ## The arms on lazy needs -/

theorem up_walkLazy {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, UpM (f o s)) :
    ∀ (o : Nat) (laz : Lazy S), UpM (walkLazy f o laz : CM Map Unit) :=
  fun o laz => aw_walkLazy up_quietSteps.toBindSteps (E := fun _ => True) o laz fun _ _ => hf _ _

theorem up_walkForks {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, UpM (f o s)) :
    ∀ (fk : List (ForkE S)), UpM (walkForks f fk : CM Map Unit) :=
  fun fk => aw_walkForks up_quietSteps.toBindSteps (E := fun _ => True) fk fun _ _ => hf _ _

theorem up_walkBonds {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, UpM (f o s)) :
    ∀ (bd : List (Nat × Lazy S)), UpM (walkBonds f bd : CM Map Unit) :=
  fun bd => aw_walkBonds up_quietSteps.toBindSteps (E := fun _ => True) bd fun _ _ => hf _ _

theorem up_kern (o : Nat) (laz : Lazy S) : UpM (kern o laz : CM Map Nat) :=
  aw_kern up_quietSteps (E := fun _ => True) (@up_getLaw Map _) (@up_proxyLaw Map _) trivial fun _ _ => trivial

theorem up_collapseGate (r o oLaz : Nat) (sur : Sure S) : UpM (collapseGate r o oLaz sur : CM Map Unit) :=
  aw_collapseGate up_quietSteps (E := fun _ => True) (@up_proxyLaw Map _) trivial

theorem up_splitLoop : ∀ (laz : Lazy S) (o : Nat), UpM (splitLoop laz o : CM Map (Lazy S × Lazy S)) :=
  fun laz o => aw_splitLoop up_quietSteps.toBindSteps (E := fun _ => True) (fun s o _ => up_splitSure s o) laz o trivial fun _ _ => trivial

theorem up_splitForks : ∀ (f : List (ForkE S)), UpM (splitForks f : CM Map (List (ForkE S) × List (ForkE S))) :=
  fun f => aw_splitForks up_quietSteps.toBindSteps (E := fun _ => True) (fun s o _ => up_splitSure s o) f fun _ _ => trivial

theorem up_splitBonds : ∀ (b : List (Nat × Lazy S)), UpM (splitBonds b : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) :=
  fun b => aw_splitBonds up_quietSteps.toBindSteps (E := fun _ => True) (fun s o _ => up_splitSure s o) b fun _ _ => trivial

theorem up_splitL (nex : NextL S) : UpM (splitL nex : CM Map (Lazy S × Lazy S × Nat)) :=
  aw_splitL up_quietSteps (E := fun _ => True) (@up_emitLaw Map _) fun _ _ => trivial

theorem up_intoLoopL (axe : Nat) : ∀ (laz : Lazy S) (o : Nat), UpM (intoLoopL axe laz o : CM Map (Lazy S × Lazy S)) :=
  fun laz o => aw_intoLoopL up_quietSteps.toBindSteps (E := fun _ => True) axe (fun s o _ => up_intoSure axe s o) laz o trivial
    fun _ _ => trivial

theorem up_intoForks (axe : Nat) : ∀ (f : List (ForkE S)), UpM (intoForks axe f : CM Map (List (ForkE S) × List (ForkE S))) :=
  fun f => aw_intoForks up_quietSteps.toBindSteps (E := fun _ => True) axe (fun s o _ => up_intoSure axe s o) f fun _ _ => trivial

theorem up_intoBonds (axe : Nat) : ∀ (b : List (Nat × Lazy S)),
    UpM (intoBonds axe b : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) :=
  fun b => aw_intoBonds up_quietSteps.toBindSteps (E := fun _ => True) axe (fun s o _ => up_intoSure axe s o) b fun _ _ => trivial

theorem up_intoL (nex : NextL S) (axe : Nat) : UpM (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) :=
  aw_intoL up_quietSteps (E := fun _ => True) (@up_emitLaw Map _) fun _ _ => trivial

theorem up_mergeForks (idx : Map (ForkE S)) : ∀ (l : List (ForkE S)),
    UpM (mergeForks idx l : CM Map (List (ForkE S))) :=
  fun l => aw_mergeForks up_quietSteps (E := fun _ => True) idx l fun _ _ => trivial

theorem up_mergeBonds (idx : Map (Nat × Lazy S)) : ∀ (l : List (Nat × Lazy S)),
    UpM (mergeBonds idx l : CM Map (List (Nat × Lazy S))) :=
  fun l => aw_mergeBonds up_quietSteps (E := fun _ => True) idx l fun _ _ => trivial

theorem up_pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    UpM (pastL cod nex nom region : CM Map (NextL S)) := by
  unfold pastL; gen_up

theorem up_bombL (miss : Option Nat) : UpM (bombL miss : CM Map (NextL S)) := by unfold bombL; gen_up

end Compiler
end Formalization

import proofs.generated.Link.RunTrap.SecondFact.s6_comp_emit
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_soft_new
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_simple_next
import proofs.Link.Workers.Setup

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

def emitArm := (slot? armtab.«s6/comp/$/emit».bax battery).getD (A 0)
theorem emit_at (d : Noun) : slot? armtab.«s6/comp/$/emit».cax (C battery d) = some emitArm := by
  have h : slot? armtab.«s6/comp/$/emit».bax battery = some emitArm := by unfold emitArm battery; kernel_rfl
  exact h
def emitFol := fastBody emitArm
theorem emit_gate (d : Noun) : nock d emitArm = some (C emitFol (C (fastBunt emitArm) d)) := by
  apply fastArm_nock
  unfold FastArm fastBody fastBunt emitArm battery
  kernel_rfl

def newArm := (slot? armtab.«s6/comp/$/soft-new».bax battery).getD (A 0)
theorem new_at (d : Noun) : slot? armtab.«s6/comp/$/soft-new».cax (C battery d) = some newArm := by
  have h : slot? armtab.«s6/comp/$/soft-new».bax battery = some newArm := by unfold newArm battery; kernel_rfl
  exact h
def newFol := plainBody newArm
theorem new_gate (d : Noun) : nock d newArm = some (C newFol (C (plainBunt newArm) d)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt newArm battery
  kernel_rfl

variable (ls b ca : Noun) {g u : GenSf TM}

theorem emit_link {bl : Blob} {o : Nat} {G : Comp.Gen TM} (hd : g.g.drop = false)
    (h : emit bl g.g = some (o,G)) :
    returns emitFol bl.toNoun (door g ca ls b) (C (A o) (state {g with g := G} ca)) := by
  have he : emitFol = Gen.RunTrap.formula2 := by
    unfold emitFol fastBody emitArm battery; kernel_rfl
  have hf : fits Gen.RunTrap.store Gen.RunTrap.emit_context (door g ca ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.RunTrap.«s6/comp/$/emit».link libP (bat := battery) (pay := pay ls b)
    (fr := softFrame g.soft g.sofp ca (A 0)) g.g hf bl hd (layer₂ _ _) _ h (A 0) [])

theorem new_link {o kin pro out : Nat} {who : Bell} {rin : Option Ring} {n : Need} {sur : NeedOrd}
    {key : Option Noun} (hd : g.g.drop = false)
    (h : softNew o kin who rin n sur pro out Option.none key g = some ((),u)) :
    returns newFol (C (A o) (C (kinNoun kin) (C who.toNoun (C (unitNoun Ring.toNoun rin)
      (C (needNoun n) (C sur.toNoun (C (A pro) (C (A out) (C (A 0) (unitNoun id key))))))))))
      (door g ca ls b) (state u ca) := by
  have he : newFol = Gen.RunTrap.formula59 := by
    unfold newFol plainBody newArm battery; kernel_rfl
  have hf : fits Gen.RunTrap.store Gen.RunTrap.soft_new_context (door g ca ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.RunTrap.«s6/comp/$/soft-new».link libP hf battery (pay ls b)
    ca (A 0) g o kin who rin n sur pro out Option.none key rfl (layer₂ _ _) _ h (A 0) [])

theorem simple_link (mode : Bool) (nom : Nomm) (goal : CGoalL LS) (region : List Nat)
    (offer : Lay) {nx : NextL LS} {G : Comp.Gen TM} (hd : g.g.drop = false)
    (h : simpleNextL goal g.g = some (nx,G)) :
    nock (frame mode nom goal region offer (door g ca ls b)) simple =
      some (C (nextNoun nx) (state {g with g := G} ca)) := by
  have hf : fits Gen.RunTrap.store Gen.RunTrap.run_simple_next_context (door g ca ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  exact nock_of_minkR (Gen.RunTrap.«s6/comp/$/run/$/^0/simple-next».link libP
    (bat := battery) (pay := pay ls b) (fr := softFrame g.soft g.sofp ca (A 0))
    (btr := C simple trap) (rgt := runFol) (mono := flag mode) (nom := nom.toNoun)
    (region := C (listNoun A region) (layNoun offer)) goal (layer₂ _ _)
    (by unfold simple trap; prove_fits)
    (by unfold runFol fastBody runArm battery; prove_fits) g.g _ _ hf hd h rfl (A 0) [])

end
end Formalization.Link.Workers.Run

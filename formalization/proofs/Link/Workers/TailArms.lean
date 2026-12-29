import proofs.generated.Link.RunTrap.SecondFact.s6_comp_copy
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_past
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_soft_bond
import proofs.generated.Link.RunTrap.SecondFact.s8_safe_fol_fol
import proofs.Link.Workers.Direct

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

def bondArm := (slot? armtab.«s6/comp/$/soft-bond».bax battery).getD (A 0)
theorem bond_at (d : Noun) : slot? armtab.«s6/comp/$/soft-bond».cax (C battery d) = some bondArm := by
  have h : slot? armtab.«s6/comp/$/soft-bond».bax battery = some bondArm := by unfold bondArm battery; kernel_rfl
  exact h
def bondFol := plainBody bondArm
theorem bond_gate (d : Noun) : nock d bondArm = some (C bondFol (C (plainBunt bondArm) d)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt bondArm battery
  kernel_rfl

def pastArm := (slot? armtab.«s6/comp/$/past».bax battery).getD (A 0)
theorem past_at (d : Noun) : slot? armtab.«s6/comp/$/past».cax (C battery d) = some pastArm := by
  have h : slot? armtab.«s6/comp/$/past».bax battery = some pastArm := by unfold pastArm battery; kernel_rfl
  exact h
def pastFol := plainBody pastArm
theorem past_gate (d : Noun) : nock d pastArm = some (C pastFol (C (plainBunt pastArm) d)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt pastArm battery
  kernel_rfl

def copyArm := (slot? armtab.«s6/comp/$/copy».bax battery).getD (A 0)
theorem copy_at (d : Noun) : slot? armtab.«s6/comp/$/copy».cax (C battery d) = some copyArm := by
  have h : slot? armtab.«s6/comp/$/copy».bax battery = some copyArm := by unfold copyArm battery; kernel_rfl
  exact h
def copyFol := fastBody copyArm
theorem copy_gate (d : Noun) : nock d copyArm = some (C copyFol (C (fastBunt copyArm) d)) := by
  apply fastArm_nock
  unfold FastArm fastBody fastBunt copyArm battery
  kernel_rfl

variable (ls b ca : Noun) {g u : GenSf TM} {r : NextL LS}

theorem bond_link {n : Need} {o : Nat} {region : List Nat} (hd : g.g.drop = false)
    (h : softBond (⟨⟨⟨n, HoonSet.empty⟩, []⟩, jmp0 o⟩ : NextL LS) region g = some (r,u)) :
    returns bondFol (C (C (A 1954047342) (C (C (C (needNoun n) (A 0)) (A 0)) (C (A 0) (A o))))
      (listNoun A region)) (door g ca ls b) (C (nextNoun r) (state u ca)) := by
  have he : bondFol = Gen.RunTrap.formula70 := by
    unfold bondFol plainBody bondArm battery; kernel_rfl
  have hf : fits Gen.RunTrap.store Gen.RunTrap.soft_bond_context (door g ca ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.RunTrap.«s6/comp/$/soft-bond».link libP (bat := battery) (pay := pay ls b)
    (cache := ca) (sofs := A 0) g hf n o region hd (layer₂ _ _) _ h (A 0) [])

theorem copy_link {nx : NextL LS} {l : Lazy LS} (hd : g.g.drop = false)
    (h : copyLS nx l g = some (r,u)) :
    returns copyFol (C (nextNoun nx) (lazyNoun l)) (door g ca ls b) (C (nextNoun r) (state u ca)) := by
  have he : copyFol = Gen.RunTrap.formula28 := by
    unfold copyFol fastBody copyArm battery; kernel_rfl
  have hf : fits Gen.RunTrap.store Gen.RunTrap.copy_context (door g ca ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.RunTrap.«s6/comp/$/copy».link libP (bat := battery) (pay := pay ls b)
    (cache := ca) (sofs := A 0) g hf nx l hd (layer₂ _ _) _ h (A 0) [])

variable {L : LongB FinMap} (j : JX FinMap Total.Regs) (pend : Noun)

theorem past_link {nx : NextL LS} {n : Nomm} {region : List Nat} {G : Comp.Gen TM}
    (hd : g.g.drop = false) (h : pastL (codeTabOf L.code).pure nx n region g.g = some (r,G)) :
    returns pastFol (C (nextNoun nx) (C n.toNoun (listNoun A region))) (door g ca (args L j pend) b)
      (C (nextNoun r) (state {g with g := G} ca)) := by
  have he : pastFol = Gen.RunTrap.formula106 := by
    unfold pastFol plainBody pastArm battery; kernel_rfl
  have hf : fits Gen.RunTrap.store Gen.RunTrap.past_context (door g ca (args L j pend) b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.RunTrap.«s6/comp/$/past».link libP (bat := battery) (pay := pay (args L j pend) b)
    (fr := softFrame g.soft g.sofp ca (A 0)) g.g hf (codeTabOf L.code) nx n region hd
    (layer₂ _ _) (layer₁ _ _) (by simp [pay,args,nock_exec,codeNoun_tab]) _ h (A 0) [])

end
end Formalization.Link.Workers.Run

import proofs.generated.ArmParts.WorkerCut
import proofs.Link.Workers.Soft
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_flatten_need

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

theorem two : case2 = case2Body direct := by
  unfold case2 case2Body direct trap
  kernel_rfl

theorem direct_eq : direct = directBody := by
  unfold direct directBody trap
  kernel_rfl

def flatArm := (slot? armtab.«s6/comp/$/flatten-need».bax battery).getD (A 0)
def flatFol := fastBody flatArm
theorem flat_at (d : Noun) : slot? armtab.«s6/comp/$/flatten-need».cax (C battery d) = some flatArm := by
  have h : slot? armtab.«s6/comp/$/flatten-need».bax battery = some flatArm := by unfold flatArm battery; kernel_rfl
  exact h

theorem flat_gate (d : Noun) : nock d flatArm = some (C flatFol (C (fastBunt flatArm) d)) := by
  apply fastArm_nock
  unfold FastArm fastBody fastBunt flatArm battery
  kernel_rfl

theorem flat_link (n : Need) (g : GenSf TM) (ca ls b : Noun) (hd : g.g.drop = false) :
    returns flatFol (needNoun n) (door g ca ls b) (listNoun A (flattenNeed n)) := by
  have he : flatFol = Gen.RunTrap.formula19 := by
    unfold flatFol fastBody flatArm battery; kernel_rfl
  have hf : fits Gen.RunTrap.store Gen.RunTrap.flatten_need_context (door g ca ls b) := by
    unfold door battery pay gate compileSccContext
    unfold state genSfNoun softFrame genNoun
    rw [hd]
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.RunTrap.«s6/comp/$/flatten-need».link libP hf n
    (by simp [door,pay,nock_exec]) (A 0) [])

theorem decision_eq (z : Worker.Entry) : ∃ f, decision z = C f z.need.toNoun := by
  cases z <;> exact ⟨_,rfl⟩

end
end Formalization.Link.Workers.Run

import proofs.Link.Workers.Soft
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_flatten_need

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

def indirect := (slot? 14 (branch 8190)).getD (A 0)
theorem two : branch 8190 =
    C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 471)))) (C indirect direct)) := by
  unfold indirect direct branch trap
  kernel_rfl

def dropBody := (slot? 14 ((slot? 127 direct).getD (A 0))).getD (A 0)
def blocksBody := (slot? 6 ((slot? 1099511627775 direct).getD (A 0))).getD (A 0)
def tailBody := (slot? 4398046511103 direct).getD (A 0)
def setup : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 523454))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 8030))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 8186))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (A 3) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C pickBody (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 24054) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1500) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 8) (C sureBody (C (A 8) (C softBody (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C blocksBody tailBody))))))))))))))))))))))))))))))))
theorem direct_eq : direct =
  (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8388607)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 2040))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 3934))) (C (A 0) (A 2)))))))) (C (A 0) (A 6)))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 2)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 492)))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 44799) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 2010))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C dropBody setup))))))))) := by
  unfold direct dropBody setup pickBody sureBody softBody blocksBody tailBody branch trap
  kernel_rfl

def flatArm := (slot? 988 battery).getD (A 0)
def flatFol := fastBody flatArm
theorem flat_at (d : Noun) : slot? 1500 (C battery d) = some flatArm := by
  have h : slot? 988 battery = some flatArm := by unfold flatArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]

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

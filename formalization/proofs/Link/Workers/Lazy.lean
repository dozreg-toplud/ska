import proofs.generated.Link.CoerceLazy.SecondFact

/-! The +coerce-lazy call from +compile-body. -/
namespace Formalization.Link.Workers.Coerce
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

def lazyArm := (slot? armtab.«s6/comp/$/coerce-lazy».bax battery).getD (A 0)
def lazyFol := fastBody lazyArm

theorem lazy_at (d : Noun) : slot? armtab.«s6/comp/$/coerce-lazy».cax (C battery d) = some lazyArm := by
  have h : slot? armtab.«s6/comp/$/coerce-lazy».bax battery = some lazyArm := by unfold lazyArm battery; kernel_rfl
  exact h

theorem lazy_gate (d : Noun) : nock d lazyArm = some (C lazyFol (C (fastBunt lazyArm) d)) := by
  apply fastArm_nock
  unfold FastArm fastBunt fastBody lazyArm battery
  kernel_rfl

theorem lazy_eq : lazyFol = Gen.CoerceLazy.formula37 := by
  unfold lazyFol fastBody lazyArm battery
  kernel_rfl

theorem lazy_run (ca ls b : Noun) {g g' : GenSf TM} {ned : Need} {less : Cape}
    {o : Nat} {laz : Lazy Gen.CoerceLazy.S} (hd : g.g.drop = false)
    (h : workerLazyS ned less o laz g = some ((),g')) :
    returns lazyFol (C (needNoun ned) (C (A o) (C (lazyNoun laz) less.toNoun)))
      (door g ca ls b) (state g' ca) := by
  have hf : fits Gen.CoerceLazy.store Gen.CoerceLazy.coerce_lazy_context (door g ca ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  rw [lazy_eq]
  exact nock_of_minkR (Gen.CoerceLazy.«s6/comp/$/coerce-lazy».link libP
    (bat := battery) (cache := ca) (sofs := A 0) g hf ned o laz less hd ⟨rfl,⟨ls,b,rfl⟩,rfl⟩
    (layer₂ ls b) (layer₁ ls b) ((),g') h (A 0) [])

end
end Formalization.Link.Workers.Coerce

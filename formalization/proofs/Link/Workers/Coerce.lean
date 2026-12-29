import proofs.Model.Ska.WorkerCoerce
import proofs.Link.Workers.Workers
import proofs.generated.Link.CoerceLazy.SecondFact.s6_comp_coerce_sure_1_plain_label
import proofs.generated.Link.CoerceLazy.SecondFact.s6_comp_coerce_sure_1_soft_label
import proofs.generated.Link.WorkerCons.SecondFact
import proofs.Sound.Workers.Rebuild

namespace Formalization.Link.Workers.Coerce
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Worker
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

def battery := armtab.«s6/comp/$».bat
def gate := plainBody armtab.«s6/comp».arm
def pay (ls b : Noun) := C gate (C (C ls (C (A 0) b)) compileSccContext)
def state (g : GenSf TM) (ca : Noun) := genSfNoun g ca (A 0)
def door (g : GenSf TM) (ca ls b : Noun) := C battery (C (state g ca) (pay ls b))

variable (g : GenSf TM) (ca ls b : Noun)

theorem layer₂ : slot? 262143 (pay ls b) = some layer2 := by
  have h : slot? 65535 compileSccContext = some layer2 := by kernel_rfl
  rw [← h]
  simp [pay,slot?,axisPath,axisPathFuel,slotAtPath]

theorem layer₁ : slot? 524287 (pay ls b) = some layer1 := by
  have h : slot? 131071 compileSccContext = some layer1 := by kernel_rfl
  rw [← h]
  simp [pay,slot?,axisPath,axisPathFuel,slotAtPath]

theorem fitsLoop (h : g.g.drop = false) :
    fits Gen.CoerceLazy.store Gen.CoerceLazy.coerce_sure_sureloopn_context (door g ca ls b) := by
  unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
  rw [h]
  prove_fits

theorem fitsCons (h : g.g.drop = false) :
    fits Gen.WorkerCons.store Gen.WorkerCons.soft_cons_context (door g ca ls b) := by
  unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
  rw [h]
  prove_fits

theorem fitsAdd (h : g.g.drop = false) :
    fits Gen.CoerceLazy.store Gen.CoerceLazy.add_ops_context (door g ca ls b) := by
  unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
  rw [h]
  prove_fits

open Gen.CoerceLazy
structure Env where
  ca : Noun
  ls : Noun
  b : Noun
  o : Nat
  blk : Nat
  sof : Option SoftPart
  lop : Noun
  opre : Noun
  sl : Noun

def frame (e : Env) (g : GenSf TM) (x : Nat) (n t : Need) :=
  C formula34 (C (A x) (C (A 0) (C (C (needNoun t) e.lop)
    (C e.opre (C (A e.blk) (C (unitNoun softPartNoun e.sof)
      (C formula35 (C (C (needNoun n) (C (A e.o) e.sl)) (door g e.ca e.ls e.b)))))))))

def Run (e : Env) (x : Nat) (n t : Need) (g g' : GenSf TM) :=
  nock (frame e g x n t) formula34 = some (state g' e.ca)

variable {g} {g' : GenSf TM} {e : Env} {x : Nat} {n t : Need}

theorem old (hd : g.g.drop = false) (hx : x ≠ 0)
    (h : sureLoopS e.o e.blk e.sof none x n t g = some ((),g')) : Run e x n t g g' := by
  unfold Run frame
  cases hs : e.sof <;> rw [hs] at h
  · exact nock_of_minkR («s6/comp/$/coerce-sure/$/^1@plain-label».link libP
      (lop0 := e.lop) (opre := e.opre) (sl0 := e.sl) (bat := battery) (cache := e.ca) (sofs := A 0)
      x none t e.blk n e.o (layer₂ e.ls e.b) (layer₁ e.ls e.b) upOk_none hx
      g.g g.soft g.sofp ((),g') _ _ _ _ _ _ _ (fitsLoop g e.ca e.ls e.b hd) hd h
      rfl rfl rfl rfl rfl rfl rfl (A 0) [])
  · next sp =>
    exact nock_of_minkR («s6/comp/$/coerce-sure/$/^1@soft-label».link libP
      (lop0 := e.lop) (opre := e.opre) (sl0 := e.sl) (bat := battery) (cache := e.ca) (sofs := A 0)
      x none t e.blk n e.o sp (layer₂ e.ls e.b) (layer₁ e.ls e.b) upOk_none hx
      g.g g.soft g.sofp ((),g') _ _ _ _ _ _ _ (fitsLoop g e.ca e.ls e.b hd) hd h
      rfl rfl rfl rfl rfl rfl rfl (A 0) [])

def sc := Gen.WorkerCons.formula2
def add := Gen.CoerceLazy.formula11
def scArm := (slot? 60 battery).getD (A 0)
def addArm := (slot? 62847 battery).getD (A 0)

theorem sc_at (d : Noun) : slot? 92 (C battery d) = some scArm := by
  have h : slot? 60 battery = some scArm := by unfold scArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]

theorem sc_gate (d : Noun) : nock d scArm = some (C sc (C (plainBunt scArm) d)) := by
  have hp : PlainArm scArm := by unfold PlainArm plainBunt plainBody scArm battery; kernel_rfl
  have he : plainBody scArm = sc := by unfold plainBody scArm battery sc; kernel_rfl
  rw [plainArm_nock hp,he]

theorem sc_run (hd : g.g.drop = false) {ops r G}
    (h : softConsM [] n 1 Sock.dunno g.g = some (([],ops,r),G)) :
    returns sc (C (needNoun n) (C (A 0) (C (A 1) (A 0)))) (door g ca ls b)
      (C (C (A 0) (C (listNoun Pole.toNoun ops) (A r))) (state {g with g := G} ca)) := by
  have H := Gen.WorkerCons.«s6/comp/$/soft-cons».link libP (bat := battery)
    (fr := softFrame g.soft g.sofp ca (A 0)) g.g (fitsCons g ca ls b hd) n [] Sock.dunno
    hd (layer₂ ls b) (layer₁ ls b) _ h (A 0) []
  exact nock_of_minkR H

theorem add_at (d : Noun) : slot? 95615 (C battery d) = some addArm := by
  have h : slot? 62847 battery = some addArm := by unfold addArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]

theorem add_gate (d : Noun) : nock d addArm = some (C add (C (fastBunt addArm) d)) := by
  have hp : FastArm addArm := by unfold FastArm fastBunt fastBody addArm battery; kernel_rfl
  have he : fastBody addArm = add := by unfold fastBody addArm battery add; kernel_rfl
  rw [fastArm_nock hp,he]

theorem add_run (hd : g.g.drop = false) {ops o G}
    (h : addOps o ops g.g = some ((),G)) :
    returns add (C (A o) (listNoun Pole.toNoun ops)) (door g ca ls b)
      (state {g with g := G} ca) := by
  exact nock_of_minkR («s6/comp/$/add-ops».link libP (bat := battery)
    (fr := softFrame g.soft g.sofp ca (A 0)) g.g (fitsAdd g ca ls b hd) o ops hd
    (layer₂ ls b) ((),G) h (A 0) [])

def loopBody : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 1) (A 3)) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 250)) (C (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 4294967295)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1014)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (A 0) (A 503))))))))) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 8184)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 8184)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 248)))) (C (C (A 0) (A 8190)) (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 246)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (A 0) (A 508)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 8589934591)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 8589934591)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))) (C (A 1) (C (A 1701736302) (A 0)))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 8589934591)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))))))))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1022))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23893) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 506)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 32766) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 95615) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65530)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))))))))) (C (A 8) (C (C (A 9) (C (A 2750) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 32762)) (C (C (A 0) (A 506)) (C (C (A 0) (A 6)) (C (A 0) (A 1015)))))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 0)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 8184)))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 510))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23893) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 16377)) (C (A 0) (A 252)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 16382) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 95615) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 32762)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))))))))) (C (A 8) (C (C (A 9) (C (A 2750) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 16378)) (C (C (A 0) (A 16377)) (C (C (A 0) (A 252)) (C (A 0) (A 30)))))) (C (A 0) (A 2))))))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 8184))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 248)))) (C (C (A 0) (A 8190)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) (C (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 8) (C (C (A 9) (C (A 95615) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 510)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 374) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 252))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (A 0) (A 8184))) (C (A 10) (C (C (A 60) (C (A 0) (A 1998))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2))))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 510)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 3))))))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (A 0) (A 8185))) (C (A 10) (C (C (A 60) (C (A 0) (A 1999))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3))))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 510)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 3)))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 248))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 8188)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1) (A 0)))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 16382) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 7) (C (C (A 10) (C (C (A 16382) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (C (A 1) (A 1752461154)) (C (C (A 0) (A 11)) (C (A 0) (A 8188))))) (C (A 0) (A 7))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 9) (C (A 95615) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1022)) (C (A 0) (A 26)))) (C (A 0) (A 2)))))))))) (C (A 0) (A 0))))))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (A 1) (C (A 1701736302) (A 0)))) (C (A 0) (A 3))))))))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (A 0) (A 8184))) (C (A 10) (C (C (A 60) (C (A 0) (A 248))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2))))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 510)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 3))))))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (A 0) (A 8185))) (C (A 10) (C (C (A 60) (C (A 0) (A 249))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3))))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 510)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 3))))))))))))))))))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 8184))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 248)))) (C (C (A 0) (A 8190)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 248)))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 16370)) (C (A 0) (A 249)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 9) (C (A 95615) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 510)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 16370)) (C (A 0) (A 249)))) (C (A 1) (A 0))))))) (C (A 0) (A 2))))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) (C (C (A 8) (C (C (A 9) (C (A 95615) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 510)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 1531382) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 32754)) (C (A 0) (A 252)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 248))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 510))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24542) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65510)) (C (A 0) (A 504)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24542) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65511)) (C (A 0) (A 505)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 9) (C (A 2750) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 16378)) (C (C (A 0) (A 32754)) (C (C (A 0) (A 252)) (C (A 0) (A 30)))))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (A 0) (A 32742))) (C (A 10) (C (C (A 60) (C (A 0) (A 248))) (C (A 10) (C (C (A 14) (C (C (A 1) (A 0)) (C (C (A 0) (A 16370)) (C (C (A 1) (A 2)) (C (A 0) (A 14)))))) (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 510)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 3))))))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (A 0) (A 32743))) (C (A 10) (C (C (A 60) (C (A 0) (A 249))) (C (A 10) (C (C (A 14) (C (C (A 1) (A 0)) (C (C (A 0) (A 16370)) (C (C (A 1) (A 3)) (C (A 0) (A 14)))))) (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 510)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 3))))))))))))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 248))))) (C (A 6) (C (C (A 5) (C (C (A 0) (A 16370)) (C (A 0) (A 498)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 510))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24542) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65510)) (C (A 0) (A 2022)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24542) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65511)) (C (A 0) (A 2023)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 9) (C (A 2750) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 16378)) (C (C (A 0) (A 32754)) (C (C (A 0) (A 252)) (C (A 0) (A 30)))))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 8) (C (C (A 9) (C (A 95615) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 510)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 16370)) (C (A 0) (A 498)))) (C (A 1) (A 0))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (A 0) (A 32742))) (C (A 10) (C (C (A 60) (C (A 0) (A 998))) (C (A 10) (C (C (A 14) (C (C (A 1) (A 0)) (C (C (A 0) (A 16370)) (C (C (A 1) (A 2)) (C (A 0) (A 14)))))) (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 510)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 3))))))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 2044) (C (A 0) (A 32743))) (C (A 10) (C (C (A 60) (C (A 0) (A 999))) (C (A 10) (C (C (A 14) (C (C (A 1) (A 0)) (C (C (A 0) (A 16370)) (C (C (A 1) (A 3)) (C (A 0) (A 14)))))) (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 510)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 3))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem loop_eq : formula34 = loopBody := by unfold loopBody; kernel_rfl

attribute [local irreducible] battery gate compileSccContext
theorem recreate {p q : Need} {ops r G G'} (hd : g.g.drop = false)
    (ht : (∃ i, t = .this i) ∨ ∃ i u v, t = .both i u v)
    (hs : softConsM [] (.pair p q) 1 Sock.dunno g.g = some (([],ops,r),G))
    (hr : Run e x (.both r p q) t {g with g := G} g')
    (hd' : g'.g.drop = false) (ha : addOps e.blk ops g'.g = some ((),G')) :
    Run e x (.pair p q) t g {g' with g := G'} := by
  have hc := sc_run e.ca e.ls e.b hd hs
  have had := add_run e.ca e.ls e.b hd' ha
  unfold returns door at hc had
  simp only [needNoun] at hc
  unfold Run frame door at hr ⊢
  conv => lhs; arg 2; rw [loop_eq]; unfold loopBody
  rcases ht with ⟨i,rfl⟩ | ⟨i,u,v,rfl⟩ <;>
    simp only [needNoun,Tag.this,Tag.both] at hr <;>
    simp [nock_exec,needNoun,Tag.this,Tag.both,needNoun_wut,atom_ne_needNoun,
      sc_at,sc_gate,hc,hr,add_at,add_gate,had]

def laxArm := (slot? 246 battery).getD (A 0)
theorem lax_at (d : Noun) : slot? 374 (C battery d) = some laxArm := by
  have h : slot? 246 battery = some laxArm := by unfold laxArm battery; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]

theorem lax_gate (d : Noun) : nock d laxArm = some (C (plainBody laxArm) (C (plainBunt laxArm) d)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt laxArm battery
  kernel_rfl

theorem lax_run (d : Noun) (i j : Nat) (u v : Noun) :
    nock (C (plainBody laxArm) (C (C (A 7889260) (C (A i) (C (A j) (C u v)))) d)) (plainBody laxArm) =
      some (listNoun Pole.toNoun (laxPartsOps i j)) := by
  have e : plainBody laxArm = C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))
    (C (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 1)) (C (A 0) (A 26))))
      (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 1) (A 0))))
        (C (A 0) (A 0)))) := by unfold plainBody laxArm battery; kernel_rfl
  rw [e]
  simp [nock_exec,laxParts_fold]

theorem layerCtx : slot? 131071 compileSccContext = some layer1 := by kernel_rfl

theorem parts {p q u v : Need} {g₁ : GenSf TM} (hx : 1 ≤ x)
    (hp : Run e (xDown e.sof x 2) p u g g₁)
    (hq : Run e (xDown e.sof x 3) q v g₁ g') :
    Run e x (.pair p q) (.pair u v) g g' := by
  have h2 := nock_of_minkR (peg_link libP x 2 (A 0) [] hx (by decide))
  have h3 := nock_of_minkR (peg_link libP x 3 (A 0) [] hx (by decide))
  unfold Run frame door at hp hq ⊢
  conv => lhs; arg 2; rw [loop_eq]; unfold loopBody
  cases hs : e.sof <;> simp [hs,unitNoun,xDown] at hp hq <;>
    simp [unitNoun,nock_exec,needNoun,needNoun_wut,atom_ne_needNoun,
      layerCtx,peg.arm_at,h2,h3,hp,hq]

theorem lax {p q u v : Need} {i j : Nat} {g₁ : GenSf TM} {G}
    (hx : 1 ≤ x) (hd : g.g.drop = false)
    (ha : addOps e.blk (laxPartsOps i j) g.g = some ((),G))
    (hp : Run e (xDown e.sof x 2) p u {g with g := G} g₁)
    (hq : Run e (xDown e.sof x 3) q v g₁ g') :
    Run e x (.pair p q) (.lax i j u v) g g' := by
  have h2 := nock_of_minkR (peg_link libP x 2 (A 0) [] hx (by decide))
  have h3 := nock_of_minkR (peg_link libP x 3 (A 0) [] hx (by decide))
  have had := add_run e.ca e.ls e.b hd ha
  unfold returns door at had
  unfold Run frame door at hp hq ⊢
  conv => lhs; arg 2; rw [loop_eq]; unfold loopBody
  cases hs : e.sof <;> simp [hs,unitNoun,xDown] at hp hq <;>
    simp [unitNoun,nock_exec,needNoun,Tag.lax,needNoun_wut,atom_ne_needNoun,
      layerCtx,peg.arm_at,h2,h3,hp,hq,lax_at,lax_gate,lax_run,add_at,add_gate,had]

instance rebuild_drop (o blk : Nat) (sof : Option SoftPart) (x : Nat) (p q t : Need) :
    KeepsDropS (rebuildS o blk sof x p q t : CMS TM Unit) := by
  unfold rebuildS
  keeps_drop_soft

instance worker_drop (o blk : Nat) (sof : Option SoftPart) (x : Nat) (n t : Need) :
    KeepsDropS (workerLoopS o blk sof x n t : CMS TM Unit) := by
  fun_induction workerLoopS (Map := TM) o blk sof x n t <;> keeps_drop_soft

theorem rebuild_run {p q : Need} (hd : g.g.drop = false) (hx : x ≠ 0)
    (ht : (∃ i, t = .this i) ∨ ∃ i u v, t = .both i u v)
    (h : rebuildS e.o e.blk e.sof x p q t g = some ((),g')) :
    Run e x (.pair p q) t g g' := by
  simp only [rebuildS,bind,StateT.bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨⟨wal,ops,r⟩,s⟩,hc,h⟩ := h
  obtain ⟨G,hs,rfl⟩ := liftS_step.mp hc
  cases wal with
  | cons => simp [crashS] at h
  | nil =>
    simp only [List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false] at h
    obtain ⟨⟨_,s⟩,hr,ha⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G',hadd,rfl⟩ := liftS_step.mp ha
    have hd' := (drop_of hs).trans hd
    exact recreate hd ht hs (old hd' hx hr) ((drop_ofS hr).trans hd') hadd

theorem down (s : Option SoftPart) (hx : x ≠ 0) (a : Nat) (ha : 0 < a) :
    xDown s x a ≠ 0 := by
  cases s with
  | none => exact Nat.one_ne_zero
  | some => exact Nat.ne_of_gt (Hoon.pegF_pos x (by omega) a ha)

theorem run (hd : g.g.drop = false) (hx : x ≠ 0)
    (h : workerLoopS e.o e.blk e.sof x n t g = some ((),g')) :
    Run e x n t g g' := by
  induction n generalizing x t g g' with
  | pair p q ih jh =>
    cases t with
    | none =>
      exact old hd hx (by simpa only [workerLoopS,sureLoopS] using h)
    | this i =>
      exact rebuild_run hd hx (.inl ⟨i,rfl⟩) (by simpa only [workerLoopS] using h)
    | both i u v =>
      exact rebuild_run hd hx (.inr ⟨i,u,v,rfl⟩) (by simpa only [workerLoopS] using h)
    | pair u v =>
      simp only [workerLoopS,bind,StateT.bind,Option.bind_eq_some_iff] at h
      obtain ⟨⟨_,s⟩,hp,hq⟩ := h
      exact parts (by omega) (ih hd (down _ hx 2 (by decide)) hp)
        (jh ((drop_ofS hp).trans hd) (down _ hx 3 (by decide)) hq)
    | lax i j u v =>
      simp only [workerLoopS,bind,StateT.bind,Option.bind_eq_some_iff] at h
      obtain ⟨⟨_,_⟩,ha,⟨_,_⟩,hp,hq⟩ := h
      obtain ⟨G,hadd,rfl⟩ := liftS_step.mp ha
      have hd' := (drop_of hadd).trans hd
      exact lax (by omega) hd hadd (ih hd' (down _ hx 2 (by decide)) hp)
        (jh ((drop_ofS hp).trans hd') (down _ hx 3 (by decide)) hq)
  | none | this | both | lax => exact old hd hx (by simpa only [workerLoopS] using h)

/-- The door produced by the compiler. The soft stack starts empty. -/
def Door (bat payload stack : Noun) : Prop :=
  bat = battery ∧ (∃ ls b, payload = pay ls b) ∧ stack = A 0

theorem loop_link (lib : Lib) {bat payload cache sofs lop opre sl : Noun}
    (t : Need) (blk : Nat) (n : Need) (o : Nat) (sof : Option SoftPart)
    (g : GenSf TM) (r : Unit × GenSf TM) (hd : Door bat payload sofs)
    (hm : g.g.drop = false) (h : workerLoopS o blk sof 1 n t g = some r)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula34 (C (A 1) (C (A 0) (C (C (needNoun t) lop)
      (C opre (C (A blk) (C (unitNoun softPartNoun sof)
        (C formula35 (C (C (needNoun n) (C (A o) sl))
          (C bat (C (genSfNoun g cache sofs) payload))))))))))) formula34 =
      some (Tone.zero (genSfNoun r.2 cache sofs)) := by
  obtain ⟨rfl,⟨ls,b,rfl⟩,rfl⟩ := hd
  obtain ⟨_,g'⟩ := r
  exact minkR_of_nock lib gul tr (run (e := ⟨cache,ls,b,o,blk,sof,lop,opre,sl⟩)
    (x := 1) (n := n) (t := t) (g' := g') hm Nat.one_ne_zero h)

end
end Formalization.Link.Workers.Coerce

namespace Formalization.Link
open Nock SkaModel SkaModel.Comp Compiler
variable {S : Type} [HoonSet S]
/-- **`+coerce-sure` by its steps.** -/
theorem workerSureS_cases {ned : Need} {o : Nat} {sur : Sure S} {less : Cape}
    {s : GenSf (TreapMap Hoon.mugF)} {r : Unit × GenSf (TreapMap Hoon.mugF)}
    (h : workerSureS ned o sur less s = some r) :
    ∃ lok tgt lop g1 g2, coerceLok sur.lok less ned = some lok ∧
      sureRequireLook ⟨(laxOpen ned sur.ned (looks lok)).1, lok⟩ s.g = some ((tgt, lop), g1) ∧
      ((HoonMap.get s.sofp o = Option.none ∧
          addOps o ((laxOpen ned sur.ned (looks lok)).2 ++ lop) g1 = some ((), g2) ∧
          workerLoopS o o Option.none 1 ned tgt ⟨g2, s.soft, s.sofp⟩ = some r) ∨
       (∃ p, HoonMap.get s.sofp o = some p ∧ softSaneV s o sur = some true ∧
          (laxOpen ned sur.ned (looks lok)).2 ++ lop = [] ∧ addOps p.o [] g1 = some ((), g2) ∧
          workerLoopS o p.o (some p) 1 ned tgt ⟨g2, s.soft, s.sofp⟩ = some r)) := by
  obtain ⟨g, soft, sofp⟩ := s
  cases hp : HoonMap.get sofp o with
  | none =>
    simp only [workerSureS, sofpGet, bind, StateT.bind, hp, Option.bind_some, pure, StateT.pure, Bool.not_true, Bool.false_eq_true,
      ite_false, Option.isSome_none, Bool.false_and] at h
    obtain ⟨⟨lok, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨tgt, lop⟩, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨u, s3⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g0, h1', e1⟩ := liftS_step.mp h1
    obtain ⟨lok', h1'', e1'⟩ := Option.map_eq_some_iff.mp h1'
    cases e1'; cases e1
    obtain ⟨g1, h2', e2⟩ := liftS_step.mp h2
    cases e2
    obtain ⟨g2, h3', e3⟩ := liftS_step.mp h3
    cases e3
    exact ⟨lok, tgt, lop, g1, g2, h1'', h2', Or.inl ⟨rfl, h3', h4⟩⟩
  | some p =>
    simp only [workerSureS, sofpGet, bind, StateT.bind, hp, Option.bind_some, softSane_eqV] at h
    obtain ⟨⟨b, s0⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb', e0⟩ := Option.map_eq_some_iff.mp hb
    cases e0
    cases b with
    | false => simp [crashS] at h
    | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Option.isSome_some, Bool.true_and, bind, StateT.bind] at h
    obtain ⟨⟨lok, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨tgt, lop⟩, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g0, h1', e1⟩ := liftS_step.mp h1
    obtain ⟨lok', h1'', e1'⟩ := Option.map_eq_some_iff.mp h1'
    cases e1'; cases e1
    obtain ⟨g1, h2', e2⟩ := liftS_step.mp h2
    cases e2
    by_cases hl : (laxOpen ned sur.ned (looks lok)).2 ++ lop = []
    · simp only [hl, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false, StateT.bind] at h
      obtain ⟨⟨u, s3⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g2, h3', e3⟩ := liftS_step.mp h3
      cases e3
      exact ⟨lok, tgt, lop, g1, g2, h1'', h2', Or.inr ⟨p, rfl, hb', hl, h3', h4⟩⟩
    · simp [hl, crashS] at h
/-- `+coerce-sure` keeps the mode, from the same of `+sure-require-look`. -/
theorem workerSureS_drop {ned : Need} {o : Nat} {sur : Sure S} {less : Cape}
    (hs : ∀ (u : Sure S), KeepsDrop (sureRequireLook u : CM (TreapMap Hoon.mugF) _))
    {s : GenSf (TreapMap Hoon.mugF)} {r : Unit × GenSf (TreapMap Hoon.mugF)}
    (h : workerSureS ned o sur less s = some r) : r.2.g.drop = s.g.drop := by
  obtain ⟨lok, tgt, lop, g1, g2, -, h2, (⟨-, h3, h4⟩ | ⟨p, -, -, -, h3, h4⟩)⟩ := workerSureS_cases h
  · exact (drop_ofS h4).trans ((drop_of h3).trans ((hs _).keeps _ _ h2))
  · exact (drop_ofS h4).trans ((drop_of h3).trans ((hs _).keeps _ _ h2))

/-- `+coerce-lazy` over its entries as one `foldlM` on the state (the `+roll`). -/
theorem workerLazyS_eq (ned : Need) (less : Cape) (o : Nat) (laz : Lazy S) (s : GenSf (TreapMap Hoon.mugF)) :
    workerLazyS ned less o laz s = (workerSureS ned o laz.sure less s).bind fun p =>
      laz.ents.foldlM (fun (p : Unit × GenSf (TreapMap Hoon.mugF)) (e : LazyEnt S) => workerSureS ned e.o e.sure less p.2) p := by
  have hw : ∀ (L : List (LazyEnt S)) (p : Unit × GenSf (TreapMap Hoon.mugF)),
      walkEntsS (fun o s => workerSureS ned o s less) L p.2 =
        L.foldlM (fun (p : Unit × GenSf (TreapMap Hoon.mugF)) (e : LazyEnt S) => workerSureS ned e.o e.sure less p.2) p := by
    intro L
    induction L with
    | nil => intro p; rfl
    | cons e L ih =>
      intro p
      simp only [walkEntsS, bind, StateT.bind, List.foldlM_cons]
      congr 1
      funext q
      exact ih q
  simp only [workerLazyS, bind, StateT.bind]
  congr 1
  funext p
  exact hw laz.ents p

end Formalization.Link

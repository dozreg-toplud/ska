import proofs.Link.Workers.TailArms

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
def argCode : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (C (A 1) (A 1954047342)) (C (C (A 8) (C (C (A 9) (C (A 94) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 0) (A 5))))) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 17179869183)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 134217214))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 9) (C (A 12012) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 1048558)))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 2)) (C (A 0) (A 131070))))))))))

def endCode : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 767) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 2097110))) (C (A 0) (A 2)))))))) (C (C (C (C (A 1) (A 1954047342)) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 0) (A 11)))) (C (A 0) (A 131070))) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 1954047342)) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 0) (A 11))))) (C (A 10) (C (C (A 58) (C (A 0) (A 1048534))) (C (A 0) (A 4095))))))))))))) (C (A 7) (C (C (A 10) (C (C (A 262142) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 96254) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 2097130)) (C (A 0) (A 2097134))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 524286) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 5) (C (A 10) (C (C (A 118) (C (C (A 1) (A 1954047342)) (C (C (A 0) (A 58)) (C (A 0) (A 11))))) (C (A 10) (C (C (A 58) (C (A 0) (A 2097130))) (C (A 0) (A 16383)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1048574) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 3059582) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 58)))) (C (A 0) (A 2))))))))))))))))))))))))))))))))

def tailCode : Noun :=
  (C (A 7) (C (C (A 10) (C (C (A 32766) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (C (A 0) (A 62)) (C (A 0) (A 2))) (C (A 0) (A 32766))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 47790) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 126)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 65534) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (C (A 1) (A 1936287860)) (C (A 0) (A 26))) (C (A 0) (A 2))) (C (A 0) (A 65534)))))))))))))))) (C (A 7) (C (C (A 10) (C (C (A 65534) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C argCode (C (A 7) (C (C (A 10) (C (C (A 131070) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) endCode))))))))))))))))))))

theorem tail_eq : tailBody = tailCode := by
  unfold tailBody direct branch trap tailCode endCode argCode
  kernel_rfl

def safeArm := (slot? 767 ana).getD (A 0)
theorem ana_at : slot? 15 compileSccContext = some ana := by kernel_rfl
theorem safe_at : slot? 767 ana = some safeArm := by unfold safeArm ana; kernel_rfl
theorem safe_gate : nock ana safeArm = some (C Gen.RunTrap.formula69 (C (plainBunt safeArm) ana)) := by
  have he : plainBody safeArm = Gen.RunTrap.formula69 := by unfold plainBody safeArm ana; kernel_rfl
  rw [← he]
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt safeArm ana
  kernel_rfl

theorem safe_link (q : Nomm) :
    returns Gen.RunTrap.formula69 q.toNoun ana (flag (safeFolFol q)) := by
  exact nock_of_minkR (Gen.RunTrap.«s8/safe-fol-fol».link libP (ctx := ana)
    (by unfold ana; prove_fits) q (A 0) [])

def s7ctx := (slot? 3 compileSccContext).getD (A 0)
theorem s7_at : slot? 3 compileSccContext = some s7ctx := by kernel_rfl

def fromArm : Noun :=
  C (A 8) (C (C (A 1) (C (A 1701736302) (A 0)))
    (C (C (A 1) (C (C (C (A 0) (A 6)) (C (A 1) (A 0))) (C (A 1) (A 0)))) (C (A 0) (A 1))))

theorem from_at : slot? 94 s7ctx = some fromArm := by
  unfold s7ctx compileSccContext fromArm
  kernel_rfl

attribute [local irreducible] trap simple runFol battery gate compileSccContext layer2 s7ctx ana

open Lazy
def argStep (n : Need) (o : Nat) (region : List Nat) : CMS TM (NextL LS) :=
  let nx : NextL LS := ⟨ofSure ⟨n,HoonSet.empty⟩,jmp0 o⟩
  withSoft fun f => if f o then softBond nx region else pure nx

variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (offer : Lay)
  (pu : Noun) (who : Bell) (key : Option Noun) (a : Sock)
  (rin : Option Ring) (z : Worker.Entry) (sf : Bool) (sur : NeedOrd) (n : Need)
  (ls b ca : Noun) {g u : GenSf TM} (o : Nat)

def argFrame (ctx : Noun) := C (C (needNoun n) (A o)) (C (A o)
  (active mode p q goal region offer pu who key a rin z sf sur n ctx))

theorem arg_link {nx : NextL LS} (hd : g.g.drop = false) (h : argStep n o region g = some (nx,u)) :
    nock (argFrame mode p q goal region offer pu who key a rin z sf sur n o (door g ca ls b))
      argCode = some (C (nextNoun nx) (state u ca)) := by
  have hh := nock_of_minkR (hasBy_link libP softCallNoun g.soft o (A 0) [])
  unfold argStep withSoft GenSf.isSoft at h
  dsimp only at h
  cases he : (HoonMap.get g.soft o).isSome <;> simp only [he, Bool.false_eq_true, ite_true, ite_false] at h hh
  · change some (_,g) = some (nx,u) at h
    cases h
    simp [argFrame,active,opFrame,frame,door,pay,state,genSfNoun,softFrame,genNoun,argCode,
      nock_exec,s7_at,from_at,fromArm,layer_at,by.arm_at,by_arm,by.has.arm_at,hh,flag,
      nextNoun,Tag.next,lazyNoun,sureNoun,ofSure,jmp0,Jmp.toNoun,listNoun]
    rfl
  · have hb := bond_link ls b ca (g := g) (n := n) (o := o) (region := region) (r := nx) (u := u) hd h
    simp only [returns,door,pay,state,genSfNoun,genNoun,softFrame] at hb
    simp [argFrame,active,opFrame,frame,door,pay,state,genSfNoun,softFrame,genNoun,argCode,
      nock_exec,s7_at,from_at,fromArm,layer_at,by.arm_at,by_arm,by.has.arm_at,hh,flag,bond_at,bond_gate,hb]

end
end Formalization.Link.Workers.Run

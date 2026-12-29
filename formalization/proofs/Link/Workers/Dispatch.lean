import proofs.generated.Link.RunTrap.SecondFact.s6_none_equivalent
import proofs.Link.Workers.Linked

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

def unusedArm := (slot? armtab.«s6/none-equivalent».cax compileSccContext).getD (A 0)
theorem unused_at : slot? armtab.«s6/none-equivalent».cax compileSccContext = some unusedArm := by
  unfold unusedArm compileSccContext; kernel_rfl

theorem unused_gate : nock compileSccContext unusedArm =
    some (C Gen.RunTrap.formula66 (C (fastBunt unusedArm) compileSccContext)) := by
  have he : fastBody unusedArm = Gen.RunTrap.formula66 := by
    unfold fastBody unusedArm compileSccContext; kernel_rfl
  rw [← he]
  apply fastArm_nock
  unfold FastArm fastBody fastBunt unusedArm compileSccContext
  kernel_rfl

theorem unused_link (l : Lazy LS) :
    returns Gen.RunTrap.formula66 (lazyNoun l) compileSccContext (flag (noneEquivalentL l)) := by
  exact nock_of_minkR (Gen.RunTrap.«s6/none-equivalent».link libP (ctx := compileSccContext)
    (by unfold compileSccContext; prove_fits) l layer_at (A 0) [])

attribute [local irreducible] trap simple runFol battery Coerce.gate compileSccContext layer2

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c : CacheX} {who : Bell}
  {p q : Nomm} {offer : Lay} {key : Option Noun} {a : Sock}
  {mode : Bool} {k : Nat} {goal : CGoalL LS} {region : List Nat} {g : GenSf TM}

theorem direct_branch (pend b : Noun) {out : Noun}
    (hx : ∃ m, realOf L.code who = some m) (hu : unused ((env L j).pure who) goal = false)
    (h : ∀ pu, nock (C pu (frame mode (.n2 p q (some (who,key,a))) goal region offer
        (door g (cacheNoun c) (args L j pend) b))) setup = some out) :
    nock (frame mode (.n2 p q (some (who,key,a))) goal region offer
      (door g (cacheNoun c) (args L j pend) b)) trap = some out := by
  obtain ⟨m,hx⟩ := hx
  rw [← Shape.codeTab_nomm] at hx
  obtain ⟨⟨m',pu,t⟩,ht,_⟩ := Option.map_eq_some_iff.mp hx
  have hg := nock_of_minkR (gotCode_link libP _ _ _ ht (A 0) [])
  have hp : (env L j).pure who = pu := by simp [env,CodeTab.pure,ht]
  rw [hp] at hu
  specialize h (flag pu)
  conv => lhs; arg 2; rw [dispatch]
  simp only [frame,Nomm.toNoun,door,pay,args,codeNoun_tab] at h ⊢
  simp [dispatchBody,nock_exec,two,case2Body,unitNoun_link_some,direct_eq,directBody,
    layer_at,by.arm_at,by_arm,
    by.got.arm_at,hg,codeEntNoun]
  cases pu with
  | false => simp [nock_exec,flag] at h ⊢; exact h
  | true =>
    cases goal with
    | done => simp [nock_exec,flag,goalNoun,Tag.done] at h ⊢; exact h
    | pick _ _ => simp [nock_exec,flag,goalNoun,Tag.pick] at h ⊢; exact h
    | next l th =>
      have hl := unused_link l
      simp [unused] at hu
      unfold returns at hl
      rw [hu] at hl
      simp [flag,nock_exec,goalNoun,Tag.next,unused_at,unused_gate,hl] at h ⊢
      exact h

theorem call_live (hL : Valid L) (hx : ∃ m, realOf L.code who = some m)
    (ha : Axis10 p) (h1 : Hinted (codeTabOf L.code).pure p) (h2 : Hinted (codeTabOf L.code).pure q)
    (pR : Linked L j mode k offer p) (qR : Linked L j mode k offer q)
    (hu : unused ((env L j).pure who) goal = false) (key : Option Noun) (a : Sock) (region : List Nat) :
    LinkedAt L j mode offer (.n2 p q (some (who,key,a))) goal region
      (run L j mode (k+1) offer (.n2 p q (some (who,key,a))) goal region) := by
  intro c g r u hc hd h pend b
  obtain ⟨z,sur,sf,he,cert⟩ := prepare_total hL hc hx ha h1 h2 offer key a
  simp only [run,step,hu,Bool.false_eq_true,ite_false,he] at h
  obtain ⟨d,hm,hk,hs⟩ := invoke_link pR qR cert hd h pend b
  exact ⟨d,hm,hk,direct_branch pend b hx hu hs⟩

theorem compose_link (ha : Axis10 p) (pR : Linked L j mode k offer p)
    (qR : ∀ v, Linked L j mode k v q) : Linked L j mode (k+1) offer (.n7 p q) := by
  intro goal region c g r u hc hd h pend b
  obtain ⟨v,hv⟩ := layOf_some p offer ha
  simp only [run,step,hv,bind,StateT.bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨nx,s,hq,hp⟩ := h
  obtain ⟨d,hm,hk,heq⟩ := qR v _ _ hc hd hq pend b
  obtain ⟨e,he,hk',hep⟩ := pR _ _ hm ((drop_ofS hq).trans hd) hp pend b
  exact ⟨e,he,hk.trans hk',compose mode p q goal region offer (args L j pend) b g
    (cacheNoun c) hv heq hep⟩

end
end Formalization.Link.Workers.Run

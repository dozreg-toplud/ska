import proofs.Total.RetCall
import proofs.Link.Workers.Blocks

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open SkaModel.RunSpec SkaModel.Raw
variable (goal : CGoalL LS) (who : Bell) (key : Option Noun) (rin : Option Ring) (z : Worker.Entry)
    (sf : Bool) (sur : NeedOrd) (n : Need)

def jumpBlob : Blob := ⟨[],[],jumpOpR who rin (pes z (flattenNeed n)) (flattenNeed n)⟩
def callBlob (out pro : Nat) : Blob :=
  ⟨[], [callOpR who rin key (pes z (flattenNeed n)) (flattenNeed n) pro], Termin.hop (jmp0 out)⟩

def blocks : CMS TM Nat :=
  if isTail goal key then do
    let o ← liftS (emit (jumpBlob who rin z n))
    writeSoft sf o 1 who rin n sur 0 0 Option.none
    pure o
  else do
    let nx ← liftS (simpleNextL goal)
    let (out,pro) ← kerfS nx
    let o ← liftS (emit (callBlob who key rin z n out pro))
    writeSoft sf o 0 who rin n sur pro out key
    pure o

variable {g u : GenSf TM}

theorem blocks_total (hf : Fresh g) (h0 : GoalPre g goal) :
    Ret (blocks goal who key rin z sf sur n) g (CallBlk sf g goal) := by
  unfold blocks
  split
  next h =>
    cases goal <;> cases key <;> try contradiction
    have hx := jumpBlock_ret (jumpBlob who rin z n) sf who rin n sur hf (FinB.jumpOp _ _ _ _)
    cases sf <;> exact hx
  next =>
    have hx := kerfBlock_ret (callBlob who key rin z n) sf who rin n sur key hf h0
      (fun _ _ _ h => FinB.hop0 h) (fun _ _ => ⟨rfl,rfl⟩)
    cases sf <;> exact hx

theorem blocks_link (mode : Bool) (p q : Nomm) (region : List Nat) (offer : Lay)
    (pu : Noun) (a : Sock) (ls b ca : Noun) {o : Nat}
    (hd : g.g.drop = false) (hh : HasHead z key (flattenNeed n))
    (h : blocks goal who key rin z sf sur n g = some (o,u)) :
    nock (active mode p q goal region offer pu who key a rin z sf sur n (door g ca ls b))
      blocksBody = some (C (A o) (state u ca)) := by
  unfold blocks at h
  cases ht : isTail goal key <;> rw [ht] at h <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,bind,StateT.bind,liftS,pure,StateT.pure,
      Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at h
  · obtain ⟨nx,_,⟨_,G,hs,rfl,rfl⟩,out,pro,v,hk,_,_,⟨_,H,he,rfl,rfl⟩,⟨⟩,_,hw,rfl,rfl⟩ := h
    have hG : G.drop = false := (drop_of hs).trans hd
    have hv : v.g.drop = false := (drop_ofS hk).trans hG
    apply call_case mode p q goal region offer pu who key a rin z sf sur n ls b ca _
      ht hd hG hs hk
    exact do_call mode p q goal region offer pu who key a rin z sf sur n ls b ca _ _ out pro
      hv ((drop_of he).trans hv) hh he hw
  · obtain ⟨_,_,⟨_,G,he,rfl,rfl⟩,⟨⟩,_,hw,rfl,rfl⟩ := h
    apply jump_case mode p q goal region offer pu who key a rin z sf sur n ls b ca _
      ht
    exact do_jump mode p q goal region offer pu who key a rin z sf sur n ls b ca
      hd ((drop_of he).trans hd) hh he hw

end
end Formalization.Link.Workers.Run

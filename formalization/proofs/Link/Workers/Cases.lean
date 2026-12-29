import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n6
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n5
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n4
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n3
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n12
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n10
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n1
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_n0
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_mean_const
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_hint_static
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_hint_dynamic
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_cons
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_call_pure
import proofs.generated.Link.RunTrap.SecondFact.s6_comp_run_0_both_call_indirect
import proofs.Link.Workers.Generic

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {mode : Bool} {fuel : Nat} {offer : Lay}
    {n : Nomm} {goal : CGoalL LS} {region : List Nat}

def commonStep (L j mode fuel offer n goal region) :=
  stepS (env L j) (sndOf (codeTabOf L.code).nomm) (run L j mode fuel offer) n goal region

local macro "common_link " f:ident " (" L:ident j:ident mode:ident fuel:ident offer:ident goal:ident region:ident hL:ident hs:ident ") " "[" args:term,* "] " "[" lib:term,* "] " "[" extra:term,* "] " "[" ih:ident,* "]" : tactic => do
  let args := args.getElems
  let lib := lib.getElems
  let extra := extra.getElems
  let recs ← ih.getElems.mapM fun e => `((($e).cont pend caller))
  `(tactic| (
  intro c g nx u hc hd he pend caller
  apply result
  unfold frame
  rw [runFol_eq]
  exact $f libP
    (bat := battery) (pay := pay (args $L $j pend) caller) (sofs := A 0) (offerN := layNoun $offer)
    $mode $args* $goal $region (layer₂ _ _) (layer₁ _ _) rfl $lib*
    changed (Memo $L $j) fixed excluded laws (fun _ => env $L $j) () (same $L $j)
    (sndOf (codeTabOf ($L).code).nomm) (fun _ => run $L $j $mode $fuel $offer)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ => inferInstance) (codeTabOf ($L).code) ($j).cole
    (code_at _ _ _ _) (calls_at _ _ _ _) rfl rfl ($hL).less rfl (konst $L $j) rfl ($hs).sound ($hs).means $extra* $recs*
    g.g g.soft g.sofp c (nx,u) _ _ _ _ (fits_run g _ _ _ hd) hd hc he rfl rfl rfl rfl (A 0) []
    (Result $L $j c nx u) (fun d _ hk hm _ => ⟨d,hm,hk,rfl⟩)))

theorem case_call_indirect (hL : Valid L) (p : Nomm) (q : Nomm)
    (hs : Static L (Nomm.n2 p q Option.none))
    (h_p : Linked L j mode fuel offer p) (h_q : Linked L j mode fuel offer q) :
    LinkedAt L j mode offer (Nomm.n2 p q Option.none) goal region
      (commonStep L j mode fuel offer (Nomm.n2 p q Option.none) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-call-indirect».link_continuation
    (L j mode fuel offer goal region hL hs) [p, q] [] [] [h_p, h_q]

theorem case_call_pure (hL : Valid L) (p : Nomm) (q : Nomm) (b : Bell) (key : Option Noun) (sk : Sock) (laz : Lazy LS) (th : Jmp)
    (hs : Static L (Nomm.n2 p q (some (b, key, sk)))) (hg : goal = CGoalL.next laz th) (hpc : ((codeTabOf L.code).pure b).getD false = true) (hne : Lazy.noneEquivalentL laz = true)
    (h_p : Linked L j mode fuel offer p) (h_q : Linked L j mode fuel offer q) :
    LinkedAt L j mode offer (Nomm.n2 p q (some (b, key, sk))) goal region
      (commonStep L j mode fuel offer (Nomm.n2 p q (some (b, key, sk))) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-call-pure».link_continuation
    (L j mode fuel offer goal region hL hs) [p, q, b, key, sk, laz, th] [] [hg, hpc, hne] [h_p, h_q]

theorem case_cons (hL : Valid L) (p : Nomm) (q : Nomm)
    (hs : Static L (Nomm.cons p q))
    (h_p : Linked L j mode fuel offer p) (h_q : Linked L j mode fuel offer q) :
    LinkedAt L j mode offer (Nomm.cons p q) goal region
      (commonStep L j mode fuel offer (Nomm.cons p q) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-cons».link_continuation
    (L j mode fuel offer goal region hL hs) [p, q] [] [] [h_p, h_q]

theorem case_hint_dynamic (hL : Valid L) (tag : Nat) (h : Nomm) (q : Nomm) (body : Noun)
    (hs : Static L (Nomm.n11d tag h q body))
    (h_h : Linked L j mode fuel offer h) (h_q : Linked L j mode fuel offer q) :
    LinkedAt L j mode offer (Nomm.n11d tag h q body) goal region
      (commonStep L j mode fuel offer (Nomm.n11d tag h q body) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-hint-dynamic».link_continuation
    (L j mode fuel offer goal region hL hs) [tag, h, q, body] [] [] [h_h, h_q]

theorem case_hint_static (hL : Valid L) (tag : Nat) (q : Nomm) (body : Noun)
    (hs : Static L (Nomm.n11s tag q body))
    (h_q : Linked L j mode fuel offer q) :
    LinkedAt L j mode offer (Nomm.n11s tag q body) goal region
      (commonStep L j mode fuel offer (Nomm.n11s tag q body) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-hint-static».link_continuation
    (L j mode fuel offer goal region hL hs) [tag, q, body] [] [] [h_q]

theorem case_mean_const (hL : Valid L) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (n : Noun)
    (hs : Static L (Nomm.mean p b q body k)) (hkc : meanKonstC (codeTabOf L.code) b = some (some n))
    (h_p : Linked L j mode fuel offer p) (h_q : Linked L j mode fuel offer q) :
    LinkedAt L j mode offer (Nomm.mean p b q body k) goal region
      (commonStep L j mode fuel offer (Nomm.mean p b q body k) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-mean-const».link_continuation
    (L j mode fuel offer goal region hL hs) [p, b, q, body, k, n] [lib_at _ _] [hkc] [h_p, h_q]

theorem case_n0 (hL : Valid L) (ax : Nat)
    (hs : Static L (Nomm.n0 ax)) :
    LinkedAt L j mode offer (Nomm.n0 ax) goal region
      (commonStep L j mode fuel offer (Nomm.n0 ax) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-n0».link_continuation
    (L j mode fuel offer goal region hL hs) [ax] [] [] []

theorem case_n1 (hL : Valid L) (k : Noun)
    (hs : Static L (Nomm.n1 k)) :
    LinkedAt L j mode offer (Nomm.n1 k) goal region
      (commonStep L j mode fuel offer (Nomm.n1 k) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-n1».link_continuation
    (L j mode fuel offer goal region hL hs) [k] [] [] []

theorem case_n10 (hL : Valid L) (a : Nat) (v : Nomm) (q : Nomm)
    (hs : Static L (Nomm.n10 a v q))
    (h_v : Linked L j mode fuel offer v) (h_q : Linked L j mode fuel offer q) :
    LinkedAt L j mode offer (Nomm.n10 a v q) goal region
      (commonStep L j mode fuel offer (Nomm.n10 a v q) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-n10».link_continuation
    (L j mode fuel offer goal region hL hs) [a, v, q] [] [] [h_v, h_q]

theorem case_n12 (hL : Valid L) (p : Nomm) (q : Nomm)
    (hs : Static L (Nomm.n12 p q))
    (h_p : Linked L j mode fuel offer p) (h_q : Linked L j mode fuel offer q) :
    LinkedAt L j mode offer (Nomm.n12 p q) goal region
      (commonStep L j mode fuel offer (Nomm.n12 p q) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-n12».link_continuation
    (L j mode fuel offer goal region hL hs) [p, q] [] [] [h_p, h_q]

theorem case_n3 (hL : Valid L) (p : Nomm)
    (hs : Static L (Nomm.n3 p))
    (h_p : Linked L j mode fuel offer p) :
    LinkedAt L j mode offer (Nomm.n3 p) goal region
      (commonStep L j mode fuel offer (Nomm.n3 p) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-n3».link_continuation
    (L j mode fuel offer goal region hL hs) [p] [] [] [h_p]

theorem case_n4 (hL : Valid L) (p : Nomm)
    (hs : Static L (Nomm.n4 p))
    (h_p : Linked L j mode fuel offer p) :
    LinkedAt L j mode offer (Nomm.n4 p) goal region
      (commonStep L j mode fuel offer (Nomm.n4 p) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-n4».link_continuation
    (L j mode fuel offer goal region hL hs) [p] [] [] [h_p]

theorem case_n5 (hL : Valid L) (p : Nomm) (q : Nomm)
    (hs : Static L (Nomm.n5 p q))
    (h_p : Linked L j mode fuel offer p) (h_q : Linked L j mode fuel offer q) :
    LinkedAt L j mode offer (Nomm.n5 p q) goal region
      (commonStep L j mode fuel offer (Nomm.n5 p q) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-n5».link_continuation
    (L j mode fuel offer goal region hL hs) [p, q] [] [] [h_p, h_q]

theorem case_n6 (hL : Valid L) (p q r : Nomm)
    (hs : Static L (Nomm.n6 p q r))
    (h_p : Linked L j mode fuel offer p) (h_q : Linked L j mode fuel offer q) (h_r : Linked L j mode fuel offer r) :
    LinkedAt L j mode offer (Nomm.n6 p q r) goal region
      (commonStep L j mode fuel offer (Nomm.n6 p q r) goal region) := by
  common_link Gen.RunTrap.«s6/comp/$/run/$/^0@both-n6».link_continuation
    (L j mode fuel offer goal region hL hs) [p, q, r] [] [] [h_p, h_q, h_r]

end
end Formalization.Link.Workers.Run

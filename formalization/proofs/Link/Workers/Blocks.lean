import proofs.Link.Workers.CallOps

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
attribute [local irreducible] trap simple runFol battery gate compileSccContext layer2 mkCall mkJump

def closed (x body : Noun) :=
  let cl := C mkCall (C (C (A 0) (A 0)) x)
  C (C mkJump (C (A 0) (C cl x))) (C cl body)

def writeSoft (sf : Bool) (o kin : Nat) (b : Bell) (rin : Option Ring) (n : Need)
    (sur : NeedOrd) (pro out : Nat) (key : Option Noun) : CMS TM Unit :=
  if sf then softNew o kin b rin n sur pro out Option.none key else pure ()

variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat) (offer : Lay)
  (pu : Noun) (who : Bell) (key : Option Noun) (a : Sock)
  (rin : Option Ring) (z : Worker.Entry) (sf : Bool) (sur : NeedOrd) (n : Need)
  (ls b ca : Noun) {g u : GenSf TM} {o : Nat} {G : Comp.Gen TM}

def active (ctx : Noun) :=
  opFrame mode p q goal region offer ctx pu who key a rin z (flag sf) sur.toNoun (needNoun n) (flattenNeed n)

theorem do_jump (hd : g.g.drop = false) (hG : G.drop = false) (hh : HasHead z key (flattenNeed n))
    (he : emit ⟨[],[],jumpOpR who rin (pes z (flattenNeed n)) (flattenNeed n)⟩ g.g = some (o,G))
    (hw : writeSoft sf o 1 who rin n sur 0 0 Option.none {g with g := G} = some ((),u)) :
    let x := active mode p q goal region offer pu who key a rin z sf sur n (door g ca ls b)
    nock (closed x x) doJump = some (C (A o) (state u ca)) := by
  let x := active mode p q goal region offer pu who key a rin z sf sur n (door g ca ls b)
  have hj := jump_op mode p q goal region offer (door g ca ls b) pu who key a rin z
    (flag sf) sur.toNoun (needNoun n) (flattenNeed n) (C mkCall (C (C (A 0) (A 0)) x)) hh
  have hem := emit_link ls b ca hd he
  simp only [returns,Blob.toNoun,listNoun,door] at hem
  dsimp only
  simp only [closed,x,active,opFrame,frame,Nomm.toNoun,door] at hj ⊢
  simp [doJump,nock_exec,hj,emit_at,emit_gate,hem]
  cases sf with
  | false =>
    change some ((),{g with g := G}) = some ((),u) at hw
    cases hw
    simp [nock_exec,flag]
  | true =>
    have hn := new_link ls b ca (g := {g with g := G}) (kin := 1) (who := who) (rin := rin)
      (n := n) (sur := sur) (o := o) (pro := 0) (out := 0) (key := Option.none) (u := u) hG hw
    simp only [returns,door,kinNoun,unitNoun_link_none] at hn
    simp [nock_exec,flag,new_at,new_gate,hn]

theorem do_call (initial nex : Noun) (out pro : Nat)
    (hd : g.g.drop = false) (hG : G.drop = false) (hh : HasHead z key (flattenNeed n))
    (he : emit ⟨[],[callOpR who rin key (pes z (flattenNeed n)) (flattenNeed n) pro],
      Termin.hop (jmp0 out)⟩ g.g = some (o,G))
    (hw : writeSoft sf o 0 who rin n sur pro out key {g with g := G} = some ((),u)) :
    let x := active mode p q goal region offer pu who key a rin z sf sur n initial
    let y := active mode p q goal region offer pu who key a rin z sf sur n (door g ca ls b)
    nock (C (C (A out) (A pro)) (C nex (closed x y))) doCall = some (C (A o) (state u ca)) := by
  have hj := call_op mode p q goal region offer initial pu who key a rin z
    (flag sf) sur.toNoun (needNoun n) (flattenNeed n) pro hh
  have hem := emit_link ls b ca hd he
  simp only [returns,Blob.toNoun,listNoun,door,Termin.toNoun,jmp0,Jmp.toNoun,Tag.hop] at hem
  dsimp only
  simp only [closed,active,opFrame,frame,Nomm.toNoun,door] at hj ⊢
  simp [doCall,nock_exec,hj,emit_at,emit_gate,hem]
  cases sf with
  | false =>
    change some ((),{g with g := G}) = some ((),u) at hw
    cases hw
    simp [nock_exec,flag]
  | true =>
    have hn := new_link ls b ca (g := {g with g := G}) (kin := 0) (who := who) (rin := rin)
      (n := n) (sur := sur) (o := o) (pro := pro) (out := out) (key := key) (u := u) hG hw
    simp only [returns,door,kinNoun] at hn
    simp [nock_exec,flag,new_at,new_gate,hn]

def isTail (goal : CGoalL LS) (key : Option Noun) : Bool :=
  match goal, key with
  | .done, .none => true
  | _, _ => false

theorem jump_case (r : Noun) (ht : isTail goal key = true)
    (hj : let x := active mode p q goal region offer pu who key a rin z sf sur n (door g ca ls b)
          nock (closed x x) doJump = some r) :
    nock (active mode p q goal region offer pu who key a rin z sf sur n (door g ca ls b))
      blocksBody = some r := by
  cases goal <;> cases key <;> try contradiction
  unfold blocksBody
  cases mode <;>
    simp [active,closed,opFrame,frame,Nomm.toNoun,goalNoun,Tag.done,unitNoun_link_none,flag,nock_exec] at hj ⊢ <;>
    exact hj

theorem call_case (r : Noun) {nx : NextL LS} {v : GenSf TM} {out pro : Nat}
    (ht : isTail goal key = false) (hd : g.g.drop = false) (hG : G.drop = false)
    (hs : simpleNextL goal g.g = some (nx,G))
    (hk : kerfS nx {g with g := G} = some ((out,pro),v))
    (hc : let x := active mode p q goal region offer pu who key a rin z sf sur n (door g ca ls b)
          let y := active mode p q goal region offer pu who key a rin z sf sur n (door v ca ls b)
          nock (C (C (A out) (A pro)) (C (nextNoun nx) (closed x y))) doCall = some r) :
    nock (active mode p q goal region offer pu who key a rin z sf sur n (door g ca ls b))
      blocksBody = some r := by
  have h1 := simple_link ls b ca mode (.n2 p q (some (who,key,a))) goal region offer hd hs
  have h2 := kerf_link ls b ca (g := {g with g := G}) hG hk
  unfold blocksBody
  simp only [returns,active,closed,opFrame,frame,Nomm.toNoun,door] at hc h1 h2 ⊢
  cases goal <;> cases key <;> try contradiction
  all_goals
    simp only [id,goalNoun,Tag.done,Tag.pick,Tag.next,unitNoun_link_none,unitNoun_link_some] at hc h1 ⊢
    simp [nock_exec,h1,kerf_at,kerf_gate,h2]
    cases mode <;> simp [flag,nock_exec] at hc ⊢ <;> exact hc

end
end Formalization.Link.Workers.Run

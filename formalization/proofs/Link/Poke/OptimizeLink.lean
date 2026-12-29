import proofs.Link.Poke.OptNock
import proofs.Sound.Optimizer.OptArm
import proofs.Sound.Optimizer.OptTopoOK
import proofs.Sound.Nary.Cache

/-!
# The input to the input trimming pass

The input trimming pass runs between the two optimizer gates. Use the invariant
at the end of the iteration, before switch conversion, to justify every
block lookup and jump arity check in the backward walk.
-/
namespace Formalization.Link.Entries
open Nock SkaModel SkaModel.Opt SkaModel.Total SkaModel.TotOpt
open SkaModel.Raw.RawStGenCheck Gate SkaModel.Nary

structure Optimized (s out : Straight TM) (topo : List Nat) : Prop where
  loop : ∃ fuel sfuel, optLoop fuel (passesH sfuel) fuel s = some out
  gate : nock (C loopFol (C s.toNoun optimizeContext)) loopFol = some out.toNoun
  input : out.need = s.need ∧ out.nargs = s.nargs
  plain : NoLti out.blocks
  order : ∃ n, bbTopo n out.blocks = some topo
  acyclic : Acyclic out.blocks
  topoOK : TopoOK out.blocks topo
  walkOK : WalkOK out.blocks topo.reverse

theorem optimized {s : Straight TM} (h : OptOK s) : ∃ out topo, Optimized s out topo := by
  have hn := Fast.noLti_of_ok h
  obtain ⟨sf,ρ,L,J,RI,R,R',hp,hf,hi,hj,hr⟩ := optIn_of_ok h
  obtain ⟨n,out,run⟩ := optLoop_totalN hp hf s rfl hi hj hr
  obtain ⟨hl,hs,_⟩ := run n n (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨k,hk⟩ := bbTopo_some hs.acyclic hs.closed hs.zero
  obtain ⟨topo,ht⟩ := Option.isSome_iff_exists.mp (hk k (Nat.le_refl _))
  have ht' := bbTopo_ok hs.acyclic ht
  refine ⟨out,topo,⟨n,sf,hl⟩,optimize_ssa_link n sf _ _ hn hl,optLoop_need n hl,
    optLoop_keepI (keepN_passesH sf) n _ _ hn hl,⟨k,ht⟩,hs.acyclic,ht',?_⟩
  intro i hm
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (ht'.2.2.1 i (List.mem_reverse.mp hm))
  refine ⟨b,hb,?_⟩
  intro j hj
  obtain ⟨t,he⟩ := Option.isSome_iff_exists.mp (hs.closed i b j hb hj)
  exact ⟨t,he,hs.arity i b j t hb hj he⟩

theorem Optimized.scan {s out : Straight TM} {topo : List Nat}
    (h : Optimized s out topo) (l : Masks) :
    ∃ bl saw, walk l out.blocks topo.reverse HoonMap.empty [] = some (bl,saw) :=
  walk_total _ _ _ h.walkOK _ _

end Formalization.Link.Entries

import proofs.Link.Workers.Exit
import proofs.Total.OptCarry.OptLinkTotalSwitch

/-! The backward walk and input renaming leave the reachable labels and
jump destinations intact. This supplies a finite fuel bound for the final
switch pass, independent of any assumptions about register contents. -/
namespace Formalization.Link.Workers.Trim
open Nock SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Worker SkaModel.Opt SkaModel.TotOpt
open SkaModel.Raw.RawStGenCheck

def labels (t : Termin) := (getJmps t).map Jmp.there

theorem edge_same {bl : TM Blob} {s : List Nat} {j j' : Jmp}
    (h : edge bl s j = some j') : j'.there = j.there := by
  simp only [edge,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨_,_,_,_,rfl⟩ := h
  rfl

theorem finish_labels {bl : TM Blob} {l : Masks} {s : List Nat} {f f' : Termin}
    (h : finish l bl s f = some f') : labels f' = labels f := by
  cases f <;> simp [finish,bind,Option.bind_eq_some_iff] at h
  all_goals first
    | subst f'; rfl
    | obtain ⟨_,hj,rfl⟩ := h; simp [labels,getJmps,edge_same hj]
    | obtain ⟨_,hz,_,ho,rfl⟩ := h; simp [labels,getJmps,edge_same hz,edge_same ho]

def Same (src out : TM Blob) := ∀ i b, HoonMap.get out i = some b →
  ∃ x, HoonMap.get src i = some x ∧ labels b.fin = labels x.fin

theorem walk_labels {l : Masks} {src m out : TM Blob} {ks seen t : List Nat}
    (hm : Same src m) (hw : walk l src ks m seen = some (out,t)) :
    Same src out ∧ ∀ i, (HoonMap.get out i).isSome ↔ i ∈ ks ∨ (HoonMap.get m i).isSome := by
  induction ks generalizing m seen with
  | nil =>
    simp [walk] at hw
    obtain ⟨rfl,rfl⟩ := hw
    exact ⟨hm,by simp⟩
  | cons k ks ih =>
    simp only [walk,bind,Option.bind_eq_some_iff] at hw
    obtain ⟨x,hx,f,hf,ht⟩ := hw
    obtain ⟨same,hkeys⟩ := ih (hw := ht) (by
      intro i y hy
      rw [HoonMap.get_put] at hy
      split at hy
      · next he => subst i; cases hy; exact ⟨x,hx,finish_labels hf⟩
      · exact hm i y hy)
    refine ⟨same,fun i => ?_⟩
    rw [hkeys,HoonMap.get_put]
    by_cases hi : i = k <;> simp [hi]

structure Shape (src out : TM Blob) (ks : List Nat) : Prop where
  labels : Same src out
  keys : ∀ i, (HoonMap.get out i).isSome ↔ i ∈ ks

theorem shape {l : Masks} {src out : TM Blob} {ks t : List Nat}
    (hw : walk l src ks.reverse HoonMap.empty [] = some (out,t)) : Shape src out ks := by
  obtain ⟨h,dom⟩ := walk_labels (by intro _ _ he; rw [HoonMap.get_empty] at he; cases he) hw
  exact ⟨h,fun i => by simp [dom,HoonMap.get_empty]⟩

theorem Shape.renamed {src out : TM Blob} {ks : List Nat} (h : Shape src out ks) (c : Cut) :
    Shape src (Trim.renamed c out).blocks ks := by
  constructor
  · intro i y hy
    change HoonMap.get (mapVals _ out) i = some y at hy
    rw [mapVals_get] at hy
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨x,hx,he⟩ := h.labels i b hb
    refine ⟨x,hx,Eq.trans ?_ he⟩
    change Trim.labels (renFin c.rename b.fin) = _
    cases b.fin <;> rfl
  · intro i
    simp [Trim.renamed,mapVals_get,h.keys]

theorem Shape.targets {src out : TM Blob} {ks : List Nat} (h : Shape src out ks) :
    TargetsSub src out := by
  intro i b hb
  obtain ⟨x,hx,he⟩ := h.labels i b hb
  refine ⟨x,hx,?_⟩
  intro j hj
  have hm : j.there ∈ Trim.labels b.fin := List.mem_map.mpr ⟨j,hj,rfl⟩
  rw [he] at hm
  exact List.mem_map.mp hm

theorem Shape.closed {src out : TM Blob} {ks : List Nat} (h : Shape src out ks)
    (ht : TopoOK src ks) : Closed out := by
  intro i b j hb hj
  obtain ⟨x,hx,htg⟩ := h.targets i b hb
  obtain ⟨j₀,hj₀,he⟩ := htg j hj
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp ((h.keys i).mp (by rw [hb];rfl))
  obtain ⟨k,_,hk⟩ := ht.2.2.2.2 p i x j₀ hp hx hj₀
  rw [← he,h.keys]
  exact List.mem_of_getElem? hk

theorem finish {raw s x : Straight TM} {ks : List Nat} (opt : Optimized raw s ks)
    (h : Shape s.blocks x.blocks ks) (nl : NoLti x.blocks) :
    ∃ fuel y, finishG (Total.passesH fuel).switch x = some y ∧
      returns optFol x.toNoun optimizeContext y.toNoun ∧ y.need = x.need ∧ y.nargs = x.nargs := by
  have hc := h.closed opt.topoOK
  have ha := acyclic_sub opt.acyclic h.targets
  have hz : (HoonMap.get x.blocks 0).isSome := by
    obtain ⟨xs,e⟩ := List.head?_eq_some_iff.mp opt.topoOK.2.1
    rw [h.keys,e];simp
  obtain ⟨F,hF⟩ := bbTopo_some ha hc hz
  obtain ⟨ρ,hr⟩ := ha
  let n := F + (ks.map ρ).sum + 1
  obtain ⟨order,ht⟩ := Option.isSome_iff_exists.mp (hF n (by unfold n; omega))
  have hok := bbTopo_ok (show Acyclic x.blocks from ⟨ρ,hr⟩) ht
  have hm : (switchChains n x.blocks).isSome := by
    simp only [switchChains,ht,Option.bind_some]
    apply switchWalk_some (ρ := ρ) hr hc
    intro i hi
    have hb := hok.2.2.1 i hi
    have hu := axis_le (List.mem_map.mpr ⟨i,(h.keys i).mp hb,rfl⟩ : ρ i ∈ ks.map ρ)
    exact ⟨hb,by unfold n;omega⟩
  obtain ⟨bl,he⟩ := Option.isSome_iff_exists.mp hm
  let y : Straight TM := {x with blocks := bl}
  have e : finishG (Total.passesH n).switch x = some y := by
    unfold finishG Total.passesH
    simp [he,y]
  exact ⟨n,y,e,finish_ssa_link n _ _ nl e,rfl,rfl⟩

end Formalization.Link.Workers.Trim

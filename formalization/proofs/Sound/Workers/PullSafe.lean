import proofs.Sound.Workers.PullDefined
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
variable {σ : Type} {O O' : Oracle σ} {l : Masks} {F : Frame → Frame}
    {R : Trace → Trace → Prop} {lib : Lib} {gul : Noun} {st st' : σ}
    {m m' r : Map (Option Noun)} {t t' : Trace} {a : Tone} {s : List Nat}
open Path
variable {c c' : Straight Map} {D : LiveSets} {seen : List Nat} {g : Termin}
variable {G : Frame → Frame} {vs : List Noun} {p : Pole} {ops : List Pole} {f : Termin}
variable {i : Nat} {b : Blob} {x y : Cfg σ Map} {e : List (Nat × Nat)}

def Safe (lib : Lib) (O : Oracle σ) (c : Straight Map) (gul : Noun) (x : Cfg σ Map) : Prop :=
  ∃ st vs t es, EntryOK lib O c gul st vs t ∧
    FromEntry (lib := lib) (O := O) (c := c) (gul := gul) st vs t es x

theorem Safe.step (h : Safe lib O c gul x) (s : Step lib O c gul x e y) : Safe lib O c gul y := by
  obtain ⟨st,vs,t,es,ok,b,hb,u⟩ := h
  exact ⟨_,_,_,_,ok,b,hb,steps_trans u (.step s (.refl _))⟩

theorem Safe.reads (h : Safe lib O c gul x) {k : Nat} (hr : ReadsAt gul x k) :
    ∃ v, read k x.regs = some v := by
  obtain ⟨_,_,_,_,ok,hrun⟩ := h
  exact ok.1 _ _ _ hrun hr

theorem Safe.pass (h : Safe lib O c gul x) (hp : evalPass x.params x.b.par x.regs = some r) :
    Safe lib O c gul ⟨x.lab,⟨[],x.b.body,x.b.fin⟩,[],r,x.t,x.st⟩ := by
  by_cases e : x.params ≠ [] ∨ x.b.par ≠ []
  · exact h.step (.pass e hp)
  · obtain ⟨i,⟨ps,ops,f⟩,vs,v,t,st⟩ := x
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    cases hp; exact h

theorem Safe.arrive {j j' : Jmp} {b' : Blob}
    (h : Safe lib O c gul ⟨j.there,b',j.args,m,t,st⟩)
    (ho : PassOK c.blocks) (hi : HoonMap.get c.blocks i = some b)
    (hj : j ∈ getJmps b.fin) (hb : HoonMap.get c.blocks j.there = some b')
    (he : edge c.blocks s j = some j') :
    ∃ r, evalPass j.args b'.par m = some r := by
  obtain ⟨_,_,_,_,ok,hrun⟩ := h
  have hp := ho _ _ _ _ hi hj hb
  rw [evalPass_ok (fun _ ha _ eq => hp _ (eq ▸ ha))]
  simp only [edge,hb,bind,Option.bind_some,Option.bind_eq_some_iff] at he
  obtain ⟨_,hk,_⟩ := he
  exact Option.isSome_iff_exists.mp (passLoop_some _ _ _ (keptBy_length _ hk).1
    (fun _ ha => ok.2.1 _ _ _ hrun ha))

theorem Safe.removed {d : Nat}
    (h : Safe lib O c gul ⟨i,⟨[],p::ops,f⟩,[],m,t,st⟩)
    (hd : safeAssign p = some d) :
    (execPole lib O gul st p m t).isSome = true := by
  obtain ⟨_,_,_,_,ok,hrun⟩ := h
  exact ok.2.2 _ _ _ _ hrun rfl rfl rfl (by rw [hd];rfl)

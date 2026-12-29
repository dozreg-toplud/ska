import proofs.Sound.Workers.PullPath
import proofs.Sound.Optimizer.OptSwitchSim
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

def Clean (lib : Lib) (O : Oracle σ) (c : Straight Map) (gul : Noun) (x : Cfg σ Map) : Prop :=
  ∀ ⦃y e⦄, Steps lib O c gul x e y → GoodAt lib O gul y

theorem Clean.cons (hg : GoodAt lib O gul x)
    (hn : ∀ ⦃y e⦄, Step lib O c gul x e y → Clean lib O c gul y) : Clean lib O c gul x := by
  intro _ _ u
  cases u with
  | refl => exact hg
  | step h p => exact hn h p

theorem Clean.before (hg : GoodAt lib O gul x) (h : Step lib O c gul x e y)
    (hc : Clean lib O c gul y) : Clean lib O c gul x := by
  apply Clean.cons hg
  intro z _ hz
  rw [(step_det hz h).2]
  exact hc

theorem Clean.pass (hp : evalPass x.params x.b.par x.regs = some r)
    (hc : Clean lib O c gul (chunk x.lab r x.st x.t x.b.body x.b.fin)) :
    Clean lib O c gul x := by
  by_cases e : x.params ≠ [] ∨ x.b.par ≠ []
  · refine Clean.before ?_ (.pass e hp) hc
    obtain ⟨hn,he⟩ := evalPass_check hp
    refine ⟨fun k h => ?_,fun k h => moved_exists he h (hn _ h k rfl),fun p rest h h' => ?_⟩
    · exact (e.elim (· h.1) (· h.2.1)).elim
    · exact (e.elim (· h) (· h')).elim
  · obtain ⟨lab,⟨ps,ops,f⟩,args,m,t,st⟩ := x
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    cases hp
    exact hc

theorem Clean.entry (h : ∀ b, HoonMap.get c.blocks 0 = some b →
    Clean lib O c gul ⟨0,b,[],regsOf vs,t,st⟩) : EntryOK lib O c gul st vs t := by
  have H : ∀ es y, FromEntry (lib := lib) (O := O) (c := c) (gul := gul) st vs t es y →
      GoodAt lib O gul y := by
    rintro _ _ ⟨b,hb,p⟩
    exact h b hb p
  exact ⟨fun es y k f => (H es y f).1 k,fun es y k f => (H es y f).2.1 k,
    fun es y p rest f => (H es y f).2.2 p rest⟩

theorem Clean.op
    (hr : ∀ k ∈ poleReads gul p, ∃ v, read k m = some v)
    (hs : (safeAssign p).isSome → (execPole lib O gul st p m t).isSome)
    (hn : ∀ v r w z, execPole lib O gul st p m t = some (.zero v,r,w,z) →
      Clean lib O c gul (chunk i r z w ops f)) :
    Clean lib O c gul (chunk i m st t (p::ops) f) := by
  apply Clean.cons
  · refine ⟨fun k h => ?_,by simp [chunk],?_⟩
    · exact hr k
        (by simpa [ReadsAt,chunk] using h)
    · intro q rest _ _ e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact hs
  · intro y e u
    cases u with
    | pass h => simp [chunk] at h
    | op _ _ eq h =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact hn _ _ _ _ h
    | jump _ _ eq => cases eq

theorem Clean.fin
    (hr : ∀ k ∈ finReads f, ∃ v, read k m = some v)
    (hn : ∀ j b, taken m f = some j → HoonMap.get c.blocks j.there = some b →
      Clean lib O c gul ⟨j.there,b,j.args,m,t,st⟩) :
    Clean lib O c gul (chunk i m st t [] f) := by
  apply Clean.cons
  · refine ⟨fun k h => hr k ?_,by simp [chunk],by simp [chunk]⟩
    simpa [ReadsAt,chunk] using h
  · intro y e u
    cases u with
    | pass h => simp [chunk] at h
    | op _ _ eq => cases eq
    | jump _ _ _ ht hb => exact hn _ _ ht hb

theorem Clean.next (h : Clean lib O c gul x) (u : Step lib O c gul x e y) : Clean lib O c gul y :=
  fun _ _ p => h (.step u p)

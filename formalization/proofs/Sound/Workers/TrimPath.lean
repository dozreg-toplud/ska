import proofs.Sound.Workers.TrimEdges
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
variable {σ : Type} {O O' : Oracle σ} {l : Masks} {F : Frame → Frame}
    {R : Trace → Trace → Prop} {lib : Lib} {gul : Noun} {st st' : σ}
    {m m' r : Map (Option Noun)} {t t' : Trace} {a : Tone} {s : List Nat}
open Path
variable {c c' : Straight Map} {D : LiveSets} {seen : List Nat} {g : Termin}

theorem pass_run {x : Cfg σ Map} (h : evalPass x.params x.b.par x.regs = some r) :
    Path.run lib O c gul x = Path.run lib O c gul (atOps x.st r x.t x.b.body x.b.fin) := by
  by_cases e : x.params ≠ [] ∨ x.b.par ≠ []
  · rw [step_run (Step.pass e h)]; rfl
  · obtain ⟨i,⟨ps,ops,f⟩,vs,v,t,st⟩ := x
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    cases h; rfl

theorem pass_of_run {x : Cfg σ Map} (h : Path.run lib O c gul x = some (a,st')) :
    ∃ r, evalPass x.params x.b.par x.regs = some r := by
  by_cases e : x.params ≠ [] ∨ x.b.par ≠ []
  · unfold Path.run at h
    rw [execBlob,ite_eq_left e] at h
    obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨r,hr⟩
  · simp at e
    rw [e.1,e.2]
    exact ⟨_,rfl⟩

def Ends (lib : Lib) (O' : Oracle σ) (c' : Straight Map) (gul : Noun) (R : Trace → Trace → Prop)
    (a : Tone) (st' : σ) (y : Cfg σ Map) : Prop :=
  ∃ a', Path.run lib O' c' gul y = some (a',st') ∧ Result R a a'

theorem Sim.terminal (H : Sim l F R O O' gul) {f : Termin} {ops : List Pole}
    (hf : finish l bl s f = some g)
    (ha : Agr (· ∈ (slice l ops (finRegs g ++ s)).2) m m')
    (h : endOf lib O gul (atOps st m t ops f) = some (a,st')) :
    Ends lib O' c' gul R a st'
      (atOps st m' (t.map F) (slice l ops (finRegs g ++ s)).1 g) := by
  cases ops with
  | nil =>
    obtain ⟨a',e,h'⟩ := H.last hf ha h
    exact ⟨_,endOf_run e,h'⟩
  | cons p ops =>
    simp only [endOf,atOps,ne_eq,not_true_eq_false,or_self,ite_false] at h
    cases hp : execPole lib O gul st p m t with
    | none => rw [hp] at h; cases h
    | some y =>
      rcases y with ⟨q,v,w,z⟩
      rw [hp] at h
      rcases slice_cons l p ops (finRegs g ++ s) with e|⟨_,hd,_,_⟩
      · rw [e] at ha ⊢
        obtain ⟨q',r',e',hq,_⟩ := H.pole ha hp
        refine ⟨q',endOf_run ?_,?_⟩ <;> cases hq <;> cases h
        all_goals first
          | simp [endOf,atOps,e']
          | constructor <;> assumption
      · rw [(safe_frame hd hp).1] at h; cases h

theorem Sim.path (H : Sim l F R O O' gul) (scan : Scanned l c.blocks c'.blocks D seen)
    (plain : NoLti c.blocks) {x y : Cfg σ Map} {es : List (Nat × Nat)}
    (path : Steps lib O c gul x es y) (he : endOf lib O gul y = some (a,st'))
    (hf : finish l c.blocks s x.b.fin = some g)
    (hn : ∀ n i z o, x.b.fin ≠ .lti n i z o)
    (hj : ∀ j ∈ getJmps x.b.fin, Reach c.blocks j.there ∧ AtEdge c.blocks D s j)
    (hp : evalPass x.params x.b.par x.regs = some r)
    (ha : Agr (· ∈ liveIn l x.b g s) r m') :
    Ends lib O' c' gul R a st'
      (atOps x.st m' (x.t.map F) (slice l x.b.body (finRegs g ++ s)).1 g) := by
  induction path generalizing g s r m' with
  | refl x =>
    obtain ⟨i,⟨ps,ops,f⟩,vs,v,t,st⟩ := x
    by_cases e : vs ≠ [] ∨ ps ≠ []
    · simp [endOf,e] at he
    · simp at e
      obtain ⟨rfl,rfl⟩ := e
      cases hp
      exact H.terminal hf ha he
  | @step x y z e es step tail ih =>
    cases step with
    | pass ne hv =>
      rw [hp] at hv
      cases hv
      exact ih he hf hn hj rfl ha
    | @op p rest n u t' st₁ h₁ h₂ h₃ h₄ =>
      rw [h₁,h₂] at hp
      cases hp
      unfold liveIn at ha
      rw [h₃] at ha ⊢
      rcases slice_cons l p rest (finRegs g ++ s) with eq|⟨d,hd,nd,eq⟩
      · rw [eq] at ha ⊢
        obtain ⟨q,r',h',hq,hr⟩ := H.pole ha h₄
        cases hq
        have next := ih he hf hn hj (r := u) (m' := r') (by simpa [h₁,h₂] using
          (show evalPass [] [] u = some u from rfl)) hr
        unfold Ends
        rw [step_run (Step.op rfl rfl rfl h')]
        exact next
      · rw [eq] at ha ⊢
        obtain ⟨_,rfl,rfl,hkeep⟩ := safe_frame hd h₄
        refine ih he hf hn hj (r := u) (by simp [h₁,h₂]; rfl) ?_
        intro i hi
        exact (hkeep i (fun e => nd (e ▸ hi))).trans (ha i hi)
    | @jump j b h₁ h₂ h₃ h₄ hb =>
      rw [h₁,h₂] at hp
      cases hp
      unfold liveIn at ha
      rw [h₃] at ha ⊢
      obtain ⟨mem,j',ej,taken',ag⟩ := take_edge hf hn h₄ ha
      obtain ⟨reach,atJ⟩ := hj j mem
      obtain ⟨b₁,g₁,s₁,hb₁,hf₁,hout,hd,hj₁⟩ := scan.block _ reach
      rw [hb] at hb₁
      cases hb₁
      have eRun := (steps_run tail).trans (endOf_run he)
      obtain ⟨r,hr⟩ := pass_of_run eRun
      obtain ⟨r',hr',ha'⟩ := edge_pass hb atJ ej hr ag
      rw [hd] at hr' ha'
      have next := ih he hf₁ (plain _ _ hb)
        (fun k hk => ⟨.jump reach hb hk,hj₁ k hk⟩) hr ha'
      rw [← edge_dest ej] at hout
      unfold Ends
      rw [step_run (Step.jump rfl rfl rfl taken' hout),pass_run (r := r') hr']
      exact next

theorem Sim.entry (H : Sim l F R O O' gul) (scan : Scanned l c.blocks c'.blocks D seen)
    (plain : NoLti c.blocks) {vs : List Noun}
    (h : execEntry lib O st c vs t gul = some (a,st'))
    (ha : Agr (· ∈ seen) (regsOf vs) m') :
    ∃ a', ((HoonMap.get c'.blocks 0).bind fun b =>
        execBlob lib O' c' gul st m' (t.map F) b []) = some (a',st') ∧ Result R a a' := by
  obtain ⟨es,y,⟨b,hb,p⟩,he⟩ := (execEntry_iff_path _ _ _ _).mp h
  obtain ⟨b₁,g,s,hb₁,hf,hout,hd,hj⟩ := scan.block _ .zero
  rw [hb] at hb₁
  cases hb₁
  obtain ⟨r,hr⟩ := pass_of_run ((steps_run p).trans (endOf_run he))
  change evalPass [] b.par (regsOf vs) = some r at hr
  have par : b.par = [] := by
    cases hp : b.par with
    | nil => rfl
    | cons => rw [hp] at hr; cases hr
  have sub := scan.entry
  rw [hd] at sub
  rw [par] at hr
  cases hr
  have f := H.path scan plain p he hf (plain _ _ hb)
    (fun j e => ⟨.jump .zero hb e,hj j e⟩) (r := regsOf vs)
    (by simp [par]; rfl) (m' := m') (fun i hi => ha i (sub hi))
  rw [hout,Option.bind_some]
  unfold edited
  rw [par,List.filter_nil]
  exact f

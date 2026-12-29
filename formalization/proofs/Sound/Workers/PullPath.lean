import proofs.Sound.Workers.PullSafe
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

def chunk (i : Nat) (m : Map (Option Noun)) (st : σ) (t : Trace) (ops : List Pole) (f : Termin) :
    Cfg σ Map := ⟨i,⟨[],ops,f⟩,[],m,t,st⟩

def Back (lib : Lib) (O : Oracle σ) (c c' : Straight Map) (gul : Noun) (l : Masks)
    (F G : Frame → Frame) (i : Nat) (ops : List Pole) (f g : Termin) (s : List Nat) : Prop :=
  ∀ {m m' : Map (Option Noun)} {st : σ} {t : Trace},
    Safe lib (pull l F G O) c gul (chunk i m st t ops f) →
    Agr (· ∈ (slice l ops (finRegs g ++ s)).2) m m' →
    (Path.run lib O c' gul (atOps st m' (t.map F) (slice l ops (finRegs g ++ s)).1 g)).isSome →
    (Path.run lib (pull l F G O) c gul (chunk i m st t ops f)).isSome

theorem back_body (H : Projects l F G)
    (base : Back lib O c c' gul l F G i [] f g s) :
    Back lib O c c' gul l F G i ops f g s := by
  induction ops with
  | nil => exact base
  | cons p ops ih =>
    intro m m' st t ok ha h
    rcases slice_cons l p ops (finRegs g ++ s) with eq|⟨d,hd,nd,eq⟩
    · rw [eq] at ha h
      have hr : ∀ k ∈ poleReads gul p, ∃ x, read k m = some x :=
        fun k hk => ok.reads ⟨rfl,rfl,.inl ⟨p,ops,rfl,hk⟩⟩
      obtain ⟨⟨q,u,w,z⟩,e⟩ := Option.isSome_iff_exists.mp (defined_pole G hr ha h)
      cases q with
      | zero v =>
        obtain ⟨_,r',e',hq,ag⟩ := (H.sim O gul).pole ha e
        cases hq
        have step := Step.op (c := c) (x := chunk i m st t (p::ops) f) (rest := ops) rfl rfl rfl e
        rw [step_run step]
        rw [step_run (Step.op rfl rfl rfl e')] at h
        exact ih (ok.step step) ag h
      | one | two =>
        unfold Path.run
        rw [execBlob]
        simp [chunk,e]
    · rw [eq] at ha h
      obtain ⟨⟨q,u,w,z⟩,e⟩ := Option.isSome_iff_exists.mp (ok.removed hd)
      obtain ⟨rfl,rfl,rfl,hkeep⟩ := safe_frame hd e
      have step := Step.op (c := c) (x := chunk i m z w (p::ops) f) (rest := ops) rfl rfl rfl e
      rw [step_run step]
      exact ih (ok.step step) (fun k hk =>
        (hkeep k (fun e => nd (e ▸ hk))).trans (ha k hk)) h

theorem back_block (H : Projects l F G) (scan : Scanned l c.blocks c'.blocks D seen)
    (plain : NoLti c.blocks) (po : PassOK c.blocks) (ac : Acyclic c.blocks)
    (hi : HoonMap.get c.blocks i = some b) (reach : Reach c.blocks i)
    (hf : finish l c.blocks s b.fin = some g)
    (hj : ∀ j ∈ getJmps b.fin, AtEdge c.blocks D s j) :
    Back lib O c c' gul l F G i b.body b.fin g s := by
  obtain ⟨ρ,lt⟩ := ac
  induction n : ρ i using Nat.strongRecOn generalizing i b g s with
  | ind n ih =>
    apply back_body H
    intro m m' st t ok ha h
    have hr : ∀ k ∈ finReads b.fin, ∃ x, read k m = some x :=
      fun k hk => ok.reads ⟨rfl,rfl,.inr ⟨rfl,hk⟩⟩
    rcases defined_last G hf (plain _ _ hi) hr ha h with tj|he
    · obtain ⟨j,tj⟩ := Option.isSome_iff_exists.mp tj
      obtain ⟨mem,j',ej,tj',ag⟩ := take_edge hf (plain _ _ hi) tj ha
      have reach' := Reach.jump reach hi mem
      obtain ⟨b',g',s',hb',hf',hout,hd,hj'⟩ := scan.block _ reach'
      have step := Step.jump (c := c) (lib := lib) (O := pull l F G O) (gul := gul)
        (x := chunk i m st t [] b.fin) rfl rfl rfl tj hb'
      have next := ok.step step
      obtain ⟨r,hp⟩ := next.arrive po hi mem hb' ej
      obtain ⟨r',hp',ha'⟩ := edge_pass hb' (hj j mem) ej hp ag
      rw [hd] at hp' ha'
      rw [← edge_dest ej] at hout
      rw [step_run (Step.jump rfl rfl rfl tj' hout),pass_run (r := r') hp'] at h
      rw [step_run step,pass_run hp]
      exact ih _ (by rw [← n]; exact lt _ _ _ hi mem) hb' reach' hf' hj' rfl (next.pass hp) ha' h
    · obtain ⟨q,he⟩ := Option.isSome_iff_exists.mp he
      exact Option.isSome_iff_exists.mpr ⟨q,endOf_run (x := chunk i m st t [] b.fin) he⟩

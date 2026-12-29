import proofs.Sound.Workers.Clean
import proofs.Sound.Optimizer.OptMiddleWalk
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

theorem read_trim (l : Masks) (gul : Noun) (p : Pole) :
    poleReads gul (trimPole l p) ⊆ poleReads gul p := by
  cases p <;> simp only [trimPole,poleReads] <;> first
    | exact List.Subset.refl _
    | exact (actuals_sub _ _ _).subset

theorem read_finish (hf : finish l bl s f = some g) : finReads g ⊆ finReads f := by
  cases f <;> simp only [finish,bind,Option.bind_eq_some_iff] at hf
  all_goals first
    | obtain ⟨_,_,_,_,e⟩ := hf; cases e; exact List.Subset.refl _
    | obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hf; exact List.Subset.refl _
    | cases hf; exact (actuals_sub _ _ _).subset
    | cases hf; exact List.Subset.refl _

def TrimSafe (lib : Lib) (O : Oracle σ) (c c' : Straight Map) (gul : Noun) (l : Masks)
    (F G : Frame → Frame) (i : Nat) (ops : List Pole) (f g : Termin) (s : List Nat) : Prop :=
  ∀ {m m' : Map (Option Noun)} {st : σ} {t : Trace},
    Safe lib (pull l F G O) c gul (chunk i m st t ops f) →
    Agr (· ∈ (slice l ops (finRegs g ++ s)).2) m m' →
    Clean lib O c' gul (chunk i m' st (t.map F) (slice l ops (finRegs g ++ s)).1 g)

theorem trim_body (H : Projects l F G)
    (base : TrimSafe lib O c c' gul l F G i [] f g s) :
    TrimSafe lib O c c' gul l F G i ops f g s := by
  induction ops with
  | nil => exact base
  | cons p ops ih =>
    intro m m' st t ok ha
    rcases slice_cons l p ops (finRegs g ++ s) with eq|⟨d,hd,nd,eq⟩
    · rw [eq] at ha ⊢
      have hr : ∀ k ∈ poleReads gul p, ∃ x, read k m = some x :=
        fun k hk => ok.reads ⟨rfl,rfl,.inl ⟨p,ops,rfl,hk⟩⟩
      have same : safeAssign (trimPole l p) = safeAssign p := by cases p <;> rfl
      apply Clean.op
      · intro k hk
        rw [ha.rd (List.mem_append_left _ (Opt.poleReads_sub hk))]
        exact hr _ (read_trim _ _ _ hk)
      · rw [same]
        intro h
        obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨⟨a,u,w,z⟩,e⟩ := Option.isSome_iff_exists.mp (ok.removed hd)
        obtain ⟨_,_,he,_⟩ := (H.sim O gul).pole ha e
        rw [he]; rfl
      · intro v r w z h
        have he := defined_same (l := l) (O := O) (F := F) (st := st) (t := t) (lib := lib) G hr
        have hagr := execPole_agr lib O gul st (trimPole l p) (t.map F) ha
          (fun _ hi => List.mem_append_left _ hi)
        rw [h] at hagr
        have hdef : (execPole lib O gul st (trimPole l p) m (t.map F)).isSome := by
          cases e : execPole lib O gul st (trimPole l p) m (t.map F) with
          | none => rw [e] at hagr; cases hagr
          | some => rfl
        obtain ⟨⟨q,u,w₀,z₀⟩,e⟩ := Option.isSome_iff_exists.mp (he hdef)
        obtain ⟨q',r',e',hq,ag⟩ := (H.sim O gul).pole ha e
        rw [h] at e'
        cases e'; cases hq
        exact ih (ok.step (.op rfl rfl rfl e)) ag
    · rw [eq] at ha ⊢
      obtain ⟨⟨q,u,w,z⟩,e⟩ := Option.isSome_iff_exists.mp (ok.removed hd)
      obtain ⟨rfl,rfl,rfl,hkeep⟩ := safe_frame hd e
      exact ih (ok.step (.op rfl rfl rfl e)) (fun k hk =>
        (hkeep k (fun e => nd (e ▸ hk))).trans (ha k hk))

theorem taken_none (hf : finish l bl s f = some g)
    (hn : ∀ n k z o, f ≠ .lti n k z o)
    (ha : Agr (· ∈ finRegs g ++ s) m m') (h : taken m f = none) : taken m' g = none := by
  cases f with
  | lti => exact (hn _ _ _ _ rfl).elim
  | hop => cases h
  | clq i z o | brn i z o | brz i z o | eqq i k z o =>
    simp only [finish,bind,Option.bind_eq_some_iff] at hf
    obtain ⟨_,_,_,_,e⟩ := hf
    cases e
    simp only [taken,ha.rd (k := i) (by simp [finRegs])] at h ⊢
    try rw [ha.rd (k := k) (by simp [finRegs])]
    generalize read i m = v at h ⊢
    cases v with
    | none => rfl
    | some v =>
      simp only [Option.bind_some,Option.map_some] at h ⊢
      try
        generalize read k m = w at h ⊢
        cases w <;> first | rfl | cases h
      try cases h
      try split at h <;> simp_all
  | _ => cases hf; rfl

theorem trim_block (H : Projects l F G) (scan : Scanned l c.blocks c'.blocks D seen)
    (plain : NoLti c.blocks) (po : PassOK c.blocks) (ac : Acyclic c.blocks)
    (hi : HoonMap.get c.blocks i = some b) (reach : Reach c.blocks i)
    (hf : finish l c.blocks s b.fin = some g)
    (hj : ∀ j ∈ getJmps b.fin, AtEdge c.blocks D s j) :
    TrimSafe lib O c c' gul l F G i b.body b.fin g s := by
  obtain ⟨ρ,lt⟩ := ac
  induction n : ρ i using Nat.strongRecOn generalizing i b g s with
  | ind n ih =>
    apply trim_body H
    intro m m' st t ok ha
    have hr : ∀ k ∈ finReads b.fin, ∃ x, read k m = some x :=
      fun k hk => ok.reads ⟨rfl,rfl,.inr ⟨rfl,hk⟩⟩
    apply Clean.fin
    · intro k hk
      rw [ha.rd (List.mem_append_left _ (Opt.finReads_sub hk))]
      exact hr _ (read_finish hf hk)
    intro w dest tw hd
    cases tj : taken m b.fin with
    | none => rw [taken_none hf (plain _ _ hi) ha tj] at tw; cases tw
    | some j =>
      obtain ⟨mem,j',ej,tj',ag⟩ := take_edge hf (plain _ _ hi) tj ha
      rw [tj'] at tw
      cases tw
      have reach' := Reach.jump reach hi mem
      obtain ⟨b',g',s',hb',hf',hout,dk,hj'⟩ := scan.block _ reach'
      rw [edge_dest ej,hout] at hd
      cases hd
      have next := ok.step (Step.jump rfl rfl rfl tj hb')
      obtain ⟨r,hp⟩ := next.arrive po hi mem hb' ej
      obtain ⟨r',hp',ha'⟩ := edge_pass hb' (hj j mem) ej hp ag
      rw [dk] at hp' ha'
      apply Clean.pass (r := r') hp'
      simp only [edge_dest ej]
      exact ih _ (by rw [← n]; exact lt _ _ _ hi mem) hb' reach' hf' hj' rfl (next.pass hp) ha'

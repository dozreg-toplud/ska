import proofs.Sound.Workers.CleanTrim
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
variable {u : Nat → Nat}
open RunSpec

theorem reads_ren (u : Nat → Nat) (gul : Noun) (p : Pole) :
    poleReads gul (renPole u p) = (poleReads gul p).map u := by
  cases p <;> simp [poleReads,renPole] <;> split <;> rfl

theorem fins_ren (u : Nat → Nat) (f : Termin) :
    finReads (renFin u f) = (finReads f).map u := by
  cases f <;> rfl

theorem taken_ren (ha : RenRel u m m') (f : Termin) :
    taken m' (renFin u f) = (taken m f).map (renJmp u) := by
  cases f with
  | clq i | lti _ i | brn i | brz i | eqq i j =>
    simp only [renFin,taken,ha.rd]
    cases read i m with
    | none => rfl
    | some v =>
      try cases read j m
      all_goals simp only [Option.map_some,Option.bind_some,Option.map_none] <;> try rfl
      all_goals repeat' first | rfl | split
  | _ => rfl

def changed (u : Nat → Nat) (x : Cfg σ Map) (r : Map (Option Noun)) : Cfg σ Map :=
  ⟨x.lab,renBlob u x.b,x.params.map (Option.map u),r,x.t,x.st⟩

theorem good_ren (hu : Inj u) (hg : GoodAt lib O gul x) (ha : RenRel u x.regs m') :
    GoodAt lib O gul (changed u x m') := by
  rcases x with ⟨i,⟨ps,ops,f⟩,args,m,t,st⟩
  simp only [changed,GoodAt,ReadsAt,renBlob,List.map_eq_nil_iff] at hg ⊢
  refine ⟨?_,?_,?_⟩
  · rintro k ⟨h₁,h₂,hk⟩
    cases ops with
    | nil =>
      simp [fins_ren] at hk
      obtain ⟨r,hr,rfl⟩ := hk
      rw [ha.rd]
      exact hg.1 _ ⟨h₁,h₂,.inr ⟨rfl,hr⟩⟩
    | cons p ops =>
      simp [reads_ren] at hk
      obtain ⟨r,hr,rfl⟩ := hk
      rw [ha.rd]
      exact hg.1 _ ⟨h₁,h₂,.inl ⟨p,ops,rfl,hr⟩⟩
  · intro k hk
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hk
    cases q with
    | none => cases eq
    | some r =>
      cases eq
      rw [ha]
      exact hg.2.1 _ hq
  · intro p rest h₁ h₂ e hs
    cases ops with
    | nil => cases e
    | cons q qs =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      have he : (safeAssign q).isSome = true := by cases q <;> exact hs
      have hp := hg.2.2 q qs h₁ h₂ rfl he
      have rel := execPole_ren hu lib O gul st q t ha
      cases e₁ : execPole lib O gul st q m t with
      | none => rw [e₁] at hp; cases hp
      | some v =>
        cases e₂ : execPole lib O gul st (renPole u q) m' t with
        | none => rw [e₁,e₂] at rel; cases rel
        | some => rfl

theorem step_ren (hu : Inj u)
    (hb : ∀ k, HoonMap.get c'.blocks k = (HoonMap.get c.blocks k).map (renBlob u))
    (ha : RenRel u x.regs m') (p : Step lib O c' gul (changed u x m') e y) :
    ∃ z r, Step lib O c gul x e z ∧ RenRel u z.regs r ∧ y = changed u z r := by
  rcases x with ⟨i,⟨ps,ops,f⟩,args,m,t,st⟩
  cases p with
  | @pass r hn hp =>
    simp only [changed,renBlob,ne_eq,List.map_eq_nil_iff] at hn hp
    have h := evalPass_ren hu args ps ha
    rw [hp] at h
    cases e : evalPass args ps m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      exact ⟨_,r,.pass hn e,h,rfl⟩
  | @op p rest v r w z h₁ h₂ e he =>
    simp only [changed,renBlob,List.map_eq_nil_iff] at h₁ h₂ e he
    cases ops with
    | nil => cases e
    | cons q qs =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      have rel := execPole_ren hu lib O gul st q t ha
      rw [he] at rel
      cases h : execPole lib O gul st q m t with
      | none => rw [h] at rel; cases rel
      | some vals =>
        obtain ⟨a,r₀,t₀,z₀⟩ := vals
        rw [h] at rel
        obtain ⟨rfl,rfl,rfl,ag⟩ := rel
        exact ⟨_,r,.op h₁ h₂ rfl h,ag,rfl⟩
  | @jump j b h₁ h₂ e ht hd =>
    simp only [changed,renBlob,List.map_eq_nil_iff] at h₁ h₂ e ht
    rw [taken_ren ha] at ht
    obtain ⟨j₀,hj,rfl⟩ := Option.map_eq_some_iff.mp ht
    rw [hb] at hd
    obtain ⟨b₀,hb₀,rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨_,_,Step.jump (j := j₀) h₁ h₂ e hj hb₀,ha,rfl⟩

theorem Clean.ren (hu : Inj u)
    (hb : ∀ k, HoonMap.get c'.blocks k = (HoonMap.get c.blocks k).map (renBlob u))
    (ha : RenRel u x.regs m') (h : Clean lib O c gul x) :
    Clean lib O c' gul (changed u x m') := by
  intro y e p
  generalize eq : changed u x m' = w at p
  induction p generalizing x m' with
  | refl => subst eq; exact good_ren hu (h (.refl _)) ha
  | step u _ ih =>
    subst eq
    obtain ⟨z,r,p',ag,e⟩ := step_ren hu hb ha u
    exact ih ag (h.next p') e.symm

import proofs.Sound.Workers.Pass
import proofs.Sound.Optimizer.OptDeadSim
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
variable {σ : Type} {O O' : Oracle σ} {l : Masks} {F : Frame → Frame}
    {R : Trace → Trace → Prop} {lib : Lib} {gul : Noun} {st st' : σ}
    {m m' r : Map (Option Noun)} {t t' : Trace} {a : Tone} {s : List Nat}

inductive Result (R : Trace → Trace → Prop) : Tone → Tone → Prop
  | zero (v) : Result R (.zero v) (.zero v)
  | one (v) : Result R (.one v) (.one v)
  | two {u v} : R u v → Result R (.two u) (.two v)

structure Sim (l : Masks) (F : Frame → Frame) (R : Trace → Trace → Prop)
    (O O' : Oracle σ) (gul : Noun) : Prop where
  stop : ∀ n v, stopTag n = true → F (n,v) = (n,v)
  meac : ∀ n, F (Tag.meac,n) = (Tag.meac,n)
  meaf : ∀ (b : Bell) vs, F (Tag.meaf,C b.toNoun (listNoun id vs)) =
    (Tag.meaf,C b.toNoun (listNoun id (select (l b) 0 vs)))
  localTrace : ∀ tr, R tr (tr.map F)
  call : ∀ st b mono vs tr a st', O.call st b mono vs tr gul = some (a,st') →
    ∃ a', O'.call st b mono (if mono then vs else select (l b) 0 vs) (tr.map F) gul =
      some (a',st') ∧ Result R a a'
  nok : ∀ st u f a st', O.nok st u f gul = some (a,st') →
    ∃ a', O'.nok st u f gul = some (a',st') ∧ ∀ tr, Result R (a.app tr) (a'.app (tr.map F))

theorem read_select {v : List Nat} {vs : List Noun}
    (h : v.mapM (read · m) = some vs) (k : Nat → Bool) (i : Nat) :
    (select k i v).mapM (read · m) = some (select k i vs) := by
  induction v generalizing i vs with
  | nil => cases h; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at h
    obtain ⟨a,ha,b,hb,e⟩ := h
    cases e
    simp only [select]
    split
    · simp [List.mapM_cons,ha,ih hb]
    · exact ih hb _

theorem Sim.pole_same (H : Sim l F R O O' gul) {p : Pole}
    (h : execPole lib O gul st p m t = some (a,r,t',st')) :
    ∃ a', execPole lib O' gul st (trimPole l p) m (t.map F) = some (a',r,t'.map F,st') ∧
      Result R a a' := by
  have boom := H.localTrace t
  cases p with
  | cal b v d | caf b v d _ | cam b v d _ =>
    simp only [execPole,Option.bind_eq_some_iff] at h
    obtain ⟨vs,hv,⟨y,z⟩,hc,h⟩ := h
    obtain ⟨y',hy',hy⟩ := H.call _ _ _ _ _ _ _ hc
    simp only [trimPole,execPole,actuals,read_select hv,Option.bind_some]
    simp only [Bool.false_eq_true,ite_false] at hy'
    cases hy <;> cases h <;> rw [hy'] <;> exact ⟨_,rfl,by constructor <;> assumption⟩
  | csl b v d | csf b v d _ | csm b v d _ =>
    simp only [execPole,Option.bind_eq_some_iff] at h
    obtain ⟨vs,hv,⟨y,z⟩,hc,h⟩ := h
    obtain ⟨y',hy',hy⟩ := H.call _ _ _ _ _ _ _ hc
    simp only [ite_true] at hy'
    simp only [trimPole,execPole,hv,Option.bind_some,hy']
    cases hy <;> cases h <;> exact ⟨_,rfl,by constructor <;> assumption⟩
  | nok u f d =>
    simp only [execPole,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,⟨q,z⟩,hc,h⟩ := h
    obtain ⟨q',hq',hq⟩ := H.nok _ _ _ _ _ hc
    simp only [trimPole,execPole,hx,hy,Option.bind_some,hq']
    specialize hq t
    cases q <;> cases q' <;> simp only [Tone.app] at hq <;> cases hq <;> cases h <;>
      exact ⟨_,rfl,by constructor <;> assumption⟩
  | hmp b v f =>
    simp only [execPole,localPole,Option.map_eq_some_iff,Option.bind_eq_some_iff] at h
    obtain ⟨_,⟨vs,hv,e⟩,e'⟩ := h
    cases e; cases e'
    simp only [trimPole,execPole,localPole,actuals,read_select hv,List.map_cons,H.meaf]
    exact ⟨_,rfl,.zero _⟩
  | hme | hce =>
    cases t <;> cases h
    exact ⟨_,rfl,.zero _⟩
  | hde n _ _ =>
    by_cases he : stopTag n = true <;> simp only [trimPole,execPole,localPole,he,↓reduceIte] at h ⊢
    · cases t <;> cases h
      exact ⟨_,rfl,.zero _⟩
    · cases h; exact ⟨_,rfl,.zero _⟩
  | hdp n q _ =>
    by_cases he : stopTag n = true <;> simp only [trimPole,execPole,localPole,he,↓reduceIte] at h ⊢
    · generalize read q m = val at h ⊢; cases val <;> cases h
      rw [List.map_cons,H.stop _ _ he]
      exact ⟨_,rfl,.zero _⟩
    · cases h; exact ⟨_,rfl,.zero _⟩
  | hcp n _ =>
    cases h; rw [List.map_cons,H.meac]; exact ⟨_,rfl,.zero _⟩
  | spy e p d =>
    simp only [trimPole,execPole,localPole] at h ⊢
    split
    · split at h <;> try contradiction
      cases h
      exact ⟨_,rfl,.two boom⟩
    · split at h <;> try contradiction
      simp only [Option.map_eq_some_iff,Option.bind_eq_some_iff] at h
      obtain ⟨_,⟨x,hx,y,hy,z,hz,w,hw,hw'⟩,e'⟩ := h
      simp only [hx,hy,hz,hw,Option.bind_some]
      cases w <;> cases hw' <;> cases e'
      · exact ⟨_,rfl,.one _⟩
      · have hx := H.localTrace ((Tag.hunk,C x y) :: t)
        simp only [List.map_cons,H.stop _ _ (show stopTag Tag.hunk = true by decide)] at hx ⊢
        exact ⟨_,rfl,.two hx⟩
      · exact ⟨_,rfl,.zero _⟩
  | inc x _ | hed x _ | tal x _ | cel x =>
    simp only [trimPole,execPole,localPole] at h ⊢
    generalize read x m = val at h ⊢; cases val with
    | none => cases h
    | some v =>
      cases v <;> cases h <;> first | exact ⟨_,rfl,.zero _⟩ | exact ⟨_,rfl,.two boom⟩
  | lob x =>
    simp only [trimPole,execPole,localPole] at h ⊢
    generalize read x m = val at h ⊢; cases val with
    | none => cases h
    | some v =>
      simp only [Option.bind_some] at h ⊢
      split <;> split at h <;> try contradiction
      · cases h; exact ⟨_,rfl,.zero _⟩
      · cases h; exact ⟨_,rfl,.two boom⟩
  | con x y _ | equ x y =>
    simp only [trimPole,execPole,localPole] at h ⊢
    generalize read x m = xx at h ⊢
    generalize read y m = yy at h ⊢
    cases xx <;> cases yy <;> cases h
    exact ⟨_,rfl,.zero _⟩
  | mov x d =>
    simp only [trimPole,execPole,localPole] at h ⊢
    generalize move x d m = val at h ⊢; cases val <;> cases h
    exact ⟨_,rfl,.zero _⟩
  | imm | hsp | hse => cases h; exact ⟨_,rfl,.zero _⟩

theorem Sim.pole (H : Sim l F R O O' gul) {p : Pole}
    (ha : Agr (· ∈ poleRegs (trimPole l p) ++ s) m m')
    (h : execPole lib O gul st p m t = some (a,r,t',st')) :
    ∃ a' r', execPole lib O' gul st (trimPole l p) m' (t.map F) = some (a',r',t'.map F,st') ∧
      Result R a a' ∧ Agr (· ∈ s) r r' := by
  obtain ⟨a',he,hr⟩ := H.pole_same h
  have he' := execPole_agr lib O' gul st (trimPole l p) (t.map F) ha
    (fun _ hi => List.mem_append_left _ hi)
  rw [he] at he'
  cases e : execPole lib O' gul st (trimPole l p) m' (t.map F) with
  | none => rw [e] at he'; cases he'
  | some y =>
    rcases y with ⟨u,v,w,z⟩
    rw [e] at he'
    obtain ⟨rfl,rfl,rfl,hs⟩ := he'
    exact ⟨_,_,rfl,hr,fun i hi => hs i (List.mem_append_right _ hi)⟩

import proofs.Sound.Workers.Pull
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

theorem read_list {v : List Nat} (h : ∀ k ∈ v, ∃ x, read k m = some x) :
    ∃ vs, v.mapM (read · m) = some vs := by
  induction v with
  | nil => exact ⟨_,rfl⟩
  | cons i v ih =>
    obtain ⟨x,hx⟩ := h i (by simp)
    obtain ⟨xs,he⟩ := ih (fun k hk => h _ (.tail _ hk))
    exact ⟨x::xs,by simp [List.mapM_cons,hx,he]⟩

theorem defined_same (G : Frame → Frame)
    (hr : ∀ i ∈ poleReads gul p, ∃ v, read i m = some v)
    (h : (execPole lib O gul st (trimPole l p) m (t.map F)).isSome) :
    (execPole lib (pull l F G O) gul st p m t).isSome := by
  cases p with
  | cal b v d | caf b v d _ | cam b v d _ =>
    obtain ⟨vs,hv⟩ := read_list (v := v) hr
    simp only [trimPole,execPole,actuals,read_select hv,pull,projected,
      Bool.false_eq_true,ite_false,hv,Option.bind_some] at h ⊢
    cases e : O.call st b false (select (l b) 0 vs) (t.map F) gul with
    | none => rw [e] at h; cases h
    | some y => rcases y with ⟨q,_⟩; cases q <;> rfl
  | csl b i d | csf b i d _ | csm b i d _ =>
    obtain ⟨x,hx⟩ := hr i (by simp [poleReads])
    simp only [trimPole,execPole,pull,projected,ite_true,hx,Option.bind_some] at h ⊢
    cases e : O.call st b true [x] (t.map F) gul with
    | none => rw [e] at h; cases h
    | some y => rcases y with ⟨q,_⟩; cases q <;> rfl
  | nok i j d =>
    obtain ⟨x,hx⟩ := hr i (by simp [poleReads])
    obtain ⟨y,hy⟩ := hr j (by simp [poleReads])
    simp only [trimPole,execPole,pull,hx,hy,Option.bind_some] at h ⊢
    cases e : O.nok st x y gul with
    | none => rw [e] at h; cases h
    | some z => rcases z with ⟨q,_⟩; cases q <;> rfl
  | hmp b v =>
    obtain ⟨vs,hv⟩ := read_list (v := v) hr
    simp [execPole,localPole,hv]
  | hme | hce => cases t <;> first | rfl | cases h
  | hde n =>
    by_cases he : stopTag n = true <;> cases t <;> simp_all [execPole,trimPole,localPole,popTrace]
  | inc i | hed i | tal i | cel i =>
    obtain ⟨x,hx⟩ := hr i (by simp [poleReads])
    cases x <;> simp_all [execPole,trimPole,localPole]
  | lob i =>
    obtain ⟨x,hx⟩ := hr i (by simp [poleReads])
    by_cases he : x = A 0 ∨ x = A 1 <;> simp [execPole,localPole,hx,he]
  | hdp n i =>
    by_cases he : stopTag n = true
    · obtain ⟨x,hx⟩ := hr i (by simp [poleReads,he])
      simp [execPole,localPole,he,hx]
    · simp [execPole,localPole,he]
  | spy i j =>
    by_cases he : gul = A 0
    · simp [execPole,localPole,he]
    obtain ⟨x,hx⟩ := hr i (by simp [poleReads,he])
    obtain ⟨y,hy⟩ := hr j (by simp [poleReads,he])
    simp only [trimPole,execPole,localPole,he,↓reduceIte,hx,hy,Option.bind_some] at h ⊢
    generalize lib.slam gul (C x y) = ret at h ⊢
    cases ret with
    | none => cases h
    | some z =>
      simp only [Option.bind_some] at h ⊢
      generalize scryDecode z = w at h ⊢
      cases w with
      | none => cases h
      | some w => cases w <;> rfl
  | imm | hsp | hse | hcp => rfl
  | _ => simpa [execPole,trimPole,localPole,Option.isSome_bind] using h

theorem defined_pole (G : Frame → Frame)
    (hr : ∀ i ∈ poleReads gul p, ∃ v, read i m = some v)
    (ha : Agr (· ∈ poleRegs (trimPole l p) ++ s) m m')
    (h : (Path.run lib O c gul (atOps st m' (t.map F) (trimPole l p :: ops) g)).isSome) :
    (execPole lib (pull l F G O) gul st p m t).isSome := by
  apply defined_same G hr
  have ag := execPole_agr lib O gul st (trimPole l p) (t.map F) ha
    (fun _ hi => List.mem_append_left _ hi)
  unfold Path.run at h
  rw [execBlob] at h
  simp only [atOps,ne_eq,not_true_eq_false,or_self,ite_false] at h
  cases e : execPole lib O gul st (trimPole l p) m' (t.map F) with
  | none => rw [e] at h; cases h
  | some y =>
    rw [e] at ag
    cases u : execPole lib O gul st (trimPole l p) m (t.map F) with
    | none => rw [u] at ag; cases ag
    | some => rfl

theorem defined_last (G : Frame → Frame)
    (hf : finish l bl s f = some g)
    (hn : ∀ n i z o, f ≠ .lti n i z o)
    (hr : ∀ i ∈ finReads f, ∃ v, read i m = some v)
    (ha : Agr (· ∈ finRegs g ++ s) m m')
    (h : (Path.run lib O c gul (atOps st m' (t.map F) [] g)).isSome) :
    (taken m f).isSome ∨ (endOf lib (pull l F G O) gul (atOps st m t [] f)).isSome := by
  unfold Path.run at h
  rw [execBlob] at h
  cases f with
  | lti => exact (hn _ _ _ _ rfl).elim
  | hop => exact .inl rfl
  | clq i | brz i =>
    obtain ⟨x,hx⟩ := hr i (by simp [finReads])
    left; simp [taken,hx]
  | eqq i j =>
    obtain ⟨x,hx⟩ := hr i (by simp [finReads])
    obtain ⟨y,hy⟩ := hr j (by simp [finReads])
    left; simp [taken,hx,hy]
  | brn i =>
    obtain ⟨x,hx⟩ := hr i (by simp [finReads])
    by_cases h0 : x = A 0 <;> by_cases h1 : x = A 1 <;> simp [taken,hx,h0,h1,endOf,atOps]
  | bom => exact .inr rfl
  | don i =>
    obtain ⟨x,hx⟩ := hr i (by simp [finReads])
    right; simp [endOf,atOps,hx]
  | jmp b v | jmf b v =>
    cases hf
    obtain ⟨vs,hv⟩ := read_list (v := v) hr
    have eq := ha.mapM (actuals l b v) (fun _ hi => List.mem_append_left _ hi)
    unfold actuals at eq
    right
    simpa [atOps,endOf,pull,projected,hv,eq,actuals,read_select hv] using h
  | jsp b i | jsf b i =>
    cases hf
    obtain ⟨x,hx⟩ := hr i (by simp [finReads])
    have eq := ha.rd (k := i) (by simp [finRegs])
    right
    simpa [atOps,endOf,pull,projected,hx,eq] using h

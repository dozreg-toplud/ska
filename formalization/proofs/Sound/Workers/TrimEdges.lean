import proofs.Sound.Workers.TraceMap
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
variable {σ : Type} {O O' : Oracle σ} {l : Masks} {F : Frame → Frame}
    {R : Trace → Trace → Prop} {lib : Lib} {gul : Noun} {st st' : σ}
    {m m' r : Map (Option Noun)} {t t' : Trace} {a : Tone} {s : List Nat}
open Path

theorem edge_dest {j j' : Jmp} (h : edge bl s j = some j') : j'.there = j.there := by
  simp only [edge,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,e⟩ := h
  cases e; rfl

theorem take_edge {f g : Termin} {j : Jmp}
    (hf : finish l bl s f = some g) (hn : ∀ n i z o, f ≠ .lti n i z o)
    (h : taken m f = some j) (ha : Agr (· ∈ finRegs g ++ s) m m') :
    j ∈ getJmps f ∧ ∃ j', edge bl s j = some j' ∧ taken m' g = some j' ∧
      Agr (fun i => i ∈ s ∨ some i ∈ j'.args) m m' := by
  have ag : ∀ w, jmpRegs w ⊆ finRegs g → Agr (fun i => i ∈ s ∨ some i ∈ w.args) m m' := by
    intro w sub i hi
    rcases hi with e|e
    · exact ha i (List.mem_append_right _ e)
    · exact ha i (List.mem_append_left _ (sub (List.mem_filterMap.mpr ⟨_,e,rfl⟩)))
  cases f with
  | lti => exact (hn _ _ _ _ rfl).elim
  | hop w =>
    cases h
    obtain ⟨w',hw,rfl⟩ := Option.map_eq_some_iff.mp hf
    exact ⟨by simp [getJmps],w',hw,rfl,ag _ (List.Subset.refl _)⟩
  | clq i z o | brn i z o | brz i z o | eqq i k z o =>
    simp only [finish,bind,Option.bind_eq_some_iff] at hf
    obtain ⟨z',hz,o',ho,e⟩ := hf
    cases e
    have az := ag z' (by intro r hr; simp [finRegs,hr])
    have ao := ag o' (by intro r hr; simp [finRegs,hr])
    simp only [taken,ha.rd (k := i) (by simp [finRegs])] at h ⊢
    try rw [ha.rd (k := k) (by simp [finRegs])]
    generalize read i m = v at h ⊢
    cases v with
    | none => cases h
    | some v =>
      simp only [Option.bind_some,Option.map_some] at h ⊢
      try
        generalize read k m = w at h ⊢
        cases w <;> simp only [Option.map_none,Option.map_some] at h ⊢ <;> try contradiction
      repeat'
        split at h <;> try simp_all only [↓reduceIte]
      all_goals cases h
      all_goals
        first | exact ⟨by simp [getJmps],z',hz,rfl,az⟩ | exact ⟨by simp [getJmps],o',ho,rfl,ao⟩
  | _ => cases h

def atOps (st : σ) (m : Map (Option Noun)) (t : Trace) (ops : List Pole) (g : Termin) :
    Cfg σ Map := ⟨0,⟨[],ops,g⟩,[],m,t,st⟩

theorem Sim.last (H : Sim l F R O O' gul) {f g : Termin}
    (hf : finish l bl s f = some g)
    (ha : Agr (· ∈ finRegs g ++ s) m m')
    (h : endOf lib O gul (atOps st m t [] f) = some (a,st')) :
    ∃ a', endOf lib O' gul (atOps st m' (t.map F) [] g) = some (a',st') ∧ Result R a a' := by
  cases f with
  | jmp b v | jmf b v _ =>
    cases hf
    simp only [endOf,atOps,ne_eq,not_true_eq_false,or_self,ite_false] at h ⊢
    obtain ⟨vs,hv,e⟩ := Option.bind_eq_some_iff.mp h
    rw [ha.mapM (actuals l b v) (fun _ hi => List.mem_append_left _ hi),actuals,read_select hv,Option.bind_some]
    exact H.call _ _ _ _ _ _ _ e
  | jsp b i | jsf b i _ =>
    cases hf
    simp only [endOf,atOps,ne_eq,not_true_eq_false,or_self,ite_false] at h ⊢
    obtain ⟨x,hx,e⟩ := Option.bind_eq_some_iff.mp h
    rw [ha.rd (k := i) (by simp [finRegs]),hx,Option.bind_some]
    exact H.call _ _ _ _ _ _ _ e
  | brn i z o =>
    simp only [finish,bind,Option.bind_eq_some_iff] at hf
    obtain ⟨_,_,_,_,e⟩ := hf
    cases e
    simp only [endOf,atOps,ne_eq,not_true_eq_false,or_self,ite_false] at h ⊢
    obtain ⟨x,hx,e⟩ := Option.bind_eq_some_iff.mp h
    rw [ha.rd (k := i) (by simp [finRegs]),hx,Option.bind_some]
    split at e
    · cases e
    · cases e
      exact ⟨_,by split <;> first | rfl | contradiction,.two (H.localTrace _)⟩
  | don i =>
    cases hf
    simp only [endOf,atOps,ne_eq,not_true_eq_false,or_self,ite_false] at h ⊢
    obtain ⟨x,hx,e⟩ := Option.bind_eq_some_iff.mp h
    cases e
    rw [ha.rd (k := i) (by simp [finRegs]),hx,Option.bind_some]
    exact ⟨_,rfl,.zero _⟩
  | bom =>
    cases hf; cases h
    exact ⟨_,rfl,.two (H.localTrace _)⟩
  | _ => cases h

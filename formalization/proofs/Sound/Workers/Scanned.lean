import proofs.Sound.Workers.Slice

namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}

abbrev LiveSets := Nat → List Nat

structure AtEdge (bl : Map Blob) (D : LiveSets) (s : List Nat) (j : Jmp) : Prop where
  sub : D j.there ⊆ s
  par : ∀ b, HoonMap.get bl j.there = some b → ∀ r ∈ b.par, r ∈ s → r ∈ D j.there

def AtBlock (l : Masks) (bl out : Map Blob) (D : LiveSets) (k : Nat) : Prop :=
  ∃ b g s, HoonMap.get bl k = some b ∧ finish l bl s b.fin = some g ∧
    HoonMap.get out k = some (edited l b g s) ∧ D k = liveIn l b g s ∧
    ∀ j ∈ getJmps b.fin, AtEdge bl D s j

structure Scanned (l : Masks) (bl out : Map Blob) (D : LiveSets) (t : List Nat) : Prop where
  block : ∀ k, Reach bl k → AtBlock l bl out D k
  entry : D 0 ⊆ t

variable [MapKeys Map] {l : Masks} {out m : Map Blob} {s t : List Nat} {D : LiveSets}

structure OrderOK (bl : Map Blob) (ks : List Nat) : Prop where
  topo : TopoOK bl ks
  reach : ∀ i ∈ ks, Reach bl i
  first : DefFirst bl
  once : DefOnceR bl

theorem OrderOK.scanAux (H : OrderOK bl ks) (rest : List Nat)
    (hs : rest ⊆ ks)
    (hr : rest.Pairwise (fun i j => ks.idxOf j < ks.idxOf i))
    (he : ∀ i ∈ rest, ∀ k ∈ ks, k ∉ rest → ks.idxOf i < ks.idxOf k)
    (done : ∀ k ∈ ks, k ∉ rest → AtBlock l bl m D k ∧ D k ⊆ s ∧
      ∀ a, HoonMap.get bl k = some a → ∀ r ∈ a.par, r ∈ s → r ∈ D k)
    (hw : walk l bl rest m s = some (out,t)) : ∃ D', Scanned l bl out D' t := by
  induction rest generalizing m s D with
  | nil =>
    simp [walk] at hw
    obtain ⟨rfl,rfl⟩ := hw
    exact ⟨D,fun k hk => (done k (H.topo.2.2.2.1 k hk) (by simp)).1,
      (done 0 (H.topo.2.2.2.1 0 .zero) (by simp)).2.1⟩
  | cons i rest ih =>
    simp only [walk,bind,Option.bind_eq_some_iff] at hw
    obtain ⟨b,hb,g,hg,hw⟩ := hw
    have hi := hs List.mem_cons_self
    have ri := H.reach i hi
    obtain ⟨hlt,hr⟩ := List.pairwise_cons.mp hr
    have sub : rest ⊆ ks := fun _ hx => hs (.tail _ hx)
    have ei : i ∉ rest := fun h => Nat.lt_irrefl _ (hlt i h)
    have e : ∀ k ∈ ks, k ∉ i :: rest → ks.idxOf i < ks.idxOf k := he _ List.mem_cons_self
    have e' : ∀ j ∈ rest, ∀ k ∈ ks, k ∉ rest → ks.idxOf j < ks.idxOf k := by
      intro j hj k hk hn
      by_cases h : k = i
      · subst h; exact hlt j hj
      · exact Nat.lt_trans (hlt j hj) (e k hk (by simp [h,hn]))
    have later : ∀ k b, Reach bl k → ks.idxOf i ≤ ks.idxOf k → HoonMap.get bl k = some b →
        ∀ j ∈ getJmps b.fin, j.there ∈ ks ∧ j.there ∉ i :: rest ∧ j.there ≠ i := by
      intro k a rk hk ha j hj
      have h := Nat.lt_of_le_of_lt hk (order_step H.topo rk ha hj)
      have hn : j.there ≠ i := by intro h';rw [h'] at h;omega
      refine ⟨H.topo.2.2.2.1 _ (.jump rk ha hj),?_,hn⟩
      rintro hmem
      have := hlt j.there ((List.mem_cons.mp hmem).resolve_left hn)
      omega
    let D' : LiveSets := fun k => if k = i then liveIn l b g s else D k
    let m' := HoonMap.put m i (edited l b g s)
    refine ih (D := D') (m := m') (s := liveIn l b g s) sub hr e' ?_ hw
    intro k hk hn
    by_cases eq : k = i
    · subst eq
      have di : D' k = liveIn l b g s := by simp [D']
      refine ⟨⟨b,g,s,hb,hg,by simp [m',HoonMap.get_put],di,?_⟩,by rw [di]; exact List.Subset.refl _,
        fun _ _ _ _ h => by rw [di]; exact h⟩
      intro j hj
      obtain ⟨h₁,h₂,h₃⟩ := later k b ri (Nat.le_refl _) hb j hj
      have p := (done _ h₁ h₂).2
      exact ⟨by simpa [D',h₃] using p.1, by simpa [D',h₃] using p.2⟩
    · have hn' : k ∉ i :: rest := by simp [eq,hn]
      have eik := e k hk hn'
      obtain ⟨⟨a,f,v,ha,hf,hm,hd,hedge⟩,had,hpar⟩ := done k hk hn'
      have dk : D' k = D k := by simp [D',eq]
      refine ⟨⟨a,f,v,ha,hf,by simp [m',HoonMap.get_put,eq,hm],dk.trans hd,?_⟩,
        by rw [dk]; exact had.trans (live_sub _ _ _ _),?_⟩
      · intro j hj
        have hn := (later k a (H.reach k hk) (Nat.le_of_lt eik) ha j hj).2.2
        exact ⟨by simpa [D',hn] using (hedge j hj).sub,by simpa [D',hn] using (hedge j hj).par⟩
      · intro a ha r hr hx
        rw [dk]
        exact hpar a ha r hr ((live_source hg hx).resolve_left
          (par_scope H.topo H.first H.once ri (H.reach _ hk) hb ha eik hr))

theorem OrderOK.scan (H : OrderOK bl ks) (hw : walk l bl ks.reverse HoonMap.empty [] = some (out,t)) :
    ∃ D, Scanned l bl out D t :=
  H.scanAux (D := fun _ => []) ks.reverse (by simp) (rev_order H.topo.1)
    (fun _ _ k hk hn => absurd (List.mem_reverse.mpr hk) hn)
    (fun _ hk hn => absurd (List.mem_reverse.mpr hk) hn) hw

end Formalization.SkaModel.Worker

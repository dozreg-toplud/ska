import proofs.Sound.Workers.Support
import proofs.Sound.Optimizer.OptAliasInv
import proofs.Sound.Optimizer.OptAliasSSADead

namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}

theorem dfs_reach : ∀ (n o : Nat) (acc res : List Nat × List Nat),
    Reach bl o → (∀ i ∈ acc.1, Reach bl i) → dfs bl n o acc = some res →
    ∀ i ∈ res.1, Reach bl i
  | 0, _, _, _, _, _, h => by cases h
  | n+1, o, (out,saw), res, ho, ha, h => by
    rw [dfs] at h
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    have fold : ∀ (js : List Jmp) (a : List Nat × List Nat), js ⊆ getJmps b.fin →
        (∀ i ∈ a.1, Reach bl i) →
        js.foldlM (fun acc j => if j.there ∈ acc.2 then some acc else dfs bl n j.there acc) a = some r →
        ∀ i ∈ r.1, Reach bl i := by
      intro js
      induction js with
      | nil =>
        intro a _ ha e
        have e' : some a = some r := e
        cases e'
        exact ha
      | cons j js ih =>
        intro a hj ha e
        rw [List.foldlM_cons] at e
        obtain ⟨a',hstep,ht⟩ := Option.bind_eq_some_iff.mp e
        apply ih a' (fun i hi => hj (List.mem_cons_of_mem _ hi)) _ ht
        split at hstep
        · cases hstep; exact ha
        · exact dfs_reach n j.there _ _ (.jump ho hb (hj List.mem_cons_self)) ha hstep
    intro i hi
    exact (List.mem_cons.mp hi).elim (fun e => e.symm ▸ ho) (fold _ (out,o :: saw) (fun _ e => e) ha hf i)

theorem order_reach {n : Nat} (h : bbTopo n bl = some ks) : ∀ i ∈ ks, Reach bl i := by
  obtain ⟨r,hf,rfl⟩ := Option.map_eq_some_iff.mp h
  exact dfs_reach n 0 ([],[]) r .zero (fun _ e => by cases e) hf

theorem order_step (ht : TopoOK bl ks) {o : Nat} {b : Blob} {j : Jmp}
    (ho : Reach bl o) (hb : HoonMap.get bl o = some b) (hj : j ∈ getJmps b.fin) :
    ks.idxOf o < ks.idxOf j.there := by
  have hm := ht.2.2.2.1 o ho
  have h : ks[ks.idxOf o]? = some o := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm),List.getElem_idxOf]
  obtain ⟨k,hk,he⟩ := ht.2.2.2.2 _ o b j h hb hj
  obtain ⟨hlt,he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [← he',ht.1.idxOf_getElem k hlt]
  exact hk

variable [MapKeys Map]
theorem order_path (ht : TopoOK bl ks) :
    ∀ {o : Nat} {p : List Nat}, BPath bl (o :: p) → ∀ k ∈ p, ks.idxOf k < ks.idxOf o
  | _, _, .start, k, h => by cases h
  | _, _, .step h hb hj, k, hk => by
    have he := order_step ht (ssk_bpath_reach h _ List.mem_cons_self) hb hj
    rcases List.mem_cons.mp hk with rfl|hk
    · exact he
    · exact Nat.lt_trans (order_path ht h _ hk) he

/-- A later block's parameters cannot occur in any earlier block. -/
theorem par_scope (ht : TopoOK bl ks) (hf : DefFirst bl) (hd : DefOnceR bl)
    {o k : Nat} {b a : Blob} (ho : Reach bl o) (hk : Reach bl k)
    (hb : HoonMap.get bl o = some b) (ha : HoonMap.get bl k = some a)
    (hord : ks.idxOf o < ks.idxOf k) {r : Nat} (hr : r ∈ a.par) : r ∉ regs b := by
  have site : DefSite bl r (k,none) := ⟨a,ha,hr⟩
  have noDef : ∀ u e, Reach bl u → ks.idxOf u ≤ ks.idxOf o →
      HoonMap.get bl u = some e → r ∉ blockDefs e := by
    intro u e hu hle he h
    have ne : u ≠ k := by intro eq; subst eq; omega
    rcases List.mem_append.mp h with h|h
    · exact ne (congrArg Prod.fst (hd r (u,none) (k,none) hu ⟨_,he,h⟩ hk site))
    · obtain ⟨i,op,hi,hx⟩ := bdef_idx h
      exact ne (congrArg Prod.fst (hd r (u,some i) (k,none) hu ⟨_,_,he,hi,hx⟩ hk site))
  have nb := noDef o b ho (Nat.le_refl _) hb
  obtain ⟨p,hp⟩ := awi_reach_bpath ho
  have nr (i) (hh : r ∈ ((b.body.drop i).head?.map aliasReads).getD [] ∨
      (i = b.body.length ∧ r ∈ finRegs b.fin)) : False := by
    have had := bdef_allDefs ha (x := r) (List.mem_append.mpr (.inl hr))
    rcases hf o p b hp hb i r hh had with h|h|⟨u,hu,e,he,h⟩
    · exact nb (List.mem_append.mpr (.inl h))
    · obtain ⟨op,hop,hd⟩ := List.mem_filterMap.mp h
      exact nb (List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨op,List.mem_of_mem_take hop,hd⟩)))
    · exact noDef u e (ssk_bpath_reach hp u (.tail _ hu)) (Nat.le_of_lt (order_path ht hp _ hu)) he h
  intro h
  rcases List.mem_append.mp h with h|h
  · exact nb (List.mem_append.mpr (.inl h))
  rcases List.mem_append.mp h with h|h
  · obtain ⟨op,hop,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hop
    apply nr i
    left
    rw [List.head?_drop,hi]
    change r ∈ aliasReads op
    unfold aliasReads
    cases e : aliasDst op with
    | none => exact hr
    | some d =>
      have ne : r ≠ d := by
        rintro rfl
        exact nb (List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨_,hop,e⟩)))
      exact (List.mem_erase_of_ne ne).mpr hr
  · exact nr _ (.inr ⟨rfl,h⟩)

theorem rev_order (hn : ks.Nodup) :
    ks.reverse.Pairwise (fun i k => ks.idxOf k < ks.idxOf i) := by
  rw [List.pairwise_reverse]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa [hn.idxOf_getElem] using hij

end Formalization.SkaModel.Worker

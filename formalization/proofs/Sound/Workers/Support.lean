import proofs.Sound.Workers.Canonical
import proofs.Sound.Workers.Guard

/-!
# Register support after trimming

The backward scan accumulates every register left in the output map,
including destinations and block parameters. Thus every application of
the partial renaming gate in +trim-worker has a result. Registers above
the old arguments are unchanged.
-/
namespace Formalization.SkaModel.Worker
open Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map]

def regs (x : Blob) := x.par ++ (x.body.flatMap poleRegs ++ finRegs x.fin)

def Supported (m : Map Blob) (seen : List Nat) :=
  ∀ k x, HoonMap.get m k = some x → regs x ⊆ seen

theorem supported_body (l : Masks) (ops acc : List Pole) (s : List Nat)
    (h : acc.flatMap poleRegs ⊆ s) :
    s ⊆ (body l ops acc s).2 ∧ (body l ops acc s).1.flatMap poleRegs ⊆ (body l ops acc s).2 := by
  induction ops generalizing acc s with
  | nil => exact ⟨List.Subset.refl _,h⟩
  | cons p ops ih =>
    rw [body]
    split
    · exact ih acc s h
    · have step := ih (trimPole l p :: acc) (poleRegs (trimPole l p) ++ s)
        (by rw [List.flatMap_cons]; intro r hr; exact List.mem_append.mpr ((List.mem_append.mp hr).imp_right (@h _)))
      exact ⟨fun _ hi => step.1 (List.mem_append_right _ hi),step.2⟩

theorem supported_walk {l : Masks} {bl m out : Map Blob} {topo s t : List Nat}
    (hs : Supported m s) (hw : walk l bl topo m s = some (out,t)) :
    s ⊆ t ∧ Supported out t := by
  induction topo generalizing m s with
  | nil =>
    simp [walk] at hw
    obtain ⟨rfl,rfl⟩ := hw
    exact ⟨List.Subset.refl _,hs⟩
  | cons k ks ih =>
    simp only [walk,bind,Option.bind_eq_some_iff] at hw
    obtain ⟨x,_,f,_,hw⟩ := hw
    have h := supported_body l x.body.reverse [] (finRegs f ++ s) (List.nil_subset _)
    have hsub : s ⊆ _ := (List.subset_append_right _ _).trans h.1
    have step := ih (hw := hw)
    have hin : s ⊆ t ∧ Supported out t := by
      suffices h1 : (body l x.body.reverse [] (finRegs f ++ s)).2 ⊆ t ∧ Supported out t from ⟨hsub.trans h1.1,h1.2⟩
      apply step
      intro j y hy
      rw [HoonMap.get_put] at hy
      split at hy
      · cases hy
        intro r hr
        rcases List.mem_append.mp hr with hp | hf
        · exact of_decide_eq_true (List.mem_filter.mp hp).2
        · rcases List.mem_append.mp hf with hb | hf
          · exact h.2 hb
          · exact h.1 (List.mem_append_left _ hf)
      · exact (hs j y hy).trans hsub
    exact hin

theorem Raw.support {x : Raw Map} {l : Masks} {out : Map Blob} {s : List Nat}
    (h : x.scans l = some (out,s)) : Supported out s :=
  (supported_walk (by intro k _ e; rw [HoonMap.get_empty] at e; cases e) h).2

namespace Cut

def rename (c : Cut) (i : Nat) := if i < c.next then c.keys.idxOf i else i

variable {n : NeedOrd} {s : List Nat} {c : Cut} {i j : Nat}

theorem index (h : cutInput (observed s) n 0 = some c)
    (hi : i < c.next) (hs : i ∈ s) :
    c.keys[c.rename i]? = some i ∧ c.rename i < c.keys.length := by
  have hm := ((cut_keys _ h).2.2 i).mpr ⟨Nat.zero_le _,hi,decide_eq_true hs⟩
  rw [rename,ite_eq_left hi]
  exact ⟨by rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf],List.idxOf_lt_length_of_mem hm⟩

theorem lookup (h : cutInput (observed s) n 0 = some c)
    (hi : i < c.next) (hs : i ∈ s) :
    HoonMap.get (number c.keys 0 (HoonMap.empty : Map Nat)) i = some (c.rename i) := by
  simpa using number_index (cut_keys _ h).2.1 (index h hi hs).1 0 (HoonMap.empty : Map Nat)

theorem size (h : cutInput (observed s) n 0 = some c) : c.keys.length ≤ c.next := by
  obtain ⟨_,hd,hk⟩ := cut_keys _ h
  have hi : c.keys ⊆ List.range c.next := fun _ he => List.mem_range.mpr ((hk _).mp he).2.1
  simpa using hd.length_le_of_subset hi

theorem injective (h : cutInput (observed s) n 0 = some c)
    (hi : i ∈ s) (hj : j ∈ s) (he : c.rename i = c.rename j) : i = j := by
  by_cases a : i < c.next
  · obtain ⟨ha,lt⟩ := index h a hi
    have b : j < c.next := by
      apply Classical.byContradiction; intro hn
      have eq : c.rename j = j := ite_eq_right hn
      have := size h
      omega
    rw [he,(index h b hj).1] at ha
    exact (Option.some.inj ha).symm
  · have eq : c.rename i = i := ite_eq_right a
    by_cases b : j < c.next
    · have := (index h b hj).2
      have := size h
      omega
    · rw [eq,rename,ite_eq_right b] at he
      exact he

theorem fix_total (h : cutInput (observed s) n 0 = some c)
    {m : Map Blob} (hm : Supported m s) {k : Nat} {x : Blob}
    (hx : HoonMap.get m k = some x) (hi : i ∈ regs x) :
    (if i < c.next then HoonMap.get (number c.keys 0 (HoonMap.empty : Map Nat)) i else some i)
      = some (c.rename i) := by
  split
  · next lt => exact lookup h lt (hm k x hx hi)
  · next ge => simp [rename,ge]

end Cut
end Formalization.SkaModel.Worker

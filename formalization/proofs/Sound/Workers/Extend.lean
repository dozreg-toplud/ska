import proofs.Sound.Compile.FinStraight
import proofs.Sound.Run.RunPrep
import proofs.Sound.Workers.Support

namespace Formalization.SkaModel.Worker
open Nock Opt Comp Formalization.SkaModel.Raw.RawStGenCheck
open RunSpec
set_option autoImplicit false

namespace Cut
variable {s : List Nat} {n : NeedOrd} {c : Worker.Cut}

/-- The generated renaming is only used on live registers. Extend it
to an injection on all registers by numbering the missing inputs last. -/
def keysAll (c : Worker.Cut) := c.keys ++ (List.range c.next).filter (fun i => decide (i ∉ c.keys))

def extend (c : Worker.Cut) (i : Nat) := if i < c.next then c.keysAll.idxOf i else i

theorem all_keys (h : cutInput (observed s) n 0 = some c) (i : Nat) :
    i ∈ c.keysAll ↔ i < c.next := by
  have hk := (cut_keys _ h).2.2 i
  simp only [keysAll,List.mem_append,List.mem_filter,List.mem_range,decide_eq_true_eq]
  by_cases hi : i ∈ c.keys
  · simp [hi, (hk.mp hi).2.1]
  · simp [hi]

theorem extend_inj (h : cutInput (observed s) n 0 = some c) : Inj c.extend := by
  have nd : c.keysAll.Nodup := by
    refine List.nodup_append.mpr ⟨(cut_keys _ h).2.1,(List.nodup_range).filter _,?_⟩
    intro x hx y hy e
    subst e
    exact of_decide_eq_true (List.mem_filter.mp hy).2 hx
  have len : c.keysAll.length ≤ c.next := by
    have hs : c.keysAll ⊆ List.range c.next := fun _ e => List.mem_range.mpr ((all_keys h _).mp e)
    simpa using nd.length_le_of_subset hs
  have lt (i) (hi : i < c.next) : c.extend i < c.next := by
    rw [extend,ite_eq_left hi]
    exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem ((all_keys h _).mpr hi)) len
  intro a b e
  by_cases ha : a < c.next
  · have hb : b < c.next := by
      apply Classical.byContradiction; intro neg
      have eb : c.extend b = b := ite_eq_right neg
      have := lt a ha
      omega
    simp only [extend,ite_eq_left ha,ite_eq_left hb] at e
    have ma := (all_keys h a).mpr ha
    have mb := (all_keys h b).mpr hb
    have eq : c.keysAll[c.keysAll.idxOf a]? = c.keysAll[c.keysAll.idxOf b]? := by rw [e]
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ma),List.getElem_idxOf,
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mb),List.getElem_idxOf] at eq
    exact Option.some.inj eq
  · have ea : c.extend a = a := ite_eq_right ha
    by_cases hb : b < c.next
    · have := lt b hb; omega
    · have eb : c.extend b = b := ite_eq_right hb
      omega

theorem extend_key (h : cutInput (observed s) n 0 = some c) {i : Nat} (hi : i ∈ c.keys) :
    c.extend i = c.keys.idxOf i := by
  have hl := (((cut_keys _ h).2.2 _).mp hi).2.1
  simp [extend,hl,keysAll,List.idxOf_append,hi]

theorem extend_seen (h : cutInput (observed s) n 0 = some c) {i : Nat} (hi : i ∈ s) :
    c.extend i = c.rename i := by
  by_cases hl : i < c.next
  · rw [extend_key h (((cut_keys _ h).2.2 _).mpr ⟨Nat.zero_le _,hl,decide_eq_true hi⟩),rename,ite_eq_left hl]
  · simp [extend,rename,hl]

theorem extend_map (h : cutInput (observed s) n 0 = some c) :
    c.keys.map c.extend = List.range' 0 c.keys.length := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_map,extend_key h (List.getElem_mem ..),(cut_keys _ h).2.1.idxOf_getElem]
    simp

theorem select_store (vs : List Noun) (i : Nat) {m m' : Regs} (ha : Agr (· ∈ s) m m') :
    Agr (· ∈ s) (SkaModel.regsFrom i vs m)
      (putsL (select (observed s) i (List.range' i vs.length)) (select (observed s) i vs) m') := by
  induction vs generalizing i m m' with
  | nil => exact ha
  | cons v vs ih =>
    simp only [List.length_cons,List.range',select]
    split
    · apply ih (m := HoonMap.put m i (some v)) (m' := HoonMap.put m' i (some v)) (i+1)
      intro k hk
      rw [HoonMap.get_put,HoonMap.get_put,ha _ hk]
    · rename_i hn
      apply ih (m := HoonMap.put m i (some v)) (m' := m') (i+1)
      intro k hk
      have ne : k ≠ i := by rintro rfl; exact hn (decide_eq_true hk)
      rw [HoonMap.get_put,ite_eq_right ne,ha _ hk]

theorem selected (h : cutInput (observed s) n 0 = some c) {x : Noun} {vs : List Noun}
    (hs : SkaModel.split n x = some vs) :
    ∃ m : Regs, Agr (· ∈ s) (SkaModel.regsOf vs) m ∧
      RenRel c.extend m (SkaModel.regsOf (select (observed s) 0 vs)) := by
  refine ⟨putsL c.keys (select (observed s) 0 vs) HoonMap.empty,?_,?_⟩
  · rw [cut_positions _ h hs]
    exact select_store _ _ (fun _ _ => rfl)
  · have e := (cut_split _ h hs).2.1
    change RenRel _ _ (SkaModel.regsFrom 0 _ _)
    rw [regsFrom_putsL,← e,← extend_map h]
    exact putsL_ren (extend_inj h) _ _ _ _ (fun _ => by rw [HoonMap.get_empty,HoonMap.get_empty])

theorem ren_supported (h : cutInput (observed s) n 0 = some c) {bl : TM Blob} (hw : Supported bl s) :
    ∀ k, HoonMap.get (mapVals (renBlob c.rename) bl) k =
      (HoonMap.get bl k).map (renBlob c.extend) := by
  intro k
  rw [get_mapVals]
  cases e : HoonMap.get bl k with
  | none => rfl
  | some b =>
    have eq : ∀ i ∈ regs b, c.rename i = c.extend i := fun _ hi => (extend_seen h (hw _ _ e hi)).symm
    exact congrArg some (renBlob_congr _ _ _ (fun i hi => eq i (List.mem_append_left _ hi))
      (fun p hp i hi => eq i (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,hi⟩))))
      (fun i hi => eq i (List.mem_append_right _ (List.mem_append_right _ hi))))

end Cut
end Formalization.SkaModel.Worker

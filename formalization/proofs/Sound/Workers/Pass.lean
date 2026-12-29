import proofs.Sound.Workers.Successful

namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
variable {s : List Nat} {args kept : List (Option Nat)} {ps : List Nat}
    {m m' r : Map (Option Noun)}

theorem pass_loop (h : evalPassLoop args ps m = some r)
    (hne : ∀ i, some i ∈ args → i ∉ ps) (hk : keptBy (observed s) args ps = some kept)
    (ha : Agr (fun i => i ∈ s ∨ some i ∈ kept) m m') :
    ∃ r', evalPassLoop kept (ps.filter (observed s)) m' = some r' ∧ Agr (· ∈ s) r r' := by
  induction args generalizing ps kept m m' with
  | nil =>
    cases ps with
    | cons => cases hk
    | nil =>
      cases hk; cases h
      exact ⟨m',rfl,fun i hi => ha i (.inl hi)⟩
  | cons a args ih =>
    cases ps with
    | nil => cases hk
    | cons p ps =>
      simp only [evalPassLoop.eq_def] at h
      obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
      rw [keptBy] at hk
      obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp hk
      have hne' : ∀ i, some i ∈ args → i ∉ ps := fun i hi h =>
        hne i (.tail _ hi) (.tail _ h)
      by_cases hu : observed s p = true
      · rw [ite_eq_left hu] at ha ⊢
        rw [List.filter_cons_of_pos hu]
        have hx : ∃ v, w = HoonMap.put m p v ∧
            (match a with
             | none => some (poison p m')
             | some z => move z p m') = some (HoonMap.put m' p v) := by
          cases a with
          | none => cases hw; exact ⟨none,rfl,rfl⟩
          | some z =>
            obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hw
            exact ⟨v,rfl,by simp [move,← ha z (.inr List.mem_cons_self),hv]⟩
        obtain ⟨v,rfl,e⟩ := hx
        obtain ⟨r',hr,ag⟩ := ih (m' := HoonMap.put m' p v) h hne' ht
          (fun i hi => ha.put p v i (hi.imp_right (List.mem_cons_of_mem _)))
        refine ⟨r',?_,ag⟩
        cases a <;> simp only [evalPassLoop.eq_def] at e ⊢ <;> rw [e,Option.bind_some]; all_goals exact hr
      · rw [ite_eq_right hu] at ha ⊢
        rw [List.filter_cons_of_neg hu]
        apply ih h hne' ht
        intro i hi
        have ne : i ≠ p := by
          rintro rfl
          exact hi.elim (fun e => hu (decide_eq_true e)) (fun e =>
            hne i (List.mem_cons_of_mem _ ((kept_sub ht).subset e)) List.mem_cons_self)
        rw [← ha i hi]
        cases a with
        | none => cases hw; simp [poison,HoonMap.get_put,ne]
        | some z =>
          obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hw
          simp [HoonMap.get_put,ne]

theorem pass_kept (h : evalPass args ps m = some r)
    (hk : keptBy (observed s) args ps = some kept)
    (ha : Agr (fun i => i ∈ s ∨ some i ∈ kept) m m') :
    ∃ r', evalPass kept (ps.filter (observed s)) m' = some r' ∧ Agr (· ∈ s) r r' := by
  obtain ⟨hn,he⟩ := evalPass_check h
  unfold evalPass
  rw [ite_eq_left]
  · exact pass_loop he (fun i hi => hn _ hi _ rfl) hk ha
  · apply List.all_eq_true.mpr
    intro a h
    cases a with
    | none => rfl
    | some z =>
      have hz : z ∉ ps.filter (observed s) := fun e => hn _ ((kept_sub hk).subset h) z rfl (List.mem_filter.mp e).1
      simp only [Bool.not_eq_true']; exact (Bool.not_eq_true _).mp (fun e => hz (List.contains_iff_mem.mp e))

theorem edge_pass {D : LiveSets} {j j' : Jmp} {b : Blob}
    (hb : HoonMap.get bl j.there = some b) (hs : AtEdge bl D s j)
    (he : edge bl s j = some j') (h : evalPass j.args b.par m = some r)
    (ha : Agr (fun i => i ∈ s ∨ some i ∈ j'.args) m m') :
    ∃ r', evalPass j'.args (b.par.filter (observed (D j.there))) m' = some r' ∧
      Agr (· ∈ D j.there) r r' := by
  have ef : b.par.filter (observed (D j.there)) = b.par.filter (observed s) := by
    apply List.filter_congr
    intro i hi
    simp only [observed]
    simp [show i ∈ D j.there ↔ i ∈ s from ⟨fun h => hs.sub h,hs.par b hb i hi⟩]
  rw [ef]
  have hk : keptBy (observed s) j.args b.par = some j'.args := by
    simp only [edge,hb,bind,Option.bind_some,Option.bind_eq_some_iff] at he
    obtain ⟨p,hp,e⟩ := he
    cases e
    exact hp
  obtain ⟨r',hr,hg⟩ := pass_kept h hk ha
  exact ⟨r',hr,fun i hi => hg i (hs.sub hi)⟩

end Formalization.SkaModel.Worker

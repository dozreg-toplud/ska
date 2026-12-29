import proofs.Sound.Workers.Order

namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}

variable {l : Masks} {s t : List Nat}

theorem kept_sub {u : Nat → Bool} {xs ys : List (Option Nat)} {ps : List Nat}
    (h : keptBy u xs ps = some ys) : ys.Sublist xs := by
  induction xs generalizing ps ys with
  | nil => cases ps <;> cases h; exact .slnil
  | cons x xs ih =>
    cases ps with
    | nil => cases h
    | cons p ps =>
      rw [keptBy] at h
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
      split
      · exact .cons_cons _ (ih hw)
      · exact .cons _ (ih hw)

theorem edge_sub {j k : Jmp} (h : edge bl s j = some k) : (jmpRegs k).Sublist (jmpRegs j) := by
  simp only [edge,bind,Option.bind_eq_some_iff] at h
  obtain ⟨b,_,args,ha,e⟩ := h
  cases e
  exact (kept_sub ha).filterMap id

theorem actuals_sub (l : Masks) (b : Bell) (xs : List Nat) : (actuals l b xs).Sublist xs := by
  unfold actuals
  generalize 0 = i
  induction xs generalizing i with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [select]
    split
    · exact .cons_cons _ (ih _)
    · exact .cons _ (ih _)

theorem pole_sub (l : Masks) (p : Pole) : (poleRegs (trimPole l p)).Sublist (poleRegs p) := by
  cases p <;> simp only [trimPole,poleRegs] <;>
    first | exact List.Sublist.refl _ | exact actuals_sub _ _ _ | exact .cons_cons _ (actuals_sub _ _ _)

theorem finish_sub {f g : Termin} (h : finish l bl s f = some g) : (finRegs g).Sublist (finRegs f) := by
  cases f <;> simp only [finish,bind,Option.bind_eq_some_iff] at h
  all_goals first
    | obtain ⟨a,ha,b,hb,e⟩ := h; cases e
      simp only [finRegs]
      repeat apply List.Sublist.cons_cons
      exact (edge_sub ha).append (edge_sub hb)
    | obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h; exact edge_sub ha
    | cases h; exact actuals_sub _ _ _
    | cases h; exact List.Sublist.refl _

theorem body_source (l : Masks) (ops acc : List Pole) (s : List Nat) :
    (body l ops acc s).2 ⊆ ops.flatMap poleRegs ++ s := by
  induction ops generalizing acc s with
  | nil => exact List.Subset.refl _
  | cons p ps ih =>
    rw [body,List.flatMap_cons,List.append_assoc]
    intro x hx
    split at hx
    · rcases List.mem_append.mp (ih _ _ hx) with e|e
      · exact List.mem_append_right _ (List.mem_append_left _ e)
      · exact List.mem_append_right _ (List.mem_append_right _ e)
    · rcases List.mem_append.mp (ih _ _ hx) with e|e
      · exact List.mem_append_right _ (List.mem_append_left _ e)
      · rcases List.mem_append.mp e with e|e
        · exact List.mem_append_left _ ((pole_sub l p).subset e)
        · exact List.mem_append_right _ (List.mem_append_right _ e)

def slice (l : Masks) (ops : List Pole) (s : List Nat) := body l ops.reverse [] s

def liveIn (l : Masks) (b : Blob) (g : Termin) (s : List Nat) := (slice l b.body (finRegs g ++ s)).2

def edited (l : Masks) (b : Blob) (g : Termin) (s : List Nat) : Blob :=
  ⟨b.par.filter (observed (liveIn l b g s)), (slice l b.body (finRegs g ++ s)).1,g⟩

theorem live_source {b : Blob} {g : Termin} (h : finish l bl s b.fin = some g)
    {i : Nat} (hi : i ∈ liveIn l b g s) : i ∈ regs b ∨ i ∈ s := by
  rcases List.mem_append.mp (body_source l b.body.reverse [] _ hi) with e|e
  · obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp e
    exact .inl (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_,List.mem_reverse.mp hp,he⟩)))
  · rcases List.mem_append.mp e with e|e
    · exact .inl (List.mem_append_right _ (List.mem_append_right _ ((finish_sub h).subset e)))
    · exact .inr e

theorem live_sub (l : Masks) (b : Blob) (g : Termin) (s : List Nat) : s ⊆ liveIn l b g s :=
  (List.subset_append_right _ _).trans
    (supported_body l b.body.reverse [] (finRegs g ++ s) (List.nil_subset _)).1

theorem body_append (l : Masks) (a b acc : List Pole) (s : List Nat) :
    body l (a ++ b) acc s = body l b (body l a acc s).1 (body l a acc s).2 := by
  induction a generalizing acc s with
  | nil => rfl
  | cons op a ih =>
    rw [List.cons_append,body,body]
    split <;> exact ih _ _

theorem slice_cons (l : Masks) (p : Pole) (ops : List Pole) (s : List Nat) :
    slice l (p :: ops) s = (trimPole l p :: (slice l ops s).1,poleRegs (trimPole l p) ++ (slice l ops s).2) ∨
      ∃ d, safeAssign p = some d ∧ d ∉ (slice l ops s).2 ∧ slice l (p :: ops) s = slice l ops s := by
  unfold slice
  rw [List.reverse_cons,body_append]
  cases e : body l ops.reverse [] s with
  | mk acc saw =>
    cases h : safeAssign p with
    | none => left; simp [body,h]
    | some d =>
      by_cases hd : d ∈ saw
      · left; simp [body,h,observed,hd]
      · exact .inr ⟨d,rfl,hd,by simp [body,h,observed,hd]⟩

end Formalization.SkaModel.Worker

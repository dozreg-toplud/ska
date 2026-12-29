import proofs.Sound.Workers.Trim

/-!
# Monotonicity of worker parameter demand

The comparison always starts from the same raw SSA. No ordering on
rewritten instructions is needed. The order on the accumulated reads is
sublist, stronger than inclusion in the sets used by Hoon.
-/

namespace Formalization.SkaModel.Worker
open Opt

def Extends (small big : Masks) : Prop :=
  ∀ b i, small b i = true → big b i = true

variable {l l' : Masks} {s t : List Nat}

theorem actuals_mono (h : Extends l l') (b : Bell) (v : List Nat) :
    (actuals l b v).Sublist (actuals l' b v) := by
  unfold actuals
  generalize 0 = i
  induction v generalizing i with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [select]
    by_cases h1 : l b i = true
    · rw [ite_eq_left h1, ite_eq_left (h b i h1)]
      exact .cons_cons _ (ih _)
    · rw [ite_eq_right h1]
      split
      · exact .cons _ (ih _)
      · exact ih _

theorem pole_mono (h : Extends l l') (op : Pole) :
    (poleRegs (trimPole l op)).Sublist (poleRegs (trimPole l' op)) := by
  cases op <;> simp only [trimPole, poleRegs] <;>
    first | exact List.Sublist.refl _ | exact actuals_mono h _ _ | exact .cons_cons _ (actuals_mono h _ _)

theorem body_mono (h : Extends l l') (hs : s.Sublist t) (ops acc acc' : List Pole) :
    (body l ops acc s).2.Sublist (body l' ops acc' t).2 := by
  induction ops generalizing s t acc acc' with
  | nil => exact hs
  | cons op ops ih =>
    rw [body, body]
    split
    · split
      · exact ih hs _ _
      · exact ih (hs.trans (List.sublist_append_right _ _)) _ _
    · next hn =>
      split
      · next hd =>
        cases he : safeAssign op with
        | none => simp [he] at hd
        | some d =>
          simp [he, observed] at hn hd
          exact (hd (hs.subset hn)).elim
      · exact ih ((pole_mono h op).append hs) _ _

theorem kept_mono (hs : s.Sublist t) {args : List (Option Nat)} {par : List Nat} {xs ys}
    (hx : keptBy (observed s) args par = some xs) (hy : keptBy (observed t) args par = some ys) :
    xs.Sublist ys := by
  induction args generalizing par xs ys with
  | nil => cases par <;> simp [keptBy] at hx hy; subst xs ys; exact .slnil
  | cons x args ih =>
    cases par with
    | nil => simp [keptBy] at hx
    | cons p par =>
      rw [keptBy] at hx hy
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
      by_cases hp : p ∈ s
      · simp only [observed, hp, hs.subset hp, decide_true, ite_true]
        exact .cons_cons _ (ih ha hb)
      · simp only [observed, hp, decide_false, Bool.false_eq_true, ite_false]
        by_cases ht : p ∈ t
        · simp only [ht, decide_true, ite_true]; exact .cons _ (ih ha hb)
        · simp only [ht, decide_false, Bool.false_eq_true, ite_false]; exact ih ha hb

variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob}

theorem edge_mono (hs : s.Sublist t) {j a b : Jmp}
    (ha : edge bl s j = some a) (hb : edge bl t j = some b) :
    (jmpRegs a).Sublist (jmpRegs b) := by
  unfold edge at ha hb
  cases he : HoonMap.get bl j.there with
  | none => simp [he] at ha
  | some dest =>
    simp only [he, bind, Option.bind_some, Option.bind_eq_some_iff, pure, Option.some.injEq] at ha hb
    obtain ⟨xs, hx, rfl⟩ := ha
    obtain ⟨ys, hy, rfl⟩ := hb
    exact (kept_mono hs hx hy).filterMap id

theorem finish_mono (h : Extends l l') (hs : s.Sublist t) {f a b : Termin}
    (ha : finish l bl s f = some a) (hb : finish l' bl t f = some b) :
    (finRegs a).Sublist (finRegs b) := by
  cases f <;> simp only [finish, bind, Option.bind_eq_some_iff, pure, Functor.map, Option.map_eq_some_iff,
    Option.some.injEq] at ha hb
  all_goals first
    | subst a b; first | exact List.Sublist.refl _ | exact actuals_mono h _ _
    | obtain ⟨_, h₁, rfl⟩ := ha; obtain ⟨_, h₂, rfl⟩ := hb; exact edge_mono hs h₁ h₂
    | obtain ⟨_, h₁, _, h₂, rfl⟩ := ha
      obtain ⟨_, h₃, _, h₄, rfl⟩ := hb
      simp only [finRegs]
      repeat apply List.Sublist.cons_cons
      exact (edge_mono hs h₁ h₃).append (edge_mono hs h₂ h₄)

theorem walk_mono (h : Extends l l') (hs : s.Sublist t) {topo : List Nat}
    {m m' out out' : Map Blob} {a b : List Nat}
    (ha : walk l bl topo m s = some (out, a)) (hb : walk l' bl topo m' t = some (out', b)) :
    a.Sublist b := by
  induction topo generalizing s t m m' with
  | nil => simp [walk] at ha hb; exact ha.2 ▸ hb.2 ▸ hs
  | cons k ks ih =>
    rw [walk] at ha hb
    cases hg : HoonMap.get bl k with
    | none => simp [hg] at ha
    | some x =>
      simp only [hg, bind, Option.bind_some, Option.bind_eq_some_iff] at ha hb
      obtain ⟨_, hf, hr⟩ := ha
      obtain ⟨_, hf', hr'⟩ := hb
      exact ih (body_mono h ((finish_mono h hs hf hf').append hs) _ _ _) hr hr'

theorem demand_mono (hs : s.Sublist t) (width i : Nat) :
    demand width s i = true → demand width t i = true := by
  simp only [demand, observed, Bool.and_eq_true, decide_eq_true_eq]
  exact fun h => ⟨h.1, hs.subset h.2⟩

end Formalization.SkaModel.Worker

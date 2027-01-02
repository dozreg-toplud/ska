import proofs.Sound.Rets.RetsRet

/-!
# What the loop of `+rets-scc` reads of `rets.cache`

`+form-of` reads `rets.cache` at the bells that the nomm calls directly and that are not members of the SCC
(`+nomm-callees`), and nowhere else.  So the loop of `+rets-scc` gives the same forms on two tables that agree at
the callees of the members outside the SCC (`retsLoop_congr`).
-/

namespace Formalization
namespace SkaModel

open Nock

theorem rfold_congr {α β : Type} {f g : α → β → Option α} :
    ∀ (l : List β), (∀ x a, a ∈ l → f x a = g x a) → ∀ x, l.foldlM f x = l.foldlM g x := by
  intro l
  induction l with
  | nil => intro _ x; rfl
  | cons a l ih =>
    intro h x
    simp only [List.foldlM_cons]
    rw [h x a (List.mem_cons_self ..)]
    congr 1
    funext y
    exact ih (fun x b hb => h x b (List.mem_cons_of_mem _ hb)) y

section

variable {scc : List Bell} {loc : Loc} {ext ext' : Bell → Option Rets}

theorem formCall_congr (info : Option (Bell × Option Noun × SiteK))
    (h : ∀ c, c ∈ (match info with | some (b, _, _) => [b] | Option.none => []) → c ∉ scc → ext c = ext' c) :
    formCall scc loc ext info = formCall scc loc ext' info := by
  rcases info with _ | ⟨bl, _ | key, s⟩
  · rfl
  · simp only [formCall]
    by_cases hm : bl ∈ scc
    · rw [ite_eq_left hm, ite_eq_left hm]
    · rw [ite_eq_right hm, ite_eq_right hm, h bl (by simp) hm]
  · rfl

/-- **`+form-of` reads `rets.cache` at the direct callees outside the SCC only.** -/
theorem formGo_congr : ∀ (nm : Nomm), (∀ c, c ∈ nommCallees nm → c ∉ scc → ext c = ext' c) →
    ∀ sub, formGo scc loc ext nm sub = formGo scc loc ext' nm sub := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h sub
    simp only [formGo, ihp (fun c hc => h c (by simp [nommCallees, hc])),
      ihq (fun c hc => h c (by simp [nommCallees, hc]))]
  | n0 p => intro _ sub; simp only [formGo]
  | n1 p => intro _ sub; simp only [formGo]
  | n2 p q info ihp ihq =>
    intro h sub
    simp only [formGo, ihp (fun c hc => h c (by simp [nommCallees, hc])),
      ihq (fun c hc => h c (by simp [nommCallees, hc])),
      formCall_congr (loc := loc) info (fun c hc => h c (by simp only [nommCallees, List.mem_append]; exact Or.inl (Or.inl hc)))]
  | n3 p ih =>
    intro h sub
    simp only [formGo, ih (fun c hc => h c (by simp [nommCallees, hc]))]
  | n4 p ih =>
    intro h sub
    simp only [formGo, ih (fun c hc => h c (by simp [nommCallees, hc]))]
  | n5 p q ihp ihq =>
    intro h sub
    simp only [formGo, ihp (fun c hc => h c (by simp [nommCallees, hc])),
      ihq (fun c hc => h c (by simp [nommCallees, hc]))]
  | n6 p q r ihp ihq ihr =>
    intro h sub
    simp only [formGo, ihp (fun c hc => h c (by simp [nommCallees, hc])),
      ihq (fun c hc => h c (by simp [nommCallees, hc])),
      ihr (fun c hc => h c (by simp [nommCallees, hc]))]
  | n7 p q ihp ihq =>
    intro h sub
    simp only [formGo, ihp (fun c hc => h c (by simp [nommCallees, hc])),
      ihq (fun c hc => h c (by simp [nommCallees, hc]))]
  | n10 axe v q ihv ihq =>
    intro h sub
    simp only [formGo, ihv (fun c hc => h c (by simp [nommCallees, hc])),
      ihq (fun c hc => h c (by simp [nommCallees, hc]))]
  | n11s t q b ih =>
    intro h sub
    simp only [formGo, ih (fun c hc => h c (by simp [nommCallees, hc]))]
  | n11d t hh q b ihh ihq =>
    intro h sub
    simp only [formGo, ihh (fun c hc => h c (by simp [nommCallees, hc])),
      ihq (fun c hc => h c (by simp [nommCallees, hc]))]
  | n12 p q ihp ihq =>
    intro h sub
    simp only [formGo, ihp (fun c hc => h c (by simp [nommCallees, hc])),
      ihq (fun c hc => h c (by simp [nommCallees, hc]))]
  | mean p b q body k ihp ihq =>
    intro h sub
    simp only [formGo, ihp (fun c hc => h c (by simp [nommCallees, hc])),
      ihq (fun c hc => h c (by simp [nommCallees, hc]))]

end

section

variable {inl : Bell → Option Nomm} {hot : Bell → Bool} {scc : List Bell} {ext ext' : Bell → Option Rets}

/-- Two tables agree at the callees of the members that are outside the SCC. -/
def AgreeAt (inl : Bell → Option Nomm) (scc : List Bell) (ext ext' : Bell → Option Rets) : Prop :=
  ∀ m, m ∈ scc → ∀ nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∉ scc → ext c = ext' c

theorem retsStep_congr (x : Bool × Loc) (m : Bell)
    (h : ∀ nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∉ scc → ext c = ext' c) :
    retsStep inl hot scc ext x m = retsStep inl hot scc ext' x m := by
  unfold retsStep
  by_cases hh : hot m = true
  · rw [ite_eq_left hh, ite_eq_left hh]
  · rw [ite_eq_right hh, ite_eq_right hh]
    cases hnm : inl m with
    | none => rfl
    | some nm =>
      simp only [Option.bind_some, formOf]
      rw [formGo_congr nm (h nm hnm)]

theorem retsRound_congr (loc : Loc) (h : AgreeAt inl scc ext ext') :
    retsRound inl hot scc ext loc = retsRound inl hot scc ext' loc :=
  rfold_congr scc (fun x m hm => retsStep_congr x m (h m hm)) _

/-- **The loop of `+rets-scc` gives the same forms on two tables that agree at the callees outside the SCC.** -/
theorem retsLoop_congr (h : AgreeAt inl scc ext ext') : ∀ (fuel : Nat) (loc : Loc),
    retsLoop inl hot scc ext fuel loc = retsLoop inl hot scc ext' fuel loc := by
  intro fuel
  induction fuel with
  | zero => intro loc; simp only [retsLoop, retsRound_congr loc h]
  | succ fuel ih => intro loc; simp only [retsLoop, retsRound_congr loc h, ih]

end

end SkaModel
end Formalization

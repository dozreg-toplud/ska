import proofs.Sound.Rets.RetsSound
import proofs.Sound.Analysis.DatFacts

/-!
# `+rets-scc` returns

* `formGo_isSome`: `+form-of` returns on a nomm none of whose `%10` has the axis 0 (`Bake.NoEdit0`).  The one crash
  of the form arms is `(cap 0)`, and `+form-of` hands the axis 0 to `+form-edit` only.
* `retsLoop_isSome`, `retsFix_isSome`: the loop of `+rets-scc` returns: it has its own fuel.
* **`retsScc_isSome`**: `+rets-scc` returns, the recursion over the SCCs of the callees included, when a callee
  outside the SCC of its caller is lower in a rank (`KidRank`).  The bound of the model on the depth of that
  recursion is then any number above the rank.
* `retsScc_mono`: a larger bound does not move a result.
-/

namespace Formalization
namespace SkaModel

open Nock Bake

/-! ## Folds -/

theorem rfold_isSome {α β : Type} {f : α → β → Option α} :
    ∀ (l : List β) (x : α), (∀ x a, a ∈ l → (f x a).isSome = true) → (l.foldlM f x).isSome = true := by
  intro l
  induction l with
  | nil => intro x _; rfl
  | cons a l ih =>
    intro x h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x a (List.mem_cons_self ..))
    simp only [List.foldlM_cons, hy, Option.bind_eq_bind, Option.bind_some]
    exact ih y fun x b hb => h x b (List.mem_cons_of_mem _ hb)

theorem rfold_sub {α β : Type} {f g : α → β → Option α} :
    ∀ (l : List β), (∀ x a y, a ∈ l → f x a = some y → g x a = some y) →
      ∀ x y, l.foldlM f x = some y → l.foldlM g x = some y := by
  intro l
  induction l with
  | nil => intro _ x y h; exact h
  | cons a l ih =>
    intro hfg x y h
    simp only [List.foldlM_cons] at h ⊢
    obtain ⟨z, hz, h⟩ := obind h
    rw [hfg x a z (List.mem_cons_self ..) hz]
    exact ih (fun x b y hb => hfg x b y (List.mem_cons_of_mem _ hb)) z y h

/-! ## `+form-of` returns -/

section

variable {scc : List Bell} {loc : Loc} {ext : Bell → Option Rets}

theorem formTest_isSome (p : Nomm) (sub : ProdForm) : (formTest p sub).isSome = true := by
  cases p with
  | n3 p =>
    cases p with
    | n0 axe =>
      simp only [formTest]
      by_cases h : axe = 0
      · simp [h]
      · simp only [h, ite_false, Option.isSome_map]
        exact formKnow_isSome _ _ _ h
    | _ => simp [formTest]
  | _ => simp [formTest]

/-- **`+form-of` returns** on a nomm none of whose `%10` has the axis 0. -/
theorem formGo_isSome : ∀ (nm : Nomm), NoEdit0 nm → ∀ sub, (formGo scc loc ext nm sub).isSome = true := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ihp h.1 sub)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ihq h.2 a.2)
    simp [formGo, ha, hb]
  | n0 p =>
    intro _ sub
    by_cases h : p = 0
    · simp [formGo, h]
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (formKnow_isSome p sub false h)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (formSlot_isSome p s h)
      simp [formGo, h, hs, hx]
  | n1 p => intro _ sub; simp [formGo]
  | n2 p q info ihp ihq =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ihp h.1 sub)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ihq h.2 a.2)
    simp [formGo, ha, hb]
  | n3 p ih =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ih h sub)
    simp [formGo, ha]
  | n4 p ih =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ih h sub)
    simp [formGo, ha]
  | n5 p q ihp ihq =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ihp h.1 sub)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ihq h.2 a.2)
    simp [formGo, ha, hb]
  | n6 p q r ihp ihq ihr =>
    intro h sub
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (ihp h.1 sub)
    obtain ⟨yn, hyn⟩ := Option.isSome_iff_exists.mp (formTest_isSome p c.2)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ihq h.2.1 yn.1)
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (ihr h.2.2 yn.2)
    simp [formGo, hc, hyn, hy, hn]
  | n7 p q ihp ihq =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ihp h.1 sub)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ihq h.2 a.1)
    simp [formGo, ha, hb]
  | n10 axe v q ihv ihq =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ihv h.2.1 sub)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ihq h.2.2 a.2)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (formEdit_isSome axe a.1 b.1 h.1)
    simp [formGo, ha, hb, hx]
  | n11s t q b ih =>
    intro h sub
    simpa [formGo] using ih h sub
  | n11d t hh q b ihh ihq =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ihh h.1 sub)
    simpa [formGo, ha] using ihq h.2 a.2
  | n12 p q ihp ihq =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ihp h.1 sub)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ihq h.2 a.2)
    simp [formGo, ha, hb]
  | mean p b q body k ihp ihq =>
    intro h sub
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ihp h.1 sub)
    simpa [formGo, ha] using ihq h.2 a.2

end

/-! ## The loop returns -/

section

variable {inl : Bell → Option Nomm} {hot : Bell → Bool} {scc : List Bell} {ext : Bell → Option Rets}

/-- What the loop asks of a member: it has a driver, or `+inlined` gave it a nomm with no `%10` at the axis 0. -/
def MemRet (inl : Bell → Option Nomm) (hot : Bell → Bool) (m : Bell) : Prop :=
  hot m = true ∨ ∃ nm, inl m = some nm ∧ NoEdit0 nm

theorem retsStep_isSome (x : Bool × Loc) (m : Bell) (h : MemRet inl hot m) :
    (retsStep inl hot scc ext x m).isSome = true := by
  unfold retsStep
  by_cases hh : hot m = true
  · rw [ite_eq_left hh]; rfl
  · rw [ite_eq_right hh]
    rcases h with h | ⟨nm, hnm, hno⟩
    · exact absurd h hh
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp
        (formGo_isSome (scc := scc) (loc := x.2) (ext := ext) nm hno ProdForm.one)
      simp [hnm, formOf, ho]

theorem retsRound_isSome (loc : Loc) (h : ∀ m, m ∈ scc → MemRet inl hot m) :
    (retsRound inl hot scc ext loc).isSome = true :=
  rfold_isSome scc _ fun x m hm => retsStep_isSome x m (h m hm)

theorem retsLoop_isSome (h : ∀ m, m ∈ scc → MemRet inl hot m) :
    ∀ (fuel : Nat) (loc : Loc), (retsLoop inl hot scc ext fuel loc).isSome = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro loc
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (retsRound_isSome (ext := ext) loc h)
    simp [retsLoop, hres]
  | succ fuel ih =>
    intro loc
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (retsRound_isSome (ext := ext) loc h)
    unfold retsLoop
    rw [hres]
    simp only [Option.bind_some]
    split
    · exact ih res.2
    · rfl

theorem retsFix_isSome (ext : RTbl) (h : ∀ m, m ∈ scc → MemRet inl hot m) :
    (retsFix inl hot scc ext).isSome = true := by
  unfold retsFix
  rw [Option.isSome_map]
  exact retsLoop_isSome h _ _

end

/-! ## The recursion over the SCCs of the callees -/

/-- **A rank of the bells that the callees go down in**, on the bells `D` (those with code): a callee of a
member is in `D`, and it is in the SCC of the member or lower in the rank; the members of the SCC of a bell are in
`D`, at the rank of the bell, and have the same SCC (the same list: `~(tap in s)` of one set). -/
structure KidRank (D : Bell → Prop) (kids : Bell → List Bell) (S : Bell → List Bell) (rk : Bell → Nat) : Prop where
  kid : ∀ m c, D m → c ∈ kids m → D c ∧ (c ∈ S m ∨ rk c < rk m)
  self : ∀ c, D c → c ∈ S c
  cls : ∀ c m, D c → m ∈ S c → D m ∧ rk m = rk c ∧ S m = S c

section

variable {inl : Bell → Option Nomm} {hot : Bell → Bool} {kids : Bell → List Bell} {S : Bell → List Bell}
variable {D : Bell → Prop} {rk : Bell → Nat}

/-- **`+rets-scc` returns**, at a bound above the rank of the members. -/
theorem retsScc_isSome (hK : KidRank D kids S rk) (hinl : ∀ m, D m → ∃ nm, inl m = some nm ∧ NoEdit0 nm) :
    ∀ (fuel : Nat) (scc : List Bell) (rets : RTbl),
      (∀ m, m ∈ scc → D m ∧ rk m < fuel ∧ ∀ x, x ∈ S m → x ∈ scc) → fuel ≠ 0 →
      (retsScc inl hot kids S fuel scc rets).isSome = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; exact absurd rfl h
  | succ fuel ih =>
    intro scc rets hm _
    unfold retsScc
    split
    · rfl
    · have h1 : (scc.foldlM (fun rets m =>
          (inl m).bind fun _ =>
            (kids m).foldlM (fun rets c =>
              if c ∈ scc ∨ (rget rets c).isSome = true then some rets
              else retsScc inl hot kids S fuel (S c) rets) rets) rets).isSome = true := by
        refine rfold_isSome scc rets fun r m hmem => ?_
        obtain ⟨hD, hrk, hS⟩ := hm m hmem
        obtain ⟨nm, hnm, -⟩ := hinl m hD
        rw [hnm]
        simp only [Option.bind_some]
        refine rfold_isSome (kids m) r fun r c hc => ?_
        split
        · rfl
        · rename_i hno
          have hcs : c ∉ scc := fun h => hno (Or.inl h)
          obtain ⟨hDc, hdown⟩ := hK.kid m c hD hc
          have hlt : rk c < rk m := by
            rcases hdown with h | h
            · exact absurd (hS c h) hcs
            · exact h
          refine ih (S c) r (fun m' hm' => ?_) (by omega)
          obtain ⟨hD', hrk', hS'⟩ := hK.cls c m' hDc hm'
          exact ⟨hD', by omega, fun x hx => hS' ▸ hx⟩
      obtain ⟨rets1, h1⟩ := Option.isSome_iff_exists.mp h1
      rw [h1]
      simp only [Option.bind_some]
      exact retsFix_isSome rets1 fun m hmem => Or.inr (hinl m (hm m hmem).1)

/-- **A larger bound on the depth does not move a result of `+rets-scc`.** -/
theorem retsScc_mono : ∀ (fuel : Nat) (scc : List Bell) (rets r' : RTbl),
    retsScc inl hot kids S fuel scc rets = some r' → retsScc inl hot kids S (fuel + 1) scc rets = some r' := by
  intro fuel
  induction fuel with
  | zero => intro scc rets r' h; simp [retsScc] at h
  | succ fuel ih =>
    intro scc rets r' h
    unfold retsScc at h ⊢
    split
    · rename_i ha; rw [ite_eq_left ha] at h; exact h
    · rename_i ha
      rw [ite_eq_right ha] at h
      obtain ⟨rets1, h1, h⟩ := obind h
      have h2 := rfold_sub (g := fun rets m =>
          (inl m).bind fun _ =>
            (kids m).foldlM (fun rets c =>
              if c ∈ scc ∨ (rget rets c).isSome = true then some rets
              else retsScc inl hot kids S (fuel + 1) (S c) rets) rets) scc
        (fun r m y _ hy => by
          obtain ⟨nm, hnm, hy⟩ := obind hy
          rw [hnm]
          simp only [Option.bind_some]
          refine rfold_sub (kids m) (fun r c y _ hy => ?_) r y hy
          split
          · rename_i hc; rw [ite_eq_left hc] at hy; exact hy
          · rename_i hc; rw [ite_eq_right hc] at hy; exact ih _ _ _ hy) rets rets1 h1
      rw [h2]
      exact h

end

end SkaModel
end Formalization

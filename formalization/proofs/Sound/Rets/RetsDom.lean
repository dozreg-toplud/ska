import proofs.Sound.Rets.RetsCongr

/-!
# The keys of `rets.cache`

What `+rets-scc` does to the keys of `rets.cache`, with a rank that the callees go down in (`KidRank`).

* `RetsGood`: the keys have code, an SCC is in the table wholly or not at all, the callees of a key are keys, and
  every entry is what the loop of `+rets-scc` gives for the SCC of its bell on the table itself.
* **`retsScc_spec`**: `+rets-scc` keeps `RetsGood` and every entry it found (`RetsExt`), the members of the SCC it was
  given are keys afterwards, and a new key is at the rank of a member or below.
* `retsScc_cover`: afterwards every member and every callee of a member is a key: `(~(got by rets.cache) b)` of
  `member` and `+callee-rets` find their entries.
* **`retsGood_agree`**: two tables with `RetsGood` have the same entry at a bell that is a key of both.  The entry of
  a bell is a function of the tables that `+rets-scc` reads, whichever poke or callee asked for it first.

An SCC stays whole because `+rets-scc` writes all the members at once, and writes them only when one of them has
no entry; by `RetsGood` none has one then, and the SCCs of the callees that are done first are lower in the rank.
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## Folds -/

theorem rfold_inv {α β : Type} {f : α → β → Option α} {I : α → Prop} :
    ∀ (l : List β), (∀ x a x', a ∈ l → I x → f x a = some x' → I x') →
      ∀ x x', I x → l.foldlM f x = some x' → I x' := by
  intro l
  induction l with
  | nil => intro _ x x' hx h; simp only [List.foldlM_nil] at h; cases h; exact hx
  | cons a l ih =>
    intro hf x x' hx h
    simp only [List.foldlM_cons] at h
    obtain ⟨y, hy, h⟩ := obind h
    exact ih (fun x b x' hb => hf x b x' (List.mem_cons_of_mem _ hb)) y x'
      (hf x a y (List.mem_cons_self ..) hx hy) h

/-- A fold that keeps `I`, where the step at `a` leaves `Q a` and the later steps keep it. -/
theorem rfold_prog {α β : Type} {f : α → β → Option α} {I : α → Prop} {Q : β → α → Prop} :
    ∀ (l : List β), (∀ x a x', a ∈ l → I x → f x a = some x' → I x' ∧ Q a x') →
      (∀ x a b x', b ∈ l → I x → Q a x → f x b = some x' → Q a x') →
      ∀ x x', I x → l.foldlM f x = some x' → I x' ∧ ∀ a, a ∈ l → Q a x' := by
  intro l
  induction l with
  | nil =>
    intro _ _ x x' hx h
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨hx, fun a ha => by cases ha⟩
  | cons a l ih =>
    intro hf hQ x x' hx h
    simp only [List.foldlM_cons] at h
    obtain ⟨y, hy, h⟩ := obind h
    obtain ⟨hIy, hQa⟩ := hf x a y (List.mem_cons_self ..) hx hy
    obtain ⟨hI', hQl⟩ := ih (fun x b x' hb => hf x b x' (List.mem_cons_of_mem _ hb))
      (fun x c b x' hb => hQ x c b x' (List.mem_cons_of_mem _ hb)) y x' hIy h
    have hQa' : Q a x' :=
      (rfold_inv (I := fun z => I z ∧ Q a z) l
        (fun z b z' hb hz hzb => ⟨(hf z b z' (List.mem_cons_of_mem _ hb) hz.1 hzb).1,
          hQ z a b z' (List.mem_cons_of_mem _ hb) hz.1 hz.2 hzb⟩) y x' ⟨hIy, hQa⟩ h).2
    refine ⟨hI', fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with e | hc
    · rw [e]; exact hQa'
    · exact hQl c hc

/-! ## Tables -/

/-- The bell has an entry. -/
def RetsHas (r : RTbl) (b : Bell) : Prop := (rget r b).isSome = true

/-- Every entry of `r` is an entry of `r'`. -/
def RetsExt (r r' : RTbl) : Prop := ∀ b v, rget r b = some v → rget r' b = some v

theorem RetsExt.refl (r : RTbl) : RetsExt r r := fun _ _ h => h

theorem RetsExt.trans {a b c : RTbl} (h1 : RetsExt a b) (h2 : RetsExt b c) : RetsExt a c := fun x v h => h2 x v (h1 x v h)

theorem RetsExt.has {r r' : RTbl} (h : RetsExt r r') {b : Bell} (hb : RetsHas r b) : RetsHas r' b := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hb
  unfold RetsHas
  rw [h b v hv]
  rfl

/-- **What holds of `rets.cache`**: a key is a bell of `D` (it has code), its SCC is in the table wholly, its
callees are keys, and its entry is what the loop of `+rets-scc` gives for its SCC on the table itself. -/
structure RetsGood (inl : Bell → Option Nomm) (hot : Bell → Bool) (D : Bell → Prop) (kids S : Bell → List Bell)
    (r : RTbl) : Prop where
  dom : ∀ b, RetsHas r b → D b
  whole : ∀ b, RetsHas r b → ∀ m, m ∈ S b → RetsHas r m
  closed : ∀ b, RetsHas r b → ∀ c, c ∈ kids b → RetsHas r c
  fixed : ∀ b v, rget r b = some v →
    ∃ loc, retsLoop inl hot (S b) (rget r) retsFuel (retsLoc0 hot (S b)) = some loc ∧ v = retsOf loc b

theorem retsGood_nil (inl : Bell → Option Nomm) (hot : Bell → Bool) (D : Bell → Prop) (kids S : Bell → List Bell) :
    RetsGood inl hot D kids S [] :=
  ⟨fun b h => by simp [RetsHas, rget] at h, fun b h => by simp [RetsHas, rget] at h,
    fun b h => by simp [RetsHas, rget] at h, fun b v h => by simp [rget] at h⟩

/-- What `+rets-scc` on `scc` leaves, from the table `r`. -/
structure RetsLeft (inl : Bell → Option Nomm) (hot : Bell → Bool) (D : Bell → Prop) (kids S : Bell → List Bell)
    (rk : Bell → Nat) (scc : List Bell) (r r' : RTbl) : Prop where
  good : RetsGood inl hot D kids S r'
  ext : RetsExt r r'
  mem : ∀ m, m ∈ scc → RetsHas r' m
  new : ∀ b, RetsHas r' b → RetsHas r b ∨ ∃ m, m ∈ scc ∧ rk b ≤ rk m

/-- Inside `+rets-scc` on `scc`, behind some of the callees: a new key is strictly below the members. -/
structure RetsMid (inl : Bell → Option Nomm) (hot : Bell → Bool) (D : Bell → Prop) (kids S : Bell → List Bell)
    (rk : Bell → Nat) (scc : List Bell) (r x : RTbl) : Prop where
  good : RetsGood inl hot D kids S x
  ext : RetsExt r x
  new : ∀ b, RetsHas x b → RetsHas r b ∨ ∃ m, m ∈ scc ∧ rk b < rk m

section

variable {inl : Bell → Option Nomm} {hot : Bell → Bool} {kids : Bell → List Bell} {S : Bell → List Bell}
variable {D : Bell → Prop} {rk : Bell → Nat}

/-- **`+rets-scc` and the keys.** -/
theorem retsScc_spec (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m) :
    ∀ (fuel : Nat) (scc : List Bell) (r r' : RTbl),
      (∀ m, m ∈ scc → D m ∧ S m = scc) → RetsGood inl hot D kids S r →
      retsScc inl hot kids S fuel scc r = some r' → RetsLeft inl hot D kids S rk scc r r' := by
  intro fuel
  induction fuel with
  | zero => intro scc r r' _ _ h; simp [retsScc] at h
  | succ fuel ih =>
    intro scc r r' hcl hg h
    unfold retsScc at h
    split at h
    · rename_i hall
      cases h
      exact ⟨hg, RetsExt.refl r, fun m hm => List.all_eq_true.mp hall m hm, fun b hb => Or.inl hb⟩
    · rename_i hall
      obtain ⟨r1, h1, h⟩ := obind h
      -- one callee
      have stepc : ∀ (m : Bell), m ∈ scc → ∀ (x : RTbl) (c : Bell) (x' : RTbl), c ∈ kids m →
          RetsMid inl hot D kids S rk scc r x →
          (if c ∈ scc ∨ (rget x c).isSome = true then some x else retsScc inl hot kids S fuel (S c) x) = some x' →
          RetsMid inl hot D kids S rk scc r x' ∧ RetsExt x x' ∧ (c ∈ scc ∨ RetsHas x' c) := by
        intro m hm x c x' hc hx hx'
        split at hx'
        · rename_i hcond
          cases hx'
          exact ⟨hx, RetsExt.refl _, hcond⟩
        · rename_i hcond
          have hcs : c ∉ scc := fun h => hcond (Or.inl h)
          obtain ⟨hDm, hSm⟩ := hcl m hm
          obtain ⟨hDc, hdown⟩ := hK.kid m c hDm hc
          have hlt : rk c < rk m := by
            rcases hdown with h | h
            · exact absurd (hSm ▸ h) hcs
            · exact h
          have hst := ih (S c) x x'
            (fun m' hm' => ⟨(hK.cls c m' hDc hm').1, (hK.cls c m' hDc hm').2.2⟩) hx.good hx'
          refine ⟨⟨hst.good, hx.ext.trans hst.ext, fun b hb => ?_⟩, hst.ext, Or.inr (hst.mem c (hK.self c hDc))⟩
          rcases hst.new b hb with h | ⟨m', hm', hle⟩
          · exact hx.new b h
          · have := (hK.cls c m' hDc hm').2.1
            exact Or.inr ⟨m, hm, by omega⟩
      -- one member
      have stepm : ∀ (x : RTbl) (m : Bell) (x' : RTbl), m ∈ scc → RetsMid inl hot D kids S rk scc r x →
          ((inl m).bind fun _ =>
            (kids m).foldlM (fun rets c =>
              if c ∈ scc ∨ (rget rets c).isSome = true then some rets
              else retsScc inl hot kids S fuel (S c) rets) x) = some x' →
          RetsMid inl hot D kids S rk scc r x' ∧ RetsExt x x' ∧ ∀ c, c ∈ kids m → c ∈ scc ∨ RetsHas x' c := by
        intro x m x' hm hx hx'
        obtain ⟨nm, -, hx'⟩ := obind hx'
        have hp := rfold_prog (I := fun z => RetsMid inl hot D kids S rk scc r z ∧ RetsExt x z)
          (Q := fun c z => c ∈ scc ∨ RetsHas z c) (kids m)
          (fun z c z' hc hz hz' => by
            obtain ⟨a1, a2, a3⟩ := stepc m hm z c z' hc hz.1 hz'
            exact ⟨⟨a1, hz.2.trans a2⟩, a3⟩)
          (fun z a c z' hc hz hq hz' => by
            obtain ⟨-, a2, -⟩ := stepc m hm z c z' hc hz.1 hz'
            exact hq.imp id (fun h => a2.has h))
          x x' ⟨hx, RetsExt.refl x⟩ hx'
        exact ⟨hp.1.1, hp.1.2, hp.2⟩
      -- the walk over the members
      have hw := rfold_prog (I := fun z => RetsMid inl hot D kids S rk scc r z)
        (Q := fun m z => ∀ c, c ∈ kids m → c ∈ scc ∨ RetsHas z c) scc
        (fun z m z' hm hz hz' => by
          obtain ⟨a1, -, a3⟩ := stepm z m z' hm hz hz'
          exact ⟨a1, a3⟩)
        (fun z a m z' hm hz hq hz' => by
          obtain ⟨-, a2, -⟩ := stepm z m z' hm hz hz'
          exact fun c hc => (hq c hc).imp id (fun h => a2.has h))
        r r1 ⟨hg, RetsExt.refl r, fun b hb => Or.inl hb⟩ h1
      obtain ⟨hmid, hkids⟩ := hw
      -- no member has an entry yet
      have hnone : ∀ m, m ∈ scc → ¬ RetsHas r1 m := by
        intro m hm hhas
        obtain ⟨hDm, hSm⟩ := hcl m hm
        rcases hmid.new m hhas with h | ⟨m', hm', hlt⟩
        · apply hall
          exact List.all_eq_true.mpr fun x hx => hg.whole m h x (hSm ▸ hx)
        · have := (hK.cls m m' hDm (hSm ▸ hm')).2.1
          omega
      -- the fixed point writes the members
      unfold retsFix at h
      obtain ⟨loc, hloc, rfl⟩ := omap h
      have hget : ∀ b, rget (retsNew loc scc ++ r1) b = if b ∈ scc then some (retsOf loc b) else rget r1 b :=
        rget_append_new loc scc r1
      have hup : ∀ b, RetsHas r1 b → RetsHas (retsNew loc scc ++ r1) b := by
        intro b hb
        unfold RetsHas
        rw [hget]
        split
        · rfl
        · exact hb
      have hmem : ∀ m, m ∈ scc → RetsHas (retsNew loc scc ++ r1) m := by
        intro m hm
        unfold RetsHas
        rw [hget, ite_eq_left hm]
        rfl
      have hdn : ∀ b, RetsHas (retsNew loc scc ++ r1) b → b ∈ scc ∨ RetsHas r1 b := by
        intro b hb
        by_cases hm : b ∈ scc
        · exact Or.inl hm
        · unfold RetsHas at hb
          rw [hget, ite_eq_right hm] at hb
          exact Or.inr hb
      refine ⟨⟨fun b hb => ?_, fun b hb m hm => ?_, fun b hb c hc => ?_, fun b v hv => ?_⟩, fun b v hv => ?_, hmem,
        fun b hb => ?_⟩
      · rcases hdn b hb with h | h
        · exact (hcl b h).1
        · exact hmid.good.dom b h
      · rcases hdn b hb with h | h
        · exact hmem m ((hcl b h).2 ▸ hm)
        · exact hup m (hmid.good.whole b h m hm)
      · rcases hdn b hb with h | h
        · rcases hkids b h c hc with h' | h'
          · exact hmem c h'
          · exact hup c h'
        · exact hup c (hmid.good.closed b h c hc)
      · rw [hget] at hv
        by_cases hm : b ∈ scc
        · rw [ite_eq_left hm] at hv
          cases hv
          refine ⟨loc, ?_, rfl⟩
          rw [(hcl b hm).2]
          exact (retsLoop_congr (fun m _ nm _ c _ hcs => by rw [hget, ite_eq_right hcs]) _ _).trans hloc
        · rw [ite_eq_right hm] at hv
          obtain ⟨loc', hloc', hv'⟩ := hmid.good.fixed b v hv
          refine ⟨loc', ?_, hv'⟩
          refine (retsLoop_congr (fun m hmS nm hnm c hc _ => ?_) _ _).trans hloc'
          have hbh : RetsHas r1 b := by unfold RetsHas; rw [hv]; rfl
          have hch : RetsHas r1 c := hmid.good.closed m (hmid.good.whole b hbh m hmS) c (hsub m nm hnm c hc)
          rw [hget, ite_eq_right (fun hcs => hnone c hcs hch)]
      · have h1v := hmid.ext b v hv
        rw [hget]
        by_cases hm : b ∈ scc
        · exact absurd (show RetsHas r1 b by unfold RetsHas; rw [h1v]; rfl) (hnone b hm)
        · rw [ite_eq_right hm]; exact h1v
      · rcases hdn b hb with h | h
        · exact Or.inr ⟨b, h, Nat.le_refl _⟩
        · rcases hmid.new b h with h' | ⟨m, hm, hlt⟩
          · exact Or.inl h'
          · exact Or.inr ⟨m, hm, Nat.le_of_lt hlt⟩

/-- **The cover**: behind `+rets-scc` on an SCC, every member and every callee of a member has an entry. -/
theorem retsScc_cover (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    {fuel : Nat} {scc : List Bell} {r r' : RTbl}
    (hcl : ∀ m, m ∈ scc → D m ∧ S m = scc) (hg : RetsGood inl hot D kids S r)
    (h : retsScc inl hot kids S fuel scc r = some r') :
    ∀ m, m ∈ scc → RetsHas r' m ∧ ∀ c, c ∈ kids m → RetsHas r' c := by
  have hst := retsScc_spec hK hsub fuel scc r r' hcl hg h
  exact fun m hm => ⟨hst.mem m hm, hst.good.closed m (hst.mem m hm)⟩

/-- **Two tables of `+rets-scc` agree where both have an entry.** -/
theorem retsGood_agree (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m) {r1 r2 : RTbl}
    (h1 : RetsGood inl hot D kids S r1) (h2 : RetsGood inl hot D kids S r2) :
    ∀ (n : Nat) (b : Bell) (v1 v2 : Rets), rk b ≤ n → rget r1 b = some v1 → rget r2 b = some v2 → v1 = v2 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro b v1 v2 hn e1 e2
    have hb1 : RetsHas r1 b := by unfold RetsHas; rw [e1]; rfl
    have hb2 : RetsHas r2 b := by unfold RetsHas; rw [e2]; rfl
    obtain ⟨l1, hl1, rfl⟩ := h1.fixed b v1 e1
    obtain ⟨l2, hl2, rfl⟩ := h2.fixed b v2 e2
    have hDb := h1.dom b hb1
    have hc : retsLoop inl hot (S b) (rget r1) retsFuel (retsLoc0 hot (S b)) =
        retsLoop inl hot (S b) (rget r2) retsFuel (retsLoc0 hot (S b)) := by
      refine retsLoop_congr (fun m hm nm hnm c hc hcs => ?_) _ _
      obtain ⟨hDm, hrm, hSm⟩ := hK.cls b m hDb hm
      obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp
        (h1.closed m (h1.whole b hb1 m hm) c (hsub m nm hnm c hc))
      obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp
        (h2.closed m (h2.whole b hb2 m hm) c (hsub m nm hnm c hc))
      have hlt : rk c < rk b := by
        rcases (hK.kid m c hDm (hsub m nm hnm c hc)).2 with h | h
        · exact absurd (hSm ▸ h) hcs
        · omega
      rw [hw1, hw2, ih (rk c) (by omega) c w1 w2 (Nat.le_refl _) hw1 hw2]
    rw [hc] at hl1
    cases hl1.symm.trans hl2
    rfl

end

end SkaModel
end Formalization

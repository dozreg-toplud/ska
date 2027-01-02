import proofs.Sound.Rets.RetsInv

/-!
# `+rets-scc` at several SCCs

`retsAll`: `+rets-scc` at the SCCs of a list, one after the other.

* `retsAll_good`: it keeps `RetsGood` and every entry, and behind it every member of a listed SCC and every
  callee of such a member has an entry (the cover: `(~(got by rets.cache) b)` of `member` and `+callee-rets`
  find their entries).
* `retsAll_inv`: it keeps the invariant `RetsInv`, with the members of the listed SCCs allowed into `nary.cache`.
* `retsAll_isSome`: it returns, at a bound above the ranks.
* **`retsAll_agree`**: two runs from one table, over any two lists, give the same entry at a bell that both
  have.
-/

namespace Formalization
namespace SkaModel

open Nock Bake

section

variable {lib : Lib} {code : Bell → Option Nomm}
variable {inl : Bell → Option Nomm} {hot : Bell → Bool} {kids : Bell → List Bell} {S : Bell → List Bell}
variable {D : Bell → Prop} {rk : Bell → Nat} {nary : Bell → Prop}

/-- **`+rets-scc` at several SCCs and the keys.** -/
theorem retsAll_good (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    {fuel : Nat} {l : List (List Bell)} {r r' : RTbl} (hcl : ∀ X, X ∈ l → ∀ m, m ∈ X → D m ∧ S m = X)
    (hg : RetsGood inl hot D kids S r) (hr : retsAll inl hot kids S fuel l r = some r') :
    RetsGood inl hot D kids S r' ∧ RetsExt r r' ∧
      ∀ X, X ∈ l → ∀ m, m ∈ X → RetsHas r' m ∧ ∀ c, c ∈ kids m → RetsHas r' c := by
  have hp := rfold_prog (I := fun z => RetsGood inl hot D kids S z ∧ RetsExt r z)
    (Q := fun X z => ∀ m, m ∈ X → RetsHas z m ∧ ∀ c, c ∈ kids m → RetsHas z c) l
    (fun z X z' hX hz hz' => by
      have hst := retsScc_spec hK hsub fuel X z z' (hcl X hX) hz.1 hz'
      exact ⟨⟨hst.good, hz.2.trans hst.ext⟩, fun m hm => ⟨hst.mem m hm, hst.good.closed m (hst.mem m hm)⟩⟩)
    (fun z X Y z' hY hz hq hz' => by
      have hst := retsScc_spec hK hsub fuel Y z z' (hcl Y hY) hz.1 hz'
      exact fun m hm => ⟨hst.ext.has (hq m hm).1, fun c hc => hst.ext.has ((hq m hm).2 c hc)⟩)
    r r' ⟨hg, RetsExt.refl r⟩ hr
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

/-- `+rets-scc` at several SCCs keeps "every entry is true" (P1). -/
theorem retsAll_sound (hc : CodeOK lib code)
    (hinl : ∀ m nm, inl m = some nm → Annot lib code (Fits m.less) m.fol nm)
    {fuel : Nat} {l : List (List Bell)} {r r' : RTbl} (hs : RetsAllSound lib (rget r))
    (hr : retsAll inl hot kids S fuel l r = some r') : RetsAllSound lib (rget r') :=
  rfold_keeps (I := fun z => RetsAllSound lib (rget z))
    (fun z X z' hz hz' => retsScc_sound hc hinl fuel X z z' hz hz') l r r' hs hr

/-- **`+rets-scc` at several SCCs keeps the invariant of `rets.cache`**; behind it the members of the listed
SCCs may enter `nary.cache`. -/
theorem retsAll_inv (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    (hc : CodeOK lib code) (hinl : ∀ m nm, inl m = some nm → Annot lib code (Fits m.less) m.fol nm)
    {fuel : Nat} {l : List (List Bell)} {r r' : RTbl} (hcl : ∀ X, X ∈ l → ∀ m, m ∈ X → D m ∧ S m = X)
    (h : RetsInv lib inl hot D kids S nary r) (hr : retsAll inl hot kids S fuel l r = some r') :
    RetsInv lib inl hot D kids S (fun b => nary b ∨ ∃ X, X ∈ l ∧ b ∈ X) r' ∧ RetsExt r r' := by
  obtain ⟨hg, he, hcov⟩ := retsAll_good hK hsub hcl h.good hr
  refine ⟨⟨hg, retsAll_sound hc hinl h.sound hr, fun b hb => ?_⟩, he⟩
  rcases hb with hb | ⟨X, hX, hb⟩
  · exact he.has (h.nary b hb)
  · exact (hcov X hX b hb).1

/-- **`+rets-scc` at several SCCs returns**, at a bound above the ranks of the members. -/
theorem retsAll_isSome (hK : KidRank D kids S rk) (hinl : ∀ m, D m → ∃ nm, inl m = some nm ∧ NoEdit0 nm)
    {fuel : Nat} (l : List (List Bell)) (r : RTbl)
    (hcl : ∀ X, X ∈ l → ∀ m, m ∈ X → D m ∧ rk m < fuel ∧ S m = X) (hf : fuel ≠ 0) :
    (retsAll inl hot kids S fuel l r).isSome = true :=
  rfold_isSome l r fun z X hX =>
    retsScc_isSome hK hinl fuel X z
      (fun m hm => ⟨(hcl X hX m hm).1, (hcl X hX m hm).2.1, fun _ hx => (hcl X hX m hm).2.2 ▸ hx⟩) hf

/-- **Two runs of `+rets-scc` from one table agree where both have an entry.** -/
theorem retsAll_agree (hK : KidRank D kids S rk)
    (hsub : ∀ m nm, inl m = some nm → ∀ c, c ∈ nommCallees nm → c ∈ kids m)
    {f1 f2 : Nat} {l1 l2 : List (List Bell)} {r ra rb : RTbl}
    (hcl1 : ∀ X, X ∈ l1 → ∀ m, m ∈ X → D m ∧ S m = X) (hcl2 : ∀ X, X ∈ l2 → ∀ m, m ∈ X → D m ∧ S m = X)
    (hg : RetsGood inl hot D kids S r) (ha : retsAll inl hot kids S f1 l1 r = some ra)
    (hb : retsAll inl hot kids S f2 l2 r = some rb) {b : Bell} {v1 v2 : Rets}
    (e1 : rget ra b = some v1) (e2 : rget rb b = some v2) : v1 = v2 :=
  retsGood_agree hK hsub (retsAll_good hK hsub hcl1 hg ha).1 (retsAll_good hK hsub hcl2 hg hb).1
    (rk b) b v1 v2 (Nat.le_refl _) e1 e2

end

end SkaModel
end Formalization

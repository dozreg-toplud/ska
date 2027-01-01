import proofs.Sound.Rets.RetsDom
import proofs.Sound.Compile.FinEnvTab

/-!
# A function that hands back an atom at a returning leaf returns one noun

`+run` asserts `?>  =(~ mine)` where it compiles `[%3 p]`, `[%4 p]` or `[%5 p q]` toward the goal `%done`: such a
leaf hands back an atom in one register, so the function must return one noun.  The goal `%done` reaches a
formula from the root through both branches of a `%6`, the second formula of a `%7`, and the formula under a
hint (`tailAtom`: a `%3`, `%4` or `%5` stands at such a place).

The assert never fires, because `+rets-scc` gives such a function the shape `~`:

* `+form-of` gives `[%3 p]`, `[%4 p]`, `[%5 p q]` the form `%a` whatever the forms of `p` and `q` are, also `%top`;
* a `%7` and a hint have the form of their last formula;
* at a `%6` a branch of the form `%a` or `%one` is never taken for a branch that does not return (only `%top`
  is), and `+form-meet` of `%a` or `%one` with a form that is not `%top` is `%a` or `%one`
  (`formMeet_flat`);

so the form of the whole formula is `%a` or `%one` (`formGo_tailAtom`), `+form-cap` leaves it, and `+form-rets`
of it is `~`.  A member with a driver has `%one`, and when the fuel of the loop runs out every member has `~`.

* **`RetsGood.tailAtom_one`**: an entry of `rets.cache` whose bell has an inlined nomm with such a leaf is `~`.

The attempt to refute it by hand, before the proof: a member whose shape is a pair needs the root form `[%c ..]`;
a returning leaf `[%3 ..]` under a `%6` whose other branch is a cons gives `(form-meet %a [%c ..])`, which is
`%one` (one side an atom); the same leaf whose own formula crashes, `[%3 [%0 0]]`, still has the form `%a`, not
`%top`, so the cons of the other branch does not win; under a `%7` whose first formula crashes the leaf is
`%a` again.  No formula found, and the proof below found none.
-/

namespace Formalization
namespace SkaModel

open Nock

-- `tailAtom` is defined in `proofs/Sound/Compile/FinEnvTab.lean`, beside the cover of `rets.cache` that names it.

/-- The forms `%a` and `%one`: a product that is returned, in one register. -/
def FlatForm (f : ProdForm) : Prop := f = ProdForm.a ∨ f = ProdForm.one

theorem FlatForm.ne_top {f : ProdForm} (h : FlatForm f) : f ≠ ProdForm.top := by
  rcases h with rfl | rfl <;> (intro e; cases e)

/-- `+form-cap` leaves `%a` and `%one`. -/
theorem FlatForm.cap {f : ProdForm} (h : FlatForm f) (d : Nat) : formCap f d = f := by
  rcases h with rfl | rfl <;> cases d <;> rfl

/-- `+form-rets` of `%a` and of `%one` is `~`. -/
theorem FlatForm.rets {f : ProdForm} (h : FlatForm f) : formRets f = Rets.one := by
  rcases h with rfl | rfl <;> rfl

/-- **The meet with `%a` or `%one`**, of two forms neither of which is `%top`, is `%a` or `%one`. -/
theorem formMeet_flat (d : Nat) {fa fb : ProdForm} (h : FlatForm fa ∨ FlatForm fb) (ha : fa ≠ ProdForm.top)
    (hb : fb ≠ ProdForm.top) : FlatForm (formMeet fa fb d) := by
  unfold formMeet
  rw [ite_eq_right ha, ite_eq_right hb]
  by_cases h3 : fa = fb
  · subst h3; rw [ite_eq_left rfl]; exact h.elim id id
  rw [ite_eq_right h3]
  by_cases h4 : (formAtom fa && formAtom fb) = true
  · rw [ite_eq_left h4]; exact Or.inl rfl
  rw [ite_eq_right h4]
  by_cases h5 : (formAtom fa || formAtom fb) = true
  · rw [ite_eq_left h5]; exact Or.inr rfl
  rw [ite_eq_right h5]
  by_cases h6 : fa = ProdForm.one ∨ fb = ProdForm.one
  · rw [ite_eq_left h6]; exact Or.inr rfl
  exfalso
  rcases h with (rfl | rfl) | (rfl | rfl)
  · exact h5 rfl
  · exact h6 (Or.inl rfl)
  · exact h5 (by simp [formAtom])
  · exact h6 (Or.inr rfl)

section

variable {scc : List Bell} {loc : Bell → Option ProdForm} {ext : Bell → Option Rets}

/-- **The form of a formula with a `%3`, `%4` or `%5` at a returning leaf is `%a` or `%one`.** -/
theorem formGo_tailAtom : ∀ (nm : Nomm), tailAtom nm = true → ∀ (sub : ProdForm) (x : ProdForm × ProdForm),
    formGo scc loc ext nm sub = some x → FlatForm x.1
  | Nomm.n3 p, _, sub, x, h => by
    unfold formGo at h
    obtain ⟨a, -, rfl⟩ := omap h
    exact Or.inl rfl
  | Nomm.n4 p, _, sub, x, h => by
    unfold formGo at h
    obtain ⟨a, -, rfl⟩ := omap h
    exact Or.inl rfl
  | Nomm.n5 p q, _, sub, x, h => by
    unfold formGo at h
    obtain ⟨a, -, h⟩ := obind h
    obtain ⟨b, -, rfl⟩ := omap h
    exact Or.inl rfl
  | Nomm.n6 p q r, ht, sub, x, h => by
    unfold formGo at h
    obtain ⟨c, -, h⟩ := obind h
    obtain ⟨yn, -, h⟩ := obind h
    obtain ⟨y, hy, h⟩ := obind h
    obtain ⟨n, hn, rfl⟩ := omap h
    have ht' : tailAtom q = true ∨ tailAtom r = true := by
      have ht2 : (tailAtom q || tailAtom r) = true := ht
      simpa using ht2
    by_cases h1 : y.1 = ProdForm.top
    · rw [ite_eq_left h1]
      rcases ht' with hq | hr
      · exact absurd h1 (formGo_tailAtom q hq _ y hy).ne_top
      · exact formGo_tailAtom r hr _ n hn
    rw [ite_eq_right h1]
    by_cases h2 : n.1 = ProdForm.top
    · rw [ite_eq_left h2]
      rcases ht' with hq | hr
      · exact formGo_tailAtom q hq _ y hy
      · exact absurd h2 (formGo_tailAtom r hr _ n hn).ne_top
    rw [ite_eq_right h2]
    exact formMeet_flat formDepth
      (ht'.imp (fun hq => formGo_tailAtom q hq _ y hy) (fun hr => formGo_tailAtom r hr _ n hn)) h1 h2
  | Nomm.n7 p q, ht, sub, x, h => by
    unfold formGo at h
    obtain ⟨a, -, h⟩ := obind h
    obtain ⟨b, hb, rfl⟩ := omap h
    exact formGo_tailAtom q ht _ b hb
  | Nomm.n11s _ q _, ht, sub, x, h => by
    unfold formGo at h
    exact formGo_tailAtom q ht _ x h
  | Nomm.n11d _ _ q _, ht, sub, x, h => by
    unfold formGo at h
    obtain ⟨a, -, h⟩ := obind h
    exact formGo_tailAtom q ht _ x h
  | Nomm.mean _ _ q _ _, ht, sub, x, h => by
    unfold formGo at h
    obtain ⟨a, -, h⟩ := obind h
    exact formGo_tailAtom q ht _ x h
  | Nomm.cons _ _, ht, _, _, _ => by cases ht
  | Nomm.n0 _, ht, _, _, _ => by cases ht
  | Nomm.n1 _, ht, _, _, _ => by cases ht
  | Nomm.n2 _ _ _, ht, _, _, _ => by cases ht
  | Nomm.n10 _ _ _, ht, _, _, _ => by cases ht
  | Nomm.n12 _ _, ht, _, _, _ => by cases ht

end

section

variable {inl : Bell → Option Nomm} {hot : Bell → Bool} {kids : Bell → List Bell} {S : Bell → List Bell}
variable {D : Bell → Prop}

/-- **A function that hands back an atom at a returning leaf has the shape `~`** in `rets.cache`: the three
asserts `?>  =(~ mine)` of `+run` at `[%3]`, `[%4]`, `[%5]` toward `%done` hold of the compile of every member
(`mine.gen` is the member's entry). -/
theorem RetsGood.tailAtom_one {r : RTbl} (hg : RetsGood inl hot D kids S r) {b : Bell} {v : Rets}
    (hv : rget r b = some v) (hself : b ∈ S b) {nm : Nomm} (hnm : inl b = some nm) (ht : tailAtom nm = true) :
    v = Rets.one := by
  obtain ⟨loc, hl, rfl⟩ := hg.fixed b v hv
  rcases retsLoop_spec retsFuel _ loc hotOne_loc0 hl with rfl | ⟨hh, hfix⟩
  · rfl
  · unfold retsOf
    rcases hfix b hself with hb | ⟨nm', f0, hnm', hf0, hcap⟩
    · rw [hh b hself hb]
      rfl
    · rw [hnm] at hnm'
      cases hnm'
      unfold formOf at hf0
      obtain ⟨x, hx, rfl⟩ := omap hf0
      have hflat := formGo_tailAtom nm ht _ x hx
      rw [← hcap, hflat.cap, hflat.rets]
      rfl

end

end SkaModel
end Formalization

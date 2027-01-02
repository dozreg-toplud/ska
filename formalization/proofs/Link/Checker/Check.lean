import proofs.Link.Checker.Walk
import proofs.Link.Checker.FuelSame

/-!
# The checker, part 3b: the nomm of a certificate that passes the walk satisfies `Annot`

`chk_annot`, by induction on the certificate; its side conditions are `chk_prod`'s (`proofs/Link/Checker/Walk.lean`:
the check `chk`, the products, the claims).  The premise (FUEL-SAME) of the constructors of `Annot` that drop
a formula is, per site, a theorem of `proofs/Link/Checker/FuelSame.lean`.
-/

namespace Formalization
namespace Link

open Nock SkaModel

section Annot

variable (lib : Lib) {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base) {tab : Tr Row} {n : Nat}
  (hrw : RowsUnder tab base) (hchk : ClaimsChecked st tab n base)
  (code : Bell → Option Nomm)
  (hcode : ∀ j row, tab.get j = some row → ∃ nb, code (bellOf st row) = some nb)
  (hgood : ∀ j row, tab.get j = some row → row.k.good = true)

include hS hB hrw hchk hcode hgood

/-- **The nomm of a certificate that passes the walk satisfies `Annot`**, on every set of subjects each
of which is within the walk's knowledge in the store extended by the parts of some subject. -/
theorem chk_annot :
    ∀ (c : Cert) (k : Knowledge) (f : Ref) (r : Knowledge), chk (st.withVars base (A 0) 0) tab n base c k f = some r →
      f.lt base = true → ∀ P : Noun → Prop, (∀ x, P x → ∃ x0 c0, fits (st.withVars base x0 c0) k x) →
        Annot lib code P (st.val f) (nommOf st tab c) := by
  have fit : ∀ {j : Nat} {row : Row} (_ : tab.get j = some row) {S : Knowledge} {y x0 : Noun} {c0 : Nat},
      S.le (st.withVars base (A 0) 0) row.k = true → fits (st.withVars base x0 c0) S y →
      Fits (bellOf st row).less y := by
    intro j row hrow S y x0 c0 hle hs
    exact (fits_iff (hgood j row hrow)).mpr ((fits_withVars (hrw j row hrow).1).mp (leW hS hB hle hs))
  intro c
  induction c with
  | lit v =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨v', hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    have := Ref.beq_eq hb
    subst this
    rw [(arg_at hS hB hf hv).1]
    exact Annot.n1
  | fold v =>
    intro k f r h hf P hP
    have hfs := chk_fold_fuel lib hS hB h hf hP
    simp only [chk] at h
    obtain ⟨r', hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hb
    refine Annot.fold (fun x gul hx => ?_) hfs
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    obtain ⟨y, m, hy⟩ := tot_mink (evW hS hB lib hv) hx0 gul
    rw [withVars_val_lt hf] at m
    have e := isRefW hS hB hb.1 hy
    rw [withVars_val_lt hb.2] at e
    rw [← e]; exact m
  | cons p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨hd, tl⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨h1, h2⟩, hc2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e1, l1, l2⟩ := cell_at hS hB hf hc
    have e2 : st.val hd = C (st.val h1) (st.val h2) := (cell_at hS hB l1 hc2).1
    have A1 : Annot lib code P (st.val hd) (nommOf st tab p) := ihp _ _ _ ha l1 P hP
    have A2 : Annot lib code P (st.val tl) (nommOf st tab q) := ihq _ _ _ hb l2 P hP
    rw [e1]
    rw [e2] at A1 ⊢
    exact Annot.cons A1 A2
  | n0 ax =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb, h⟩ := gd_some h
    have := Ref.beq_eq hb
    subst this
    rw [(arg_at hS hB hf ht).1]
    exact Annot.n0
  | indirect p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    exact Annot.indirect (ihp _ _ _ ha l1 P hP) (ihq _ _ _ hb l2 P hP)
  | direct p q j key ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hg
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    simp only [nommOf, bellAt_eq hrow]
    refine Annot.direct (ihp _ _ _ ha l1 P hP) (ihq _ _ _ hb l2 P hP) hnb ?_ ?_ (fun _ _ y _ _ => siteFits_dunno _ _ y)
    · intro x gul y hx hm
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact fit hrow hg.2 (prodW lib hS hB hrw hchk ha l1 hx0 hm)
    · intro x gul g hx hm
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      rw [isRefW hS hB hg.1 (prodW lib hS hB hrw hchk hb l2 hx0 hm)]
      exact withVars_env_lt (hrw j row hrow).2
  | n3 p ihp =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨b, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1⟩ := arg_at hS hB hf hc
    rw [e]
    exact Annot.n3 (ihp _ _ _ ha l1 P hP)
  | n4 p ihp =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨b, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1⟩ := arg_at hS hB hf hc
    rw [e]
    exact Annot.n4 (ihp _ _ _ ha l1 P hP)
  | n5 p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    exact Annot.n5 (ihp _ _ _ ha l1 P hP) (ihq _ _ _ hb l2 P hP)
  | n6 p q r' ihp ihq ihr =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c, d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l2 hcd
    rw [e, e2]
    exact Annot.n6 (ihp _ _ _ ha l1 P hP) (ihq _ _ _ hb l3 P hP) (ihr _ _ _ hd l4 P hP)
  | six0 c ih =>
    intro k f r h hf P hP
    obtain ⟨b0, c0', d0, e0, hfs⟩ := chk_six0_fuel lib hS hB h hf hP
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l2 hcd
    rw [e, e2]
    refine Annot.six0 (fun x gul hx => ?_) (ih _ _ _ h l3 P hP)
      (by rw [e, e2] at e0; rw [(Noun.cell.inj (Noun.cell.inj e0).2).1]; exact hfs)
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    obtain ⟨y, m, hy⟩ := tot_mink (evW hS hB lib hcv) hx0 gul
    rw [withVars_val_lt l1] at m
    have e3 : y = A 0 := isRefW hS hB hg hy
    subst e3; exact m
  | six1 c ih =>
    intro k f r h hf P hP
    obtain ⟨b0, c0', d0, e0, hfs⟩ := chk_six1_fuel lib hS hB h hf hP
    simp only [chk] at h
    obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l2 hcd
    rw [e, e2]
    refine Annot.six1 (fun x gul hx => ?_) (ih _ _ _ h l4 P hP)
      (by rw [e, e2] at e0; rw [(Noun.cell.inj (Noun.cell.inj e0).2).1]; exact hfs)
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    obtain ⟨y, m, hy⟩ := tot_mink (evW hS hB lib hcv) hx0 gul
    rw [withVars_val_lt l1] at m
    have e3 : y = A 1 := isRefW hS hB hg hy
    subst e3; exact m
  | n7 p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    refine Annot.n7 (ihp _ _ _ ha l1 P hP) (ihq _ _ _ h l2 _ ?_)
    rintro y ⟨x, gul, hx, hm⟩
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    exact ⟨x0, c0, prodW lib hS hB hrw hchk ha l1 hx0 hm⟩
  | n8 p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨b, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    refine Annot.n8 (ihp _ _ _ ha l1 P hP) (ihq _ _ _ h l2 _ ?_)
    rintro z ⟨x, y, gul, hx, hm, rfl⟩
    obtain ⟨x0, c0, hx0⟩ := hP x hx
    exact ⟨x0, c0, fits_mkCell (prodW lib hS hB hrw hchk ha l1 hx0 hm) hx0⟩
  | n9d q ax j key ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    rw [axisPathK_eq] at hp
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hax
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    simp only [nommOf, bellAt_eq hrow]
    have hI : ∀ s, Img lib P (st.val c) s → ∃ x0 c0, fits (st.withVars base x0 c0) S s := by
      rintro s ⟨x, gul, hx, hm⟩
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact ⟨x0, c0, prodW lib hS hB hrw hchk ha l2 hx0 hm⟩
    have harm : ∀ s, Img lib P (st.val c) s → slot? ax s = some (st.env row.f) := by
      intro s hs
      obtain ⟨x0, c0, h0⟩ := hI s hs
      obtain ⟨y, hy, hGy⟩ := slotW hS hB hp hG h0
      rw [hy, isRefW hS hB hg.1 hGy]
      exact congrArg some (withVars_env_lt (hrw j row hrow).2)
    refine Annot.n9 (ihq _ _ _ ha l2 P hP) (Annot.direct Annot.n0 (Annot.fold ?_ (n9_slot_fuel lib _ ax)) hnb ?_ ?_
      (fun _ _ y _ _ => siteFits_dunno _ _ y))
    · intro s gul hs
      exact mink_mk_n0 (harm s hs)
    · intro s gul y hs hm
      have e := mink_inv_n0 hm
      simp at e
      subst e
      obtain ⟨x0, c0, h0⟩ := hI s hs
      exact fit hrow hg.2 h0
    · intro s gul g hs hm
      have e := mink_inv_n0 hm
      rw [harm s hs] at e
      cases e; rfl
  | n9u q ax j key ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    rw [axisPathK_eq] at hp
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hax
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    simp only [nommOf, bellAt_eq hrow]
    have hI : ∀ s, Img lib P (st.val c) s → ∃ x0 c0, fits (st.withVars base x0 c0) S s := by
      rintro s ⟨x, gul, hx, hm⟩
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact ⟨x0, c0, prodW lib hS hB hrw hchk ha l2 hx0 hm⟩
    have harm : ∀ s, Img lib P (st.val c) s → slot? ax s = some (st.env row.f) := by
      intro s hs
      obtain ⟨x0, c0, h0⟩ := hI s hs
      obtain ⟨y, hy, hGy⟩ := slotW hS hB hp hG h0
      rw [hy, isRefW hS hB hg.1 hGy]
      exact congrArg some (withVars_env_lt (hrw j row hrow).2)
    refine Annot.n9 (ihq _ _ _ ha l2 P hP) (Annot.direct Annot.n0 Annot.n0 hnb ?_ ?_
      (fun _ _ y _ _ => siteFits_dunno _ _ y))
    · intro s gul y hs hm
      have e := mink_inv_n0 hm
      simp at e
      subst e
      obtain ⟨x0, c0, h0⟩ := hI s hs
      exact fit hrow hg.2 h0
    · intro s gul g hs hm
      have e := mink_inv_n0 hm
      rw [harm s hs] at e
      cases e; rfl
  | n9i q ax ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    have := Ref.beq_eq hax
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    exact Annot.n9 (ihq _ _ _ ha l2 P hP) (Annot.indirect Annot.n0 Annot.n0)
  | n9inl q ax g body ihq ihb =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨a, c⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    rw [axisPathK_eq] at hp
    obtain ⟨S, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, hfin⟩ := gd_some h
    clear h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hax
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    have hgl : (Ref.r g).lt base = true := hg.2
    have hI : ∀ s, Img lib P (st.val c) s → ∃ x0 c0, fits (st.withVars base x0 c0) S s := by
      rintro s ⟨x, gul, hx, hm⟩
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact ⟨x0, c0, prodW lib hS hB hrw hchk ha l2 hx0 hm⟩
    have harm : ∀ s, Img lib P (st.val c) s → slot? ax s = some (st.env g) := by
      intro s hs
      obtain ⟨x0, c0, h0⟩ := hI s hs
      obtain ⟨y, hy, hGy⟩ := slotW hS hB hp hG h0
      rw [hy, isRefW hS hB hg.1 hGy]
      exact congrArg some (withVars_env_lt ((Nat.blt_eq).mp hg.2))
    refine Annot.n9 (ihq _ _ _ ha l2 P hP)
      (Annot.inline (g := st.env g) Annot.n0 ?_ (ihb _ _ _ hfin hgl _ ?_) (n9_slot_fuel lib _ ax))
    · intro s gul hs
      exact mink_mk_n0 (harm s hs)
    · rintro y ⟨s, gul, hs, hm⟩
      have e := mink_inv_n0 hm
      simp at e
      subst e
      exact hI s hs
  | n10 ax p q ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨av, tg⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a, v⟩, hav, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hax, h⟩ := gd_some h
    obtain ⟨pa, hpa, h⟩ := Option.bind_eq_some_iff.mp h
    rw [axisPathK_eq] at hpa
    obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
    have := Ref.beq_eq hax
    subst this
    have h0 : ax ≠ 0 := by
      intro h0; subst h0; cases hpa
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l1 hav
    rw [e, e2]
    exact Annot.n10 h0 (ihp _ _ _ hV l4 P hP) (ihq _ _ _ hT l2 P hP)
  | n11s tag q body ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, hfin⟩ := gd_some h
    clear h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    rw [e]
    exact Annot.n11s (ihq _ _ _ hfin l2 P hP)
  | n11d tag p q body ihp ihq =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨cv, hcv, hfin⟩ := Option.bind_eq_some_iff.mp h
    clear h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l1 htc
    rw [e, e2]
    exact Annot.n11d (ihp _ _ _ hcv l4 P hP) (ihq _ _ _ hfin l2 P hP)
  | mean p j q body key ihp ihq =>
    intro k f r h hf P hP
    have h0 := h
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨S, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg2, hfin⟩ := gd_some h
    clear h
    simp only [Bool.and_eq_true] at hg hg2
    have := Ref.beq_eq hg.1.1
    subst this
    have := Ref.beq_eq hg.1.2
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l1 htc
    rw [e, e2]
    simp only [nommOf, bellAt_eq hrow]
    refine Annot.mean (ihp _ _ _ hcv l4 P hP) (ihq _ _ _ hfin l2 P hP) (hcode j row hrow) ?_ ?_
      (chk_mean_cell hS hB hrw hrow h0)
    · intro x gul y hx hm
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      exact fit hrow hg2.2 (prodW lib hS hB hrw hchk hcv l4 hx0 hm)
    · intro x gul y hx hm
      obtain ⟨x0, c0, hx0⟩ := hP x hx
      have hs := prodW lib hS hB hrw hchk hcv l4 hx0 hm
      obtain ⟨z, hz, hGz⟩ := slotDW hS hB hG hs
      have e3 := isRefW hS hB hg2.1 hGz
      cases y with
      | atom a => cases hz
      | cell hd tl =>
        simp only [slotAtPath, Option.some.injEq] at hz
        subst hz
        refine ⟨tl, ?_⟩
        rw [e3]
        exact congrArg (fun z => C z tl) (withVars_env_lt (hrw j row hrow).2)
  | memo j key body =>
    intro k f r h hf P hP
    obtain ⟨hh0, e0, hfs⟩ := chk_memo_fuel lib hS hB h hf hP
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1.1.1
    subst this
    have := Ref.beq_eq hg.1.1.2
    subst this
    have := Ref.beq_eq hg.1.2
    subst this
    obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
    obtain ⟨e2, l3, l4⟩ := cell_at hS hB l1 htc
    have e0' := e0
    rw [e, e2] at e0'
    rw [e, e2]
    obtain ⟨nb, hnb⟩ := hcode j row hrow
    simp only [nommOf, bellAt_eq hrow]
    refine Annot.memo (fun x gul hx => ?_) (Annot.direct Annot.n0 Annot.n1 hnb ?_ ?_
      (fun _ _ y _ _ => siteFits_dunno _ _ y))
      (by rw [(Noun.cell.inj (Noun.cell.inj (Noun.cell.inj e0').2).1).2]; exact hfs)
    · obtain ⟨x0, c0, hx0⟩ := hP x hx
      obtain ⟨y, m, _⟩ := tot_mink (evW hS hB lib hcv) hx0 gul
      rw [withVars_val_lt l4] at m
      exact ⟨y, m⟩
    · intro s gul y hs hm
      have e := mink_inv_n0 hm
      simp at e
      subst e
      obtain ⟨x0, c0, hx0⟩ := hP s hs
      exact fit hrow hg.2 hx0
    · intro s gul g hs hm
      exact mink_inv_n1 hm
  | bare g =>
    intro k f r h hf P hP
    simp only [chk] at h
    obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, h⟩ := gd_some h
    simp only [Bool.and_eq_true] at hg
    have := Ref.beq_eq hg.1
    subst this
    have := Ref.beq_eq hg.2
    subst this
    simp only [nommOf]
    refine Annot.bare ?_
    rw [(arg2_at hS hB hf hc).1]
    show isBare (C (A 11) (C (A Tag.bare) _)) = true
    simp [isBare]

end Annot

end Link
end Formalization

import lemmas.Link.Check

/-!
# Link generator, part 4: a checked table is `CodeOK` (track LG1, a prototype)

`tabOK (st.vars base) tab n base` is the test of a table of bells: the certificate of every row passes
`chk` on its formula, from the row's sock with a variable at every part it does not know (`K.seed`),
and the product is within the row's claim (`rowOK`).  `tab.all (rowU base)` is the static part: normal
socks, and no row names a variable.  The kernel evaluates both on a dumped table; the store of the
walk is the store proper extended by the variables (`Store.vars`: the walk reads no noun of it).
`codeOK`: then the table's nomms (`codeOf`) are `CodeOK`, so (`link`) the nomm of every row runs
as `+mink` runs the row's formula on the subjects of the row's sock; and (`claim`) every row's claim
holds of every product.  The table is closed by the test itself: a certificate that calls a row not
in the table does not pass.  A table whose rows are checked one by one (`row_annot`) asks the claims
only of the rows that have one (`rowCl`): a row that is not checked keeps the claim `any`.
-/

namespace Formalization
namespace Link

open Nock SkaModel

def Tr.all {α : Type} (p : α → Bool) : Tr α → Bool
  | .nil => true
  | .node v l r =>
      (match v with
        | some a => p a
        | none => true) && l.all p && r.all p

theorem Tr.all_get {α : Type} {p : α → Bool} : ∀ {t : Tr α} {j : Nat} {a : α},
    t.all p = true → t.get j = some a → p a = true := by
  intro t
  induction t with
  | nil => intro j a _ h; cases h
  | node v l r ihl ihr =>
    intro j a h hg
    simp only [Tr.all, Bool.and_eq_true] at h
    unfold Tr.get at hg
    cases h0 : (j == 0) with
    | true =>
      rw [h0] at hg
      simp only [cond_true] at hg
      subst hg
      exact h.1.1
    | false =>
      rw [h0] at hg
      simp only [cond_false] at hg
      cases h1 : (j % 2 == 1) with
      | true => rw [h1] at hg; exact ihl h.1.2 hg
      | false => rw [h1] at hg; exact ihr h.2 hg

/-! A big table is closed node by node (the generated `Ok.lean` of a whole-dump table): one evaluation of
`Tr.all` over every row is too large for the kernel. -/

theorem Tr.all_nil {α : Type} {p : α → Bool} : (Tr.nil : Tr α).all p = true := rfl

theorem Tr.all_node {α : Type} {p : α → Bool} {a : α} {l r : Tr α} (ha : p a = true) (hl : l.all p = true)
    (hr : r.all p = true) : (Tr.node (some a) l r).all p = true := by
  simp only [Tr.all, ha, hl, hr, Bool.and_self]

theorem Tr.all_node_none {α : Type} {p : α → Bool} {l r : Tr α} (hl : l.all p = true)
    (hr : r.all p = true) : (Tr.node none l r).all p = true := by
  simp only [Tr.all, hl, hr, Bool.and_self]

theorem Tr.all_mono {α : Type} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) :
    ∀ {t : Tr α}, t.all p = true → t.all q = true := by
  intro t
  induction t with
  | nil => intro _; rfl
  | node v l r ihl ihr =>
    intro ht
    simp only [Tr.all, Bool.and_eq_true] at ht ⊢
    refine ⟨⟨?_, ihl ht.1.2⟩, ihr ht.2⟩
    cases v with
    | none => rfl
    | some a => exact h a ht.1.1

/-- The store the walk runs on: the store proper and the variables of a subject's parts from `base` on.
The subject is immaterial (`Store.Same.chk`). -/
abbrev Store.vars (st : Store) (base : Nat) : Store := st.withVars base (A 0) 0

/-- The static test of a row: a normal sock over the store proper, the formula a noun of it. -/
def rowU (base : Nat) (row : Row) : Bool := row.k.good && row.k.under base && Nat.blt row.f base

/-- The walk of a row from its seeded sock passes, with a product within the row's claim. -/
def rowOK (st : Store) (tab : Tr Row) (n base : Nat) (row : Row) : Bool :=
  match chk st tab n base row.c (K.seed base 1 row.k) (.r row.f) with
  | some r => r.le st row.cl
  | none => false

/-- A row with a claim is checked. -/
def rowCl (st : Store) (tab : Tr Row) (n base : Nat) (row : Row) : Bool :=
  row.cl.isAny || rowOK st tab n base row

/-- The test of a table. -/
def tabOK (st : Store) (tab : Tr Row) (n base : Nat) : Bool := tab.all (rowOK st tab n base)

/-- A table whose every row passes the walk has every claim checked. -/
theorem tabCl_of_tabOK {st : Store} {tab : Tr Row} {n base : Nat} (h : tabOK st tab n base = true) :
    tab.all (rowCl st tab n base) = true :=
  Tr.all_mono (fun row hr => by simp only [rowCl, hr, Bool.or_true]) h

theorem rowsUnder_of {tab : Tr Row} {base : Nat} (hU : tab.all (rowU base) = true) :
    RowsUnder tab base ∧ ∀ j row, tab.get j = some row → row.k.good = true := by
  have h : ∀ j row, tab.get j = some row → rowU base row = true := fun j row hj => Tr.all_get hU hj
  constructor
  · intro j row hj
    have := h j row hj
    simp only [rowU, Bool.and_eq_true] at this
    exact ⟨this.1.2, (Nat.blt_eq).mp this.2⟩
  · intro j row hj
    have := h j row hj
    simp only [rowU, Bool.and_eq_true] at this
    exact this.1.1

theorem rowOK_walk {st : Store} {base : Nat} {tab : Tr Row} {n : Nat} {row : Row}
    (h : rowOK (st.vars base) tab n base row = true) (x0 : Noun) (c0 : Nat) :
    ∃ r, chk (st.withVars base x0 c0) tab n base row.c (K.seed base 1 row.k) (.r row.f) = some r ∧
      r.le (st.withVars base x0 c0) row.cl = true := by
  unfold rowOK at h
  split at h
  · rename_i r hr
    refine ⟨r, ?_, ?_⟩
    · rw [(same_withVars st base x0 c0 (A 0) 0).chk]; exact hr
    · rw [(same_withVars st base x0 c0 (A 0) 0).le]; exact h
  · cases h

theorem claimsChecked_of {st : Store} {base : Nat} {tab : Tr Row} {n : Nat}
    (hC : tab.all (rowCl (st.vars base) tab n base) = true) : ClaimsChecked st tab n base := by
  intro j row hj x0 c0
  have h := Tr.all_get hC hj
  simp only [rowCl, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (isAny_eq h)
  · exact Or.inr (rowOK_walk h x0 c0)

theorem claimsChecked_of_tabOK {st : Store} {base : Nat} {tab : Tr Row} {n : Nat}
    (hT : tabOK (st.vars base) tab n base = true) : ClaimsChecked st tab n base :=
  fun _ _ hj x0 c0 => Or.inr (rowOK_walk (Tr.all_get hT hj) x0 c0)

/-- The nomms of the table, by bell. -/
noncomputable def codeOf (st : Store) (tab : Tr Row) : Bell → Option Nomm := fun bl =>
  open Classical in
  if h : ∃ row, (∃ j, tab.get j = some row) ∧ bellOf st row = bl then
    some (nommOf st tab (Classical.choose h).c)
  else none

theorem codeOf_some {st : Store} {tab : Tr Row} {j : Nat} {row : Row} (h : tab.get j = some row) :
    ∃ nb, codeOf st tab (bellOf st row) = some nb := by
  unfold codeOf
  have hx : ∃ row', (∃ j, tab.get j = some row') ∧ bellOf st row' = bellOf st row := ⟨row, ⟨j, h⟩, rfl⟩
  rw [dif_pos hx]
  exact ⟨_, rfl⟩

section Top

variable (lib : Lib) {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base) {tab : Tr Row} {n : Nat}
  (hU : tab.all (rowU base) = true)

include hS hB hU

/-- **The nomm of a row whose walk passes satisfies `Annot`** on the subjects of the row's sock; the
claims the walk used are those of checked rows. -/
theorem row_annot (hchk : ClaimsChecked st tab n base) {j : Nat} {row : Row} (hj : tab.get j = some row)
    (hc : rowOK (st.vars base) tab n base row = true) :
    Annot lib (codeOf st tab) (den st row.k) (st.env row.f) (nommOf st tab row.c) := by
  obtain ⟨hrw, hgood⟩ := rowsUnder_of hU
  obtain ⟨r, hr, _⟩ := rowOK_walk hc (A 0) 0
  have hu := hrw j row hj
  refine chk_annot lib hS hB hrw hchk (codeOf st tab) (fun _ _ h => codeOf_some h) hgood _ _ _ _ hr
    ((Nat.blt_eq).mpr hu.2) _ ?_
  intro x hx
  exact ⟨x, 0, den_seed hu.1 (Nat.le_refl 1) hx (slot?_one x)⟩

/-- **The claim of a row holds**: the product of the row's formula on a subject of the row's sock is
within the row's claim, read in the store extended by that subject's parts. -/
theorem claim (hchk : ClaimsChecked st tab n base) {j : Nat} {row : Row} (hj : tab.get j = some row)
    {x gul y : Noun} (hx : den st row.k x) (hm : Mink lib gul [] x (st.env row.f) (Tone.zero y)) (c : Nat) :
    den (st.withVars base x c) row.cl y :=
  claims_mink lib hS hB (rowsUnder_of hU).1 hchk hj hx hm c

/-- **A table that passes the test is `CodeOK`.** -/
theorem codeOK (hT : tabOK (st.vars base) tab n base = true) : CodeOK lib (codeOf st tab) := by
  intro bl nb e
  unfold codeOf at e
  split at e
  · rename_i hx
    cases e
    have hsp := Classical.choose_spec hx
    generalize Classical.choose hx = row at hsp ⊢
    obtain ⟨⟨j, hj⟩, hb⟩ := hsp
    subst hb
    have hA := row_annot lib hS hB hU (claimsChecked_of_tabOK hT) hj (Tr.all_get hT hj)
    have hg := (rowsUnder_of hU).2 j row hj
    have e : (fun x => den st row.k x) = Fits (bellOf st row).less := by
      funext x; exact propext (fits_iff hg).symm
    exact e ▸ hA
  · cases e

/-- **The link of a row**: on a subject of the row's sock, `+mink` on the row's formula returns
what the row's nomm returns, with the table's nomms for the callees. -/
theorem link (hT : tabOK (st.vars base) tab n base = true) {j : Nat} {row : Row}
    (hj : tab.get j = some row) (gul : Noun) {x : Noun} (hx : den st row.k x) (t : Trace) (r : Tone) :
    Mink lib gul t x (st.env row.f) r ↔
      ∃ m, nommF lib gul (codeOf st tab) m t x (nommOf st tab row.c) = some r :=
  nomm_agree lib gul (codeOf st tab) (codeOK lib hS hB hU hT)
    (row_annot lib hS hB hU (claimsChecked_of_tabOK hT) hj (Tr.all_get hT hj)) hx t r

end Top

#print axioms row_annot
#print axioms claim
#print axioms codeOK

end Link
end Formalization

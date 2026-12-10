import lemmas.Link.Check

/-!
# Link generator, part 4: a checked table is `CodeOK` (track LG1, a prototype)

`tabOK st tab n` is the test of a table of bells: every row has a normal sock and its certificate
passes `chk` on its formula under its sock.  The kernel evaluates it on a dumped table.
`codeOK`: then the table's nomms (`codeOf`) are `CodeOK`, so (`link`) the nomm of every row runs
as `+mink` runs the row's formula on the subjects of the row's sock.  The table is closed by the
test itself: a certificate that calls a row not in the table does not pass.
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

def rowOK (st : Store) (tab : Tr Row) (n : Nat) (row : Row) : Bool :=
  row.k.good && (chk st tab n row.c row.k (.r row.f)).isSome

/-- The test of a table. -/
def tabOK (st : Store) (tab : Tr Row) (n : Nat) : Bool := tab.all (rowOK st tab n)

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

theorem row_sound (lib : Lib) {st : Store} (hS : st.OK) {tab : Tr Row} {n : Nat}
    (hT : tabOK st tab n = true) {j : Nat} {row : Row} (hj : tab.get j = some row) :
    row.k.good = true ∧ ∃ r, Sound lib st (codeOf st tab) row.k (st.env row.f) (nommOf st tab row.c) r := by
  have hgood : ∀ j row, tab.get j = some row → row.k.good = true := by
    intro j row hj
    have := Tr.all_get hT hj
    simp only [rowOK, Bool.and_eq_true] at this
    exact this.1
  have h := Tr.all_get hT hj
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h.2
  exact ⟨h.1, r, chk_sound lib hS tab n (codeOf st tab) (fun _ _ h => codeOf_some h) hgood _ _ _ _ hr⟩

/-- **A table that passes the test is `CodeOK`.** -/
theorem codeOK (lib : Lib) {st : Store} (hS : st.OK) {tab : Tr Row} {n : Nat}
    (hT : tabOK st tab n = true) : CodeOK lib (codeOf st tab) := by
  intro bl nb e
  unfold codeOf at e
  split at e
  · rename_i hx
    cases e
    have hsp := Classical.choose_spec hx
    generalize Classical.choose hx = row at hsp ⊢
    obtain ⟨⟨j, hj⟩, hb⟩ := hsp
    subst hb
    obtain ⟨hg, r, hA, _⟩ := row_sound lib hS hT hj
    exact hA _ fun x hx => (fits_iff hg).mp hx
  · cases e

/-- **The link of a row**: on a subject of the row's sock, `+mink` on the row's formula returns
what the row's nomm returns, with the table's nomms for the callees. -/
theorem link (lib : Lib) {st : Store} (hS : st.OK) {tab : Tr Row} {n : Nat}
    (hT : tabOK st tab n = true) {j : Nat} {row : Row} (hj : tab.get j = some row)
    (gul : Noun) {x : Noun} (hx : den st row.k x) (t : Trace) (r : Tone) :
    Mink lib gul t x (st.env row.f) r ↔
      ∃ m, nommF lib gul (codeOf st tab) m t x (nommOf st tab row.c) = some r := by
  obtain ⟨_, _, hA, _⟩ := row_sound lib hS hT hj
  exact nomm_agree lib gul (codeOf st tab) (codeOK lib hS hT) (hA (den st row.k) fun _ h => h) hx t r

end Link
end Formalization

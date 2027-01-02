import proofs.Link.Checker.Table
import proofs.Link.Checker.NoInfo

/-!
# The checker, part 5: the nomm as an equation on `+mink`

`nommG lib gul t s n` runs the nomm `n` as `nommF` does, without fuel and without a table: a
direct call of the bell `b` is `+mink` on `b`'s formula.  `annot_run`: a nomm that satisfies
`Annot` for the formula `f` returns what `+mink` returns on `f`.  It needs no `CodeOK`: the callee
is its Nock, to which the callee's own link (or a theorem on its Nock) applies.  So one bell is
linked alone (`link_run`): its row passes `chk`, the rows it calls have normal socks, and a row
whose claim is used passes too.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- `.^` of `+mink`, from the reference and the path. -/
def scryG (lib : Lib) (gul : Noun) (t : Trace) (r p : Noun) : Option Tone :=
  if gul = A 0 then some (Tone.two t) else
  (lib.slam gul (C r p)).bind fun res =>
    (scryDecode res).bind fun d =>
      match d with
      | ScryRes.block => some (Tone.one p)
      | ScryRes.hunk => some (Tone.two ((Tag.hunk, C r p) :: t))
      | ScryRes.val v => some (Tone.zero v)

noncomputable def nommG (lib : Lib) (gul : Noun) : Trace → Noun → Nomm → Option Tone
  | t, s, .cons p q => tbind (nommG lib gul t s p) fun a =>
      tbind (nommG lib gul t s q) fun b => some (Tone.zero (C a b))
  | t, s, .n0 ax => okOr t (slot? ax s)
  | _, _, .n1 k => some (Tone.zero k)
  | t, s, .n2 p q none => tbind (nommG lib gul t s p) fun s' =>
      tbind (nommG lib gul t s q) fun f' => minkR lib gul t s' f'
  | t, s, .n2 p q (some (b, _)) => tbind (nommG lib gul t s p) fun s' =>
      tbind (nommG lib gul t s q) fun _ => minkR lib gul t s' b.fol
  | t, s, .n3 p => tbind (nommG lib gul t s p) fun x => some (Tone.zero (wut x))
  | t, s, .n4 p => tbind (nommG lib gul t s p) fun x => okOr t (lus x)
  | t, s, .n5 p q => tbind (nommG lib gul t s p) fun x =>
      tbind (nommG lib gul t s q) fun y => some (Tone.zero (eqCode x y))
  | t, s, .n6 p q r => tbind (nommG lib gul t s p) fun c =>
      match c with
      | Noun.atom 0 => nommG lib gul t s q
      | Noun.atom 1 => nommG lib gul t s r
      | _ => some (Tone.two t)
  | t, s, .n7 p q => tbind (nommG lib gul t s p) fun s' => nommG lib gul t s' q
  | t, s, .n10 a v q =>
      if a = 0 then some (Tone.two t) else
      tbind (nommG lib gul t s q) fun tg => tbind (nommG lib gul t s v) fun x => okOr t (edit? a x tg)
  | t, s, .n11s _ q _ => nommG lib gul t s q
  | t, s, .n11d tag h q _ => tbind (nommG lib gul t s h) fun c =>
      nommG lib gul (if stopTag tag then (tag, c) :: t else t) s q
  | t, s, .n12 p q => tbind (nommG lib gul t s p) fun r =>
      tbind (nommG lib gul t s q) fun path => scryG lib gul t r path
  | t, s, .mean p _ q _ _ => tbind (nommG lib gul t s p) fun trap =>
      nommG lib gul ((Tag.mean, trap) :: t) s q

theorem tbind_congr {x : Option Tone} {k k' : Noun → Option Tone}
    (h : ∀ p, x = some (Tone.zero p) → k p = k' p) : tbind x k = tbind x k' := by
  match x, h with
  | none, _ => rfl
  | some (Tone.zero p), h => exact h p rfl
  | some (Tone.one _), _ => rfl
  | some (Tone.two _), _ => rfl

theorem mz {lib : Lib} {gul : Noun} {t : Trace} {x f y : Noun}
    (h : minkR lib gul t x f = some (Tone.zero y)) : Mink lib gul [] x f (Tone.zero y) :=
  minkR_eq_some.mp (mr_trace [] h)

theorem zm {lib : Lib} {gul : Noun} (t : Trace) {x f y : Noun}
    (h : Mink lib gul [] x f (Tone.zero y)) : minkR lib gul t x f = some (Tone.zero y) :=
  mr_trace t (minkR_eq_some.mpr h)

theorem minkR_op12 (lib : Lib) (gul : Noun) (t : Trace) (s ref path : Noun) :
    minkR lib gul t s (C (A 12) (C ref path)) =
      tbind (minkR lib gul t s ref) fun r => tbind (minkR lib gul t s path) fun p => scryG lib gul t r p :=
  minkR_unfold ..

theorem minkR_self (lib : Lib) (gul : Noun) (t : Trace) (s f : Noun) :
    minkR lib gul t s (C (A 2) (C (C (A 0) (A 1)) (C (A 1) f))) = minkR lib gul t s f := by
  rw [minkR_op2, minkR_op0, minkR_op1]
  simp

/-- **A nomm that satisfies the invariant, as an equation**: `+mink` on the formula returns what
the nomm returns, a direct call being `+mink` on the callee's formula. -/
theorem annot_run {lib : Lib} {code : Bell → Option Nomm} : ∀ {P : Noun → Prop} {f : Noun} {nm : Nomm},
    Annot lib code P f nm → ∀ (gul : Noun) (t : Trace) (x : Noun), P x →
      minkR lib gul t x f = nommG lib gul t x nm := by
  intro P f nm h
  induction h with
  | cons _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_cell, ih1 gul t x hx, ih2 gul t x hx]; simp only [nommG]
  | n0 => intro gul t x _; rw [minkR_op0]; simp only [nommG]
  | n1 => intro gul t x _; rw [minkR_op1]; simp only [nommG]
  | indirect _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op2, ih1 gul t x hx, ih2 gul t x hx]; simp only [nommG]
  | direct _ _ _ _ hfol _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op2, ih1 gul t x hx]
    simp only [nommG]
    refine tbind_congr fun s' _ => ?_
    rw [ih2 gul t x hx]
    refine tbind_congr fun f' hf' => ?_
    rw [← ih2 gul t x hx] at hf'
    rw [hfol x gul f' hx (mz hf')]
  | foldKeep _ _ hg hv _hfs ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op2, ih1 gul t x hx]
    simp only [nommG]
    cases hs : nommG lib gul t x _ with
    | none => rfl
    | some s' =>
      cases s' with
      | zero s' =>
        rw [← ih1 gul t x hx] at hs
        simp only [tbind_zero]
        rw [ih2 gul t x hx]
        cases hf : nommG lib gul t x _ with
        | none => rfl
        | some f' =>
          cases f' with
          | zero f' =>
            rw [← ih2 gul t x hx] at hf
            cases hg x gul f' hx (mz hf)
            exact zm t (hv s' gul ⟨x, gul, hx, mz hs⟩)
          | _ => rfl
      | _ => rfl
  | inline _ htot _ _hfs ih1 ih3 =>
    intro gul t x hx
    rw [minkR_op2, ih1 gul t x hx]
    simp only [nommG]
    refine tbind_congr fun s' hs' => ?_
    rw [← ih1 gul t x hx] at hs'
    rw [zm t (htot x gul hx), tbind_zero]
    exact ih3 gul t s' ⟨x, gul, hx, mz hs'⟩
  | n3 _ ih => intro gul t x hx; rw [minkR_op3, ih gul t x hx]; simp only [nommG]
  | n4 _ ih => intro gul t x hx; rw [minkR_op4, ih gul t x hx]; simp only [nommG]
  | n5 _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op5, ih1 gul t x hx, ih2 gul t x hx]; simp only [nommG]
  | n6 _ _ _ ih1 ih2 ih3 =>
    intro gul t x hx
    rw [minkR_op6, ih1 gul t x hx]
    simp only [nommG]
    refine tbind_congr fun v _ => ?_
    rcases v with ((_ | _ | _) | _)
    · exact ih2 gul t x hx
    · exact ih3 gul t x hx
    · rfl
    · rfl
  | n7 _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op7, ih1 gul t x hx]
    simp only [nommG]
    refine tbind_congr fun s' hs' => ?_
    rw [← ih1 gul t x hx] at hs'
    exact ih2 gul t s' ⟨x, gul, hx, mz hs'⟩
  | n8 _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op8]
    simp only [nommG, slot?_one, okOr_some, tbind_zero]
    rw [← ih1 gul t x hx]
    cases hv : minkR lib gul t x _ with
    | none => rfl
    | some tn =>
      cases tn with
      | zero y => simp only [tbind_zero]; exact ih2 gul t _ ⟨x, y, gul, hx, mz hv, rfl⟩
      | one _ => rfl
      | two _ => rfl
  | n9 _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op9, ih1 gul t x hx]
    simp only [nommG]
    refine tbind_congr fun core hc => ?_
    rw [← ih1 gul t x hx] at hc
    rw [← ih2 gul t core ⟨x, gul, hx, mz hc⟩, minkR_op2, minkR_op0, minkR_op0]
    simp only [slot?_one, okOr_some, tbind_zero]
    cases slot? _ core <;> rfl
  | n10 h0 _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op10, ih1 gul t x hx, ih2 gul t x hx]; simp only [nommG]
  | n11s _ ih => intro gul t x hx; rw [minkR_op11, ih gul t x hx]; simp only [nommG]
  | n11d _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op11d, ih1 gul t x hx]
    simp only [nommG]
    exact tbind_congr fun c _ => ih2 gul _ x hx
  | n11c _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op11c, ih1 gul t x hx]
    simp only [nommG]
    refine tbind_congr fun c _ => ?_
    have : stopTag 0 = false := by decide
    rw [this]
    exact ih2 gul t x hx
  | mean _ _ _ _ _ _hfc ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op11d, ih1 gul t x hx]
    simp only [nommG]
    refine tbind_congr fun c _ => ?_
    have : stopTag Tag.mean = true := by decide
    rw [this]
    exact ih2 gul _ x hx
  | n12 _ _ ih1 ih2 =>
    intro gul t x hx
    rw [minkR_op12, ih1 gul t x hx, ih2 gul t x hx]; simp only [nommG]
  | bare _ =>
    intro gul t x _
    simp only [nommG, slot?_one, okOr_some, tbind_zero]
  | memo htot _ _hfs ih =>
    intro gul t x hx
    obtain ⟨c, hc⟩ := htot x gul hx
    have : stopTag Tag.memo = false := by decide
    rw [← ih gul t x hx, minkR_self, minkR_op11d, zm t hc, tbind_zero, this]
    rfl
  | crash h =>
    intro gul t x _
    rw [minkR_eq_some.mpr (h gul t x)]
    simp only [nommG]
    rfl
  | fold h => intro gul t x hx; rw [zm t (h x gul hx)]; simp only [nommG]
  | six0 h _ _hfs ih =>
    intro gul t x hx
    rw [minkR_op6, zm t (h x gul hx), tbind_zero]
    exact ih gul t x hx
  | six1 h _ _hfs ih =>
    intro gul t x hx
    rw [minkR_op6, zm t (h x gul hx), tbind_zero]
    exact ih gul t x hx
  | n8g _ _ _ ih1 ihr ih2 =>
    intro gul t x hx
    rw [minkR_op8]
    simp only [nommG]
    rw [← ih1 gul t x hx, ← ihr gul t x hx, minkR_op0]
    simp only [slot?_one, okOr_some, tbind_zero]
    cases hv : minkR lib gul t x _ with
    | none => rfl
    | some tn =>
      cases tn with
      | zero y => simp only [tbind_zero]; exact ih2 gul t _ ⟨x, y, gul, hx, mz hv, rfl⟩
      | one _ => rfl
      | two _ => rfl
  | n8l h _ ih =>
    intro gul t x hx
    obtain ⟨hb, rfl⟩ := h x gul hx
    rw [minkR_op8, zm t hb, tbind_zero]
    simp only [nommG, tbind_zero]
    exact ih gul t _ ⟨x, _, gul, hx, hb, rfl⟩
  | bareLit _ h =>
    intro gul t x hx
    cases h x hx
    simp only [nommG, tbind_zero]

/-- **The link of one row, alone**: its certificate passes the walk (`rowOK`), the rows of the table have
normal socks over the store proper (`rowU`), and the rows with a claim pass (`rowCl`).  The rows it calls
need not pass when their claim is `any`. -/
theorem link_run (lib : Lib) {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base) {tab : Tr Row}
    {n : Nat} (hU : tab.all (rowU base) = true) (hC : tab.all (rowCl (st.vars base) tab n base) = true)
    {j : Nat} {row : Row} (hj : tab.get j = some row) (hc : rowOK (st.vars base) tab n base row = true)
    (gul : Noun) (t : Trace) {x : Noun} (hx : fits st row.k x) :
    minkR lib gul t x (st.env row.f) = nommG lib gul t x (nommOf st tab row.c) :=
  annot_run (row_annot lib hS hB hU (claimsChecked_of hC) hj hc) gul t x hx

/-- The link of a row of a table that passes the test, as an equation. -/
theorem link_run_tab (lib : Lib) {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base) {tab : Tr Row}
    {n : Nat} (hU : tab.all (rowU base) = true) (hT : tabOK (st.vars base) tab n base = true)
    {j : Nat} {row : Row} (hj : tab.get j = some row)
    (gul : Noun) (t : Trace) {x : Noun} (hx : fits st row.k x) :
    minkR lib gul t x (st.env row.f) = nommG lib gul t x (nommOf st tab row.c) :=
  annot_run (row_annot lib hS hB hU (claimsChecked_of_tabOK hT) hj (Tr.all_get hT hj)) gul t x hx

/-- The noun that the knowledge `k` has at the axis `ax`, when it has one there. -/
def Knowledge.at? (st : Store) (ax : Nat) (k : Knowledge) : Option Noun :=
  (axisPath ax).bind fun p => (Knowledge.slotD st p k).bind fun r =>
    match r with
    | .lit i => some (st.env i)
    | .atom n => some (A n)
    | _ => none

/-- A noun of the knowledge has, at an axis where the knowledge has a noun, that noun. -/
theorem fits_at {st : Store} (hS : st.OK) {k : Knowledge} {x : Noun} {ax : Nat} {v : Noun}
    (hx : fits st k x) (h : k.at? st ax = some v) : slot? ax x = some v := by
  unfold Knowledge.at? at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, hd⟩ := slotD_slot hS hp hr hx
  rw [hy]
  cases r with
  | lit i => cases h; cases hd; rfl
  | atom n => cases h; cases hd; rfl
  | _ => cases h

end Link
end Formalization

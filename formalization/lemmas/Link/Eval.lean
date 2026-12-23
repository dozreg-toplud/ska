import lemmas.Link.Store
import lemmas.Ska.FolLoopFacts

/-!
# Link generator, part 2: total evaluation on knowledge (track LG1, a prototype)

`ev st n k f`: what the formula `f` (a noun of the store) returns on the subjects of `k`, when it
returns on every one of them and never calls a formula it does not know.  `ev_sound`: then `+mink`
returns a product in the answer, from every scry gate.  This is what the rules of `Annot` with a
side condition "returns on every subject" ask (a literal that `+know` folded, a `%6` whose
condition is known, the formula of an inlined call, the clue of a `%memo`).
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-! ## Products of `+mink` from the empty trace -/

/-- `+mink` returns the product `y` on `[x f]`. -/
def M (lib : Lib) (gul : Noun) (x f y : Noun) : Prop := minkR lib gul [] x f = some (Tone.zero y)

theorem M_iff {lib : Lib} {gul x f y : Noun} : M lib gul x f y ↔ Mink lib gul [] x f (Tone.zero y) :=
  minkR_eq_some

theorem mr_trace {lib : Lib} {gul : Noun} {t : Trace} (t' : Trace) {x f y : Noun}
    (h : minkR lib gul t x f = some (Tone.zero y)) : minkR lib gul t' x f = some (Tone.zero y) := by
  obtain ⟨n, hn⟩ := minkR_eq_some.mp h
  exact minkR_eq_some.mpr ⟨n, mink_t_of_nil_zero t' (mink_nil_of_zero hn)⟩

section rules
variable {lib : Lib} {gul : Noun}

theorem M.det {x f y y' : Noun} (h : M lib gul x f y) (h' : M lib gul x f y') : y = y' := by
  have e := h.symm.trans h'
  cases e; rfl

theorem m_cell {x b c d l r : Noun} (h1 : M lib gul x (C b c) l) (h2 : M lib gul x d r) :
    M lib gul x (C (C b c) d) (C l r) := by
  unfold M at *; rw [minkR_cell, h1, tbind_zero, h2, tbind_zero]

theorem m_0 {x y : Noun} {ax : Nat} (h : slot? ax x = some y) : M lib gul x (C (A 0) (A ax)) y := by
  unfold M; rw [minkR_op0, h]; rfl

theorem m_1 (x k : Noun) : M lib gul x (C (A 1) k) k := by
  unfold M; rw [minkR_op1]

theorem m_2 {x b c s' f' y : Noun} (h1 : M lib gul x b s') (h2 : M lib gul x c f')
    (h3 : M lib gul s' f' y) : M lib gul x (C (A 2) (C b c)) y := by
  unfold M at *; rw [minkR_op2, h1, tbind_zero, h2, tbind_zero, h3]

theorem m_3 {x b p : Noun} (h : M lib gul x b p) : M lib gul x (C (A 3) b) (wut p) := by
  unfold M at *; rw [minkR_op3, h, tbind_zero]

theorem m_4 {x b : Noun} {n : Nat} (h : M lib gul x b (A n)) : M lib gul x (C (A 4) b) (A (n + 1)) := by
  unfold M at *; rw [minkR_op4, h, tbind_zero]; rfl

theorem m_5 {x b c p q : Noun} (h1 : M lib gul x b p) (h2 : M lib gul x c q) :
    M lib gul x (C (A 5) (C b c)) (eqCode p q) := by
  unfold M at *; rw [minkR_op5, h1, tbind_zero, h2, tbind_zero]

theorem m_6_0 {x b c d y : Noun} (h1 : M lib gul x b (A 0)) (h2 : M lib gul x c y) :
    M lib gul x (C (A 6) (C b (C c d))) y := by
  unfold M at *; rw [minkR_op6, h1, tbind_zero]; exact h2

theorem m_6_1 {x b c d y : Noun} (h1 : M lib gul x b (A 1)) (h2 : M lib gul x d y) :
    M lib gul x (C (A 6) (C b (C c d))) y := by
  unfold M at *; rw [minkR_op6, h1, tbind_zero]; exact h2

theorem m_7 {x b c s' y : Noun} (h1 : M lib gul x b s') (h2 : M lib gul s' c y) :
    M lib gul x (C (A 7) (C b c)) y := by
  unfold M at *; rw [minkR_op7, h1, tbind_zero, h2]

theorem m_8 {x b c h y : Noun} (h1 : M lib gul x b h) (h2 : M lib gul (C h x) c y) :
    M lib gul x (C (A 8) (C b c)) y := by
  unfold M at *; rw [minkR_op8, h1, tbind_zero, h2]

theorem m_9 {x c core arm y : Noun} {ax : Nat} (h1 : M lib gul x c core)
    (h2 : slot? ax core = some arm) (h3 : M lib gul core arm y) :
    M lib gul x (C (A 9) (C (A ax) c)) y := by
  unfold M at *; rw [minkR_op9, h1, tbind_zero, h2]; exact h3

theorem m_10 {x v tgt tg w y : Noun} {ax : Nat} (h0 : ax ≠ 0) (h1 : M lib gul x tgt tg)
    (h2 : M lib gul x v w) (h3 : edit? ax w tg = some y) :
    M lib gul x (C (A 10) (C (C (A ax) v) tgt)) y := by
  unfold M at *; rw [minkR_op10, if_neg h0, h1, tbind_zero, h2, tbind_zero, h3]; rfl

theorem m_11s {x nx y : Noun} (tag : Nat) (h : M lib gul x nx y) :
    M lib gul x (C (A 11) (C (A tag) nx)) y := by
  unfold M at *; rw [minkR_op11, h]

theorem m_11d {x clue nx c y : Noun} (tag : Nat) (h1 : M lib gul x clue c) (h2 : M lib gul x nx y) :
    M lib gul x (C (A 11) (C (C (A tag) clue) nx)) y := by
  unfold M at *; rw [minkR_op11d, h1, tbind_zero]; exact mr_trace _ h2

end rules

/-! ## Knowledge of `?`, `+` and `=` -/

/-- The knowledge says the noun is a cell. -/
def K.isCell (st : Store) : K → Bool
  | .cell _ _ => true
  | .lit i => (st.kids i).isSome
  | _ => false

theorem isCell_sound {st : Store} (hS : st.OK) {k : K} {y : Noun} (h : k.isCell st = true)
    (hy : den st k y) : ∃ a b, y = C a b := by
  cases k with
  | cell a b => obtain ⟨h1, t1, e, _, _⟩ := hy; exact ⟨h1, t1, e⟩
  | lit i =>
    simp only [K.isCell] at h
    cases hk : st.kids i with
    | none => rw [hk] at h; cases h
    | some p => exact ⟨_, _, hy.trans (hS.1 i p.1 p.2 hk)⟩
  | _ => cases h

def K.wut (st : Store) (k : K) : K :=
  match k with
  | .void => .void
  | .atom _ => .atom 1
  | _ => bif k.isCell st then .atom 0 else .any

theorem wut_sound {st : Store} (hS : st.OK) {k : K} {y : Noun} (hy : den st k y) :
    den st (k.wut st) (wut y) := by
  unfold K.wut
  split
  · exact hy.elim
  · cases hy; rfl
  · cases hc : k.isCell st with
    | false => trivial
    | true => obtain ⟨a, b, rfl⟩ := isCell_sound hS hc hy; rfl

def K.lus : K → Option K
  | .void => some .void
  | .atom n => some (.atom (n + 1))
  | _ => none

theorem lus_sound {st : Store} {k r : K} {y : Noun} (e : k.lus = some r) (hy : den st k y) :
    ∃ n, y = A n ∧ den st r (A (n + 1)) := by
  cases k with
  | void => exact hy.elim
  | atom n => cases e; cases hy; exact ⟨n, rfl, rfl⟩
  | _ => cases e

def K.eqK (st : Store) : K → K → K
  | .void, _ => .void
  | _, .void => .void
  | .atom n, .atom m => bif n == m then .atom 0 else .atom 1
  | .lit i, .lit j => bif i == j then .atom 0 else .any
  | .atom _, b => bif b.isCell st then .atom 1 else .any
  | a, .atom _ => bif a.isCell st then .atom 1 else .any
  | .lit i, .cell b1 b2 => bif (K.cell b1 b2).isRef st (.r i) then .atom 0 else .any
  | .cell a1 a2, .lit j => bif (K.cell a1 a2).isRef st (.r j) then .atom 0 else .any
  | _, _ => .any

theorem eqK_sound {st : Store} (hS : st.OK) {a b : K} {x y : Noun} (hx : den st a x) (hy : den st b y) :
    den st (K.eqK st a b) (eqCode x y) := by
  unfold K.eqK
  split
  · exact hx.elim
  · exact hy.elim
  · cases hx; cases hy
    rename_i n m
    cases e : (n == m) with
    | true => have : n = m := by simpa using e
              subst this; simp [eqCode]; rfl
    | false => have : n ≠ m := by simpa using e
               have : A n ≠ A m := fun h => this (by cases h; rfl)
               simp [eqCode, this]; rfl
  · rename_i i j
    cases e : (i == j) with
    | true => have : i = j := by simpa using e
              subst this; cases hx; cases hy; simp [eqCode]; rfl
    | false => trivial
  · rename_i b' _ _
    cases hc : K.isCell st b with
    | false => trivial
    | true =>
      obtain ⟨p, q, rfl⟩ := isCell_sound hS hc hy
      cases hx
      simp [eqCode]; rfl
  · rename_i a' _ _ _
    cases hc : K.isCell st a with
    | false => trivial
    | true =>
      obtain ⟨p, q, rfl⟩ := isCell_sound hS hc hx
      cases hy
      simp [eqCode]; rfl
  · rename_i i b1 b2
    cases hc : K.isRef st (K.cell b1 b2) (.r i) with
    | false => trivial
    | true =>
      have e : y = st.env i := isRef_sound hS _ _ _ hc hy
      have hx' : x = st.env i := hx
      subst hx'; subst e
      simp [eqCode]; rfl
  · rename_i a1 a2 j
    cases hc : K.isRef st (K.cell a1 a2) (.r j) with
    | false => trivial
    | true =>
      have e : x = st.env j := isRef_sound hS _ _ _ hc hx
      have hy' : y = st.env j := hy
      subst hy'; subst e
      simp [eqCode]; rfl
  · trivial

/-! ## Total evaluation -/

/-- `f` is `[op t]`. -/
def Store.arg (st : Store) (op : Nat) (f : Ref) : Option Ref :=
  match st.cell? f with
  | some (.a o, t) => bif o == op then some t else none
  | _ => none

theorem Store.arg_sound {st : Store} (hS : st.OK) {op : Nat} {f t : Ref} (e : st.arg op f = some t) :
    st.val f = C (A op) (st.val t) := by
  unfold Store.arg at e
  split at e
  · rename_i o t' hc
    cases ho : (o == op) with
    | false => rw [ho] at e; cases e
    | true =>
      rw [ho] at e; cases e
      have : o = op := by simpa using ho
      subst this
      exact Store.cell?_sound hS hc
  · cases e

/-- `f` is `[op b c]`. -/
def Store.arg2 (st : Store) (op : Nat) (f : Ref) : Option (Ref × Ref) :=
  (st.arg op f).bind st.cell?

theorem Store.arg2_sound {st : Store} (hS : st.OK) {op : Nat} {f b c : Ref}
    (e : st.arg2 op f = some (b, c)) : st.val f = C (A op) (C (st.val b) (st.val c)) := by
  unfold Store.arg2 at e
  obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  rw [Store.arg_sound hS e1, Store.cell?_sound hS e2]

/-- One formula with an opcode, its operands by `go`. -/
def evOp (st : Store) (go : K → Ref → Option K) (k : K) : Nat → Ref → Option K
  | 0, t => match t with
      | .a ax => (axisPath ax).bind fun p => K.slotD st p k
      | _ => none
  | 1, v => some (K.ofRef v)
  | 2, t => (st.cell? t).bind fun bc => (go k bc.1).bind fun S => (go k bc.2).bind fun G =>
      match G with
      | .lit g => go S (.r g)
      | .void => some .void
      | _ => none
  | 3, b => (go k b).bind fun r => some (r.wut st)
  | 4, b => (go k b).bind K.lus
  | 5, t => (st.cell? t).bind fun bc => (go k bc.1).bind fun a => (go k bc.2).bind fun b =>
      some (K.eqK st a b)
  | 6, t => (st.cell? t).bind fun bcd => (st.cell? bcd.2).bind fun cd => (go k bcd.1).bind fun c =>
      match c with
      | .atom 0 => go k cd.1
      | .atom 1 => go k cd.2
      | .void => some .void
      | _ => none
  | 7, t => (st.cell? t).bind fun bc => (go k bc.1).bind fun S => go S bc.2
  | 8, t => (st.cell? t).bind fun bc => (go k bc.1).bind fun S => go (K.mkCell S k) bc.2
  | 9, t => (st.cell? t).bind fun ac => match ac.1 with
      | .a ax => (axisPath ax).bind fun p => (go k ac.2).bind fun S => (K.slotD st p S).bind fun G =>
          match G with
          | .lit g => go S (.r g)
          | .void => some .void
          | _ => none
      | _ => none
  | 10, t => (st.cell? t).bind fun at' => (st.cell? at'.1).bind fun av => match av.1 with
      | .a ax => (axisPath ax).bind fun p => (go k at'.2).bind fun T => (go k av.2).bind fun V =>
          K.editD st p V T
      | _ => none
  | 11, t => (st.cell? t).bind fun hn => match hn.1 with
      | .a _ => go k hn.2
      | .r i => (st.kids i).bind fun tc => match tc.1 with
          | .a _ => (go k tc.2).bind fun _ => go k hn.2
          | _ => none
  | _, _ => none

def ev (st : Store) : Nat → K → Ref → Option K
  | 0, _, _ => none
  | n + 1, k, f =>
      match k with
      | .void => some .void
      | _ =>
        match st.cell? f with
        | none => none
        | some (.r i, t) => (st.kids i).bind fun _ => (ev st n k (.r i)).bind fun a =>
            (ev st n k t).bind fun b => some (K.mkCell a b)
        | some (.a op, t) => evOp st (ev st n) k op t

/-- `f` returns on every subject of `k`, a product of `r`. -/
def Tot (lib : Lib) (st : Store) (k : K) (f : Noun) (r : K) : Prop :=
  ∀ x, den st k x → ∀ gul, ∃ y, M lib gul x f y ∧ den st r y

theorem slotD_slot {st : Store} (hS : st.OK) {ax : Nat} {p : List Bool} {k r : K} {x : Noun}
    (hp : axisPath ax = some p) (e : K.slotD st p k = some r) (hx : den st k x) :
    ∃ y, slot? ax x = some y ∧ den st r y := by
  obtain ⟨y, hy, hr⟩ := slotD_sound hS p k r x e hx
  exact ⟨y, by unfold slot?; rw [hp]; exact hy, hr⟩

theorem evOp_sound (lib : Lib) {st : Store} (hS : st.OK) {go : K → Ref → Option K}
    (hgo : ∀ k f r, go k f = some r → Tot lib st k (st.val f) r) (k : K) (op : Nat) (t : Ref) (r : K)
    (h : evOp st go k op t = some r) : Tot lib st k (C (A op) (st.val t)) r := by
  intro x hx gul
  unfold evOp at h
  split at h
  · -- 0
    split at h
    · rename_i ax
      obtain ⟨p, hp, e⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, hr⟩ := slotD_slot hS hp e hx
      exact ⟨y, m_0 hy, hr⟩
    · cases h
  · -- 1
    cases h
    exact ⟨_, m_1 x _, den_ofRef.mpr rfl⟩
  · -- 2
    obtain ⟨⟨b, c⟩, hbc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, hSv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.cell?_sound hS hbc]
    obtain ⟨s', m1, hs'⟩ := hgo _ _ _ hSv x hx gul
    obtain ⟨g', m2, hg'⟩ := hgo _ _ _ hG x hx gul
    split at h
    · rename_i g
      obtain ⟨y, m3, hy⟩ := hgo _ _ _ h s' hs' gul
      have : g' = st.val (.r g) := hg'
      subst this
      exact ⟨y, m_2 m1 m2 m3, hy⟩
    · exact hg'.elim
    · cases h
  · -- 3
    obtain ⟨r', h1, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨p, m1, hp⟩ := hgo _ _ _ h1 x hx gul
    exact ⟨_, m_3 m1, wut_sound hS hp⟩
  · -- 4
    obtain ⟨r', h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, m1, hp⟩ := hgo _ _ _ h1 x hx gul
    obtain ⟨n, rfl, hn⟩ := lus_sound h hp
    exact ⟨_, m_4 m1, hn⟩
  · -- 5
    obtain ⟨⟨b, c⟩, hbc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [Store.cell?_sound hS hbc]
    obtain ⟨p, m1, hp⟩ := hgo _ _ _ ha x hx gul
    obtain ⟨q, m2, hq⟩ := hgo _ _ _ hb x hx gul
    exact ⟨_, m_5 m1 m2, eqK_sound hS hp hq⟩
  · -- 6
    obtain ⟨⟨b, cd'⟩, hbcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c, d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hc, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.cell?_sound hS hbcd, Store.cell?_sound hS hcd]
    obtain ⟨p, m1, hp⟩ := hgo _ _ _ hc x hx gul
    split at h
    · cases hp
      obtain ⟨y, m2, hy⟩ := hgo _ _ _ h x hx gul
      exact ⟨y, m_6_0 m1 m2, hy⟩
    · cases hp
      obtain ⟨y, m2, hy⟩ := hgo _ _ _ h x hx gul
      exact ⟨y, m_6_1 m1 m2, hy⟩
    · exact hp.elim
    · cases h
  · -- 7
    obtain ⟨⟨b, c⟩, hbc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, hSv, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.cell?_sound hS hbc]
    obtain ⟨s', m1, hs'⟩ := hgo _ _ _ hSv x hx gul
    obtain ⟨y, m2, hy⟩ := hgo _ _ _ h s' hs' gul
    exact ⟨y, m_7 m1 m2, hy⟩
  · -- 8
    obtain ⟨⟨b, c⟩, hbc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, hSv, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.cell?_sound hS hbc]
    obtain ⟨s', m1, hs'⟩ := hgo _ _ _ hSv x hx gul
    obtain ⟨y, m2, hy⟩ := hgo _ _ _ h (C s' x) (den_mkCell hs' hx) gul
    exact ⟨y, m_8 m1 m2, hy⟩
  · -- 9
    obtain ⟨⟨a, c⟩, hac, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.cell?_sound hS hac]
    split at h
    · rename_i ax hax
      simp only at hax
      subst hax
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨S, hSv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨core, m1, hcore⟩ := hgo _ _ _ hSv x hx gul
      obtain ⟨arm, harm, hg'⟩ := slotD_slot hS hp hG hcore
      split at h
      · rename_i g
        obtain ⟨y, m3, hy⟩ := hgo _ _ _ h core hcore gul
        have : arm = st.val (.r g) := hg'
        subst this
        exact ⟨y, m_9 m1 harm m3, hy⟩
      · exact hg'.elim
      · cases h
    · cases h
  · -- 10
    obtain ⟨⟨av1, tg⟩, hat, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a, v⟩, hav, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.cell?_sound hS hat, Store.cell?_sound hS hav]
    split at h
    · rename_i ax hax
      simp only at hax
      subst hax
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tgv, m1, htg⟩ := hgo _ _ _ hT x hx gul
      obtain ⟨w, m2, hw⟩ := hgo _ _ _ hV x hx gul
      obtain ⟨y, ey, hy⟩ := editD_sound hS p V T r w tgv h htg hw
      have h0 : ax ≠ 0 := by
        intro h0; subst h0; cases hp
      exact ⟨y, m_10 h0 m1 m2 (by unfold edit?; rw [hp]; exact ey), hy⟩
    · cases h
  · -- 11
    obtain ⟨⟨hint, nx⟩, hhn, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Store.cell?_sound hS hhn]
    split at h
    · rename_i tag htag
      simp only at htag
      subst htag
      obtain ⟨y, m1, hy⟩ := hgo _ _ _ h x hx gul
      exact ⟨y, m_11s tag m1, hy⟩
    · rename_i i hi
      simp only at hi
      subst hi
      obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i tag htag
        simp only at htag
        subst htag
        obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨c', m1, _⟩ := hgo _ _ _ hcv x hx gul
        obtain ⟨y, m2, hy⟩ := hgo _ _ _ h x hx gul
        refine ⟨y, ?_, hy⟩
        show M lib gul x (C (A 11) (C (st.env i) (st.val nx))) y
        rw [hS.1 i _ _ htc]
        exact m_11d tag m1 m2
      · cases h
  · cases h

theorem ev_sound (lib : Lib) {st : Store} (hS : st.OK) : ∀ (n : Nat) (k : K) (f : Ref) (r : K),
    ev st n k f = some r → Tot lib st k (st.val f) r := by
  intro n
  induction n with
  | zero => intro k f r h; cases h
  | succ n ih =>
    intro k f r h x hx gul
    unfold ev at h
    split at h
    · exact hx.elim
    · split at h
      · cases h
      · rename_i i t hc
        obtain ⟨⟨kd1, kd2⟩, hkd, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        obtain ⟨l, m1, hl⟩ := ih _ _ _ ha x hx gul
        obtain ⟨r', m2, hr'⟩ := ih _ _ _ hb x hx gul
        rw [Store.cell?_sound hS hc]
        refine ⟨C l r', ?_, den_mkCell hl hr'⟩
        have e : st.val (.r i) = C (st.val kd1) (st.val kd2) := hS.1 i _ _ hkd
        rw [e] at m1 ⊢
        exact m_cell m1 m2
      · rename_i op t hc
        rw [Store.cell?_sound hS hc]
        exact evOp_sound lib hS ih k op t r h x hx gul

end Link
end Formalization

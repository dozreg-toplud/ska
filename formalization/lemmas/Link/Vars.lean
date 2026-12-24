import lemmas.Link.Store
import lemmas.Sound
import lemmas.Ska.FolLoopFacts

/-!
# Link generator: provenance (track PIL, task 2 step 2, the first layer)

The check of a bell needs to say "the product has, at this place, the same noun as that part of the
subject": a callee's product is then known as far as the CALLER knows its subject, not only as far as the
callee's sock does (`+add-ops` returns `gen` with `blocks` replaced: what the caller knows of the other
fields of `gen` must survive the call).

Provenance is not a new constructor of `K`.  The part of the bell's subject at axis `n` is a literal with
the id `base + n`, in a store extended by the parts of a subject `x0` (`Store.withVars`): `rho x0 c n` is
that part, and the atom `c` where `x0` has no such axis.  The weak kids of the extended store say that the
parts of the part at `n` are the parts at `2n` and `2n + 1`, so `K.parts`, `K.slotP`, `K.editP`, `K.le`,
`K.join`, `K.isRef` keep provenance with no change, and every lemma of `lemmas/Link/Store.lean` applies
(they ask only `Store.OK`).

* `K.seed base ax k`: the sock `k` of a bell with every unknown part replaced by its variable: what the walk
  of the bell's formula starts from (`den_seed`).
* `K.subst st base S cl`: a claim `cl` of a callee (a knowledge over the callee's subject, with variables),
  at a call whose subject is known as `S`: the variable `n` becomes the part of `S` at axis `n`
  (`subst_sound`).  It does not ask that the axis exists: the claim holds in the callee's store for the two
  defaults `c = 0` and `c = 1`, so a claim that names a missing part of the subject has no noun.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- The part of the subject at an axis; the atom `c` where it has none. -/
def rho (x0 : Noun) (c : Nat) (n : Nat) : Noun := (slot? n x0).getD (A c)

theorem slot?_kids {n : Nat} (hn : 1 ≤ n) {x a b : Noun} (h : slot? n x = some (C a b)) :
    slot? (2 * n) x = some a ∧ slot? (2 * n + 1) x = some b := by
  unfold slot? at h ⊢
  rw [axisPath_step (2 * n) (by omega), axisPath_step (2 * n + 1) (by omega)]
  have e1 : 2 * n / 2 = n := by omega
  have e2 : (2 * n + 1) / 2 = n := by omega
  rw [e1, e2]
  cases hp : axisPath n with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Option.map_some] at h ⊢
    rw [slotAtPath_append, slotAtPath_append, h]
    have d1 : decide (2 * n % 2 = 1) = false := by simp
    have d2 : decide ((2 * n + 1) % 2 = 1) = true := by simp
    rw [d1, d2]
    exact ⟨rfl, rfl⟩

theorem rho_of_slot {x0 : Noun} {c n : Nat} {y : Noun} (h : slot? n x0 = some y) : rho x0 c n = y := by
  unfold rho; rw [h]; rfl

theorem rho_kids (x0 : Noun) (c : Nat) {n : Nat} (hn : 1 ≤ n) {a b : Noun} (h : rho x0 c n = C a b) :
    rho x0 c (2 * n) = a ∧ rho x0 c (2 * n + 1) = b := by
  unfold rho at h
  cases hs : slot? n x0 with
  | none => rw [hs] at h; cases h
  | some y =>
    rw [hs] at h
    have e : y = C a b := h
    subst e
    obtain ⟨h1, h2⟩ := slot?_kids hn hs
    exact ⟨rho_of_slot h1, rho_of_slot h2⟩

/-- The store with the parts of the subject `x0` at the ids from `base` on (`base + n` is the part at axis
`n`). -/
def Store.withVars (st : Store) (base : Nat) (x0 : Noun) (c : Nat) : Store where
  kids := fun i => bif Nat.blt i base then st.kids i else none
  env := fun i => bif Nat.blt i base then st.env i else rho x0 c (i - base)
  kidsW := fun i => bif Nat.blt i base then st.kidsW i else
    bif Nat.ble 1 (i - base) then some (.r (base + 2 * (i - base)), .r (base + 2 * (i - base) + 1)) else none

/-- The ids of the store proper are below `base`, and so are the parts they name. -/
def Store.Below (st : Store) (base : Nat) : Prop :=
  ∀ i h t, i < base → (st.kids i = some (h, t) ∨ st.kidsW i = some (h, t)) → h.lt base = true ∧ t.lt base = true

theorem withVars_env_lt {st : Store} {base : Nat} {x0 : Noun} {c i : Nat} (h : i < base) :
    (st.withVars base x0 c).env i = st.env i := by
  show (bif Nat.blt i base then st.env i else rho x0 c (i - base)) = st.env i
  rw [show Nat.blt i base = true from (Nat.blt_eq).mpr h]; rfl

theorem withVars_env_ge {st : Store} {base : Nat} {x0 : Noun} {c : Nat} (n : Nat) :
    (st.withVars base x0 c).env (base + n) = rho x0 c n := by
  show (bif Nat.blt (base + n) base then st.env (base + n) else rho x0 c (base + n - base)) = rho x0 c n
  have e : Nat.blt (base + n) base = false := by
    cases hb : Nat.blt (base + n) base with
    | false => rfl
    | true => have := (Nat.blt_eq).mp hb; omega
  rw [e, show base + n - base = n by omega]; rfl

theorem withVars_val_lt {st : Store} {base : Nat} {x0 : Noun} {c : Nat} {r : Ref} (h : r.lt base = true) :
    (st.withVars base x0 c).val r = st.val r := by
  cases r with
  | a n => rfl
  | r i => exact withVars_env_lt (by simpa [Ref.lt, Nat.blt_eq] using h)

theorem withVars_ok {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base) (x0 : Noun) (c : Nat) :
    (st.withVars base x0 c).OK := by
  constructor
  · intro i h t e
    have e' : (bif Nat.blt i base then st.kids i else none) = some (h, t) := e
    cases hb : Nat.blt i base with
    | false => rw [hb] at e'; cases e'
    | true =>
      rw [hb] at e'
      have hi : i < base := (Nat.blt_eq).mp hb
      obtain ⟨b1, b2⟩ := hB i h t hi (Or.inl e')
      rw [withVars_env_lt hi, withVars_val_lt b1, withVars_val_lt b2]
      exact hS.1 i h t e'
  · intro i h t e a b ea
    have e' : (bif Nat.blt i base then st.kidsW i else
        bif Nat.ble 1 (i - base) then some (Ref.r (base + 2 * (i - base)), Ref.r (base + 2 * (i - base) + 1))
        else none) = some (h, t) := e
    cases hb : Nat.blt i base with
    | true =>
      rw [hb] at e'
      have hi : i < base := (Nat.blt_eq).mp hb
      obtain ⟨b1, b2⟩ := hB i h t hi (Or.inr e')
      rw [withVars_env_lt hi] at ea
      rw [withVars_val_lt b1, withVars_val_lt b2]
      exact hS.2 i h t e' a b ea
    | false =>
      rw [hb] at e'
      have hi : base ≤ i := by
        rcases Nat.lt_or_ge i base with h' | h'
        · rw [(Nat.blt_eq).mpr h'] at hb; cases hb
        · exact h'
      obtain ⟨n, rfl⟩ : ∃ n, i = base + n := ⟨i - base, by omega⟩
      rw [show base + n - base = n by omega] at e'
      cases h1 : Nat.ble 1 n with
      | false => rw [h1] at e'; cases e'
      | true =>
        rw [h1] at e'
        cases e'
        have hn : 1 ≤ n := Nat.le_of_ble_eq_true h1
        rw [withVars_env_ge] at ea
        obtain ⟨r1, r2⟩ := rho_kids x0 c hn ea
        show a = (st.withVars base x0 c).env (base + 2 * n) ∧ b = (st.withVars base x0 c).env (base + 2 * n + 1)
        rw [withVars_env_ge, show base + 2 * n + 1 = base + (2 * n + 1) by omega, withVars_env_ge]
        exact ⟨r1.symm, r2.symm⟩

theorem kidsOf_lt {tr : Tr Ent} {i : Nat} {h t : Ref} (e : kidsOf tr i = some (h, t)) :
    h.lt i = true ∧ t.lt i = true := by
  unfold kidsOf at e
  split at e
  · rename_i h' t' _
    cases hb : (h'.lt i && t'.lt i) with
    | false => rw [hb] at e; cases e
    | true => rw [hb] at e; cases e; simpa [Bool.and_eq_true] using hb
  · cases e

theorem Ref.lt_mono {r : Ref} {i j : Nat} (h : r.lt i = true) (hij : i ≤ j) : r.lt j = true := by
  cases r with
  | a n => rfl
  | r k =>
    have hk : k < i := by simpa [Ref.lt, Nat.blt_eq] using h
    show Nat.blt k j = true
    exact (Nat.blt_eq).mpr (by omega)

/-- A store made from a table is below every `base`: an entry names only parts below itself. -/
theorem mkStore_below (tr : Tr Ent) (base : Nat) : (mkStore tr).Below base := by
  intro i h t hi e
  rcases e with e | e
  · obtain ⟨a, b⟩ := kidsOf_lt (show kidsOf tr i = some (h, t) from e)
    exact ⟨Ref.lt_mono a (by omega), Ref.lt_mono b (by omega)⟩
  · cases e

/-- Every literal of the knowledge is an id of the store proper. -/
def K.under (base : Nat) : K → Bool
  | .lit i => Nat.blt i base
  | .cell a b => a.under base && b.under base
  | .when i k => Nat.blt i base && k.under base
  | _ => true

theorem den_withVars {st : Store} {base : Nat} {x0 : Noun} {c : Nat} :
    ∀ {k : K} {y : Noun}, k.under base = true → (den (st.withVars base x0 c) k y ↔ den st k y) := by
  intro k
  induction k with
  | any => intro y _; exact Iff.rfl
  | void => intro y _; exact Iff.rfl
  | atom n => intro y _; exact Iff.rfl
  | lit i =>
    intro y hb
    have hi : i < base := (Nat.blt_eq).mp hb
    show y = (st.withVars base x0 c).env i ↔ y = st.env i
    rw [withVars_env_lt hi]
  | cell a b iha ihb =>
    intro y hb
    simp only [K.under, Bool.and_eq_true] at hb
    constructor
    · rintro ⟨h, t, e, h1, h2⟩; exact ⟨h, t, e, (iha hb.1).mp h1, (ihb hb.2).mp h2⟩
    · rintro ⟨h, t, e, h1, h2⟩; exact ⟨h, t, e, (iha hb.1).mpr h1, (ihb hb.2).mpr h2⟩
  | when i k ih =>
    intro y hb
    simp only [K.under, Bool.and_eq_true] at hb
    have hi : i < base := (Nat.blt_eq).mp hb.1
    show ((∃ h t, (st.withVars base x0 c).env i = C h t) → den (st.withVars base x0 c) k y) ↔
      ((∃ h t, st.env i = C h t) → den st k y)
    rw [withVars_env_lt hi]
    exact ⟨fun h hc => (ih hb.2).mp (h hc), fun h hc => (ih hb.2).mpr (h hc)⟩

/-- The sock of a bell, every part it does not know replaced by the variable of that part. -/
def K.seed (base : Nat) : Nat → K → K
  | ax, .any => .lit (base + ax)
  | ax, .cell a b => .cell (K.seed base (2 * ax) a) (K.seed base (2 * ax + 1) b)
  | _, k => k

/-- A subject that fits the sock fits the seeded sock in the store extended by its own parts. -/
theorem den_seed {st : Store} {base : Nat} {x0 : Noun} {c : Nat} :
    ∀ {k : K} {ax : Nat} {y : Noun}, k.under base = true → 1 ≤ ax → den st k y → slot? ax x0 = some y →
      den (st.withVars base x0 c) (K.seed base ax k) y := by
  intro k
  induction k with
  | any =>
    intro ax y _ _ _ hs
    show y = (st.withVars base x0 c).env (base + ax)
    rw [withVars_env_ge, rho_of_slot hs]
  | void => intro ax y _ _ hy _; exact hy.elim
  | atom n => intro ax y _ _ hy _; exact hy
  | lit i => intro ax y hb _ hy _; exact (den_withVars (k := K.lit i) hb).mpr hy
  | when i k _ => intro ax y hb _ hy _; exact (den_withVars (k := K.when i k) hb).mpr hy
  | cell a b iha ihb =>
    intro ax y hb hax hy hs
    simp only [K.under, Bool.and_eq_true] at hb
    obtain ⟨h, t, e, h1, h2⟩ := hy
    subst e
    obtain ⟨s1, s2⟩ := slot?_kids hax hs
    exact ⟨h, t, rfl, iha hb.1 (by omega) h1 s1, ihb hb.2 (by omega) h2 s2⟩

/-- A claim of a callee at a call: the variable of the part at axis `n` of the callee's subject becomes
what the caller knows of that part of the call's subject `S`.  A condition on a part of the callee's subject
is met when the caller knows that part to be a cell (`K.cellAt`); it becomes a condition on a noun of the
caller's (`K.keyOf` of what the caller knows there) when that noun being a cell makes the part one
(`K.strip`); otherwise the claim is dropped. -/
def K.subst (st : Store) (base : Nat) : K → K → K
  | S, .lit i => bif Nat.blt i base then .lit i else
      (match axisPath (i - base) with
       | some p => K.slotP st p S
       | none => .any)
  | S, .cell a b => K.mkCell (K.subst st base S a) (K.subst st base S b)
  | S, .when i k =>
      bif S.isVoid then .void else
      bif Nat.blt i base then K.mkWhenS st i (K.subst st base S k) else
      (match axisPath (i - base) with
       | none => .any
       | some p =>
         bif K.cellAt st p S then K.subst st base S k else
         (match (K.slotP st p S).keyOf with
          | none => .any
          | some m =>
            bif K.cellAt st p (K.strip st m S) then K.mkWhenS st m (K.subst st base (K.strip st m S) k)
            else .any))
  | _, k => k

theorem cellAt_rho {st : Store} (hS : st.OK) {n : Nat} {p : List Bool} (hp : axisPath n = some p) {S : K}
    {s : Noun} (h : K.cellAt st p S = true) (hs : den st S s) (c : Nat) : ∃ a b, rho s c n = C a b := by
  obtain ⟨a, b, e⟩ := cellAt_sound hS h hs
  refine ⟨a, b, rho_of_slot ?_⟩
  unfold slot?
  rw [hp]
  exact e

/-- **A claim at a call.**  `stC` is the caller's store (it agrees with the store proper below `base`), `S`
what the caller knows of the call's subject `s`.  A product `y` that is within the claim in the callee's
store, for both defaults, is within the substituted claim in the caller's store. -/
theorem subst_sound {st stC : Store} (hC : stC.OK) {base : Nat}
    (hagree : ∀ i, i < base → stC.env i = st.env i) {s : Noun} :
    ∀ (cl : K) (S : K) (y : Noun), den stC S s → den (st.withVars base s 0) cl y →
      den (st.withVars base s 1) cl y → den stC (K.subst stC base S cl) y := by
  intro cl
  induction cl with
  | any => intro S y _ _ _; trivial
  | void => intro S y _ h0 _; exact h0.elim
  | atom n => intro S y _ h0 _; exact h0
  | lit i =>
    intro S y hs h0 h1
    show den stC (bif Nat.blt i base then K.lit i else
      (match axisPath (i - base) with | some p => K.slotP stC p S | none => K.any)) y
    cases hb : Nat.blt i base with
    | true =>
      have hi : i < base := (Nat.blt_eq).mp hb
      have e0 : y = (st.withVars base s 0).env i := h0
      rw [withVars_env_lt hi] at e0
      show y = stC.env i
      rw [hagree i hi]; exact e0
    | false =>
      have hi : base ≤ i := by
        rcases Nat.lt_or_ge i base with h' | h'
        · rw [(Nat.blt_eq).mpr h'] at hb; cases hb
        · exact h'
      obtain ⟨n, rfl⟩ : ∃ n, i = base + n := ⟨i - base, by omega⟩
      have e0 : y = (st.withVars base s 0).env (base + n) := h0
      have e1 : y = (st.withVars base s 1).env (base + n) := h1
      rw [withVars_env_ge] at e0 e1
      rw [show base + n - base = n by omega]
      cases hsl : slot? n s with
      | none =>
        unfold rho at e0 e1
        rw [hsl] at e0 e1
        rw [e0] at e1
        cases e1
      | some z =>
        rw [rho_of_slot hsl] at e0
        subst e0
        unfold slot? at hsl
        cases hp : axisPath n with
        | none => rw [hp] at hsl; cases hsl
        | some p =>
          rw [hp] at hsl
          exact slotP_sound hC p S s y hs hsl
  | cell a b iha ihb =>
    intro S y hs h0 h1
    obtain ⟨h, t, e, a0, b0⟩ := h0
    obtain ⟨h', t', e', a1, b1⟩ := h1
    subst e
    cases e'
    exact den_mkCell (iha S h hs a0 a1) (ihb S t hs b0 b1)
  | when i k ih =>
    intro S y hs h0 h1
    simp only [K.subst]
    cases hv : S.isVoid with
    | true =>
      cases S with
      | void => exact hs.elim
      | _ => cases hv
    | false =>
      simp only [cond_false]
      cases hb : Nat.blt i base with
      | true =>
        have hi : i < base := (Nat.blt_eq).mp hb
        simp only [cond_true]
        refine den_mkWhenS hC fun hc => ?_
        rw [hagree i hi] at hc
        refine ih S y hs (h0 ?_) (h1 ?_)
        · rw [withVars_env_lt hi]; exact hc
        · rw [withVars_env_lt hi]; exact hc
      | false =>
        have hi : base ≤ i := by
          rcases Nat.lt_or_ge i base with h' | h'
          · rw [(Nat.blt_eq).mpr h'] at hb; cases hb
          · exact h'
        obtain ⟨n, rfl⟩ : ∃ n, i = base + n := ⟨i - base, by omega⟩
        simp only [cond_false]
        rw [show base + n - base = n by omega]
        have key : ∀ S', den stC S' s → (∀ c, ∃ a b, rho s c n = C a b) → den stC (K.subst stC base S' k) y := by
          intro S' hs' hr
          refine ih S' y hs' (h0 ?_) (h1 ?_)
          · rw [withVars_env_ge]; exact hr 0
          · rw [withVars_env_ge]; exact hr 1
        cases hp : axisPath n with
        | none => trivial
        | some p =>
          simp only
          cases hca : K.cellAt stC p S with
          | true => exact key S hs fun c => cellAt_rho hC hp hca hs c
          | false =>
            simp only [cond_false]
            cases hk : (K.slotP stC p S).keyOf with
            | none => trivial
            | some m =>
              simp only
              cases hcb : K.cellAt stC p (K.strip stC m S) with
              | false => trivial
              | true =>
                simp only [cond_true]
                refine den_mkWhenS hC fun hc => ?_
                have hs' := strip_sound hC hc hs
                exact key _ hs' fun c => cellAt_rho hC hp hcb hs' c

/-! ## A `%6` whose test is known -/

/-- **Nock: a `%6` that returned took the branch its test named.**  (`mink_inv_n6` without the test's
value dropped.)  From Nock alone: nothing here says that the test returns; a `%6` that returned has a test
that returned 0 or 1. -/
theorem mink_inv_n6_test {lib : Lib} {gul : Noun} {x b c d p : Noun}
    (h : Mink lib gul [] x (n4 (A 6) b c d) (Tone.zero p)) :
    (Mink lib gul [] x b (Tone.zero (A 0)) ∧ Mink lib gul [] x c (Tone.zero p)) ∨
    (Mink lib gul [] x b (Tone.zero (A 1)) ∧ Mink lib gul [] x d (Tone.zero p)) := by
  obtain ⟨n, hn⟩ := mink_succ h
  simp only [minkStep] at hn
  obtain ⟨t, ht, hn⟩ := tbind_zero_inv hn
  match t, ht, hn with
  | Noun.atom 0, ht, hn => exact Or.inl ⟨⟨n, ht⟩, ⟨n, hn⟩⟩
  | Noun.atom 1, ht, hn => exact Or.inr ⟨⟨n, ht⟩, ⟨n, hn⟩⟩
  | Noun.atom (_ + 2), _, hn => simp at hn
  | Noun.cell _ _, _, hn => simp at hn

/-- The product of a `%6` whose test's product is known as `c`: the branch that `c` names when it is the
atom 0 or 1, the join of both otherwise. -/
def K.pick6 (st : Store) (c a b : K) : K :=
  match c with
  | .atom 0 => a
  | .atom 1 => b
  | _ => K.join st a b

/-- **The known-condition rule**, on knowledge: the test returned `t` within `c`, the product is within the
taken branch's knowledge. -/
theorem pick6_sound {st : Store} (hS : st.OK) {c a b : K} {t y : Noun} (ht : den st c t)
    (h : (t = A 0 ∧ den st a y) ∨ (t = A 1 ∧ den st b y)) : den st (K.pick6 st c a b) y := by
  have hj : den st (K.join st a b) y := join_sound hS a b y (h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
  cases c with
  | atom n =>
    have e : t = A n := ht
    match n, e with
    | 0, e =>
      rcases h with h | h
      · exact h.2
      · rw [h.1] at e; cases e
    | 1, e =>
      rcases h with h | h
      · rw [h.1] at e; cases e
      · exact h.2
    | _ + 2, _ => exact hj
  | any => exact hj
  | void => exact hj
  | lit i => exact hj
  | cell c1 c2 => exact hj
  | when i k => exact hj

#print axioms mink_inv_n6_test
#print axioms pick6_sound
#print axioms withVars_ok
#print axioms den_seed
#print axioms subst_sound

end Link
end Formalization

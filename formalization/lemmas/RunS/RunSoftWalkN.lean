import lemmas.RunS.RunSoftSubj

/-! # The subject of a soft call's cold path, with every part handed on WALKED along the callee's need

Track RN1, Fable 5.2, the thirty-second run (2026-12-20).  Groundwork for the Hoon round that follows the run
(choice (i) of report section 4.88, approved by the author in principle on 2026-12-20: "cold path change is ok"):
the emitted `+soft-cons` is to rebuild, below a part handed on, what the hook of `RunS` builds.  NOTHING here
reads the model of `+soft-emit`: the file is about `subjectOf` and `softCut` of `lemmas/Run/RunSoft.lean`.

Today (`subj_top` of `RunSoftSubj.lean`) the open subject under the node of a part handed on is the noun of the
part only ON THE CALLEE'S NEED (`sameOn`), and the three sites of (SOFT-EMIT) pay for the difference with
`OracleSame`.  Here:

* `walkN n k v`: the noun `v` of a part walked along the callee's need `n` there: a cell goes on into its
  halves where the need has a pair, an atom is whole, a `%this` and a `%both` take the noun whole, and where the
  need has nothing the walk gives what the callee's bell knows (the sock's data).  It is the meaning of the
  blocks that the variant emits (harness H60 / H61, `softWalkV60`: the subject of the hook is the noun that the
  blocks build at 1,258,351 points of 857 shards, 0 false, where the emission of today has 47,162 false).
* `walkN_whole`: with no `%none` in the need the walk is the identity, so the code of today (the register of the
  part, no test) is unchanged there.
* `coversS`: (COVER) in the STRICT form: where the callee needs nothing the part is not taken apart.  Executed
  first (harness H61, all 857 shards: rows `s7CovS1` 553,821 points, `s7CoverS0` 500,173, `uGEntCovS` 234,478,
  `uNEntCovS` 87,378, 0 false each).  It is NOT proved as an invariant: `subj_topV` takes it as a hypothesis.
* **`subj_topV`**: under the hypotheses of `subj_top`, with (COVER) strict, the open subject under the node of a
  part handed on IS `walkN` of the noun of the part.  An equality of nouns: no oracle is asked anything. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **The noun of a part handed on, walked along the callee's need there** (the cold path of a soft call after
the Hoon change of section 4.88).  `none`: the sock is `void` where the need has nothing (`subjectOf` is stuck
there too). -/
def walkN : Need → Sock → Noun → Option Noun
  | Need.none, k, _ => (match k with
    | Sock.mk _ d => some d
    | Sock.void => Option.none)
  | Need.pair h t, k, Noun.cell x y =>
    (walkN h (So.hed k) x).bind fun a => (walkN t (So.tel k) y).map fun b => Noun.cell a b
  | _, _, v => some v

/-- The need has a part with nothing in it below no `%this` and no `%both` (`+need-has-none` of the diff). -/
def needHasNone : Need → Bool
  | Need.none => true
  | Need.pair h t => needHasNone h || needHasNone t
  | _ => false

/-- **Where the need has no part with nothing in it the walk is the identity**: the part is handed on whole, as
today, and no test is emitted. -/
theorem walkN_whole : ∀ (n : Need) (k : Sock) (v : Noun), needHasNone n = false → walkN n k v = some v := by
  intro n
  induction n with
  | none => intro k v h; simp [needHasNone] at h
  | this r => intro k v _; cases v <;> rfl
  | both r h t _ _ => intro k v _; cases v <;> rfl
  | lax g r h t _ _ => intro k v _; cases v <;> rfl
  | pair h t ih1 ih2 =>
    intro k v hn
    simp only [needHasNone, Bool.or_eq_false_iff] at hn
    cases v with
    | atom m => rfl
    | cell x y => simp [walkN, ih1 (So.hed k) x hn.1, ih2 (So.tel k) y hn.2]

/-- **(COVER) in the strict form**: as `covers`, and where the callee needs nothing the part is not taken apart
(no pair, no `%both`): no try fails at a node where the callee's need has nothing. -/
def coversS : Need → Need → Bool
  | Need.none, Need.pair _ _ => false
  | Need.none, Need.both _ _ _ => false
  | Need.none, _ => true
  | Need.this r, Need.this r' => r == r'
  | Need.this r, Need.both r' _ _ => r == r'
  | Need.both r _ _, Need.this r' => r == r'
  | Need.both r _ _, Need.both r' _ _ => r == r'
  | Need.pair h t, Need.pair h' t' => coversS h h' && coversS t t'
  | Need.pair h t, Need.both _ h' t' => coversS h h' && coversS t t'
  | _, _ => false

theorem coversS_covers : ∀ (n tn : Need), coversS n tn = true → covers n tn = true := by
  intro n
  induction n with
  | none => intro tn _; cases tn <;> rfl
  | this r => intro tn h; cases tn <;> simp_all [coversS, covers]
  | both r h t _ _ => intro tn h; cases tn <;> simp_all [coversS, covers]
  | lax g r h t _ _ => intro tn h; cases tn <;> simp [coversS] at h
  | pair h t ih1 ih2 =>
    intro tn hc
    cases tn with
    | pair h' t' =>
      simp only [coversS, Bool.and_eq_true] at hc
      simp [covers, ih1 h' hc.1, ih2 t' hc.2]
    | both r h' t' =>
      simp only [coversS, Bool.and_eq_true] at hc
      simp [covers, ih1 h' hc.1, ih2 t' hc.2]
    | none => simp [coversS] at hc
    | this _ => simp [coversS] at hc
    | lax _ _ _ _ => simp [coversS] at hc

theorem coversS_none {tn : Need} (hc : coversS Need.none tn = true) : pairParts tn = Option.none := by
  cases tn <;> simp_all [coversS, pairParts]

theorem coversS_pair {h t tn : Need} (hc : coversS (Need.pair h t) tn = true) :
    ∃ h' t', pairParts tn = some (h', t') ∧ coversS h h' = true ∧ coversS t t' = true := by
  cases tn with
  | pair h' t' =>
    simp only [coversS, Bool.and_eq_true] at hc
    exact ⟨h', t', rfl, hc.1, hc.2⟩
  | both r h' t' =>
    simp only [coversS, Bool.and_eq_true] at hc
    exact ⟨h', t', rfl, hc.1, hc.2⟩
  | none => simp [coversS] at hc
  | this _ => simp [coversS] at hc
  | lax _ _ _ _ => simp [coversS] at hc

/-- A try at the node of the cut itself: the need of the part has a cell there and the noun is an atom. -/
theorem try_root_atom (sur : NeedOrd) (k : Sock) {tn : Need} {v : Noun} {a : Nat} {c : Cut} (ha : a ≠ 0)
    (hc : softCut sur k tn v a 1 = some c) {t : Nat × Noun × Need} (ht : t ∈ c.tries) (e : t.1 = a) :
    (∃ p, pairParts tn = some p) ∧ ∃ m, v = Noun.atom m := by
  cases hp : pairParts tn with
  | none => rw [cut_flat sur k hp hc] at ht; cases ht
  | some p =>
    obtain ⟨h', t'⟩ := p
    cases v with
    | atom n => exact ⟨⟨_, rfl⟩, n, rfl⟩
    | cell x y =>
      obtain ⟨cx, cy, hx, hy, _, htr⟩ := cut_cell sur k ha hp hc
      rw [htr] at ht
      exfalso
      rcases List.mem_append.1 ht with h1 | h1
      · have := under_le ((softCut_nodes sur k _ _ _ _ cx hx).1 t h1).2
        omega
      · have := under_le ((softCut_nodes sur k _ _ _ _ cy hy).1 t h1).2
        omega

/-- **Under the node of a part handed on the open subject IS the walk of the noun of the part.**  The hypotheses
are those of `subj_top` with (COVER) strict; the conclusion is an equality of nouns where `subj_top` has
`sameOn` of the callee's need. -/
theorem subj_topV (sur : NeedOrd) (k0 : Sock) (tomF : List (Nat × Noun)) (mo : Regs) :
    ∀ (n tn : Need) (v : Noun) (a : Nat) (k : Sock) (c : Cut) (S : Noun), a ≠ 0 → coversS n tn = true →
      softCut sur k0 tn v a 1 = some c → (∀ o ∈ c.own, read o.1 mo = some o.2) →
      (∀ t ∈ c.tries, tomF.lookup t.1 = some t.2.1) →
      (∀ a' u, under a a' → tomF.lookup a' = some u → ∃ t ∈ c.tries, t.1 = a' ∧ t.2.1 = u) →
      subjectOf tomF mo n a k = some S → walkN n k v = some S := by
  have root : ∀ (n tn : Need) (v : Noun) (a : Nat) (k : Sock) (c : Cut) (S u : Noun), a ≠ 0 →
      coversS n tn = true → softCut sur k0 tn v a 1 = some c →
      (∀ a' u, under a a' → tomF.lookup a' = some u → ∃ t ∈ c.tries, t.1 = a' ∧ t.2.1 = u) →
      tomF.lookup a = some u → subjectOf tomF mo n a k = some S → walkN n k v = some S := by
    intro n tn v a k c S u ha hcov hc hF2 hl hS
    rw [subjectOf.eq_def] at hS
    simp only [hl] at hS
    obtain ⟨t, ht, e1, e2⟩ := hF2 a u (under_refl a) hl
    have hv := try_root sur k0 ha hc ht e1
    obtain ⟨⟨p, hp⟩, m, hm⟩ := try_root_atom sur k0 ha hc ht e1
    have hS' : u = S := Option.some.inj hS
    rw [← hS', ← e2, hv, hm]
    cases n with
    | none => rw [coversS_none hcov] at hp; cases hp
    | this r => rfl
    | both r h t => rfl
    | lax g r h t => rfl
    | pair h t => rfl
  intro n
  induction n with
  | none =>
    intro tn v a k c S ha hcov hc hown hF1 hF2 hS
    cases hl : tomF.lookup a with
    | some u => exact root _ tn v a k c S u ha hcov hc hF2 hl hS
    | none =>
      rw [subjectOf.eq_def] at hS
      simp only [hl] at hS
      cases k with
      | void => cases hS
      | mk cp d => cases v <;> exact hS
  | lax g r h t _ _ =>
    intro tn v a k c S ha hcov hc hown hF1 hF2 hS
    cases tn <;> simp [coversS] at hcov
  | this r =>
    intro tn v a k c S ha hcov hc hown hF1 hF2 hS
    cases hl : tomF.lookup a with
    | some u => exact root _ tn v a k c S u ha hcov hc hF2 hl hS
    | none =>
      rw [subjectOf.eq_def] at hS
      simp only [hl] at hS
      have hg := hown _ (cut_head sur k0 ha (covers_this (coversS_covers _ _ hcov)) hc)
      have hS' : read r mo = some S := hS
      rw [hg] at hS'
      rw [← Option.some.inj hS']
      cases v <;> rfl
  | both r h t _ _ =>
    intro tn v a k c S ha hcov hc hown hF1 hF2 hS
    cases hl : tomF.lookup a with
    | some u => exact root _ tn v a k c S u ha hcov hc hF2 hl hS
    | none =>
      rw [subjectOf.eq_def] at hS
      simp only [hl] at hS
      have hg := hown _ (cut_head sur k0 ha (covers_both (coversS_covers _ _ hcov)) hc)
      have hS' : read r mo = some S := hS
      rw [hg] at hS'
      rw [← Option.some.inj hS']
      cases v <;> rfl
  | pair h t ih1 ih2 =>
    intro tn v a k c S ha hcov hc hown hF1 hF2 hS
    cases hl : tomF.lookup a with
    | some u => exact root _ tn v a k c S u ha hcov hc hF2 hl hS
    | none =>
      obtain ⟨h', t', hp, c1, c2⟩ := coversS_pair hcov
      cases v with
      | atom n =>
        have htr := (cut_atom sur k0 hp hc).2
        have := hF1 (a, Noun.atom n, Need.pair h' t') (by rw [htr]; exact List.mem_singleton_self _)
        rw [hl] at this; cases this
      | cell x y =>
        obtain ⟨cx, cy, hx, hy, eo, htr⟩ := cut_cell sur k0 ha hp hc
        have ox : ∀ o ∈ cx.own, o ∈ c.own := fun o ho => by
          rw [eo]; exact List.mem_append_right _ (List.mem_append_left _ ho)
        have oy : ∀ o ∈ cy.own, o ∈ c.own := fun o ho => by
          rw [eo]; exact List.mem_append_right _ (List.mem_append_right _ ho)
        rw [subjectOf.eq_def] at hS
        simp only [hl, pegF_2, pegF_3] at hS
        obtain ⟨Sa, ea, hS2⟩ := Option.bind_eq_some_iff.1 hS
        obtain ⟨Sb, eb, eS⟩ := Option.map_eq_some_iff.1 hS2
        have a1 : 1 ≤ a := by omega
        have sa := ih1 h' x (2 * a) (So.hed k) cx Sa (by omega) c1 hx (fun o ho => hown o (ox o ho))
          (fun t' ht' => hF1 t' (by rw [htr]; exact List.mem_append_left _ ht'))
          (fun a' u hu hl' => by
            obtain ⟨t', ht', e1, e2⟩ := hF2 a' u (under_of_child a1 (i := 0) (by omega) hu) hl'
            rw [htr] at ht'
            rcases List.mem_append.1 ht' with h1 | h1
            · exact ⟨t', h1, e1, e2⟩
            · exfalso
              have hu2 := ((softCut_nodes sur k0 _ _ _ _ cy hy).1 t' h1).2
              rw [e1] at hu2
              have := under_sib a1 a' (i := 0) (j := 1) (by omega) (by omega) hu hu2
              omega) ea
        have sb := ih2 t' y (2 * a + 1) (So.tel k) cy Sb (by omega) c2 hy (fun o ho => hown o (oy o ho))
          (fun t' ht' => hF1 t' (by rw [htr]; exact List.mem_append_right _ ht'))
          (fun a' u hu hl' => by
            obtain ⟨t', ht', e1, e2⟩ := hF2 a' u (under_of_child a1 (i := 1) (by omega) hu) hl'
            rw [htr] at ht'
            rcases List.mem_append.1 ht' with h1 | h1
            · exfalso
              have hu2 := ((softCut_nodes sur k0 _ _ _ _ cx hx).1 t' h1).2
              rw [e1] at hu2
              have := under_sib a1 a' (i := 0) (j := 1) (by omega) (by omega) hu2 hu
              omega
            · exact ⟨t', h1, e1, e2⟩) eb
        rw [← eS]
        simp [walkN, sa, sb]

/-! ## The walk from the node 1 -/

/-- **The subject of the callee on the cold path after the change** (`+soft-cons` with the walks, as a
meaning): `subjectOf` with the noun of every part handed on (`tomV`: node, noun) WALKED along the callee's need
at its node, where `subjectOf` of the closed code of today has the noun whole. -/
def subjectOfW (tomV : List (Nat × Noun)) (m : Regs) : Need → Nat → Sock → Option Noun
  | ned, axe, k => match tomV.lookup axe with
    | some v => walkN ned k v
    | Option.none => match ned with
      | Need.this r => read r m
      | Need.both r _ _ => read r m
      | Need.none => (match k with
        | Sock.mk _ d => some d
        | Sock.void => Option.none)
      | Need.lax _ _ _ _ => Option.none
      | Need.pair h t =>
        (subjectOfW tomV m h (Hoon.pegF axe 2) (So.hed k)).bind fun a =>
          (subjectOfW tomV m t (Hoon.pegF axe 3) (So.tel k)).map fun b => Noun.cell a b

/-- (COVER) with `coversS` at the node of a part handed on (`coverAt` of `RunSoftSubj.lean`, strict). -/
def coverAtS (topsN : List (Nat × Need)) (dfn : List Nat) : Need → Nat → Bool
  | n, a => match topsN.lookup a with
    | some t => coversS n t
    | Option.none => match n with
      | Need.this r => !dfn.contains r
      | Need.both r _ _ => !dfn.contains r
      | Need.none => true
      | Need.lax _ _ _ _ => true
      | Need.pair h t => coverAtS topsN dfn h (Hoon.pegF a 2) && coverAtS topsN dfn t (Hoon.pegF a 3)

/-- **The two subjects are the same noun.**  `subj_walk` of `RunSoftSubj.lean` with the parts handed on walked:
under (COVER) strict, where the two stores hold the same in the registers below `N` that are in the need of no
try, and under a part handed on the open subject is the walk of the noun of the part (`subj_topV`), the subject
that the open code gives the callee (`subjectOf` over the failed tries `tomF`) IS the subject of the cold path
after the change (`subjectOfW`).  `subj_walk` concludes `sameOn` of the callee's need, and (SOFT-EMIT) pays
for the difference with `OracleSame`; here nothing is left to pay. -/
theorem subj_walkV (tomV tomF : List (Nat × Noun)) (topsN : List (Nat × Need)) (dfn : List Nat) (m0 mo : Regs)
    (N : Nat) (hD : ∀ r, r < N → r ∉ dfn → read r m0 = read r mo)
    (hV : ∀ a v, tomV.lookup a = some v → a ≠ 0 ∧ ∃ tn, topsN.lookup a = some tn ∧
      ∀ n k S, coversS n tn = true → subjectOf tomF mo n a k = some S → walkN n k v = some S)
    (hVn : ∀ a, tomV.lookup a = none → topsN.lookup a = none)
    (hF : ∀ a u, tomF.lookup a = some u → ∃ nd, tomV.lookup nd ≠ none ∧ under nd a) :
    ∀ (ned : Need) (a : Nat) (k : Sock) (S : Noun), 1 ≤ a →
      (∀ nd, tomV.lookup nd ≠ none → under nd a → nd = a) →
      coverAtS topsN dfn ned a = true → (∀ r ∈ flattenNeed ned, r < N) →
      subjectOf tomF mo ned a k = some S → subjectOfW tomV m0 ned a k = some S := by
  have hit : ∀ (ned : Need) (a : Nat) (k : Sock) (S v : Noun), tomV.lookup a = some v →
      coverAtS topsN dfn ned a = true → subjectOf tomF mo ned a k = some S →
      subjectOfW tomV m0 ned a k = some S := by
    intro ned a k S v hv hcov hS
    obtain ⟨_, tn, htn, hT⟩ := hV a v hv
    rw [coverAtS.eq_def] at hcov
    simp only [htn] at hcov
    rw [subjectOfW.eq_def]
    simp only [hv]
    exact hT _ k S hcov hS
  have miss : ∀ (a : Nat), tomV.lookup a = none → (∀ nd, tomV.lookup nd ≠ none → under nd a → nd = a) →
      tomF.lookup a = none := by
    intro a hv hanc
    cases hf : tomF.lookup a with
    | none => rfl
    | some u =>
      obtain ⟨nd, h1, h2⟩ := hF a u hf
      rw [hanc nd h1 h2] at h1
      exact absurd hv h1
  have child : ∀ (a : Nat) (i : Nat), i < 2 → 1 ≤ a → tomV.lookup a = none →
      (∀ nd, tomV.lookup nd ≠ none → under nd a → nd = a) →
      ∀ nd, tomV.lookup nd ≠ none → under nd (2 * a + i) → nd = 2 * a + i := by
    intro a i hi ha hv hanc nd h1 h2
    have hnd : 1 ≤ nd := by
      cases hq : tomV.lookup nd with
      | none => exact absurd hq h1
      | some v => have := (hV nd v hq).1; omega
    rcases (under_iff hnd (2 * a + i)).1 h2 with e | ⟨_, h3⟩
    · exact e.symm
    · have ed : (2 * a + i) / 2 = a := by omega
      rw [ed] at h3
      rw [hanc nd h1 h3] at h1
      exact absurd hv h1
  intro ned
  induction ned with
  | none =>
    intro a k S ha hanc hcov hN hS
    cases hv : tomV.lookup a with
    | some v => exact hit _ a k S v hv hcov hS
    | none =>
      have hf := miss a hv hanc
      rw [subjectOf.eq_def] at hS
      rw [subjectOfW.eq_def]
      simp only [hf] at hS
      simp only [hv]
      exact hS
  | lax g r h t _ _ =>
    intro a k S ha hanc hcov hN hS
    cases hv : tomV.lookup a with
    | some v => exact hit _ a k S v hv hcov hS
    | none =>
      have hf := miss a hv hanc
      rw [subjectOf.eq_def] at hS
      simp only [hf] at hS
      cases hS
  | this r =>
    intro a k S ha hanc hcov hN hS
    cases hv : tomV.lookup a with
    | some v => exact hit _ a k S v hv hcov hS
    | none =>
      have hf := miss a hv hanc
      have htn := hVn a hv
      rw [coverAtS.eq_def] at hcov
      simp only [htn] at hcov
      rw [subjectOf.eq_def] at hS
      rw [subjectOfW.eq_def]
      simp only [hf] at hS
      simp only [hv]
      have hS' : read r mo = some S := hS
      show read r m0 = some S
      rw [hD r (hN r (by simp [flattenNeed])) (by simpa using hcov)]
      exact hS'
  | both r h t _ _ =>
    intro a k S ha hanc hcov hN hS
    cases hv : tomV.lookup a with
    | some v => exact hit _ a k S v hv hcov hS
    | none =>
      have hf := miss a hv hanc
      have htn := hVn a hv
      rw [coverAtS.eq_def] at hcov
      simp only [htn] at hcov
      rw [subjectOf.eq_def] at hS
      rw [subjectOfW.eq_def]
      simp only [hf] at hS
      simp only [hv]
      have hS' : read r mo = some S := hS
      show read r m0 = some S
      rw [hD r (hN r (by simp [flattenNeed])) (by simpa using hcov)]
      exact hS'
  | pair h t ih1 ih2 =>
    intro a k S ha hanc hcov hN hS
    cases hv : tomV.lookup a with
    | some v => exact hit _ a k S v hv hcov hS
    | none =>
      have hf := miss a hv hanc
      have htn := hVn a hv
      rw [coverAtS.eq_def] at hcov
      simp only [htn, pegF_2, pegF_3, Bool.and_eq_true] at hcov
      rw [subjectOf.eq_def] at hS
      rw [subjectOfW.eq_def]
      simp only [hf, pegF_2, pegF_3] at hS
      simp only [hv, pegF_2, pegF_3]
      obtain ⟨Sa, ea, hS2⟩ := Option.bind_eq_some_iff.1 hS
      obtain ⟨Sb, eb, eS⟩ := Option.map_eq_some_iff.1 hS2
      have ea' := ih1 (2 * a) (So.hed k) Sa (by omega) (child a 0 (by omega) ha hv hanc) hcov.1
        (fun r hr => hN r (by simp [flattenNeed, hr])) ea
      have eb' := ih2 (2 * a + 1) (So.tel k) Sb (by omega) (child a 1 (by omega) ha hv hanc) hcov.2
        (fun r hr => hN r (by simp [flattenNeed, hr])) eb
      rw [ea', eb', ← eS]
      rfl

/-- No part handed on at or below the node `a` has a `%none` in the callee's need at its node: the walk of
`+soft-cons` from `a` meets no part that is walked. -/
def wholeAt (tomV : List (Nat × Noun)) : Need → Nat → Bool
  | ned, a => match tomV.lookup a with
    | some _ => !needHasNone ned
    | Option.none => match ned with
      | Need.pair h t => wholeAt tomV h (Hoon.pegF a 2) && wholeAt tomV t (Hoon.pegF a 3)
      | _ => true

/-- **Where no part handed on is walked, the subject of the cold path after the change is the subject of the
closed code of today**: the change emits nothing there. -/
theorem subjectOfW_eq (tomV : List (Nat × Noun)) (m : Regs) :
    ∀ (ned : Need) (a : Nat) (k : Sock), wholeAt tomV ned a = true →
      subjectOfW tomV m ned a k = subjectOf tomV m ned a k := by
  intro ned
  induction ned with
  | none =>
    intro a k hW
    cases hv : tomV.lookup a with
    | none => rw [subjectOfW.eq_def, subjectOf.eq_def]; simp only [hv]; cases k <;> rfl
    | some v =>
      rw [wholeAt.eq_def] at hW
      simp [hv, needHasNone] at hW
  | this r =>
    intro a k hW
    cases hv : tomV.lookup a with
    | none => rw [subjectOfW.eq_def, subjectOf.eq_def]; simp only [hv]
    | some v =>
      rw [subjectOfW.eq_def, subjectOf.eq_def]; simp only [hv]
      exact walkN_whole (Need.this r) k v rfl
  | both r h t _ _ =>
    intro a k hW
    cases hv : tomV.lookup a with
    | none => rw [subjectOfW.eq_def, subjectOf.eq_def]; simp only [hv]
    | some v =>
      rw [subjectOfW.eq_def, subjectOf.eq_def]; simp only [hv]
      exact walkN_whole (Need.both r h t) k v rfl
  | lax g r h t _ _ =>
    intro a k hW
    cases hv : tomV.lookup a with
    | none => rw [subjectOfW.eq_def, subjectOf.eq_def]; simp only [hv]
    | some v =>
      rw [subjectOfW.eq_def, subjectOf.eq_def]; simp only [hv]
      exact walkN_whole (Need.lax g r h t) k v rfl
  | pair h t ih1 ih2 =>
    intro a k hW
    rw [wholeAt.eq_def] at hW
    cases hv : tomV.lookup a with
    | some v =>
      simp only [hv, Bool.not_eq_true'] at hW
      rw [subjectOfW.eq_def, subjectOf.eq_def]; simp only [hv]
      exact walkN_whole (Need.pair h t) k v hW
    | none =>
      simp only [hv, Bool.and_eq_true] at hW
      rw [subjectOfW.eq_def, subjectOf.eq_def]; simp only [hv]
      rw [ih1 (Hoon.pegF a 2) (So.hed k) hW.1, ih2 (Hoon.pegF a 3) (So.tel k) hW.2]

end Formalization.SkaModel.RunSpec

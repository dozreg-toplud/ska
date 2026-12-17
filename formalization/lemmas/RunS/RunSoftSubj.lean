import lemmas.RunS.RunSoftEmitMean
import lemmas.RunS.RunSoftEmitFree0

/-! # (SUBJ) as a lemma, part 1: the two subjects of a soft call whose try has failed

Track RN1, item B (Fable 5.2, twenty-sixth run, 2026-12-17).

After a failed try the open code (`softJump`) gives the callee `subjectOf tomF mo ned 1 k`: the registers of the
callee's need read from the open store `mo`, with the failed atoms (`tomF`) at their nodes.  The closed code runs
the ops of `+soft-cons`, which leave `subjectOf tomV m0 ned 1 k` (`ConsConc`): the registers of the need read
from the closed store `m0`, with the noun of EVERY part handed on (`tomV`) whole at its node.  This file proves
that the two are the same on the callee's need (`sameOn`), from two facts of the state and three of the stores:

* (COVER), `coverAt`: on the way of `+soft-cons` over the callee's need, at the node of a part handed on the
  need there is covered by the need of the part (`covers`: the same register where the callee reads one, a cell
  where the callee has one), and a register read elsewhere is in the need of no try.  Executed: harness H46,
  row `eCover`.
* the two stores hold the same in the registers that are in the need of no try (`hD`);
* in the open store a register of the cut of a part handed on holds its part (`hown`);
* the failed tries are those of the cuts of the parts handed on, each under the node of its part, and the
  nodes of two parts are apart (`hF1`, `hF2`; row `eTopsApart` of H46).

1. `covers`, `coverAt`, `pairParts`: the static relation.
2. `cut_head`, `cut_cell`, `cut_atom`, `try_root`: what `softCut` gives at the node itself.
3. `subj_top`: under the node of a part handed on, the open subject is the noun of the part on the need.
4. `subj_walk`: the walk from the node 1. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. (COVER) -/

/-- The two halves of a need that is a cell: of a pair, and of a `%both`. -/
def pairParts : Need → Option (Need × Need)
  | Need.pair h t => some (h, t)
  | Need.both _ h t => some (h, t)
  | _ => Option.none

/-- **The callee's need `n` is covered by the need `t` of a part handed on**: where the callee reads a register
the part has the same one, where the callee has a cell the part has one, and where the callee needs nothing the
part may hold anything.  (`covers46` of harness H46.) -/
def covers : Need → Need → Bool
  | Need.none, _ => true
  | Need.this r, Need.this r' => r == r'
  | Need.this r, Need.both r' _ _ => r == r'
  | Need.both r _ _, Need.this r' => r == r'
  | Need.both r _ _, Need.both r' _ _ => r == r'
  | Need.pair h t, Need.pair h' t' => covers h h' && covers t t'
  | Need.pair h t, Need.both _ h' t' => covers h h' && covers t t'
  | _, _ => false

/-- **(COVER)**: the walk of `+soft-cons` over the callee's need from the node `a`.  At the node of a part
handed on (`topsN`: node, need) the need there is covered by the need of the part; elsewhere a register that is
read is in the need of no try (`dfn`).  (`coverAt46` of harness H46, row `eCover`.) -/
def coverAt (topsN : List (Nat × Need)) (dfn : List Nat) : Need → Nat → Bool
  | n, a => match topsN.lookup a with
    | some t => covers n t
    | Option.none => match n with
      | Need.this r => !dfn.contains r
      | Need.both r _ _ => !dfn.contains r
      | Need.none => true
      | Need.lax _ _ _ _ => true
      | Need.pair h t => coverAt topsN dfn h (Hoon.pegF a 2) && coverAt topsN dfn t (Hoon.pegF a 3)

theorem covers_this {r : Nat} {tn : Need} (h : covers (Need.this r) tn = true) : headReg tn = some r := by
  cases tn <;> simp_all [covers, headReg]

theorem covers_both {r : Nat} {h t tn : Need} (hc : covers (Need.both r h t) tn = true) : headReg tn = some r := by
  cases tn <;> simp_all [covers, headReg]

theorem covers_pair {h t tn : Need} (hc : covers (Need.pair h t) tn = true) :
    ∃ h' t', pairParts tn = some (h', t') ∧ covers h h' = true ∧ covers t t' = true := by
  cases tn with
  | none => simp [covers] at hc
  | lax _ _ _ _ => simp [covers] at hc
  | this _ => simp [covers] at hc
  | pair h' t' =>
    simp only [covers, Bool.and_eq_true] at hc
    exact ⟨h', t', rfl, hc.1, hc.2⟩
  | both _ h' t' =>
    simp only [covers, Bool.and_eq_true] at hc
    exact ⟨h', t', rfl, hc.1, hc.2⟩

/-! ## 2. The cut at the node itself -/

theorem pegF_2 (a : Nat) : Hoon.pegF a 2 = 2 * a := by rw [Hoon.pegF]; simp; omega

theorem pegF_3 (a : Nat) : Hoon.pegF a 3 = 2 * a + 1 := by rw [Hoon.pegF]; simp; omega

/-- The register of a `%this` or of a `%both` receives the noun whole. -/
theorem cut_head (sur : NeedOrd) (k : Sock) {tn : Need} {v : Noun} {a : Nat} {c : Cut} {r : Nat} (ha : a ≠ 0)
    (hh : headReg tn = some r) (hc : softCut sur k tn v a 1 = some c) : (r, v) ∈ c.own := by
  cases tn with
  | none => simp [headReg] at hh
  | lax _ _ _ _ => simp [headReg] at hh
  | pair _ _ => simp [headReg] at hh
  | this r0 =>
    simp only [headReg, Option.some.injEq] at hh
    subst hh
    simp only [softCut, Option.some.injEq] at hc
    subst hc
    exact List.mem_singleton_self _
  | both r0 h t =>
    simp only [headReg, Option.some.injEq] at hh
    subst hh
    cases v with
    | atom n =>
      unfold softCut at hc
      split at hc
      · simp only [Option.some.injEq] at hc; subst hc
        exact List.mem_singleton_self _
      · cases hc
    | cell x y =>
      unfold softCut at hc
      simp only [softHalves_one ha] at hc
      cases hx : softCut sur k h x (2 * a) 1 with
      | none => rw [hx] at hc; cases hc
      | some cx =>
        cases hy : softCut sur k t y (2 * a + 1) 1 with
        | none => rw [hx, hy] at hc; cases hc
        | some cy =>
          rw [hx, hy] at hc
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
          subst hc
          exact List.mem_cons_self ..

/-- A cell against a cell of the need: the cut of the two halves, at the two nodes below. -/
theorem cut_cell (sur : NeedOrd) (k : Sock) {tn h' t' : Need} {x y : Noun} {a : Nat} {c : Cut} (ha : a ≠ 0)
    (hp : pairParts tn = some (h', t')) (hc : softCut sur k tn (Noun.cell x y) a 1 = some c) :
    ∃ cx cy, softCut sur k h' x (2 * a) 1 = some cx ∧ softCut sur k t' y (2 * a + 1) 1 = some cy ∧
      (∀ o ∈ cx.own, o ∈ c.own) ∧ (∀ o ∈ cy.own, o ∈ c.own) ∧ c.tries = cx.tries ++ cy.tries := by
  cases tn with
  | none => simp [pairParts] at hp
  | lax _ _ _ _ => simp [pairParts] at hp
  | this _ => simp [pairParts] at hp
  | pair h t =>
    simp only [pairParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    unfold softCut at hc
    simp only [softHalves_one ha] at hc
    cases hx : softCut sur k h x (2 * a) 1 with
    | none => rw [hx] at hc; cases hc
    | some cx =>
      cases hy : softCut sur k t y (2 * a + 1) 1 with
      | none => rw [hx, hy] at hc; cases hc
      | some cy =>
        rw [hx, hy] at hc
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact ⟨cx, cy, rfl, rfl, fun o ho => List.mem_append_left _ ho, fun o ho => List.mem_append_right _ ho, rfl⟩
  | both r h t =>
    simp only [pairParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    unfold softCut at hc
    simp only [softHalves_one ha] at hc
    cases hx : softCut sur k h x (2 * a) 1 with
    | none => rw [hx] at hc; cases hc
    | some cx =>
      cases hy : softCut sur k t y (2 * a + 1) 1 with
      | none => rw [hx, hy] at hc; cases hc
      | some cy =>
        rw [hx, hy] at hc
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact ⟨cx, cy, rfl, rfl, fun o ho => List.mem_cons_of_mem _ (List.mem_append_left _ ho),
          fun o ho => List.mem_cons_of_mem _ (List.mem_append_right _ ho), rfl⟩

/-- An atom against a cell of the need: one try, at the node, of the atom. -/
theorem cut_atom (sur : NeedOrd) (k : Sock) {tn h' t' : Need} {n : Nat} {a pre : Nat} {c : Cut}
    (hp : pairParts tn = some (h', t')) (hc : softCut sur k tn (Noun.atom n) a pre = some c) :
    c.tries = [(a, Noun.atom n, Need.pair h' t')] := by
  cases tn with
  | none => simp [pairParts] at hp
  | lax _ _ _ _ => simp [pairParts] at hp
  | this _ => simp [pairParts] at hp
  | pair h t =>
    simp only [pairParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    unfold softCut at hc
    split at hc
    · simp only [Option.some.injEq] at hc; subst hc; rfl
    · cases hc
  | both r h t =>
    simp only [pairParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    unfold softCut at hc
    split at hc
    · simp only [Option.some.injEq] at hc; subst hc; rfl
    · cases hc

/-- A need that is no cell has no try. -/
theorem cut_flat (sur : NeedOrd) (k : Sock) {tn : Need} {v : Noun} {a pre : Nat} {c : Cut}
    (hp : pairParts tn = Option.none) (hc : softCut sur k tn v a pre = some c) : c.tries = [] := by
  cases tn with
  | none => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
  | lax _ _ _ _ => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
  | this _ => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
  | pair _ _ => simp [pairParts] at hp
  | both _ _ _ => simp [pairParts] at hp

/-- **A try at the node of the cut itself is the try of the whole noun.** -/
theorem try_root (sur : NeedOrd) (k : Sock) {tn : Need} {v : Noun} {a : Nat} {c : Cut} (ha : a ≠ 0)
    (hc : softCut sur k tn v a 1 = some c) {t : Nat × Noun × Need} (ht : t ∈ c.tries) (e : t.1 = a) :
    t.2.1 = v := by
  cases hp : pairParts tn with
  | none => rw [cut_flat sur k hp hc] at ht; cases ht
  | some p =>
    obtain ⟨h', t'⟩ := p
    cases v with
    | atom n =>
      rw [cut_atom sur k hp hc] at ht
      rw [List.mem_singleton.1 ht]
    | cell x y =>
      obtain ⟨cx, cy, hx, hy, _, _, htr⟩ := cut_cell sur k ha hp hc
      rw [htr] at ht
      exfalso
      rcases List.mem_append.1 ht with h1 | h1
      · have := under_le ((softCut_nodes sur k _ _ _ _ cx hx).1 t h1).2
        omega
      · have := under_le ((softCut_nodes sur k _ _ _ _ cy hy).1 t h1).2
        omega

/-! ## 3. Under the node of a part handed on -/

/-- **Under the node of a part handed on the open subject is the noun of the part, on the callee's need.**
`tn`, `v` are the need and the noun of the part at the node `a`, `c` its cut per cell; in the open store `mo`
every register of the cut holds its part; the failed tries `tomF` at or under `a` are those of the cut.  Where
the callee's need `n` at `a` is covered by `tn`, what `subjectOf` reads is `v` on `n`. -/
theorem subj_top (sur : NeedOrd) (k0 : Sock) (tomF : List (Nat × Noun)) (mo : Regs) :
    ∀ (n tn : Need) (v : Noun) (a : Nat) (k : Sock) (c : Cut) (S : Noun), a ≠ 0 → covers n tn = true →
      softCut sur k0 tn v a 1 = some c → (∀ o ∈ c.own, read o.1 mo = some o.2) →
      (∀ t ∈ c.tries, tomF.lookup t.1 = some t.2.1) →
      (∀ a' u, under a a' → tomF.lookup a' = some u → ∃ t ∈ c.tries, t.1 = a' ∧ t.2.1 = u) →
      subjectOf tomF mo n a k = some S → sameOn (needToOrd n) v S = true := by
  have root : ∀ (n tn : Need) (v : Noun) (a : Nat) (k : Sock) (c : Cut) (S u : Noun), a ≠ 0 →
      softCut sur k0 tn v a 1 = some c →
      (∀ a' u, under a a' → tomF.lookup a' = some u → ∃ t ∈ c.tries, t.1 = a' ∧ t.2.1 = u) →
      tomF.lookup a = some u → subjectOf tomF mo n a k = some S → sameOn (needToOrd n) v S = true := by
    intro n tn v a k c S u ha hc hF2 hl hS
    rw [subjectOf.eq_def] at hS
    simp only [hl] at hS
    obtain ⟨t, ht, e1, e2⟩ := hF2 a u (under_refl a) hl
    have := try_root sur k0 ha hc ht e1
    rw [e2] at this
    have hS' : u = S := Option.some.inj hS
    rw [← hS', this]
    exact sameOn_refl _ _
  intro n
  induction n with
  | none => intro tn v a k c S _ _ _ _ _ _ _; rfl
  | lax g r h t _ _ =>
    intro tn v a k c S ha hcov hc hown hF1 hF2 hS
    cases tn <;> simp [covers] at hcov
  | this r =>
    intro tn v a k c S ha hcov hc hown hF1 hF2 hS
    cases hl : tomF.lookup a with
    | some u => exact root _ tn v a k c S u ha hc hF2 hl hS
    | none =>
      rw [subjectOf.eq_def] at hS
      simp only [hl] at hS
      have hg := hown _ (cut_head sur k0 ha (covers_this hcov) hc)
      have hS' : read r mo = some S := hS
      rw [hg] at hS'
      rw [← Option.some.inj hS']
      exact sameOn_refl _ _
  | both r h t _ _ =>
    intro tn v a k c S ha hcov hc hown hF1 hF2 hS
    cases hl : tomF.lookup a with
    | some u => exact root _ tn v a k c S u ha hc hF2 hl hS
    | none =>
      rw [subjectOf.eq_def] at hS
      simp only [hl] at hS
      have hg := hown _ (cut_head sur k0 ha (covers_both hcov) hc)
      have hS' : read r mo = some S := hS
      rw [hg] at hS'
      rw [← Option.some.inj hS']
      exact sameOn_refl _ _
  | pair h t ih1 ih2 =>
    intro tn v a k c S ha hcov hc hown hF1 hF2 hS
    cases hl : tomF.lookup a with
    | some u => exact root _ tn v a k c S u ha hc hF2 hl hS
    | none =>
      obtain ⟨h', t', hp, c1, c2⟩ := covers_pair hcov
      cases v with
      | atom n =>
        have htr := cut_atom sur k0 hp hc
        have := hF1 (a, Noun.atom n, Need.pair h' t') (by rw [htr]; exact List.mem_singleton_self _)
        rw [hl] at this; cases this
      | cell x y =>
        obtain ⟨cx, cy, hx, hy, ox, oy, htr⟩ := cut_cell sur k0 ha hp hc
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
        simp [sameOn, needToOrd, sa, sb]

/-! ## 4. The walk from the node 1 -/

/-- **The two subjects are the same on the callee's need.**  `tomV` holds the noun of every part handed on at
its node, `topsN` its need, `tomF` the failed tries; `m0` is the closed store and `mo` the open one.  Under
(COVER), where the two stores hold the same in the registers below `N` that are in the need of no try, and
under a part handed on the open subject is the noun of the part (`subj_top`), the subject that the open code
gives the callee is on the callee's need the subject that the ops of `+soft-cons` build. -/
theorem subj_walk (tomV tomF : List (Nat × Noun)) (topsN : List (Nat × Need)) (dfn : List Nat) (m0 mo : Regs)
    (N : Nat) (hD : ∀ r, r < N → r ∉ dfn → read r m0 = read r mo)
    (hV : ∀ a v, tomV.lookup a = some v → a ≠ 0 ∧ ∃ tn, topsN.lookup a = some tn ∧
      ∀ n k S, covers n tn = true → subjectOf tomF mo n a k = some S → sameOn (needToOrd n) v S = true)
    (hVn : ∀ a, tomV.lookup a = none → topsN.lookup a = none)
    (hF : ∀ a u, tomF.lookup a = some u → ∃ nd, tomV.lookup nd ≠ none ∧ under nd a) :
    ∀ (ned : Need) (a : Nat) (k : Sock) (S : Noun), 1 ≤ a →
      (∀ nd, tomV.lookup nd ≠ none → under nd a → nd = a) →
      coverAt topsN dfn ned a = true → (∀ r ∈ flattenNeed ned, r < N) →
      subjectOf tomF mo ned a k = some S →
      ∃ S', subjectOf tomV m0 ned a k = some S' ∧ sameOn (needToOrd ned) S' S = true := by
  have hit : ∀ (ned : Need) (a : Nat) (k : Sock) (S v : Noun), tomV.lookup a = some v →
      coverAt topsN dfn ned a = true → subjectOf tomF mo ned a k = some S →
      ∃ S', subjectOf tomV m0 ned a k = some S' ∧ sameOn (needToOrd ned) S' S = true := by
    intro ned a k S v hv hcov hS
    obtain ⟨_, tn, htn, hT⟩ := hV a v hv
    rw [coverAt.eq_def] at hcov
    simp only [htn] at hcov
    refine ⟨v, ?_, hT _ k S hcov hS⟩
    rw [subjectOf.eq_def]
    simp only [hv]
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
      rw [subjectOf.eq_def] at hS ⊢
      simp only [hf] at hS
      simp only [hv]
      exact ⟨S, hS, rfl⟩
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
      rw [coverAt.eq_def] at hcov
      simp only [htn] at hcov
      rw [subjectOf.eq_def] at hS ⊢
      simp only [hf] at hS
      simp only [hv]
      have hS' : read r mo = some S := hS
      refine ⟨S, ?_, sameOn_refl _ _⟩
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
      rw [coverAt.eq_def] at hcov
      simp only [htn] at hcov
      rw [subjectOf.eq_def] at hS ⊢
      simp only [hf] at hS
      simp only [hv]
      have hS' : read r mo = some S := hS
      refine ⟨S, ?_, sameOn_refl _ _⟩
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
      rw [coverAt.eq_def] at hcov
      simp only [htn, pegF_2, pegF_3, Bool.and_eq_true] at hcov
      rw [subjectOf.eq_def] at hS ⊢
      simp only [hf, pegF_2, pegF_3] at hS
      simp only [hv, pegF_2, pegF_3]
      obtain ⟨Sa, ea, hS2⟩ := Option.bind_eq_some_iff.1 hS
      obtain ⟨Sb, eb, eS⟩ := Option.map_eq_some_iff.1 hS2
      obtain ⟨Sa', ea', sa⟩ := ih1 (2 * a) (So.hed k) Sa (by omega) (child a 0 (by omega) ha hv hanc) hcov.1
        (fun r hr => hN r (by simp [flattenNeed, hr])) ea
      obtain ⟨Sb', eb', sb⟩ := ih2 (2 * a + 1) (So.tel k) Sb (by omega) (child a 1 (by omega) ha hv hanc) hcov.2
        (fun r hr => hN r (by simp [flattenNeed, hr])) eb
      rw [ea', eb']
      refine ⟨Noun.cell Sa' Sb', rfl, ?_⟩
      rw [← eS]
      simp [sameOn, needToOrd, sa, sb]

end Formalization.SkaModel.RunSpec

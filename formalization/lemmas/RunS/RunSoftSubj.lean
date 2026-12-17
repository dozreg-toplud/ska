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
4. `subj_walk`: the walk from the node 1.
5. Lists, pure ops, the cuts of the tops (`topsCut_mem`, `cut_parts`, `tops_own_out`).
6. `fail_agree`: the brief's first statement (rows `eAgreeFailC`, `eAgreeFailK` of H46).
7. `subj_fail`: the common part of the two forms of (SUBJ).
8. `subj_free_ok`, `subj_ok`: `SubjFreeOK` and `SubjOK` as lemmas, from `StOK`, `ReqOK`, `hsrc`, (SRC-BOND),
   (NED-NOPROXY), (FREE-YES) and four premises that are OURS and executed (0 false): (BOND-PURE) (row `eSubjPure`
   of H38), (REQ-NODEF), (COVER), (TOPS-APART) (rows `eReqNoDef`, `eCover`, `eTopsApart` of H46). -/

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
      c.own = ((headReg tn).toList.map fun r => (r, Noun.cell x y)) ++ (cx.own ++ cy.own) ∧
      c.tries = cx.tries ++ cy.tries := by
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
        exact ⟨cx, cy, rfl, rfl, rfl, rfl⟩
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
        exact ⟨cx, cy, rfl, rfl, rfl, rfl⟩

/-- An atom against a cell of the need: one try, at the node, of the atom. -/
theorem cut_atom (sur : NeedOrd) (k : Sock) {tn h' t' : Need} {n : Nat} {a pre : Nat} {c : Cut}
    (hp : pairParts tn = some (h', t')) (hc : softCut sur k tn (Noun.atom n) a pre = some c) :
    c.own = ((headReg tn).toList.map fun r => (r, Noun.atom n)) ∧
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
    · simp only [Option.some.injEq] at hc; subst hc; exact ⟨rfl, rfl⟩
    · cases hc
  | both r h t =>
    simp only [pairParts, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    unfold softCut at hc
    split at hc
    · simp only [Option.some.injEq] at hc; subst hc; exact ⟨rfl, rfl⟩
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
      rw [(cut_atom sur k hp hc).2] at ht
      rw [List.mem_singleton.1 ht]
    | cell x y =>
      obtain ⟨cx, cy, hx, hy, _, htr⟩ := cut_cell sur k ha hp hc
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

/-! ## 5. Lists, pure ops, the cuts of the tops -/

/-- An op that cannot crash on defined operands and calls nothing (`pureOp38` of harness H38, row
`eSubjPure`). -/
def pureOp : Pole → Bool
  | Pole.imm _ _ => true
  | Pole.mov _ _ => true
  | Pole.con _ _ _ => true
  | _ => false

theorem pureOp_ren (u : Nat → Nat) (p : Pole) : pureOp (renPole u p) = pureOp p := by cases p <;> rfl

theorem execPole_pure (O : Oracle σ) (scry : Noun) (st : σ) (p : Pole) (m : Regs) (tr : Trace)
    (hp : pureOp p = true) : ∀ (ton : Tone) (m' : Regs) (tr' : Trace) (st' : σ),
      execPole libT O scry st p m tr = some (ton, m', tr', st') → ton = Tone.zero (A 0) := by
  intro ton m' tr' st' h
  cases p with
  | imm n d =>
    simp [execPole, localPole] at h
    exact h.1.symm
  | mov s d =>
    have h' : ((move s d m).bind fun r => some (Tone.zero (A 0), r, tr)).map
        (fun x => (x.1, x.2.1, x.2.2, st)) = some (ton, m', tr', st') := h
    cases hm : move s d m with
    | none => rw [hm] at h'; cases h'
    | some r =>
      rw [hm] at h'
      simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
      exact h'.1.symm
  | con hh t d =>
    have h' : ((read hh m).bind fun vh => (read t m).bind fun vt =>
        some (Tone.zero (A 0), store d (C vh vt) m, tr)).map
        (fun x => (x.1, x.2.1, x.2.2, st)) = some (ton, m', tr', st') := h
    cases h1 : read hh m with
    | none => rw [h1] at h'; cases h'
    | some vh =>
      cases h2 : read t m with
      | none => rw [h1, h2] at h'; cases h'
      | some vt =>
        rw [h1, h2] at h'
        simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
        exact h'.1.symm
  | _ => simp [pureOp] at hp

/-- **Pure ops do not crash**: where they give a result, it is a product. -/
theorem runOps_pure (O : Oracle σ) (scry : Noun) : ∀ (ops : List Pole), (∀ p ∈ ops, pureOp p = true) →
    ∀ (st : σ) (m : Regs) (tr : Trace) (t : Tone) (m' : Regs) (tr' : Trace) (st' : σ),
      runOps O scry st m tr ops = some (t, m', tr', st') → t = Tone.zero (A 0)
  | [], _, st, m, tr, t, m', tr', st', h => by
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  | p :: rest, hp, st, m, tr, t, m', tr', st', h => by
    simp only [runOps] at h
    obtain ⟨x, hx, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ton, m1, tr1, st1⟩ := x
    have e1 := execPole_pure O scry st p m tr (hp p (List.mem_cons_self ..)) ton m1 tr1 st1 hx
    subst e1
    exact runOps_pure O scry rest (fun q hq => hp q (List.mem_cons_of_mem _ hq)) st1 m1 tr1 t m' tr' st' h2

/-- The value of a key that the list has once. -/
theorem lookup_fun {β : Type} {l : List (Nat × β)} {a : Nat} {b : β} (hm : (a, b) ∈ l)
    (hf : ∀ b', (a, b') ∈ l → b' = b) : l.lookup a = some b := by
  cases h : l.lookup a with
  | none => exact absurd h (lookup_ne_none l a b hm)
  | some b' => rw [hf b' (lookup_mem l a b' h)]

theorem flatMap_nodup_mem {α β : Type} (f : α → List β) : ∀ (l : List α), (l.flatMap f).Nodup →
    ∀ a ∈ l, (f a).Nodup
  | [], _, a, ha => by cases ha
  | x :: l, hn, a, ha => by
    rw [List.flatMap_cons] at hn
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact n1
    · exact flatMap_nodup_mem f l n2 a ha'

theorem nodup_map_inj {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => by cases ha
  | x :: l, hn, a, ha, b, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨n1, n2⟩ := hn
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.2 ⟨b, hb', e.symm⟩) n1
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd (List.mem_map.2 ⟨a, ha', e⟩) n1
      · exact nodup_map_inj f l n2 a ha' b hb' e

/-- The cuts of the meaning of the tops: each top has its cut, whose registers and tries are among those of the
whole; and every try of the whole is a try of the cut of a top. -/
theorem topsCut_mem (sur : NeedOrd) (k : Sock) : ∀ (tops : List (Nat × Noun × Need)) (T : Cut),
    topsCut sur k tops = some T →
    (∀ c ∈ tops, ∃ X, topCut sur k c = some X ∧ (∀ o ∈ X.own, o ∈ T.own) ∧ ∀ t ∈ X.tries, t ∈ T.tries) ∧
    ∀ t ∈ T.tries, ∃ c ∈ tops, ∃ X, topCut sur k c = some X ∧ t ∈ X.tries
  | [], T, h => by
    simp only [topsCut, Option.some.injEq] at h
    subst h
    exact ⟨fun c hc => (by cases hc), fun t ht => (by cases ht)⟩
  | c :: tops, T, h => by
    rw [topsCut] at h
    obtain ⟨X, hX, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨Y, hY, e⟩ := Option.map_eq_some_iff.1 h2
    subst e
    obtain ⟨i1, i2⟩ := topsCut_mem sur k tops Y hY
    refine ⟨fun c' hc' => ?_, fun t ht => ?_⟩
    · rcases List.mem_cons.1 hc' with rfl | hc''
      · exact ⟨X, hX, fun o ho => List.mem_append_left _ ho, fun t ht => List.mem_append_left _ ht⟩
      · obtain ⟨X', hX', a1, a2⟩ := i1 c' hc''
        exact ⟨X', hX', fun o ho => List.mem_append_right _ (a1 o ho),
          fun t ht => List.mem_append_right _ (a2 t ht)⟩
    · rcases List.mem_append.1 ht with h1 | h1
      · exact ⟨c, List.mem_cons_self .., X, hX, h1⟩
      · obtain ⟨c', hc', X', hX', ht'⟩ := i2 t h1
        exact ⟨c', List.mem_cons_of_mem _ hc', X', hX', ht'⟩

/-- **The registers of the cut of a part at a node**: the register of a `%this` or a `%both` with the noun
whole, then registers of the two halves; and the registers of a try are registers of the two halves. -/
theorem cut_parts (sur : NeedOrd) (k : Sock) {tn : Need} {v : Noun} {a : Nat} {c : Cut} (ha : a ≠ 0)
    (hc : softCut sur k tn v a 1 = some c) :
    (∀ t ∈ c.tries, ∀ r ∈ flattenNeed t.2.2, ∃ p, pairParts tn = some p ∧ r ∈ flattenNeed (Need.pair p.1 p.2)) ∧
    ∃ rest, c.own = ((headReg tn).toList.map fun r => (r, v)) ++ rest ∧
      ∀ o ∈ rest, ∃ p, pairParts tn = some p ∧ o.1 ∈ flattenNeed (Need.pair p.1 p.2) := by
  cases hp : pairParts tn with
  | none =>
    refine ⟨fun t ht => (by rw [cut_flat sur k hp hc] at ht; cases ht), [], ?_, fun o ho => (by cases ho)⟩
    cases tn with
    | none => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
    | lax _ _ _ _ => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
    | this _ => simp only [softCut, Option.some.injEq] at hc; subst hc; rfl
    | pair _ _ => simp [pairParts] at hp
    | both _ _ _ => simp [pairParts] at hp
  | some p =>
    obtain ⟨h', t'⟩ := p
    cases v with
    | atom n =>
      obtain ⟨eo, et⟩ := cut_atom sur k hp hc
      refine ⟨fun t ht r hr => ⟨(h', t'), rfl, ?_⟩, [], by rw [eo, List.append_nil], fun o ho => (by cases ho)⟩
      rw [et] at ht
      rw [List.mem_singleton.1 ht] at hr
      exact hr
    | cell x y =>
      obtain ⟨cx, cy, hx, hy, eo, et⟩ := cut_cell sur k ha hp hc
      obtain ⟨x1, x2⟩ := softCut_regs sur k _ _ _ _ cx hx
      obtain ⟨y1, y2⟩ := softCut_regs sur k _ _ _ _ cy hy
      refine ⟨fun t ht r hr => ⟨(h', t'), rfl, ?_⟩, cx.own ++ cy.own, eo, fun o ho => ⟨(h', t'), rfl, ?_⟩⟩
      · rw [et] at ht
        show r ∈ flattenNeed (Need.pair h' t')
        simp only [flattenNeed, List.mem_append]
        rcases List.mem_append.1 ht with h1 | h1
        · exact Or.inl (x2 t h1 r hr)
        · exact Or.inr (y2 t h1 r hr)
      · show o.1 ∈ flattenNeed (Need.pair h' t')
        simp only [flattenNeed, List.mem_append]
        rcases List.mem_append.1 ho with h1 | h1
        · exact Or.inl (x1 o h1)
        · exact Or.inr (y1 o h1)

/-- The try of a top is the pair of its two halves. -/
theorem topTry_parts {c c0 : Nat × Noun × Need} (h : topTry c = some c0) :
    ∃ p, pairParts c.2.2 = some p ∧ c0.2.2 = Need.pair p.1 p.2 := by
  obtain ⟨nd, v, ned⟩ := c
  cases ned with
  | pair h' t' =>
    simp only [topTry, Option.some.injEq] at h; subst h; exact ⟨(h', t'), rfl, rfl⟩
  | both r h' t' =>
    simp only [topTry, Option.some.injEq] at h; subst h; exact ⟨(h', t'), rfl, rfl⟩
  | none => simp [topTry] at h
  | this _ => simp [topTry] at h
  | lax _ _ _ _ => simp [topTry] at h

/-- A static top with two halves has a try, of the pair of the halves. -/
theorem triesP_of_parts {tops : List (Nat × Nat × Need)} {t : Nat × Nat × Need} (ht : t ∈ tops) {p : Need × Need}
    (hp : pairParts t.2.2 = some p) : (t.1, t.2.1, Need.pair p.1 p.2) ∈ softTriesP tops := by
  unfold softTriesP
  refine List.mem_filterMap.2 ⟨t, ht, ?_⟩
  obtain ⟨q, r, ned⟩ := t
  cases ned with
  | pair h' t' => simp only [pairParts, Option.some.injEq] at hp; subst hp; rfl
  | both r h' t' => simp only [pairParts, Option.some.injEq] at hp; subst hp; rfl
  | none => simp [pairParts] at hp
  | this _ => simp [pairParts] at hp
  | lax _ _ _ _ => simp [pairParts] at hp

/-- **Outside the halves of the tops, the registers of the cuts of the meaning of the tops are the moves.** -/
theorem tops_own_out (sur : NeedOrd) (k : Sock) (y : Nat) : ∀ (tops : List (Nat × Noun × Need)) (T : Cut)
    (m : Regs), topsCut sur k tops = some T → (∀ c ∈ tops, c.1 ≠ 0) →
    (∀ c ∈ tops, ∀ p, pairParts c.2.2 = some p → y ∉ flattenNeed (Need.pair p.1 p.2)) →
    HoonMap.get (fillOwn T.own m) y = HoonMap.get (tops.foldl (fun m t => topMove t m) m) y
  | [], T, m, h, _, _ => by
    simp only [topsCut, Option.some.injEq] at h
    subst h
    rfl
  | c :: tops, T, m, h, hn, hy => by
    rw [topsCut] at h
    obtain ⟨X, hX, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨Y, hY, e⟩ := Option.map_eq_some_iff.1 h2
    subst e
    show HoonMap.get (fillOwn (X.own ++ Y.own) m) y = HoonMap.get (tops.foldl (fun m t => topMove t m) (topMove c m)) y
    rw [fillOwn_append, ← tops_own_out sur k y tops Y (topMove c m) hY
      (fun c' hc' => hn c' (List.mem_cons_of_mem _ hc')) (fun c' hc' => hy c' (List.mem_cons_of_mem _ hc'))]
    apply fillOwn_get_congr
    obtain ⟨_, rest, eo, hrest⟩ := cut_parts sur k (hn c (List.mem_cons_self ..)) hX
    rw [eo, fillOwn_append, fillOwn_get_notin rest _ y (fun o ho e => by
      obtain ⟨p, hp, hm⟩ := hrest o ho
      exact hy c (List.mem_cons_self ..) p hp (e ▸ hm))]
    unfold topMove
    cases headReg c.2.2 <;> rfl

/-! ## 6. The first statement: the two stores on entry to the block of the bond -/

/-- **The open store and the closed store on entry to the block of the bond hold the same outside the halves of
the tops**, whether a part fits or not (rows `eAgreeFailK`, `eAgreeK` of H46: 0 false).  `C` is the cut per cell
of the recorded requests, `H` the cut of the ops; the closed store has the registers of `H` and the moves of
the tops. -/
theorem fail_agree (sur : NeedOrd) (k : Sock) {H : HCut} {C T : Cut} (hT : topsCut sur k H.tops = some T)
    (t1 : C.tries = T.tries) (p1 : C.own.Perm (H.own ++ T.own)) (ndC : (C.own.map (·.1)).Nodup)
    (hn : ∀ c ∈ H.tops, c.1 ≠ 0) (a : Regs) (y : Nat)
    (hy : ∀ c ∈ H.tops, ∀ p, pairParts c.2.2 = some p → y ∉ flattenNeed (Need.pair p.1 p.2)) :
    HoonMap.get (fillTries C.tries (fillOwn C.own a)) y =
      HoonMap.get (H.tops.foldl (fun m t => topMove t m) (fillOwn H.own a)) y := by
  obtain ⟨tm1, tm2⟩ := topsCut_mem sur k H.tops T hT
  rw [fillTries_get_out C.tries _ y (fun t ht hm => by
    rw [t1] at ht
    obtain ⟨c, hc, X, hX, htX⟩ := tm2 t ht
    obtain ⟨p, hp, hm'⟩ := (cut_parts sur k (hn c hc) hX).1 t htX y hm
    exact hy c hc p hp hm'), fillOwn_perm p1 ndC a, fillOwn_append]
  exact tops_own_out sur k y H.tops T _ hT hn hy

/-- The store of the flag path (`closedFill`) outside the halves of the tops: the moves alone. -/
theorem closedFill_out (tops : List (Nat × Noun × Need)) (m : Regs) (y : Nat)
    (hy : ∀ c ∈ tops, ∀ p, pairParts c.2.2 = some p → y ∉ flattenNeed (Need.pair p.1 p.2)) :
    HoonMap.get (closedFill tops m) y = HoonMap.get (tops.foldl (fun m t => topMove t m) m) y := by
  unfold closedFill
  refine fillTries_get_out _ _ y (fun c0 hc0 hm => ?_)
  obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hc0
  obtain ⟨p, hp, e2⟩ := topTry_parts e
  rw [e2] at hm
  exact hy c hc p hp hm

end Formalization.SkaModel.RunSpec

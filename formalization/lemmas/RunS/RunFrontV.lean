import lemmas.RunS.RunVwGateDef
import lemmas.RunS.RunMede

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The gate facts (READ), (COVER), (DEFS-AT): the kit, and the gate of `+kern` (track W, run three, 2026-12-23)

`FrontV S C D s s'` of `RunVwGate.lean` (track V) says of a step that puts ops in front of blocks what the ops
READ (a register of `S`, or the destination of an op in front of it) and that they COVER the registers of the
requests; `FrontAt C D s s'` says that a destination of a front is new or a register of a request AT the block.
This file proves them from the model functions alone, beside the walks: the law of a gate (`GateLaw`, `Wk`) is
not changed, the facts are twins of the gates.

* section 1: `RdOps` under `::`, `++`, a renaming (`RdOps.cons`, `RdOps.append`, `RdOps.map`), and of the ops of
  `+lax-whole` (`rdOps_laxWhole`);
* section 2: the ops of `+sure-require-look` read registers of the need RETURNED, and every register of the
  need of the sure part is of the need returned or a destination of those ops (`sureRequireLook_rd`);
* section 3: the ops of `+kern-need` read the source or themselves, and define every register of the need
  (`kernLoop_rd`);
* section 4: `FrontV.ofBlocks` (ops in front of blocks, no record), and **`kernGate_frontV`**: the gate of `+kern`
  at one entry, with `S := (· = r)`;
* section 5: (DEFS-AT) of a walk over ONE request at a block is the walk's own (DEFS) (`FrontAt.ofWk1`);
* section 6: **`FrontW`**, the whole fact of a step (`FrontV`, `FrontAt`, and what makes steps compose and the
  consumer's side conditions hold), `FrontW.append` with no side hypothesis, `FrontW.ofWk`, the projections
  for the consumer (`toV`, `toAt`, `hsn`, `hnpK`, `hnpR`, `old`);
* section 7: the `roll` of `+walk-lazy` with a gate that leaves `FrontW` at one entry (`walkEnts_fw`,
  `walkEntsS_fw`), with the consumer's `C` and `D` (`FrCs`, `FrDs`).

This file is LOW: it imports `RunVwGate.lean` and `RunMede.lean` only, so that the gate files (`RunKern.lean`
and up) can hold `FrontW` as a field of what a gate leaves.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Lazy

/-! ## 1. (READ) of lists of ops -/

theorem dsts_cons_iff {op : Pole} {l : List Pole} {ρ : Nat} :
    ρ ∈ (op :: l).filterMap aliasDst ↔ aliasDst op = some ρ ∨ ρ ∈ l.filterMap aliasDst := by
  rw [List.filterMap_cons]
  cases h : aliasDst op with
  | none => simp
  | some d =>
    simp only [List.mem_cons, Option.some.injEq]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

theorem RdOps.mono {S S' : Nat → Prop} {K : List Pole} (h : RdOps S K) (hS : ∀ ρ, S ρ → S' ρ) : RdOps S' K :=
  fun i op ρ hi hρ => (h i op ρ hi hρ).imp (hS ρ) id

/-- An op in front: its reads are of `S`, and the ops behind may read its destination. -/
theorem RdOps.cons {S : Nat → Prop} {op : Pole} {K : List Pole} (h1 : ∀ ρ ∈ aliasReads op, S ρ)
    (h2 : RdOps (fun ρ => S ρ ∨ aliasDst op = some ρ) K) : RdOps S (op :: K) := by
  intro i op' ρ hi hρ
  cases i with
  | zero =>
    have e : op = op' := by simpa using hi
    subst e
    exact Or.inl (h1 ρ hρ)
  | succ i =>
    have hi' : K[i]? = some op' := by simpa using hi
    show S ρ ∨ ρ ∈ (op :: K.take i).filterMap aliasDst
    rw [dsts_cons_iff]
    rcases h2 i op' ρ hi' hρ with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem RdOps.uncons {S : Nat → Prop} {op : Pole} {K : List Pole} (h : RdOps S (op :: K)) :
    (∀ ρ ∈ aliasReads op, S ρ) ∧ RdOps (fun ρ => S ρ ∨ aliasDst op = some ρ) K := by
  refine ⟨fun ρ hρ => ?_, fun i op' ρ hi hρ => ?_⟩
  · rcases h 0 op ρ (by simp) hρ with h' | h'
    · exact h'
    · exact absurd h' (by simp)
  · have h' : S ρ ∨ ρ ∈ (op :: K.take i).filterMap aliasDst := h (i + 1) op' ρ (by simpa using hi) hρ
    rw [dsts_cons_iff] at h'
    rcases h' with h' | h' | h'
    · exact Or.inl (Or.inl h')
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'

/-- Ops in front of ops: those behind may read the destinations of those in front. -/
theorem RdOps.append {S : Nat → Prop} : ∀ {K1 K2 : List Pole}, RdOps S K1 →
    RdOps (fun ρ => S ρ ∨ ρ ∈ K1.filterMap aliasDst) K2 → RdOps S (K1 ++ K2)
  | [], K2, _, h2 => h2.mono fun ρ h => h.elim id (fun h' => absurd h' (by simp))
  | op :: K1, K2, h1, h2 =>
    RdOps.cons h1.uncons.1 (RdOps.append h1.uncons.2 (h2.mono fun ρ h => by
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases dsts_cons_iff.1 h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h))

theorem RdOps.of_noReads {S : Nat → Prop} : ∀ {K : List Pole}, (∀ op ∈ K, aliasReads op = []) → RdOps S K
  | [], _ => RdOps.nil S
  | op :: K, h =>
    RdOps.cons (fun ρ hρ => by rw [h op List.mem_cons_self] at hρ; exact absurd hρ (by simp))
      (RdOps.of_noReads fun op' h' => h op' (List.mem_cons_of_mem _ h'))

/-- A register left by erasing `f d` from the images is the image of one left by erasing `d`. -/
theorem map_erase_mem (f : Nat → Nat) (d : Nat) : ∀ (l : List Nat) (x : Nat), x ∈ (l.map f).erase (f d) →
    ∃ y ∈ l.erase d, x = f y
  | [], x, h => absurd h (by simp)
  | a :: l, x, h => by
    by_cases e : f a = f d
    · have h' : x ∈ l.map f := by
        have e' : ((a :: l).map f).erase (f d) = l.map f := by simp [e]
        rwa [e'] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h'
      by_cases ead : a = d
      · subst ead
        exact ⟨y, by simpa [List.erase_cons] using hy, rfl⟩
      · have e2 : (a :: l).erase d = a :: l.erase d := by simp [ead]
        by_cases eyd : y = d
        · subst eyd
          exact ⟨a, by rw [e2]; exact List.mem_cons_self, e.symm⟩
        · exact ⟨y, by rw [e2]; exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne eyd).2 hy), rfl⟩
    · have ead : a ≠ d := fun h' => e (by rw [h'])
      have e2 : (a :: l).erase d = a :: l.erase d := by simp [ead]
      have h' : x ∈ f a :: (l.map f).erase (f d) := by
        have e' : ((a :: l).map f).erase (f d) = f a :: (l.map f).erase (f d) := by simp [e]
        rwa [e'] at h
      rcases List.mem_cons.1 h' with h' | h'
      · exact ⟨a, by rw [e2]; exact List.mem_cons_self, h'⟩
      · obtain ⟨y, hy, e''⟩ := map_erase_mem f d l x h'
        exact ⟨y, by rw [e2]; exact List.mem_cons_of_mem _ hy, e''⟩

theorem aliasDst_renW (u : Nat → Nat) (p : Pole) : aliasDst (renPole u p) = (aliasDst p).map u := by
  cases p <;> rfl

/-- A read of a renamed op is the image of a read of the op (no injectivity asked). -/
theorem aliasReads_renW (f : Nat → Nat) (op : Pole) {x : Nat} (h : x ∈ aliasReads (renPole f op)) :
    ∃ y ∈ aliasReads op, x = f y := by
  unfold Opt.aliasReads at h ⊢
  rw [aliasDst_renW, poleRegs_renPole] at h
  cases hd : aliasDst op with
  | none =>
    rw [hd] at h
    have h' : x ∈ (Opt.poleRegs op).map f := h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h'
    exact ⟨y, hy, rfl⟩
  | some d =>
    rw [hd] at h
    have h' : x ∈ ((Opt.poleRegs op).map f).erase (f d) := h
    exact map_erase_mem f d _ x h'

/-- **(READ) under a renaming** that sends the sources into the sources. -/
theorem RdOps.map (f : Nat → Nat) : ∀ {K : List Pole} {S0 S : Nat → Prop}, RdOps S0 K → (∀ ρ, S0 ρ → S (f ρ)) →
    RdOps S (K.map (renPole f))
  | [], _, S, _, _ => RdOps.nil S
  | op :: K, S0, S, h, hS =>
    RdOps.cons (fun ρ' hρ' => by
        obtain ⟨ρ, hρ, rfl⟩ := aliasReads_renW f op hρ'
        exact hS ρ (h.uncons.1 ρ hρ))
      (RdOps.map f h.uncons.2 fun ρ (hρ : S0 ρ ∨ aliasDst op = some ρ) =>
        hρ.elim (fun h' => Or.inl (hS ρ h')) (fun h' => Or.inr (by rw [aliasDst_renW, h']; rfl)))

theorem erase2_mem {a b ρ : Nat} (h : ρ ∈ [a, b].erase b) : ρ = a := by
  by_cases e : a = b
  · subst e
    simpa [List.erase_cons] using h
  · have e' : [a, b].erase b = [a] := by simp [e]
    rw [e'] at h
    simpa using h

theorem rdMov {s d ρ : Nat} (h : ρ ∈ aliasReads (Pole.mov s d)) : ρ = s :=
  erase2_mem (show ρ ∈ [s, d].erase d from h)

theorem rdHed {s d ρ : Nat} (h : ρ ∈ aliasReads (Pole.hed s d)) : ρ = s :=
  erase2_mem (show ρ ∈ [s, d].erase d from h)

theorem rdTal {s d ρ : Nat} (h : ρ ∈ aliasReads (Pole.tal s d)) : ρ = s :=
  erase2_mem (show ρ ∈ [s, d].erase d from h)

theorem rdCel {p ρ : Nat} (h : ρ ∈ aliasReads (Pole.cel p)) : ρ = p :=
  List.mem_singleton.1 (show ρ ∈ [p] from h)

theorem rdImm (n : Noun) (d : Nat) : aliasReads (Pole.imm n d) = [] := by
  show [d].erase d = []
  simp

/-- The ops of `+lax-whole` read the source only. -/
theorem rdOps_laxWhole (w g r : Nat) (h t : Need) : RdOps (· = w) (laxWholeOps w g r h t) := by
  unfold laxWholeOps
  refine RdOps.cons (fun ρ hρ => rdMov hρ) (RdOps.of_noReads fun op hop => ?_)
  simp only [List.mem_cons, List.mem_map] at hop
  rcases hop with rfl | ⟨x, _, rfl⟩
  · exact rdImm _ _
  · exact rdImm _ _

/-! ## 2. The ops of `+sure-require-look` -/

/-- Two steps that move `re-gen` only. -/
theorem reOnlyW {g g1 g2 : Gen TM} (h1 : g1 = { g with re := g1.re }) (h2 : g2 = { g1 with re := g2.re }) :
    g2 = { g with re := g2.re } := by
  rw [h2, h1]

theorem wrapCons_flat (o : Option Nat) (a b : Need) :
    flattenNeed (wrapN o (consNeed a b)) = optL o ++ (flattenNeed a ++ flattenNeed b) := by
  unfold consNeed
  by_cases h : a = Need.none ∧ b = Need.none
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    cases o <;> simp [wrapN, flattenNeed, optL]
  · rw [if_neg h]
    exact wrapN_flat o a b

/-- **The ops of one looked-at axis** read registers of the need returned (the new register that takes a `%lax`
noun whole stays in the need), and a register of the need is of the need returned or a destination of the ops
(those of a `%lax` need that the look went into). -/
theorem lookPath_rd : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    ∃ K, lop' = K ++ lop ∧ RdOps (· ∈ flattenNeed n') K ∧
      (∀ ρ ∈ flattenNeed n, ρ ∈ flattenNeed n' ∨ ρ ∈ opDsts K) ∧ g' = { g with re := g'.re } ∧ n' ≠ Need.none
  | axe, hax, n, lop, g, g', n', lop', h => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => absurd hρ (by simp [flattenNeed]), rfl, fun h => by cases h⟩
      | this r => cases h; exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl, fun h => by cases h⟩
      | pair p q => cases h; exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl, fun h => by cases h⟩
      | both r p q => cases h; exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl, fun h => by cases h⟩
      | lax g0 r p q => cases h; exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl, fun h => by cases h⟩
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop'), g') := h
        obtain ⟨K1, hK1, r1, c1, s1, ne1⟩ := lookPath_rd axe hax (Need.this g.re) _ _ g' n' lop' h'
        refine ⟨K1 ++ laxWholeOps g.re g0 r hh t, by rw [hK1, List.append_assoc], ?_, fun ρ hρ => ?_,
          reOnlyW rfl s1, ne1⟩
        · refine RdOps.append r1 ((rdOps_laxWhole g.re g0 r hh t).mono fun ρ hρ => ?_)
          have e : ρ = g.re := hρ
          subst e
          exact c1 _ (by simp [flattenNeed])
        · right
          rw [opDsts_append, opDsts_laxWhole]
          refine List.mem_append_right _ ?_
          simp only [flattenNeed, List.mem_cons] at hρ ⊢
          rcases hρ with h0 | h0 | h0
          · exact Or.inr (Or.inl h0)
          · exact Or.inl h0
          · exact Or.inr (Or.inr h0)
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        have hflat := split3_flat n hnl
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          obtain ⟨K, e, rK, cK, sK, hne⟩ := lookPath_rd (mas axe) hm _ lop g g1 x lop1 hx
          have hw := wrapCons_flat (split3 n).1 x (split3 n).2.2
          have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
          refine ⟨K, e, rK.mono fun ρ hρ => ?_, fun ρ hρ => ?_, sK, by rw [hcons]; exact wrapN_ne _ _ _⟩
          · show ρ ∈ flattenNeed _
            rw [hw]
            exact List.mem_append_right _ (List.mem_append_left _ hρ)
          · rw [hflat] at hρ
            rw [hw]
            rcases List.mem_append.1 hρ with h0 | h0
            · exact Or.inl (List.mem_append_left _ h0)
            · rcases List.mem_append.1 h0 with h0 | h0
              · exact (cK ρ h0).imp (fun h' => List.mem_append_right _ (List.mem_append_left _ h')) id
              · exact Or.inl (List.mem_append_right _ (List.mem_append_right _ h0))
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          obtain ⟨K, e, rK, cK, sK, hne⟩ := lookPath_rd (mas axe) hm _ lop g g1 x lop1 hx
          have hw := wrapCons_flat (split3 n).1 (split3 n).2.1 x
          have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
          refine ⟨K, e, rK.mono fun ρ hρ => ?_, fun ρ hρ => ?_, sK, by rw [hcons]; exact wrapN_ne _ _ _⟩
          · show ρ ∈ flattenNeed _
            rw [hw]
            exact List.mem_append_right _ (List.mem_append_right _ hρ)
          · rw [hflat] at hρ
            rw [hw]
            rcases List.mem_append.1 hρ with h0 | h0
            · exact Or.inl (List.mem_append_left _ h0)
            · rcases List.mem_append.1 h0 with h0 | h0
              · exact Or.inl (List.mem_append_right _ (List.mem_append_left _ h0))
              · exact (cK ρ h0).imp (fun h' => List.mem_append_right _ (List.mem_append_right _ h')) id
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

theorem lookFold_rd : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n, lop) g = some ((n', lop'), g') →
    ∃ K, lop' = K ++ lop ∧ RdOps (· ∈ flattenNeed n') K ∧
      (∀ ρ ∈ flattenNeed n, ρ ∈ flattenNeed n' ∨ ρ ∈ opDsts K) ∧ g' = { g with re := g'.re } ∧
      (n ≠ Need.none → n' ≠ Need.none) ∧ (K = [] ∨ n' ≠ Need.none)
  | [], n, lop, g, g', n', lop', h => by
    cases h
    exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl, id, Or.inl rfl⟩
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : ∃ K, lop1 = K ++ lop ∧ RdOps (· ∈ flattenNeed n1) K ∧
        (∀ ρ ∈ flattenNeed n, ρ ∈ flattenNeed n1 ∨ ρ ∈ opDsts K) ∧ g1 = { g with re := g1.re } ∧
        (n ≠ Need.none → n1 ≠ Need.none) ∧ (K = [] ∨ n1 ≠ Need.none) := by
      unfold RunSpec.lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl, id, Or.inl rfl⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          obtain ⟨K, e, r, c, s, hne⟩ := lookPath_rd a (by omega) n lop g g1 n1 lop1 hs
          exact ⟨K, e, r, c, s, fun _ => hne, Or.inr hne⟩
    obtain ⟨K1, e1, r1, c1, s1, i1, d1⟩ := step
    obtain ⟨K2, e2, r2, c2, s2, i2, d2⟩ := lookFold_rd l n1 lop1 g1 g' n' lop' h
    refine ⟨K2 ++ K1, by rw [e2, e1, List.append_assoc], RdOps.append r2 (r1.mono fun ρ hρ => c2 ρ hρ),
      fun ρ hρ => ?_, reOnlyW s1 s2, fun hn => i2 (i1 hn), ?_⟩
    · rcases c1 ρ hρ with h0 | h0
      · exact (c2 ρ h0).imp id (fun h' => by rw [opDsts_append]; exact List.mem_append_left _ h')
      · exact Or.inr (by rw [opDsts_append]; exact List.mem_append_right _ h0)
    · by_cases hn' : n' = Need.none
      · have hK2 : K2 = [] := d2.resolve_right (fun h' => h' hn')
        have hn1 : n1 = Need.none := Classical.not_not.1 (fun h' => i2 h' hn')
        have hK1 : K1 = [] := d1.resolve_right (fun h' => h' hn1)
        exact Or.inl (by rw [hK2, hK1]; rfl)
      · exact Or.inr hn'

/-- **The ops of `+sure-require-look`**: they read registers of the need returned or their own destinations, a
register of the sure part's need is of the need returned or one of their destinations, and the state moves
`re-gen` only. -/
theorem sureRequireLook_rd {sur : Sure LS} {g g' : Gen TM} {ned' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((ned', lop), g')) :
    RdOps (· ∈ flattenNeed ned') lop ∧ (∀ ρ ∈ flattenNeed sur.ned, ρ ∈ flattenNeed ned' ∨ ρ ∈ opDsts lop) ∧
      g' = { g with re := g'.re } ∧ (ned' = Need.none → lop = []) := by
  rw [sureRequireLook_eq] at h
  obtain ⟨K, hK, r, c, s, _, d⟩ := lookFold_rd _ _ _ g g' ned' lop h
  rw [List.append_nil] at hK
  subst hK
  exact ⟨r, c, s, fun hn => d.resolve_right (fun h' => h' hn)⟩

/-! ## 3. `+kern-need` -/

theorem append_self_nil {α : Type} {K l : List α} (h : l = K ++ l) : K = [] := by
  have h' := congrArg List.length h
  rw [List.length_append] at h'
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- (READ) and (COVER) of `+kern-need`: the ops that it adds are in front, read the source or themselves, and
define every register of the need; the state moves `re-gen` only. -/
def KernRd (ned : Need) (k : Nat → List Pole → CM TM (List Pole)) : Prop :=
  ∀ (r : Nat) (ops : List Pole) (g g' : Gen TM) (ops' : List Pole), k r ops g = some (ops', g') →
    ∃ K, ops' = K ++ ops ∧ RdOps (· = r) K ∧ (∀ ρ ∈ flattenNeed ned, ρ ∈ opDsts K) ∧ g' = { g with re := g'.re }

theorem kernBoth_rd {h t : Need} {kh kt : Nat → List Pole → CM TM (List Pole)}
    (hh : KernRd h kh) (ht : KernRd t kt) (r d : Nat) (ops : List Pole) (g g' : Gen TM)
    (ops' : List Pole) (hk : kernBoth r d kh kt ops g = some (ops', g')) :
    ∃ K, ops' = K ++ ops ∧ RdOps (· = r) K ∧ d ∈ opDsts K ∧
      (∀ ρ ∈ flattenNeed h ++ flattenNeed t, ρ ∈ opDsts K) ∧ g' = { g with re := g'.re } := by
  unfold kernBoth at hk
  obtain ⟨rt, g1, e1', hk⟩ := bindC_some hk
  have e1'' : some (g.re, { g with re := g.re + 1 }) = some (rt, g1) := e1'
  cases e1''
  obtain ⟨ops1, g2, h1, hk⟩ := bindC_some hk
  obtain ⟨Kt, e1, r1, c1, s1⟩ := ht g.re ops _ g2 ops1 h1
  obtain ⟨rh, g3, e3, hk⟩ := bindC_some hk
  have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (rh, g3) := e3
  cases e3'
  obtain ⟨ops2, g4, h2, hk⟩ := bindC_some hk
  obtain ⟨Kh, e2, r2, c2, s2⟩ := hh g2.re _ _ g4 ops2 h2
  by_cases hrd : r = d
  · rw [if_pos hrd] at hk; simp [crashM] at hk
  · rw [if_neg hrd] at hk
    have hk' : some ((_ : List Pole), g4) = some (ops', g') := hk
    cases hk'
    obtain ⟨Ka, ea, ra, ca⟩ : ∃ Ka, (if ops1 ≠ ops then Pole.tal d g.re :: ops1 else ops1) = Ka ++ ops ∧
        RdOps (· = d) Ka ∧ ∀ ρ ∈ flattenNeed t, ρ ∈ opDsts Ka := by
      by_cases hc : ops1 = ops
      · have hn : Kt = [] := append_self_nil (hc.symm.trans e1)
        subst hn
        exact ⟨[], by rw [if_neg (fun h' => h' hc)]; exact hc, RdOps.nil _, c1⟩
      · exact ⟨Pole.tal d g.re :: Kt, by rw [if_pos hc, e1]; rfl,
          RdOps.cons (fun ρ hρ => rdTal hρ) (r1.mono fun ρ hρ => Or.inr (by
            have e : ρ = g.re := hρ
            rw [e]; rfl)),
          fun ρ hρ => List.mem_cons_of_mem _ (c1 ρ hρ)⟩
    rw [ea] at e2
    obtain ⟨Kb, eb, rb, cb⟩ : ∃ Kb,
        (if ops2 ≠ Ka ++ ops then Pole.hed d g2.re :: ops2 else ops2) = Kb ++ (Ka ++ ops) ∧
        RdOps (· = d) Kb ∧ ∀ ρ ∈ flattenNeed h, ρ ∈ opDsts Kb := by
      by_cases hc : ops2 = Ka ++ ops
      · have hn : Kh = [] := append_self_nil (hc.symm.trans e2)
        subst hn
        exact ⟨[], by rw [if_neg (fun h' => h' hc)]; exact hc, RdOps.nil _, c2⟩
      · exact ⟨Pole.hed d g2.re :: Kh, by rw [if_pos hc, e2]; rfl,
          RdOps.cons (fun ρ hρ => rdHed hρ) (r2.mono fun ρ hρ => Or.inr (by
            have e : ρ = g2.re := hρ
            rw [e]; rfl)),
          fun ρ hρ => List.mem_cons_of_mem _ (c2 ρ hρ)⟩
    have hbelow : RdOps (· = d) (Pole.cel d :: (Kb ++ Ka)) :=
      RdOps.cons (fun ρ hρ => rdCel hρ)
        ((RdOps.append rb (ra.mono fun ρ hρ => Or.inl hρ)).mono fun ρ hρ => Or.inl hρ)
    refine ⟨Pole.mov r d :: Pole.cel d :: (Kb ++ Ka), by rw [ea, eb]; simp,
      RdOps.cons (fun ρ hρ => rdMov hρ) (hbelow.mono fun ρ hρ => Or.inr (by
        have e : ρ = d := hρ
        rw [e]; rfl)),
      ?_, fun ρ hρ => ?_, reOnlyW (reOnlyW (reOnlyW rfl s1) rfl) s2⟩
    · show d ∈ d :: opDsts (Kb ++ Ka)
      exact List.mem_cons_self
    · show ρ ∈ d :: opDsts (Kb ++ Ka)
      rw [opDsts_append]
      refine List.mem_cons_of_mem _ (List.mem_append.2 ?_)
      rcases List.mem_append.1 hρ with h0 | h0
      · exact Or.inl (cb ρ h0)
      · exact Or.inr (ca ρ h0)

/-- **(READ) and (COVER) of the loop of `+kern-need`.** -/
theorem kernLoop_rd : ∀ (ned : Need), KernRd ned (fun r ops => kernLoop r ned ops)
  | Need.none => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    cases h
    exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => absurd hρ (by simp [flattenNeed]), rfl⟩
  | Need.this d => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    split at h
    · cases h
    · cases h
      exact ⟨[Pole.mov r d], rfl, RdOps.cons (fun ρ hρ => rdMov hρ) (RdOps.nil _), fun ρ hρ => hρ, rfl⟩
  | Need.pair p q => by
    intro r ops g g' ops' h
    simp only [kernLoop, bind, StateT.bind, re] at h
    obtain ⟨K, e, rd, _, c, s⟩ := kernBoth_rd (kernLoop_rd p) (kernLoop_rd q) r g.re ops _ g' ops' h
    exact ⟨K, e, rd, c, reOnlyW rfl s⟩
  | Need.both d hh t => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    obtain ⟨K, e, rd, hd, c, s⟩ := kernBoth_rd (kernLoop_rd hh) (kernLoop_rd t) r d ops g g' ops' h
    refine ⟨K, e, rd, fun ρ hρ => ?_, s⟩
    rcases List.mem_cons.1 hρ with h0 | h0
    · rw [h0]; exact hd
    · exact c ρ h0
  | Need.lax gg d hh t => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    split at h
    · cases h
    · cases h
      refine ⟨laxWholeOps r gg d hh t, rfl, rdOps_laxWhole r gg d hh t, fun ρ hρ => ?_, rfl⟩
      rw [opDsts_laxWhole]
      simp only [flattenNeed, List.mem_cons] at hρ ⊢
      rcases hρ with h0 | h0 | h0
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h0
      · exact Or.inr (Or.inr h0)

/-! ## 4. The gate of `+kern`: (READ) and (COVER) -/

/-- **Ops in front of blocks, no record filed**: (READ) and (COVER) block by block. -/
theorem FrontV.ofBlocks {S : Nat → Prop} {C : Nat → Nat → Prop} {s s' : GenSf TM} {K : Nat → List Pole}
    (hb : ∀ x, HoonMap.get s'.g.blocks x =
      (HoonMap.get s.g.blocks x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hs : s'.soft = s.soft)
    (hr : ∀ x, RdOps S ((K x).map (renPole (unproxy s'.g.cond))))
    (hc : ∀ x ρ, C x ρ → S ρ ∨ ρ ∈ (K x).filterMap aliasDst) :
    FrontV S C (fun _ _ => False) s s' :=
  ⟨fun x b hx => ⟨K x, by rw [hb x, hx]; rfl, hr x, hc x⟩,
    fun x hx => by rw [hb x, hx]; rfl,
    fun o e he => ⟨[], by rw [hs, he]; rfl, fun y hy => absurd hy (by simp), fun ρ h => h.elim⟩⟩

/-- **(READ) and (COVER) of the gate of `+kern` at one entry** (Hoon `+kern`, the gate handed to `+walk-lazy`):
the front of the block `oL` is the ops of `+kern-need` from the source, then the ops of the looks.  Through the
proxies of the state behind the source is `r`; the ops of the looks read registers of the need that
`+kern-need` fills.  No record is filed: the block is no soft label. -/
theorem kernGate_frontV {r o oL : Nat} {sur : Sure LS} {g g' : Gen TM} (so : TM SoftCall) (sp : TM SoftPart)
    (h : kernGate r o oL sur g = some ((), g')) (hd : g.drop = false) (hcr : HoonMap.get g.cond r = none) :
    FrontV (· = r) (fun x ρ => x = oL ∧ ρ ∈ flattenNeed sur.ned) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
  unfold kernGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  obtain ⟨hrl, hcl, hg1, hnl⟩ := sureRequireLook_rd h1
  have hb1 : g1.blocks = g.blocks := by rw [hg1]
  have hd1 : g1.drop = false := by rw [hg1]; exact hd
  have hc1 : g1.cond = g.cond := by rw [hg1]
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    have hgg : g1 = g' := by
      have h' : some ((), g1) = some ((), g') := h
      cases h'; rfl
    subst hgg
    subst hne
    have hl := hnl rfl
    subst hl
    refine FrontV.ofBlocks (K := fun _ => []) (fun x => ?_) rfl (fun x => RdOps.nil _) (fun x ρ hρ => ?_)
    · show HoonMap.get g1.blocks x = (HoonMap.get g.blocks x).map _
      rw [hb1]
      cases HoonMap.get g.blocks x <;> rfl
    · rcases hcl ρ hρ.2 with h' | h'
      · exact absurd h' (by simp [flattenNeed])
      · exact absurd h' (by simp)
  · rw [if_neg hne] at h
    obtain ⟨ua, ga, ha, h⟩ := bindC_some h
    obtain ⟨src, g2, h2, h⟩ := bindC_some h
    obtain ⟨ops, g3, h3, h4⟩ := bindC_some h
    have hPa := prep_addOps g1 ga oL lop hd1 ha
    have hda : ga.drop = false := by rw [hPa.rest]; exact hd1
    have hca : ga.cond = g.cond := by rw [hPa.rest]; exact hc1
    -- the source: `r`, or a proxy of it
    have hsrc : g2.blocks = ga.blocks ∧ g2.drop = false ∧ unproxy g2.cond src = r := by
      by_cases ho : oL = o
      · rw [if_pos ho] at h2
        have h2' : some (r, ga) = some (src, g2) := h2
        cases h2'
        exact ⟨rfl, hda, by unfold unproxy; rw [hca, hcr]⟩
      · rw [if_neg ho] at h2
        have h2' : (if ga.drop = true then some (ga.re, ({ ga with re := ga.re + 1 } : Gen TM)) else
            (HoonMap.get ga.tags oL).map fun tag =>
              (ga.re, ({ ga with re := ga.re + 1, cond := HoonMap.put ga.cond ga.re (r, tag) } : Gen TM))) =
            some (src, g2) := h2
        rw [if_neg (by rw [hda]; simp)] at h2'
        cases htag : HoonMap.get ga.tags oL with
        | none => rw [htag] at h2'; cases h2'
        | some tag =>
          rw [htag] at h2'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2'
          obtain ⟨rfl, rfl⟩ := h2'
          refine ⟨rfl, hda, ?_⟩
          show unproxy (HoonMap.put ga.cond ga.re (r, tag)) ga.re = r
          simp [unproxy, HoonMap.get_put]
    obtain ⟨hb2, hd2, hur⟩ := hsrc
    obtain ⟨K, hK, hrK, hcK, hg3⟩ := kernLoop_rd ned' src [] g2 g3 ops h3
    rw [List.append_nil] at hK
    subst hK
    have hd3 : g3.drop = false := by rw [hg3]; exact hd2
    have hb3 : g3.blocks = g2.blocks := by rw [hg3]
    have hP4 := prep_addOps g3 g' oL ops hd3 h4
    have hf : unproxy g'.cond src = r := by
      have e4 : g'.cond = g3.cond := by rw [hP4.rest]
      have e3 : g3.cond = g2.cond := by rw [hg3]
      rw [e4, e3]; exact hur
    have hall : RdOps (· = r) ((ops ++ lop).map (renPole (unproxy g'.cond))) :=
      RdOps.map _ (RdOps.append hrK (hrl.mono fun ρ hρ => Or.inr (hcK ρ hρ))) (fun ρ hρ => by
        have e : ρ = src := hρ
        rw [e]; exact hf)
    refine FrontV.ofBlocks (K := at1 oL (ops ++ lop)) (fun x => ?_) rfl (fun x => ?_) (fun x ρ hρ => ?_)
    · show HoonMap.get g'.blocks x = (HoonMap.get g.blocks x).map _
      rw [hP4.blocks, hb3, hb2, hPa.blocks, hb1]
      cases HoonMap.get g.blocks x with
      | none => rfl
      | some b =>
        simp only [Option.map_some, at1]
        by_cases hx : x = oL
        · simp [hx]
        · simp [hx]
    · show RdOps (· = r) ((at1 oL (ops ++ lop) x).map (renPole (unproxy g'.cond)))
      unfold at1
      by_cases hx : x = oL
      · rw [if_pos hx]; exact hall
      · rw [if_neg hx]; exact RdOps.nil _
    · obtain ⟨hx, hρ⟩ := hρ
      subst hx
      right
      show ρ ∈ opDsts (at1 x (ops ++ lop) x)
      have e : at1 x (ops ++ lop) x = ops ++ lop := by simp [at1]
      rw [e, opDsts_append]
      rcases hcl ρ hρ with h' | h'
      · exact List.mem_append_left _ (hcK ρ h')
      · exact List.mem_append_right _ h'

/-! ## 4b. The gate of `+mede`: (READ) and (COVER) -/

/-- **The ops of `+crash-need` at an immediate** (Hoon line 6173): the immediate into a new register, the `%cel`
that reads it, the fills.  Nothing is read from outside, and every register of the need is filled. -/
theorem crashNeed_rd {o n : Nat} {ned : Need} {g g' : Gen TM}
    (h : crashNeed o (Sum.inl n) ned g = some ((), g')) (hd : g.drop = false) :
    ∃ K, Prep (at1 o K) g g' ∧ RdOps (fun _ => False) K ∧ ∀ ρ ∈ flattenNeed ned, ρ ∈ opDsts K := by
  unfold crashNeed at h
  obtain ⟨r, g1, h1, h2⟩ := bindC_some h
  have h1' : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := h1
  cases h1'
  have hP2 := prep_addOps _ g' o _ (by exact hd) h2
  refine ⟨Pole.imm (A n) g.re :: Pole.cel g.re :: (flattenNeed ned).map (fun x => Pole.imm (A 0) x),
    ((Prep.re g (g.re + 1) (Nat.le_succ _)).trans hP2).of_eq (fun x => by simp [at1]), ?_, fun ρ hρ => ?_⟩
  · refine RdOps.cons (fun ρ hρ => by rw [rdImm] at hρ; exact absurd hρ (by simp))
      (RdOps.cons (fun ρ hρ => Or.inr (by rw [rdCel hρ]; rfl)) (RdOps.of_noReads fun op hop => ?_))
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hop
    exact rdImm _ _
  · refine dsts_cons_iff.2 (Or.inr (dsts_cons_iff.2 (Or.inr ?_)))
    show ρ ∈ opDsts ((flattenNeed ned).map fun x => Pole.imm (A 0) x)
    rw [opDsts_imms (fun _ => A 0)]
    exact hρ

/-- **The loop of `+mede`** (Hoon line 6078) at a block: ops in front of the block that read nothing from
outside (immediates, and the `%cel` of `+crash-need` on the register of the immediate in front of it) and that
define every register of the need. -/
theorem medeLoop_rd (o : Nat) : ∀ (som : Noun) (ned : Need) (g g' : Gen TM),
    medeLoop o som ned g = some ((), g') → g.drop = false →
    ∃ K, Prep (at1 o K) g g' ∧ RdOps (fun _ => False) K ∧ ∀ ρ ∈ flattenNeed ned, ρ ∈ opDsts K
  | som, Need.none, g, g', h, _ => by
    simp only [medeLoop] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact ⟨[], (Prep.refl g).of_eq (fun x => by simp [at1]), RdOps.nil _,
      fun ρ hρ => by simp [flattenNeed] at hρ⟩
  | som, Need.this r, g, g', h, hd => by
    simp only [medeLoop] at h
    refine ⟨[Pole.imm som r], prep_addOps g g' o _ hd h, RdOps.of_noReads (fun op hop => ?_), fun ρ hρ => ?_⟩
    · rw [List.mem_singleton.1 hop]; exact rdImm _ _
    · have e : ρ = r := by simpa [flattenNeed] using hρ
      rw [e]; exact dsts_cons_iff.2 (Or.inl rfl)
  | som, Need.lax g0 r hh t, g, g', h, hd => by
    simp only [medeLoop] at h
    refine ⟨Pole.imm som r :: (laxWholeOps r g0 r hh t).tail, prep_addOps g g' o _ hd h,
      RdOps.of_noReads (fun op hop => ?_), fun ρ hρ => ?_⟩
    · simp only [laxWholeOps, List.tail_cons, List.mem_cons, List.mem_map] at hop
      rcases hop with rfl | rfl | ⟨x, _, rfl⟩ <;> exact rdImm _ _
    · have hρ' : ρ = g0 ∨ ρ = r ∨ ρ ∈ flattenNeed hh ++ flattenNeed t := by simpa [flattenNeed] using hρ
      simp only [laxWholeOps, List.tail_cons]
      rcases hρ' with e | e | h'
      · rw [e]; exact dsts_cons_iff.2 (Or.inr (dsts_cons_iff.2 (Or.inl rfl)))
      · rw [e]; exact dsts_cons_iff.2 (Or.inl rfl)
      · refine dsts_cons_iff.2 (Or.inr (dsts_cons_iff.2 (Or.inr ?_)))
        show ρ ∈ opDsts ((flattenNeed hh ++ flattenNeed t).map fun x => Pole.imm (A 0) x)
        rw [opDsts_imms (fun _ => A 0)]
        exact h'
  | Noun.atom n, Need.pair p q, g, g', h, hd => by
    simp only [medeLoop] at h
    exact crashNeed_rd h hd
  | Noun.cell a b, Need.pair p q, g, g', h, hd => by
    simp only [medeLoop] at h
    obtain ⟨u, g1, h1, h2⟩ := bindC_some h
    obtain ⟨Kp, hPp, hrp, hcp⟩ := medeLoop_rd o a p g g1 h1 hd
    have hd1 : g1.drop = false := by rw [hPp.rest]; exact hd
    obtain ⟨Kq, hPq, hrq, hcq⟩ := medeLoop_rd o b q g1 g' h2 hd1
    refine ⟨Kq ++ Kp, (hPp.trans hPq).of_eq (fun x => at1_append o Kq Kp x),
      RdOps.append hrq (hrp.mono fun ρ h => h.elim), fun ρ hρ => ?_⟩
    have hρ' : ρ ∈ flattenNeed p ++ flattenNeed q := hρ
    rw [opDsts_append]
    rcases List.mem_append.1 hρ' with h' | h'
    · exact List.mem_append_right _ (hcp ρ h')
    · exact List.mem_append_left _ (hcq ρ h')
  | Noun.atom n, Need.both r hh t, g, g', h, hd => by
    simp only [medeLoop] at h
    exact crashNeed_rd h hd
  | Noun.cell a b, Need.both r hh t, g, g', h, hd => by
    simp only [medeLoop] at h
    obtain ⟨u0, g0, h0, h⟩ := bindC_some h
    obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
    have hP0 := prep_addOps g g0 o _ hd h0
    have hd0 : g0.drop = false := by rw [hP0.rest]; exact hd
    obtain ⟨Kh, hPh, hrh, hch⟩ := medeLoop_rd o a hh g0 g1 h1 hd0
    have hd1 : g1.drop = false := by rw [hPh.rest]; exact hd0
    obtain ⟨Kt, hPt, hrt, hct⟩ := medeLoop_rd o b t g1 g' h2 hd1
    have h1r : RdOps (fun _ => False) [Pole.imm (C a b) r] :=
      RdOps.of_noReads (fun op hop => by rw [List.mem_singleton.1 hop]; exact rdImm _ _)
    refine ⟨Kt ++ (Kh ++ [Pole.imm (C a b) r]), ((hP0.trans hPh).trans hPt).of_eq (fun x => ?_),
      RdOps.append hrt ((RdOps.append hrh (h1r.mono fun ρ h => h.elim)).mono fun ρ h => h.elim),
      fun ρ hρ => ?_⟩
    · simp only [at1]; split <;> simp
    · have hρ' : ρ = r ∨ ρ ∈ flattenNeed hh ++ flattenNeed t := by simpa [flattenNeed] using hρ
      rw [opDsts_append, opDsts_append]
      rcases hρ' with e | h'
      · rw [e]
        exact List.mem_append_right _ (List.mem_append_right _ (dsts_cons_iff.2 (Or.inl rfl)))
      · rcases List.mem_append.1 h' with h'' | h''
        · exact List.mem_append_right _ (List.mem_append_left _ (hch ρ h''))
        · exact List.mem_append_left _ (hct ρ h'')

/-- **(READ) and (COVER) of the gate of `+mede` at one entry at a block** (Hoon lines 6062..6093, `sof = ~`): the
front of the block `o` is the ops of the loop, then the ops of the looks.  The ops of the loop read nothing from
outside; the ops of the looks read registers of the need that the loop fills.  No source, no record. -/
theorem medeGate_frontV {k : Noun} {o : Nat} {sur : Sure LS} {g g' : Gen TM} (so : TM SoftCall) (sp : TM SoftPart)
    (h : medeGate k o sur g = some ((), g')) (hd : g.drop = false) :
    FrontV (fun _ => False) (fun x ρ => x = o ∧ ρ ∈ flattenNeed sur.ned) (fun _ _ => False) ⟨g, so, sp⟩
      ⟨g', so, sp⟩ := by
  unfold medeGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  obtain ⟨u, g2, h2, h3⟩ := bindC_some h
  obtain ⟨hrl, hcl, hg1, _⟩ := sureRequireLook_rd h1
  have hb1 : g1.blocks = g.blocks := by rw [hg1]
  have hd1 : g1.drop = false := by rw [hg1]; exact hd
  have hPa := prep_addOps g1 g2 o lop hd1 h2
  have hd2 : g2.drop = false := by rw [hPa.rest]; exact hd1
  obtain ⟨K, hP, hrK, hcK⟩ := medeLoop_rd o k ned' g2 g' h3 hd2
  have hall : RdOps (fun _ => False) ((K ++ lop).map (renPole (unproxy g'.cond))) :=
    RdOps.map _ (RdOps.append hrK (hrl.mono fun ρ hρ => Or.inr (hcK ρ hρ))) (fun ρ hρ => hρ)
  refine FrontV.ofBlocks (K := at1 o (K ++ lop)) (fun x => ?_) rfl (fun x => ?_) (fun x ρ hρ => ?_)
  · show HoonMap.get g'.blocks x = (HoonMap.get g.blocks x).map _
    rw [hP.blocks, hPa.blocks, hb1]
    cases HoonMap.get g.blocks x with
    | none => rfl
    | some b =>
      simp only [Option.map_some, at1]
      by_cases hx : x = o
      · simp [hx]
      · simp [hx]
  · show RdOps (fun _ => False) ((at1 o (K ++ lop) x).map (renPole (unproxy g'.cond)))
    unfold at1
    by_cases hx : x = o
    · rw [if_pos hx]; exact hall
    · rw [if_neg hx]; exact RdOps.nil _
  · obtain ⟨hx, hρ⟩ := hρ
    subst hx
    right
    show ρ ∈ opDsts (at1 x (K ++ lop) x)
    have e : at1 x (K ++ lop) x = K ++ lop := by simp [at1]
    rw [e, opDsts_append]
    rcases hcl ρ hρ with h' | h'
    · exact List.mem_append_left _ (hcK ρ h')
    · exact List.mem_append_right _ h'

/-! ## 5. (DEFS-AT) of a walk over one request at a block -/

/-- **(DEFS-AT) of a walk over ONE request**, from the walk's own clauses: its ops are at the block of the
request only (`nil`), and define new registers or registers of the request (`dfs`).  No record is filed. -/
theorem FrontAt.ofWk1 {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {g g' : Gen TM} {q : Req}
    {K : Nat → List Pole} (w : Wk N P Q g g' [q] K) (so : TM SoftCall) (sp : TM SoftPart) :
    FrontAt (fun x ρ => x = q.o ∧ ρ ∈ flattenNeed q.sur.ned) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
  refine ⟨fun x b K' hb hb' d hd => ?_, fun c e R he he' y hy => ?_⟩
  · have hb0 : HoonMap.get g.blocks x = some b := hb
    have hb1 : HoonMap.get g'.blocks x = some ⟨b.par, K' ++ b.body, b.fin⟩ := hb'
    have hp : HoonMap.get g'.blocks x = some ⟨b.par, K x ++ b.body, b.fin⟩ := by
      have := w.prep.blocks x
      rw [hb0] at this
      exact this
    rw [hp] at hb1
    have eK : K x ++ b.body = K' ++ b.body := by
      have := Option.some.inj hb1
      exact congrArg Blob.body this
    have eK' : K' = K x := (List.append_cancel_right eK).symm
    subst eK'
    obtain ⟨p, hp', hpd⟩ := List.mem_filterMap.1 hd
    rcases (w.dfs x p hp' d hpd).2 with h' | h'
    · exact Or.inl h'
    · have h'' : d ∈ flattenNeed q.sur.ned := by
        have h3 : d ∈ [q].flatMap fun q => flattenNeed q.sur.ned := h'
        simpa using h3
      refine Or.inr ⟨?_, h''⟩
      apply Classical.byContradiction
      intro hx
      have hnil : [q].filter (·.o == x) = [] := by
        rw [List.filter_cons]
        have : (q.o == x) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun e => hx e.symm
        simp [this]
      rw [w.nil x hnil] at hp'
      exact absurd hp' (by simp)
  · have he0 : HoonMap.get so c = some e := he
    have he1 : HoonMap.get so c = some { e with req := R ++ e.req } := he'
    rw [he0] at he1
    have eR : e.req = R ++ e.req := congrArg SoftCall.req (Option.some.inj he1)
    have hR : R = [] := append_self_nil eR
    subst hR
    exact absurd hy (by simp)

theorem FrontAt.mono {C D C' D' : Nat → Nat → Prop} {s s' : GenSf TM} (h : FrontAt C D s s')
    (hC : ∀ x ρ, C x ρ → C' x ρ) (hD : ∀ c ρ, D c ρ → D' c ρ) : FrontAt C' D' s s' :=
  ⟨fun x b K hb hb' d hd => (h.blk x b K hb hb' d hd).imp id (hC x d),
    fun c e R he he' y hy ρ hρ => (h.req c e R he he' y hy ρ hρ).imp id (hD c ρ)⟩

/-! ## 6. The whole fact of a step: `FrontW` -/

/-- The front of a block is fixed by the two states. -/
theorem front_inj {b : Blob} {K K' : List Pole} {o : Option Blob}
    (h1 : o = some ⟨b.par, K ++ b.body, b.fin⟩) (h2 : o = some ⟨b.par, K' ++ b.body, b.fin⟩) : K = K' := by
  rw [h1] at h2
  exact List.append_cancel_right (congrArg Blob.body (Option.some.inj h2))

/-- The new records of a call are fixed by the two states. -/
theorem recs_inj {e : SoftCall} {R R' : List (Nat × Need × Nat × Nat)} {o : Option SoftCall}
    (h1 : o = some { e with req := R ++ e.req }) (h2 : o = some { e with req := R' ++ e.req }) : R = R' := by
  rw [h1] at h2
  exact List.append_cancel_right (congrArg SoftCall.req (Option.some.inj h2))

/-- **What a gate, or a walk of gates, leaves for the view** (track W, run three): (READ) and (COVER) (`fv`),
(DEFS-AT) (`fa`), and what makes two steps compose and the consumer's side conditions hold: `re-gen` grows, the
old registers keep their proxies, the registers of the fronts and of the new records are below `re-gen` behind,
a destination of a front and a register of the need of a new record are no proxies behind, no call is new. -/
structure FrontW (S : Nat → Prop) (C D : Nat → Nat → Prop) (s s' : GenSf TM) : Prop where
  fv : FrontV S C D s s'
  fa : FrontAt C D s s'
  re_le : s.g.re ≤ s'.g.re
  cond_old : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k
  regs : ∀ x b K, HoonMap.get s.g.blocks x = some b →
    HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ → ∀ p ∈ K, ∀ r ∈ Opt.poleRegs p, r < s'.g.re
  npK : ∀ x b K, HoonMap.get s.g.blocks x = some b →
    HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
    ∀ d ∈ K.filterMap aliasDst, HoonMap.get s'.g.cond d = none
  rreg : ∀ c e R, HoonMap.get s.soft c = some e →
    HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
    ∀ y ∈ R, y.1 < s'.g.re ∧ ∀ ρ ∈ flattenNeed y.2.1, ρ < s'.g.re
  npR : ∀ c e R, HoonMap.get s.soft c = some e →
    HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
    ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, HoonMap.get s'.g.cond ρ = none
  soft_new : ∀ c, HoonMap.get s.soft c = none → HoonMap.get s'.soft c = none

namespace FrontW

variable {S S' : Nat → Prop} {C D C' D' : Nat → Nat → Prop} {s s' : GenSf TM}

/-- For the consumer (`VwN.ofFront` of track V): the two facts in V's text, and its side binders. -/
theorem toV (h : FrontW S C D s s') : FrontV S C D s s' := h.fv
theorem toAt (h : FrontW S C D s s') : FrontAt C D s s' := h.fa
theorem hsn (h : FrontW S C D s s') : ∀ c, HoonMap.get s.soft c = none → HoonMap.get s'.soft c = none :=
  h.soft_new

theorem hnpK (h : FrontW S C D s s') : ∀ x b K, HoonMap.get s.g.blocks x = some b →
    HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
    ∀ d ∈ K.filterMap aliasDst, unproxy s'.g.cond d = d := fun x b K hb hb' d hd => by
  unfold unproxy; rw [h.npK x b K hb hb' d hd]

theorem hnpR (h : FrontW S C D s s') : ∀ c e R, HoonMap.get s.soft c = some e →
    HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
    ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, unproxy s'.g.cond ρ = ρ := fun c e R he he' y hy ρ hρ => by
  unfold unproxy; rw [h.npR c e R he he' y hy ρ hρ]

/-- A register below `re-gen` of the state before is read through the same proxy behind. -/
theorem old (h : FrontW S C D s s') {x : Nat} (hx : x < s.g.re) : unproxy s'.g.cond x = unproxy s.g.cond x :=
  unproxy_congr (h.cond_old x hx)

/-- **(REQ-NP) across a gate** (track V, run six, 2026-12-24; the binder `hRq` of `VwG.ofFront`): the old
records keep their needs, whose registers are below `re-gen` and keep their proxies (`cond_old`); the need of a
new record names no proxy (`npR`). -/
theorem reqNP (h : FrontW S C D s s') (hok : StOK s) : ReqNP s → ReqNP s' := fun h0 =>
  h0.frame (fun c e he q hq => (hok.soft.req c e he q hq).2) h.cond_old (fun c e' q he' hq => by
    cases hc : HoonMap.get s.soft c with
    | none => rw [h.soft_new c hc] at he'; cases he'
    | some e =>
      obtain ⟨R, hR, _, _⟩ := h.fv.req c e hc
      rw [hR] at he'
      have ee := Option.some.inj he'
      subst ee
      have hq' : q ∈ R ++ e.req := hq
      rcases List.mem_append.1 hq' with hqR | hqo
      · exact Or.inr (h.npR c e R hc hR q hqR)
      · exact Or.inl ⟨e, rfl, hqo⟩)

theorem congr (h : FrontW S C D s s') (hC : ∀ x ρ, C' x ρ ↔ C x ρ) (hD : ∀ c ρ, D' c ρ ↔ D c ρ) :
    FrontW S C' D' s s' :=
  ⟨h.fv.mono (fun x ρ => (hC x ρ).1) (fun c ρ => (hD c ρ).1),
    h.fa.mono (fun x ρ => (hC x ρ).2) (fun c ρ => (hD c ρ).2), h.re_le, h.cond_old, h.regs, h.npK, h.rreg, h.npR,
    h.soft_new⟩

/-- More sources. -/
theorem monoS (h : FrontW S C D s s') (hS : ∀ ρ, S ρ → S' ρ) : FrontW S' C D s s' :=
  ⟨⟨fun x b hb => by
      obtain ⟨K, h1, h2, h3⟩ := h.fv.blk x b hb
      exact ⟨K, h1, h2.mono hS, fun ρ hρ => (h3 ρ hρ).imp (hS ρ) id⟩,
    h.fv.new,
    fun o e he => by
      obtain ⟨R, h1, h2, h3⟩ := h.fv.req o e he
      exact ⟨R, h1, fun y hy => (h2 y hy).imp (hS _) id, fun ρ hρ => (h3 ρ hρ).imp (hS ρ) id⟩⟩,
    h.fa, h.re_le, h.cond_old, h.regs, h.npK, h.rreg, h.npR, h.soft_new⟩

/-- A step that puts nothing: the blocks, the calls and the proxies are the same. -/
theorem same (S : Nat → Prop) {s s' : GenSf TM} (hb : s'.g.blocks = s.g.blocks) (hs : s'.soft = s.soft)
    (hc : s'.g.cond = s.g.cond) (hre : s.g.re ≤ s'.g.re) :
    FrontW S (fun _ _ => False) (fun _ _ => False) s s' := by
  have nK : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ → K = [] := fun x b K h0 h1 => by
    rw [hb] at h1
    exact front_inj h1 (show HoonMap.get s.g.blocks x = some ⟨b.par, [] ++ b.body, b.fin⟩ from h0)
  have nR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → R = [] := fun c e R h0 h1 => by
    rw [hs] at h1
    exact recs_inj h1 (show HoonMap.get s.soft c = some { e with req := [] ++ e.req } from h0)
  refine ⟨⟨fun x b h0 => ⟨[], by rw [hb, h0]; rfl, RdOps.nil S, fun ρ h => h.elim⟩,
      fun x hx => by rw [hb]; exact hx,
      fun o e he => ⟨[], by rw [hs, he]; rfl, fun y hy => absurd hy (by simp), fun ρ h => h.elim⟩⟩,
    ⟨fun x b K h0 h1 d hd => ?_, fun c e R h0 h1 y hy => ?_⟩, hre, fun k _ => by rw [hc],
    fun x b K h0 h1 p hp => ?_, fun x b K h0 h1 d hd => ?_, fun c e R h0 h1 y hy => ?_,
    fun c e R h0 h1 y hy => ?_, fun c h => by rw [hs]; exact h⟩
  · rw [nK x b K h0 h1] at hd; exact absurd hd (by simp)
  · rw [nR c e R h0 h1] at hy; exact absurd hy (by simp)
  · rw [nK x b K h0 h1] at hp; exact absurd hp (by simp)
  · rw [nK x b K h0 h1] at hd; exact absurd hd (by simp)
  · rw [nR c e R h0 h1] at hy; exact absurd hy (by simp)
  · rw [nR c e R h0 h1] at hy; exact absurd hy (by simp)

/-- **A step that files records and puts no op**: the records `R c` at each call `c`, newest first; their
sources are of `S`, they cover `D`, and `C` holds only of registers of `S` at a block. -/
theorem ofRecs {s s' : GenSf TM} (R : Nat → List (Nat × Need × Nat × Nat))
    (hb : s'.g.blocks = s.g.blocks)
    (hs : ∀ c, HoonMap.get s'.soft c = (HoonMap.get s.soft c).map fun e => { e with req := R c ++ e.req })
    (hre : s.g.re ≤ s'.g.re) (hco : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hsrc : ∀ c, ∀ y ∈ R c, S (unproxy s'.g.cond y.1))
    (hC : ∀ x b ρ, HoonMap.get s.g.blocks x = some b → C x ρ → S ρ)
    (hD : ∀ c ρ, D c ρ → S ρ ∨ ∃ y ∈ R c, ρ ∈ flattenNeed y.2.1)
    (hat : ∀ c, ∀ y ∈ R c, ∀ ρ ∈ flattenNeed y.2.1, s.g.re ≤ ρ ∨ D c ρ)
    (hrr : ∀ c, ∀ y ∈ R c, y.1 < s'.g.re ∧ ∀ ρ ∈ flattenNeed y.2.1, ρ < s'.g.re)
    (hnp : ∀ c, ∀ y ∈ R c, ∀ ρ ∈ flattenNeed y.2.1, HoonMap.get s'.g.cond ρ = none) :
    FrontW S C D s s' := by
  have nK : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ → K = [] := fun x b K h0 h1 => by
    rw [hb] at h1
    exact front_inj h1 (show HoonMap.get s.g.blocks x = some ⟨b.par, [] ++ b.body, b.fin⟩ from h0)
  have nR : ∀ c e R', HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R' ++ e.req } → R' = R c := fun c e R' h0 h1 =>
    recs_inj h1 (by rw [hs, h0]; rfl)
  refine ⟨⟨fun x b h0 => ⟨[], by rw [hb, h0]; rfl, RdOps.nil S, fun ρ h => Or.inl (hC x b ρ h0 h)⟩,
      fun x hx => by rw [hb]; exact hx,
      fun o e he => ⟨R o, by rw [hs, he]; rfl, fun y hy => Or.inl (hsrc o y hy), fun ρ h => hD o ρ h⟩⟩,
    ⟨fun x b K h0 h1 d hd => ?_, fun c e R' h0 h1 y hy => ?_⟩, hre, hco,
    fun x b K h0 h1 p hp => ?_, fun x b K h0 h1 d hd => ?_, fun c e R' h0 h1 y hy => ?_,
    fun c e R' h0 h1 y hy => ?_, fun c h => by rw [hs, h]; rfl⟩
  · rw [nK x b K h0 h1] at hd; exact absurd hd (by simp)
  · rw [nR c e R' h0 h1] at hy; exact hat c y hy
  · rw [nK x b K h0 h1] at hp; exact absurd hp (by simp)
  · rw [nK x b K h0 h1] at hd; exact absurd hd (by simp)
  · rw [nR c e R' h0 h1] at hy; exact hrr c y hy
  · rw [nR c e R' h0 h1] at hy; exact hnp c y hy

/-- **Two steps one after the other**: the fronts and the records of the second step go in front of those of
the first; no side hypothesis. -/
theorem append {C1 D1 C2 D2 : Nat → Nat → Prop} {s s1 s2 : GenSf TM}
    (h1 : FrontW S C1 D1 s s1) (h2 : FrontW S C2 D2 s1 s2) :
    FrontW S (fun x ρ => C1 x ρ ∨ C2 x ρ) (fun c ρ => D1 c ρ ∨ D2 c ρ) s s2 := by
  have old2 : ∀ x, x < s1.g.re → unproxy s2.g.cond x = unproxy s1.g.cond x :=
    fun x hx => unproxy_congr (h2.cond_old x hx)
  have decB : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s2.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∃ K1 K2, K = K2 ++ K1 ∧ HoonMap.get s1.g.blocks x = some ⟨b.par, K1 ++ b.body, b.fin⟩ ∧
        HoonMap.get s2.g.blocks x = some ⟨b.par, K2 ++ (K1 ++ b.body), b.fin⟩ := by
    intro x b K hb hb2
    obtain ⟨K1, e1, _, _⟩ := h1.fv.blk x b hb
    obtain ⟨K2, e2, _, _⟩ := h2.fv.blk x _ e1
    have e2' : HoonMap.get s2.g.blocks x = some ⟨b.par, (K2 ++ K1) ++ b.body, b.fin⟩ := by
      rw [List.append_assoc]; exact e2
    exact ⟨K1, K2, front_inj hb2 e2', e1, e2⟩
  have decR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s2.soft c = some { e with req := R ++ e.req } →
      ∃ R1 R2, R = R2 ++ R1 ∧ HoonMap.get s1.soft c = some { e with req := R1 ++ e.req } ∧
        HoonMap.get s2.soft c = some { e with req := R2 ++ (R1 ++ e.req) } := by
    intro c e R he he2
    obtain ⟨R1, q1, _, _⟩ := h1.fv.req c e he
    obtain ⟨R2, q2, _, _⟩ := h2.fv.req c _ q1
    have q2' : HoonMap.get s2.soft c = some { e with req := (R2 ++ R1) ++ e.req } := by
      rw [List.append_assoc]; exact q2
    exact ⟨R1, R2, recs_inj he2 q2', q1, q2⟩
  refine ⟨⟨fun x b hb => ?_, fun x hx => h2.fv.new x (h1.fv.new x hx), fun c e he => ?_⟩,
    ⟨fun x b K hb hb2 d hd => ?_, fun c e R he he2 y hy ρ hρ => ?_⟩,
    Nat.le_trans h1.re_le h2.re_le,
    fun k hk => by rw [h2.cond_old k (Nat.lt_of_lt_of_le hk h1.re_le), h1.cond_old k hk],
    fun x b K hb hb2 p hp r hr => ?_, fun x b K hb hb2 d hd => ?_,
    fun c e R he he2 y hy => ?_, fun c e R he he2 y hy ρ hρ => ?_,
    fun c hc => h2.soft_new c (h1.soft_new c hc)⟩
  · obtain ⟨K1, e1, rd1, cv1⟩ := h1.fv.blk x b hb
    obtain ⟨K2, e2, rd2, cv2⟩ := h2.fv.blk x _ e1
    have hK1 : K1.map (renPole (unproxy s2.g.cond)) = K1.map (renPole (unproxy s1.g.cond)) :=
      List.map_congr_left fun p hp =>
        RunSpec.renPole_congr _ _ p fun r hr => old2 r (h1.regs x b K1 hb e1 p hp r hr)
    refine ⟨K2 ++ K1, by rw [List.append_assoc]; exact e2, ?_, fun ρ hρ => ?_⟩
    · rw [List.map_append]
      exact RdOps.append rd2 (by rw [hK1]; exact rd1.mono fun ρ hρ => Or.inl hρ)
    · rw [List.filterMap_append]
      rcases hρ with hρ | hρ
      · exact (cv1 ρ hρ).imp id (fun h' => List.mem_append_right _ h')
      · exact (cv2 ρ hρ).imp id (fun h' => List.mem_append_left _ h')
  · obtain ⟨R1, q1, sr1, cv1⟩ := h1.fv.req c e he
    obtain ⟨R2, q2, sr2, cv2⟩ := h2.fv.req c _ q1
    refine ⟨R2 ++ R1, by rw [List.append_assoc]; exact q2, fun y hy => ?_, fun ρ hρ => ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · rcases sr2 y hy with h' | ⟨b1, K, hb1, hb2, hyK⟩
        · exact Or.inl h'
        · have hb1' : HoonMap.get s1.g.blocks e.head = some b1 := hb1
          have hb2' : HoonMap.get s2.g.blocks e.head = some ⟨b1.par, K ++ b1.body, b1.fin⟩ := hb2
          rcases hb0 : HoonMap.get s.g.blocks e.head with _ | b
          · rw [h1.fv.new _ hb0] at hb1'; cases hb1'
          · obtain ⟨K1, e1, _, _⟩ := h1.fv.blk _ b hb0
            rw [e1] at hb1'
            cases hb1'
            refine Or.inr ⟨b, K ++ K1, rfl, ?_, ?_⟩
            · rw [List.append_assoc]; exact hb2'
            · rw [List.filterMap_append]; exact List.mem_append_left _ hyK
      · rcases sr1 y hy with h' | ⟨b, K, hb0, hb1, hyK⟩
        · exact Or.inl (by rw [old2 _ (h1.rreg c e R1 he q1 y hy).1]; exact h')
        · obtain ⟨K2, e2, _, _⟩ := h2.fv.blk _ _ hb1
          refine Or.inr ⟨b, K2 ++ K, hb0, ?_, ?_⟩
          · rw [List.append_assoc]; exact e2
          · rw [List.filterMap_append]; exact List.mem_append_right _ hyK
    · rcases hρ with hρ | hρ
      · exact (cv1 ρ hρ).imp id (fun ⟨y, hy, h'⟩ => ⟨y, List.mem_append_right _ hy, h'⟩)
      · exact (cv2 ρ hρ).imp id (fun ⟨y, hy, h'⟩ => ⟨y, List.mem_append_left _ hy, h'⟩)
  · obtain ⟨K1, K2, rfl, e1, e2⟩ := decB x b K hb hb2
    rw [List.filterMap_append] at hd
    rcases List.mem_append.1 hd with hd | hd
    · rcases h2.fa.blk x _ K2 e1 e2 d hd with h' | h'
      · exact Or.inl (Nat.le_trans h1.re_le h')
      · exact Or.inr (Or.inr h')
    · exact (h1.fa.blk x b K1 hb e1 d hd).imp id Or.inl
  · obtain ⟨R1, R2, rfl, q1, q2⟩ := decR c e R he he2
    rcases List.mem_append.1 hy with hy | hy
    · rcases h2.fa.req c _ R2 q1 q2 y hy ρ hρ with h' | h'
      · exact Or.inl (Nat.le_trans h1.re_le h')
      · exact Or.inr (Or.inr h')
    · exact (h1.fa.req c e R1 he q1 y hy ρ hρ).imp id Or.inl
  · obtain ⟨K1, K2, rfl, e1, e2⟩ := decB x b K hb hb2
    rcases List.mem_append.1 hp with hp | hp
    · exact h2.regs x _ K2 e1 e2 p hp r hr
    · exact Nat.lt_of_lt_of_le (h1.regs x b K1 hb e1 p hp r hr) h2.re_le
  · obtain ⟨K1, K2, rfl, e1, e2⟩ := decB x b K hb hb2
    rw [List.filterMap_append] at hd
    rcases List.mem_append.1 hd with hd | hd
    · exact h2.npK x _ K2 e1 e2 d hd
    · obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
      rw [h2.cond_old d (h1.regs x b K1 hb e1 p hp d (RunSpec.aliasDst_mem hpd))]
      exact h1.npK x b K1 hb e1 d hd
  · obtain ⟨R1, R2, rfl, q1, q2⟩ := decR c e R he he2
    rcases List.mem_append.1 hy with hy | hy
    · exact h2.rreg c _ R2 q1 q2 y hy
    · obtain ⟨a, b⟩ := h1.rreg c e R1 he q1 y hy
      exact ⟨Nat.lt_of_lt_of_le a h2.re_le, fun ρ hρ => Nat.lt_of_lt_of_le (b ρ hρ) h2.re_le⟩
  · obtain ⟨R1, R2, rfl, q1, q2⟩ := decR c e R he he2
    rcases List.mem_append.1 hy with hy | hy
    · exact h2.npR c _ R2 q1 q2 y hy ρ hρ
    · rw [h2.cond_old ρ ((h1.rreg c e R1 he q1 y hy).2 ρ hρ)]
      exact h1.npR c e R1 he q1 y hy ρ hρ

/-- **From a walk over requests at blocks** (`Wk`): the walk gives everything but (READ) / (COVER) and
(DEFS-AT), which are the twins'. -/
theorem ofWk {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {g g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (so : TM SoftCall) (sp : TM SoftPart) (w : Wk N P Q g g' L K)
    (fv : FrontV S C (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩)
    (fa : FrontAt C (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩) :
    FrontW S C (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
  have eK : ∀ x b K', HoonMap.get g.blocks x = some b →
      HoonMap.get g'.blocks x = some ⟨b.par, K' ++ b.body, b.fin⟩ → K' = K x := fun x b K' h0 h1 => by
    have hp : HoonMap.get g'.blocks x = some ⟨b.par, K x ++ b.body, b.fin⟩ := by
      have := w.prep.blocks x
      rw [h0] at this
      exact this
    exact front_inj h1 hp
  have nR : ∀ c e R, HoonMap.get so c = some e →
      HoonMap.get so c = some { e with req := R ++ e.req } → R = [] := fun c e R h0 h1 =>
    recs_inj h1 (show HoonMap.get so c = some { e with req := [] ++ e.req } from h0)
  refine ⟨fv, fa, w.re_le, w.cond_old, fun x b K' h0 h1 p hp r hr => ?_, fun x b K' h0 h1 d hd => ?_,
    fun c e R h0 h1 y hy => ?_, fun c e R h0 h1 y hy => ?_, fun c h => h⟩
  · rw [eK x b K' h0 h1] at hp
    exact w.regs x p hp r hr
  · rw [eK x b K' h0 h1] at hd
    obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
    exact (w.dfs x p hp d hpd).1
  · rw [nR c e R h0 h1] at hy; exact absurd hy (by simp)
  · rw [nR c e R h0 h1] at hy; exact absurd hy (by simp)

end FrontW

/-! ## 6b. Beside `FrontW`: the sources of the new records, and the registers handed back -/

/-- **The source of every new record**, read through the proxies behind, is of `T`. -/
def FrontSrc (T : Nat → Prop) (s s' : GenSf TM) : Prop :=
  ∀ c e R, HoonMap.get s.soft c = some e → HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
    ∀ y ∈ R, T (unproxy s'.g.cond y.1)

theorem FrontSrc.same (T : Nat → Prop) {s s' : GenSf TM} (hs : s'.soft = s.soft) : FrontSrc T s s' :=
  fun c e R h0 h1 y hy => by
    rw [hs] at h1
    have e0 : R = [] := recs_inj h1 (show HoonMap.get s.soft c = some { e with req := [] ++ e.req } from h0)
    rw [e0] at hy; exact absurd hy (by simp)

theorem FrontSrc.mono {T T' : Nat → Prop} {s s' : GenSf TM} (h : FrontSrc T s s') (hT : ∀ x, T x → T' x) :
    FrontSrc T' s s' := fun c e R h0 h1 y hy => hT _ (h c e R h0 h1 y hy)

theorem FrontSrc.ofRecs {T : Nat → Prop} {s s' : GenSf TM} (R : Nat → List (Nat × Need × Nat × Nat))
    (hs : ∀ c, HoonMap.get s'.soft c = (HoonMap.get s.soft c).map fun e => { e with req := R c ++ e.req })
    (hsrc : ∀ c, ∀ y ∈ R c, T (unproxy s'.g.cond y.1)) : FrontSrc T s s' := fun c e R' h0 h1 y hy => by
  have e0 : R' = R c := recs_inj h1 (by rw [hs, h0]; rfl)
  rw [e0] at hy; exact hsrc c y hy

/-- Two steps one after the other: the records of the first keep their sources (they are below `re-gen` of the
state between, so their proxies are kept). -/
theorem FrontSrc.append {T S : Nat → Prop} {C1 D1 C2 D2 : Nat → Nat → Prop} {s s1 s2 : GenSf TM}
    (h1 : FrontW S C1 D1 s s1) (h2 : FrontW S C2 D2 s1 s2)
    (a1 : FrontSrc T s s1) (a2 : FrontSrc T s1 s2) : FrontSrc T s s2 := fun c e R he he2 y hy => by
  obtain ⟨R1, q1, _, _⟩ := h1.fv.req c e he
  obtain ⟨R2, q2, _, _⟩ := h2.fv.req c _ q1
  have q2' : HoonMap.get s2.soft c = some { e with req := (R2 ++ R1) ++ e.req } := by
    rw [List.append_assoc]; exact q2
  have eR : R = R2 ++ R1 := recs_inj he2 q2'
  rw [eR] at hy
  rcases List.mem_append.1 hy with h | h
  · exact a2 c _ R2 q1 q2 y h
  · have hlt : y.1 < s1.g.re := (h1.rreg c e R1 he q1 y h).1
    rw [unproxy_congr (h2.cond_old y.1 hlt)]
    exact a1 c e R1 he q1 y h

/-- **What the consumer asks of the registers `sr` handed back, beside `FrontW`** (`hnd`, `hndR` of
`VwG.ofFront`, and for its `hmede`): no front and no need of a new record defines a register of `sr`, and the
source of every new record is of `sr`. -/
structure FrontK (sr : List Nat) (s s' : GenSf TM) : Prop where
  nd : ∀ x b K, HoonMap.get s.g.blocks x = some b →
    HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ → ∀ d ∈ K.filterMap aliasDst, d ∉ sr
  ndR : ∀ c e R, HoonMap.get s.soft c = some e →
    HoonMap.get s'.soft c = some { e with req := R ++ e.req } → ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, ρ ∉ sr
  src : ∀ c e R, HoonMap.get s.soft c = some e →
    HoonMap.get s'.soft c = some { e with req := R ++ e.req } → ∀ y ∈ R, unproxy s'.g.cond y.1 ∈ sr

/-- From (DEFS-AT) of a step that starts ABOVE the registers of `sr`, whose requests name none of them. -/
theorem FrontK.ofAt {sr : List Nat} {C D : Nat → Nat → Prop} {s s' : GenSf TM} (fa : FrontAt C D s s')
    (fs : FrontSrc (· ∈ sr) s s') (hlt : ∀ r ∈ sr, r < s.g.re) (hC : ∀ x ρ, C x ρ → ρ ∉ sr)
    (hD : ∀ c ρ, D c ρ → ρ ∉ sr) : FrontK sr s s' :=
  ⟨fun x b K hb hb' d hd hm => (fa.blk x b K hb hb' d hd).elim
      (fun h => by have := hlt d hm; omega) (fun h => hC x d h hm),
    fun c e R he he' y hy ρ hρ hm => (fa.req c e R he he' y hy ρ hρ).elim
      (fun h => by have := hlt ρ hm; omega) (fun h => hD c ρ h hm),
    fs⟩

/-- From a state with the same blocks and calls (`re-gen` set back). -/
theorem FrontK.base {sr : List Nat} {s s1 s' : GenSf TM} (h : FrontK sr s1 s') (hb : s1.g.blocks = s.g.blocks)
    (hs : s1.soft = s.soft) : FrontK sr s s' :=
  ⟨fun x b K h0 => h.nd x b K (by rw [hb]; exact h0), fun c e R h0 => h.ndR c e R (by rw [hs]; exact h0),
    fun c e R h0 => h.src c e R (by rw [hs]; exact h0)⟩

/-! ## 7. The walk -/

/-- The registers of the request of one entry, at its block. -/
abbrev FrC (o : Nat) (sur : Sure LS) : Nat → Nat → Prop := fun x ρ => x = o ∧ ρ ∈ flattenNeed sur.ned

/-- The registers of the requests of the entries, block by block (the consumer's text). -/
abbrev FrCs (es : List (LazyEnt LS)) : Nat → Nat → Prop :=
  fun x ρ => ∃ e ∈ es, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned

/-- The registers of the request of one entry at a soft label, at the call of the label. -/
abbrev FrD (sofp : TM SoftPart) (o : Nat) (sur : Sure LS) : Nat → Nat → Prop :=
  fun c ρ => ∃ p, HoonMap.get sofp o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed sur.ned

/-- The registers of the requests of the entries at soft labels, call by call (the consumer's text). -/
abbrev FrDs (sofp : TM SoftPart) (es : List (LazyEnt LS)) : Nat → Nat → Prop :=
  fun c ρ => ∃ e ∈ es, ∃ p, HoonMap.get sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned

/-- The registers of the requests of a need at the target `o`: its sure part there, every entry at its block
(the consumer's text). -/
abbrev FrCL (o : Nat) (l : Lazy LS) : Nat → Nat → Prop :=
  fun x ρ => (x = o ∧ ρ ∈ flattenNeed l.sure.ned) ∨ ∃ e ∈ l.ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned

theorem FrCs_cons (e : LazyEnt LS) (rest : List (LazyEnt LS)) (x ρ : Nat) :
    FrCs (e :: rest) x ρ ↔ FrC e.o e.sure x ρ ∨ FrCs rest x ρ := by
  constructor
  · rintro ⟨e', he', hx, hρ⟩
    rcases List.mem_cons.1 he' with h' | he'
    · subst h'; exact Or.inl ⟨hx.symm, hρ⟩
    · exact Or.inr ⟨e', he', hx, hρ⟩
  · rintro (⟨hx, hρ⟩ | ⟨e', he', hx, hρ⟩)
    · exact ⟨e, List.mem_cons_self, hx.symm, hρ⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', hx, hρ⟩

theorem FrCL_iff (o : Nat) (l : Lazy LS) (x ρ : Nat) :
    FrCL o l x ρ ↔ FrCs (⟨o, [], l.sure⟩ :: l.ents) x ρ :=
  (FrCs_cons ⟨o, [], l.sure⟩ l.ents x ρ).symm

theorem bindS_someW {α β : Type} {x : CMS TM α} {f : α → CMS TM β} {s : GenSf TM} {r : β × GenSf TM}
    (h : (x >>= f) s = some r) : ∃ a s', x s = some (a, s') ∧ f a s' = some r := by
  have h' : (x s).bind (fun p => f p.1 p.2) = some r := h
  cases hx : x s with
  | none => rw [hx] at h'; cases h'
  | some p => rw [hx] at h'; exact ⟨p.1, p.2, rfl, h'⟩

/-- **The `roll` of `+walk-lazy` over entries at blocks**, with a gate that leaves `FrontW` at one entry and keeps
an invariant `I` of the entries still to walk. -/
theorem walkEnts_fw {S : Nat → Prop} {f : Nat → Sure LS → CM TM Unit} (so : TM SoftCall) (sp : TM SoftPart)
    (I : List (LazyEnt LS) → Gen TM → Prop)
    (step : ∀ e rest g g1, I (e :: rest) g → f e.o e.sure g = some ((), g1) →
      I rest g1 ∧ FrontW S (FrC e.o e.sure) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g1, so, sp⟩) :
    ∀ (es : List (LazyEnt LS)) (g g' : Gen TM), walkEnts f es g = some ((), g') → I es g →
      I [] g' ∧ FrontW S (FrCs es) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩
  | [], g, g', h, hI => by
    simp only [walkEnts] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact ⟨hI, (FrontW.same S rfl rfl rfl (Nat.le_refl _)).congr
      (fun x ρ => ⟨fun ⟨e, he, _⟩ => absurd he (by simp), False.elim⟩) (fun c ρ => Iff.rfl)⟩
  | e :: rest, g, g', h, hI => by
    simp only [walkEnts] at h
    obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
    obtain ⟨hI1, fw1⟩ := step e rest g g1 hI h1
    obtain ⟨hI', fw2⟩ := walkEnts_fw so sp I step rest g1 g' h2 hI1
    exact ⟨hI', (fw1.append fw2).congr (FrCs_cons e rest) (fun c ρ => ⟨False.elim, fun h' => h'.elim id id⟩)⟩

/-- **The `roll` of `+walk-lazy` over entries at blocks or at soft labels**, no two entries at one label: the
step retires at most the label of its entry. -/
theorem walkEntsS_fw {S T : Nat → Prop} {f : Nat → Sure LS → CMS TM Unit}
    (I : List (LazyEnt LS) → GenSf TM → Prop)
    (step : ∀ e rest s s1, I (e :: rest) s → f e.o e.sure s = some ((), s1) →
      I rest s1 ∧ FrontW S (FrC e.o e.sure) (FrD s.sofp e.o e.sure) s s1 ∧ FrontSrc T s s1 ∧
        ∀ l, l ≠ e.o → HoonMap.get s1.sofp l = HoonMap.get s.sofp l) :
    ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM), walkEntsS f es s = some ((), s') → I es s →
      (es.map (·.o)).Nodup → I [] s' ∧ FrontW S (FrCs es) (FrDs s.sofp es) s s' ∧ FrontSrc T s s'
  | [], s, s', h, hI, _ => by
    have h' : some ((), s) = some ((), s') := h
    cases h'
    exact ⟨hI, (FrontW.same S rfl rfl rfl (Nat.le_refl _)).congr
      (fun x ρ => ⟨fun ⟨e, he, _⟩ => absurd he (by simp), False.elim⟩)
      (fun c ρ => ⟨fun ⟨e, he, _⟩ => absurd he (by simp), False.elim⟩), FrontSrc.same T rfl⟩
  | e :: rest, s, s', h, hI, hnd => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_someW h
    obtain ⟨hI1, fw1, fs1, hsp⟩ := step e rest s s1 hI h1
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hI', fw2, fs2⟩ := walkEntsS_fw I step rest s1 s' h2 hI1 hnd.2
    have hne : ∀ e' ∈ rest, e'.o ≠ e.o := fun e' he' h' => hnd.1 (h' ▸ List.mem_map_of_mem he')
    refine ⟨hI', (fw1.append fw2).congr (FrCs_cons e rest) (fun c ρ => ?_), FrontSrc.append fw1 fw2 fs1 fs2⟩
    constructor
    · rintro ⟨e', he', p, hp, hc, hρ⟩
      rcases List.mem_cons.1 he' with h' | he'
      · subst h'; exact Or.inl ⟨p, hp, hc, hρ⟩
      · exact Or.inr ⟨e', he', p, by rw [hsp _ (hne e' he')]; exact hp, hc, hρ⟩
    · rintro (⟨p, hp, hc, hρ⟩ | ⟨e', he', p, hp, hc, hρ⟩)
      · exact ⟨e, List.mem_cons_self, p, hp, hc, hρ⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', p, by rw [← hsp _ (hne e' he')]; exact hp, hc, hρ⟩


/-! ## 8. The walk of `+mede`, entries at blocks -/

/-- **`FrontW` of the gate of `+mede` at one entry at a block**: (READ) / (COVER) from the model
(`medeGate_frontV`), the rest from the law of the gate (`mede_gate` of `RunMede.lean`).  No source. -/
theorem medeGate_fw (N : Nat) (k : Noun) {oL : Nat} {sur : Sure LS} {g g' : Gen TM} (so : TM SoftCall)
    (sp : TM SoftPart) (h : medeGate k oL sur g = some ((), g')) (hw : WalkPre N g [⟨oL, sur, k, whole⟩]) :
    FrontW (fun _ => False) (FrC oL sur) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ ∧
      ∃ K, Wk N (fun _ => True) (fun _ => False) g g' [⟨oL, sur, k, whole⟩] K := by
  obtain ⟨⟨fe, K, hΦ, w⟩, _⟩ := mede_gate N k oL sur g g' h trivial hw
  have hΦ' : fe = whole := hΦ
  subst hΦ'
  exact ⟨FrontW.ofWk so sp w (medeGate_frontV so sp h hw.drop) (FrontAt.ofWk1 w so sp), K, w⟩

/-- **`FrontW` of `+walk-lazy` with the gate of `+mede`**, entries at blocks: no source, the requests are the
sure part at `o` and the entries at their blocks, no record is filed. -/
theorem medeWalk_fw (N : Nat) (k : Noun) (o : Nat) (l : Lazy LS) (g g' : Gen TM) (so : TM SoftCall)
    (sp : TM SoftPart) (h : walkLazy (medeGate k) o l g = some ((), g'))
    (hw : WalkPre N g (about k o l whole)) :
    FrontW (fun _ => False) (FrCL o l) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
  haveI : LibAt libRow := ⟨⟩
  have h' : walkEnts (medeGate k) (⟨o, [], l.sure⟩ :: l.ents) g = some ((), g') := h
  have hw1 : WalkPre N g ((⟨o, [], l.sure⟩ :: l.ents).map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)) := hw
  obtain ⟨_, fw⟩ := walkEnts_fw (S := fun _ => False) so sp
    (fun es g => WalkPre N g (es.map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)))
    (fun e rest g g1 hI h1 => by
      have hw' : WalkPre N g ([(⟨e.o, e.sure, k, whole⟩ : Req)] ++
          rest.map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)) := hI
      obtain ⟨fw1, K, w1⟩ := medeGate_fw (libS := libRow) N k so sp h1 hw'.left
      exact ⟨hw'.next w1, fw1⟩)
    _ g g' h' hw1
  exact fw.congr (FrCL_iff o l) (fun c ρ => Iff.rfl)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.RdOps.append
#print axioms Formalization.SkaModel.Total.RdOps.map
#print axioms Formalization.SkaModel.Total.sureRequireLook_rd
#print axioms Formalization.SkaModel.Total.kernLoop_rd
#print axioms Formalization.SkaModel.Total.FrontV.ofBlocks
#print axioms Formalization.SkaModel.Total.kernGate_frontV
#print axioms Formalization.SkaModel.Total.FrontAt.ofWk1
#print axioms Formalization.SkaModel.Total.FrontW.ofRecs
#print axioms Formalization.SkaModel.Total.FrontSrc.append
#print axioms Formalization.SkaModel.Total.FrontK.ofAt
#print axioms Formalization.SkaModel.Total.FrontW.append
#print axioms Formalization.SkaModel.Total.FrontW.ofWk
#print axioms Formalization.SkaModel.Total.walkEnts_fw
#print axioms Formalization.SkaModel.Total.walkEntsS_fw
#print axioms Formalization.SkaModel.Total.medeGate_frontV
#print axioms Formalization.SkaModel.Total.medeWalk_fw

import lemmas.RunS.RunVwGate
import lemmas.RunS.RunKern
import lemmas.RunS.RunOnceOps
import lemmas.RunS.RunUse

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
* section 5: (DEFS-AT) of a walk over ONE request at a block is the walk's own (DEFS) (`FrontAt.ofWk1`), so
  **`kernGate_frontAt`** from `kern_gate`.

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

/-- A read of a renamed op is the image of a read of the op (no injectivity asked). -/
theorem aliasReads_renW (f : Nat → Nat) (op : Pole) {x : Nat} (h : x ∈ aliasReads (renPole f op)) :
    ∃ y ∈ aliasReads op, x = f y := by
  unfold Opt.aliasReads at h ⊢
  rw [aliasDst_renV, poleRegs_renPole] at h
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
        hρ.elim (fun h' => Or.inl (hS ρ h')) (fun h' => Or.inr (by rw [aliasDst_renV, h']; rfl)))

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
      (∀ ρ ∈ flattenNeed n, ρ ∈ flattenNeed n' ∨ ρ ∈ opDsts K) ∧ g' = { g with re := g'.re }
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
        exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => absurd hρ (by simp [flattenNeed]), rfl⟩
      | this r => cases h; exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl⟩
      | pair p q => cases h; exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl⟩
      | both r p q => cases h; exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl⟩
      | lax g0 r p q => cases h; exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl⟩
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
        obtain ⟨K1, hK1, r1, c1, s1⟩ := lookPath_rd axe hax (Need.this g.re) _ _ g' n' lop' h'
        refine ⟨K1 ++ laxWholeOps g.re g0 r hh t, by rw [hK1, List.append_assoc], ?_, fun ρ hρ => ?_,
          reOnly_trans rfl s1⟩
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
          obtain ⟨K, e, rK, cK, sK⟩ := lookPath_rd (mas axe) hm _ lop g g1 x lop1 hx
          have hw := wrapCons_flat (split3 n).1 x (split3 n).2.2
          refine ⟨K, e, rK.mono fun ρ hρ => ?_, fun ρ hρ => ?_, sK⟩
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
          obtain ⟨K, e, rK, cK, sK⟩ := lookPath_rd (mas axe) hm _ lop g g1 x lop1 hx
          have hw := wrapCons_flat (split3 n).1 (split3 n).2.1 x
          refine ⟨K, e, rK.mono fun ρ hρ => ?_, fun ρ hρ => ?_, sK⟩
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
      (∀ ρ ∈ flattenNeed n, ρ ∈ flattenNeed n' ∨ ρ ∈ opDsts K) ∧ g' = { g with re := g'.re }
  | [], n, lop, g, g', n', lop', h => by
    cases h
    exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl⟩
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : ∃ K, lop1 = K ++ lop ∧ RdOps (· ∈ flattenNeed n1) K ∧
        (∀ ρ ∈ flattenNeed n, ρ ∈ flattenNeed n1 ∨ ρ ∈ opDsts K) ∧ g1 = { g with re := g1.re } := by
      unfold RunSpec.lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        exact ⟨[], rfl, RdOps.nil _, fun ρ hρ => Or.inl hρ, rfl⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          exact lookPath_rd a (by omega) n lop g g1 n1 lop1 hs
    obtain ⟨K1, e1, r1, c1, s1⟩ := step
    obtain ⟨K2, e2, r2, c2, s2⟩ := lookFold_rd l n1 lop1 g1 g' n' lop' h
    refine ⟨K2 ++ K1, by rw [e2, e1, List.append_assoc], RdOps.append r2 (r1.mono fun ρ hρ => c2 ρ hρ),
      fun ρ hρ => ?_, reOnly_trans s1 s2⟩
    rcases c1 ρ hρ with h0 | h0
    · exact (c2 ρ h0).imp id (fun h' => by rw [opDsts_append]; exact List.mem_append_left _ h')
    · exact Or.inr (by rw [opDsts_append]; exact List.mem_append_right _ h0)

/-- **The ops of `+sure-require-look`**: they read registers of the need returned or their own destinations, a
register of the sure part's need is of the need returned or one of their destinations, and the state moves
`re-gen` only. -/
theorem sureRequireLook_rd {sur : Sure LS} {g g' : Gen TM} {ned' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((ned', lop), g')) :
    RdOps (· ∈ flattenNeed ned') lop ∧ (∀ ρ ∈ flattenNeed sur.ned, ρ ∈ flattenNeed ned' ∨ ρ ∈ opDsts lop) ∧
      g' = { g with re := g'.re } := by
  rw [sureRequireLook_eq] at h
  obtain ⟨K, hK, r, c, s⟩ := lookFold_rd _ _ _ g g' ned' lop h
  rw [List.append_nil] at hK
  subst hK
  exact ⟨r, c, s⟩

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
      ?_, fun ρ hρ => ?_, reOnly_trans (reOnly_trans (reOnly_trans rfl s1) rfl) s2⟩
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
    exact ⟨K, e, rd, c, reOnly_trans rfl s⟩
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
  obtain ⟨hrl, hcl, hg1⟩ := sureRequireLook_rd h1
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
    have hl := sureRequireLook_none sur g g1 lop h1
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

/-- **(DEFS-AT) of the gate of `+kern` at one entry**: a destination of the front of the block of the entry is
new or a register of the entry's need. -/
theorem kernGate_frontAt {r o oL : Nat} (v : Noun) {sur : Sure LS} {g g' : Gen TM} (so : TM SoftCall)
    (sp : TM SoftPart) (h : kernGate r o oL sur g = some ((), g'))
    (hJ : r < g.re ∧ HoonMap.get g.cond r = none) (hw : WalkPre r g [⟨oL, sur, v, whole⟩]) :
    FrontAt (fun x ρ => x = oL ∧ ρ ∈ flattenNeed sur.ned) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨⟨fe, K, _, w⟩, _⟩ :=
    kern_gate (libS := Formalization.SkaModel.Comp.libRow) r o v oL sur g g' h hJ hw
  exact FrontAt.ofWk1 w so sp

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.RdOps.append
#print axioms Formalization.SkaModel.Total.RdOps.map
#print axioms Formalization.SkaModel.Total.sureRequireLook_rd
#print axioms Formalization.SkaModel.Total.kernLoop_rd
#print axioms Formalization.SkaModel.Total.FrontV.ofBlocks
#print axioms Formalization.SkaModel.Total.kernGate_frontV
#print axioms Formalization.SkaModel.Total.FrontAt.ofWk1
#print axioms Formalization.SkaModel.Total.kernGate_frontAt

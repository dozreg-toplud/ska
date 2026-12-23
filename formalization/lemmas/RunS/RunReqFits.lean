import lemmas.RunS.RunSoftRet
import lemmas.RunS.RunFitsHalf
import lemmas.RunS.RunEntStep
import lemmas.RunS.RunMedeSoft
import lemmas.RunS.RunKernSoft
import lemmas.RunS.RunMedeWalk
import lemmas.RunS.RunNext

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (FITS) of a request from the three clauses of an entry (track RN1, run forty-three, 2026-12-23)

`+soft-fits` (Hoon line 5684, `softFits` of `lemmas/Run/Model/Ska/SccLoopSoftTry.lean`) is what `+soft-emit`
asserts of every recorded request of an open call (`RetPre.fits` of `RunSoftRet.lean`; the field `fits` of the
finish track's `RetGap`): every register of the callee's need that the need of the request holds is at the
place the request says, below the prefix, where the node has it.

Here: **a need that meets the three clauses of an entry at a soft label against the callee's need** (`EntR` of
`RunEntDef.lean`: (ENT-SHAPE), (ENT-REG), (ENT-PATH) with (ENT-OFF)), holds no `%lax`, names no register twice
**fits** (`entR_softFits`), against a callee's need that holds no `%lax` and
names no register twice.  A pure fact of needs and axes; no state.

Parts: `axesOf`, the list that `+soft-axes` puts in front (`softAxes_eq`), and its lookups
(`axesOf_lookup_none`, `axesOf_lookup_mem`); `softFits_free` (a need with no register of the callee's fits
anywhere); `softFits_same` (the part of the callee's need at the node fits at the prefix); `softFits_at` (the
walk of `ShapeAt` to the node); `softFits_path` (the walk along the prefix).

Executed first: harness H57 and later, row `s7Fits1` (H82: 553,821 requests, 0 false). -/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. The list of `+soft-axes` -/

/-- The places of the registers of a need from the axis `a`, in the order in which `+soft-axes` puts them in
front of its map (the last put first). -/
def axesOf : Need → Nat → List (Nat × Nat)
  | Need.none, _ => []
  | Need.lax _ _ _ _, _ => []
  | Need.this r, a => [(r, a)]
  | Need.pair h t, a => axesOf t (Hoon.pegF a 3) ++ axesOf h (Hoon.pegF a 2)
  | Need.both r h t, a => axesOf t (Hoon.pegF a 3) ++ (axesOf h (Hoon.pegF a 2) ++ [(r, a)])

/-- `+soft-axes` of a need with no `%lax` puts `axesOf` in front. -/
theorem softAxes_eq : ∀ (ned : Need) (axe : Nat) (m : List (Nat × Nat)), noLax ned = true →
    softAxes ned axe m = some (axesOf ned axe ++ m)
  | Need.none, _, m, _ => rfl
  | Need.this _, _, _, _ => rfl
  | Need.pair h t, axe, m, hn => by
    simp only [noLax, Bool.and_eq_true] at hn
    simp only [softAxes, softAxes_eq h _ m hn.1, Option.bind_some, softAxes_eq t _ _ hn.2, axesOf,
      List.append_assoc]
  | Need.both r h t, axe, m, hn => by
    simp only [noLax, Bool.and_eq_true] at hn
    simp only [softAxes, softAxes_eq h _ _ hn.1, Option.bind_some, softAxes_eq t _ _ hn.2, axesOf,
      List.append_assoc, List.cons_append, List.nil_append]
  | Need.lax _ _ _ _, _, _, hn => by simp [noLax] at hn

theorem lookup_cons_ne' {k a b : Nat} {l : List (Nat × Nat)} (h : k ≠ a) :
    ((a, b) :: l).lookup k = l.lookup k := by
  have hb : (k == a) = false := by simpa using h
  simp [List.lookup, hb]

theorem lookup_cons_eq' {a b : Nat} {l : List (Nat × Nat)} : ((a, b) :: l).lookup a = some b := by
  simp [List.lookup]

/-- A key of `axesOf` is a register of the need. -/
theorem axesOf_key : ∀ (ned : Need) (a : Nat) (p : Nat × Nat), p ∈ axesOf ned a → p.1 ∈ flattenNeed ned
  | Need.none, _, _, h => by simp [axesOf] at h
  | Need.lax _ _ _ _, _, _, h => by simp [axesOf] at h
  | Need.this r, a, p, h => by
    simp [axesOf] at h
    subst h
    simp [flattenNeed]
  | Need.pair h t, a, p, hm => by
    simp only [axesOf, List.mem_append] at hm
    simp only [flattenNeed, List.mem_append]
    rcases hm with hm | hm
    · exact Or.inr (axesOf_key t _ p hm)
    · exact Or.inl (axesOf_key h _ p hm)
  | Need.both r h t, a, p, hm => by
    simp only [axesOf, List.mem_append, List.mem_singleton] at hm
    simp only [flattenNeed, List.mem_cons, List.mem_append]
    rcases hm with hm | hm | hm
    · exact Or.inr (Or.inr (axesOf_key t _ p hm))
    · exact Or.inr (Or.inl (axesOf_key h _ p hm))
    · subst hm; exact Or.inl rfl

/-- A register that the need does not name is looked up behind `axesOf`. -/
theorem axesOf_lookup_none : ∀ (ned : Need) (a r : Nat), r ∉ flattenNeed ned → ∀ m : List (Nat × Nat),
    (axesOf ned a ++ m).lookup r = m.lookup r
  | Need.none, _, _, _, _ => rfl
  | Need.lax _ _ _ _, _, _, _, _ => rfl
  | Need.this r0, a, r, h, m => by
    have hne : r ≠ r0 := fun e => h (by simp [flattenNeed, e])
    simp only [axesOf, List.cons_append, List.nil_append]
    exact lookup_cons_ne' hne
  | Need.pair p q, a, r, h, m => by
    simp only [flattenNeed, List.mem_append, not_or] at h
    simp only [axesOf, List.append_assoc]
    rw [axesOf_lookup_none q _ r h.2, axesOf_lookup_none p _ r h.1]
  | Need.both r0 p q, a, r, h, m => by
    simp only [flattenNeed, List.mem_cons, List.mem_append, not_or] at h
    simp only [axesOf, List.append_assoc, List.cons_append, List.nil_append]
    rw [axesOf_lookup_none q _ r h.2.2, axesOf_lookup_none p _ r h.2.1]
    exact lookup_cons_ne' h.1

/-- A pair of `axesOf` of a need that names no register twice is what the lookup gives. -/
theorem axesOf_lookup_mem : ∀ (ned : Need) (a r x : Nat), (flattenNeed ned).Nodup → (r, x) ∈ axesOf ned a →
    ∀ m : List (Nat × Nat), (axesOf ned a ++ m).lookup r = some x
  | Need.none, _, _, _, _, h, _ => by simp [axesOf] at h
  | Need.lax _ _ _ _, _, _, _, _, h, _ => by simp [axesOf] at h
  | Need.this r0, a, r, x, _, h, m => by
    simp [axesOf] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [axesOf, List.cons_append, List.nil_append]
    exact lookup_cons_eq'
  | Need.pair p q, a, r, x, hd, h, m => by
    simp only [flattenNeed] at hd
    obtain ⟨d1, d2, d3⟩ := List.nodup_append.1 hd
    simp only [axesOf, List.mem_append] at h
    simp only [axesOf, List.append_assoc]
    rcases h with h | h
    · exact axesOf_lookup_mem q _ r x d2 h _
    · have hr : r ∈ flattenNeed p := axesOf_key p _ (r, x) h
      rw [axesOf_lookup_none q _ r (fun hq => d3 r hr r hq rfl)]
      exact axesOf_lookup_mem p _ r x d1 h _
  | Need.both r0 p q, a, r, x, hd, h, m => by
    simp only [flattenNeed] at hd
    obtain ⟨d0, hd'⟩ := List.nodup_cons.1 hd
    obtain ⟨d1, d2, d3⟩ := List.nodup_append.1 hd'
    simp only [axesOf, List.mem_append, List.mem_singleton] at h
    simp only [axesOf, List.append_assoc, List.cons_append, List.nil_append]
    rcases h with h | h | h
    · exact axesOf_lookup_mem q _ r x d2 h _
    · have hr : r ∈ flattenNeed p := axesOf_key p _ (r, x) h
      rw [axesOf_lookup_none q _ r (fun hq => d3 r hr r hq rfl)]
      exact axesOf_lookup_mem p _ r x d1 h _
    · have h1 : r = r0 := (Prod.mk.inj h).1
      have h2 : x = a := (Prod.mk.inj h).2
      rw [h1, h2]
      rw [axesOf_lookup_none q _ r0 (fun hq => d0 (List.mem_append_right _ hq)),
        axesOf_lookup_none p _ r0 (fun hq => d0 (List.mem_append_left _ hq))]
      exact lookup_cons_eq'

/-! ## 2. `+soft-fits` on the three kinds of parts -/

/-- **A need with no `%lax` and no register of the callee's need fits**, at every place. -/
theorem softFits_free (axs : List (Nat × Nat)) (node pre : Nat) : ∀ (e : Need) (x : Nat), noLax e = true →
    (∀ y ∈ flattenNeed e, axs.lookup y = none) → softFits axs node pre e x = some true
  | Need.none, _, _, _ => rfl
  | Need.this r, x, _, h => by
    simp only [softFits, softOk, h r (by simp [flattenNeed])]
  | Need.pair p q, x, hn, h => by
    simp only [noLax, Bool.and_eq_true] at hn
    simp only [softFits,
      softFits_free axs node pre p _ hn.1 (fun y hy => h y (by simp [flattenNeed, hy])),
      softFits_free axs node pre q _ hn.2 (fun y hy => h y (by simp [flattenNeed, hy])), andB]
  | Need.both r p q, x, hn, h => by
    simp only [noLax, Bool.and_eq_true] at hn
    simp only [softFits, softOk, h r (by simp [flattenNeed]),
      softFits_free axs node pre p _ hn.1 (fun y hy => h y (by simp [flattenNeed, hy])),
      softFits_free axs node pre q _ hn.2 (fun y hy => h y (by simp [flattenNeed, hy])), andB]
  | Need.lax _ _ _ _, _, hn, _ => by simp [noLax] at hn

/-- **The part of the callee's need at the node fits at the prefix**: the need `n` whose registers `axs` has at
the axes of `n` from the axis `z` of the node, seen at the axis `z` of the prefix. -/
theorem softFits_same (axs : List (Nat × Nat)) {node pre : Nat} (hn : node ≠ 0) (hp : 1 ≤ pre) :
    ∀ (n : Need) (z x : Nat), noLax n = true → 1 ≤ z → x = Hoon.pegF pre z →
    (∀ p ∈ axesOf n (Hoon.pegF node z), axs.lookup p.1 = some p.2) → softFits axs node pre n x = some true
  | Need.none, _, _, _, _, _, _ => rfl
  | Need.this r, z, x, _, hz, hx, h => by
    have hl : axs.lookup r = some (Hoon.pegF node z) := h (r, _) (by simp [axesOf])
    simp only [softFits, softOk_at hl hn hp hz hx]
  | Need.pair p q, z, x, hl, hz, hx, h => by
    simp only [noLax, Bool.and_eq_true] at hl
    have e2 : Hoon.pegF x 2 = Hoon.pegF pre (Hoon.pegF z 2) := by rw [hx]; exact mpeg_assoc pre hz 2 (by omega)
    have e3 : Hoon.pegF x 3 = Hoon.pegF pre (Hoon.pegF z 3) := by rw [hx]; exact mpeg_assoc pre hz 3 (by omega)
    have a2 : Hoon.pegF (Hoon.pegF node z) 2 = Hoon.pegF node (Hoon.pegF z 2) := mpeg_assoc node hz 2 (by omega)
    have a3 : Hoon.pegF (Hoon.pegF node z) 3 = Hoon.pegF node (Hoon.pegF z 3) := mpeg_assoc node hz 3 (by omega)
    have f1 := softFits_same axs hn hp p (Hoon.pegF z 2) _ hl.1 (mpeg_pos hz (by omega)) e2
      (fun y hy => h y (by simp only [axesOf, List.mem_append]; rw [a2]; exact Or.inr hy))
    have f2 := softFits_same axs hn hp q (Hoon.pegF z 3) _ hl.2 (mpeg_pos hz (by omega)) e3
      (fun y hy => h y (by simp only [axesOf, List.mem_append]; rw [a3]; exact Or.inl hy))
    simp only [softFits, f1, f2, andB]
  | Need.both r p q, z, x, hl, hz, hx, h => by
    simp only [noLax, Bool.and_eq_true] at hl
    have hr : axs.lookup r = some (Hoon.pegF node z) := h (r, _) (by simp [axesOf])
    have e2 : Hoon.pegF x 2 = Hoon.pegF pre (Hoon.pegF z 2) := by rw [hx]; exact mpeg_assoc pre hz 2 (by omega)
    have e3 : Hoon.pegF x 3 = Hoon.pegF pre (Hoon.pegF z 3) := by rw [hx]; exact mpeg_assoc pre hz 3 (by omega)
    have a2 : Hoon.pegF (Hoon.pegF node z) 2 = Hoon.pegF node (Hoon.pegF z 2) := mpeg_assoc node hz 2 (by omega)
    have a3 : Hoon.pegF (Hoon.pegF node z) 3 = Hoon.pegF node (Hoon.pegF z 3) := mpeg_assoc node hz 3 (by omega)
    have f1 := softFits_same axs hn hp p (Hoon.pegF z 2) _ hl.1 (mpeg_pos hz (by omega)) e2
      (fun y hy => h y (by simp only [axesOf, List.mem_append]; rw [a2]; exact Or.inr (Or.inl hy)))
    have f2 := softFits_same axs hn hp q (Hoon.pegF z 3) _ hl.2 (mpeg_pos hz (by omega)) e3
      (fun y hy => h y (by simp only [axesOf, List.mem_append]; rw [a3]; exact Or.inl hy))
    simp only [softFits, softOk_at hr hn hp hz hx, f1, f2, andB]
  | Need.lax _ _ _ _, _, _, hl, _, _, _ => by simp [noLax] at hl

/-- **At the node**: a need that is the part `n` of the callee's need at the node, or `n` with its top decorated
by a register that is none of the callee's, fits at the prefix. -/
theorem softFits_root (axs : List (Nat × Nat)) {node pre : Nat} (hn : node ≠ 0) (hp : 1 ≤ pre) {n e : Need}
    (hR : RootR n e) (hln : noLax n = true) (hax : ∀ p ∈ axesOf n node, axs.lookup p.1 = some p.2)
    (htop : ∀ r, (n = Need.none ∧ e = Need.this r) ∨ (∃ h t, n = Need.pair h t ∧ e = Need.both r h t) →
      axs.lookup r = none) : softFits axs node pre e pre = some true := by
  have hs : softFits axs node pre n pre = some true :=
    softFits_same axs hn hp n 1 pre hln (Nat.le_refl 1) (zpeg_one pre).symm (by rw [zpeg_one]; exact hax)
  rcases hR with rfl | ⟨rfl, r, rfl⟩ | ⟨h, t, r, rfl, rfl⟩
  · exact hs
  · simp only [softFits, softOk, htop r (Or.inl ⟨rfl, rfl⟩)]
  · have hr := htop r (Or.inr ⟨h, t, rfl, rfl⟩)
    simp only [softFits] at hs
    simp only [softFits, softOk, hr, andB]
    exact hs

/-- **The walk of `ShapeAt` to the node**: a need of the shape of the part of the callee's need at the node,
whose registers are registers of that part or none of the callee's, fits at the prefix. -/
theorem softFits_at (axs : List (Nat × Nat)) {node pre : Nat} (hn : node ≠ 0) (hp : 1 ≤ pre) {e : Need}
    (hle : noLax e = true) (hde : (flattenNeed e).Nodup) :
    ∀ (cn : Need) (a : Nat), 1 ≤ a → noLax cn = true →
    (∀ p ∈ axesOf cn a, axs.lookup p.1 = some p.2) → ShapeAt cn a node e →
    (∀ y ∈ flattenNeed e, RegAt cn a node y ∨ axs.lookup y = none) → softFits axs node pre e pre = some true
  | Need.none, a, ha, _, hax, hS, hreg => by
    rw [ShapeAt] at hS
    have hR : RootR Need.none e := by rcases hS with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    refine softFits_root axs hn hp hR rfl (fun p hp' => by simp [axesOf] at hp') (fun r hr => ?_)
    rcases hr with ⟨_, rfl⟩ | ⟨h, t, e1, _⟩
    · rcases hreg r (by simp [flattenNeed]) with h | h
      · simp [RegAt] at h
      · exact h
    · cases e1
  | Need.this r0, a, ha, _, hax, hS, hreg => by
    rw [ShapeAt] at hS
    rcases hS with ⟨e1, hR⟩ | ⟨e1, hR⟩
    · subst e1
      refine softFits_root axs hn hp hR rfl hax (fun r hr => ?_)
      rcases hr with ⟨e2, _⟩ | ⟨h, t, e2, _⟩ <;> cases e2
    · refine softFits_root axs hn hp hR rfl (fun p hp' => by simp [axesOf] at hp') (fun r hr => ?_)
      rcases hr with ⟨_, rfl⟩ | ⟨h, t, e2, _⟩
      · rcases hreg r (by simp [flattenNeed]) with h | h
        · rw [RegAt] at h; exact absurd h.1 e1
        · exact h
      · cases e2
  | Need.pair h t, a, ha, hl, hax, hS, hreg => by
    simp only [noLax, Bool.and_eq_true] at hl
    rw [ShapeAt] at hS
    rcases hS with ⟨e1, hR⟩ | ⟨e1, ⟨hu, hS'⟩ | ⟨hu, hS'⟩⟩
    · subst e1
      refine softFits_root axs hn hp hR (by simp [noLax, hl.1, hl.2]) hax (fun r hr => ?_)
      rcases hr with ⟨e2, _⟩ | ⟨h', t', e2, rfl⟩
      · cases e2
      · cases e2
        rcases hreg r (by simp [flattenNeed]) with h1 | h1
        · rw [RegAt] at h1
          rcases h1 with ⟨_, hm⟩ | ⟨hne, _⟩
          · simp only [flattenNeed] at hde hm
            exact absurd hm (List.nodup_cons.1 hde).1
          · exact absurd rfl hne
        · exact h1
    · have e2 : Hoon.pegF a 2 = 2 * a := by rw [pegF_two a ha]; omega
      refine softFits_at axs hn hp hle hde h (2 * a) (by omega) hl.1
        (fun p hp' => hax p (by simp only [axesOf, List.mem_append]; rw [e2]; exact Or.inr hp')) hS'
        (fun y hy => ?_)
      rcases hreg y hy with h1 | h1
      · rw [RegAt] at h1
        rcases h1 with ⟨e3, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨hu', _⟩⟩
        · exact absurd e3 e1
        · exact Or.inl h2
        · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu hu') (by omega)
      · exact Or.inr h1
    · have e3 : Hoon.pegF a 3 = 2 * a + 1 := pegF_three a ha
      refine softFits_at axs hn hp hle hde t (2 * a + 1) (by omega) hl.2
        (fun p hp' => hax p (by simp only [axesOf, List.mem_append]; rw [e3]; exact Or.inl hp')) hS'
        (fun y hy => ?_)
      rcases hreg y hy with h1 | h1
      · rw [RegAt] at h1
        rcases h1 with ⟨e4, _⟩ | ⟨_, ⟨hu', _⟩ | ⟨_, h2⟩⟩
        · exact absurd e4 e1
        · exact absurd (under_sib ha node (i := 1) (j := 0) (by omega) (by omega) hu hu') (by omega)
        · exact Or.inl h2
      · exact Or.inr h1
  | Need.both r0 h t, a, ha, hl, hax, hS, hreg => by
    simp only [noLax, Bool.and_eq_true] at hl
    rw [ShapeAt] at hS
    rcases hS with ⟨e1, hR⟩ | ⟨e1, ⟨hu, hS'⟩ | ⟨hu, hS'⟩⟩
    · subst e1
      refine softFits_root axs hn hp hR (by simp [noLax, hl.1, hl.2]) hax (fun r hr => ?_)
      rcases hr with ⟨e2, _⟩ | ⟨h', t', e2, _⟩ <;> cases e2
    · have e2 : Hoon.pegF a 2 = 2 * a := by rw [pegF_two a ha]; omega
      refine softFits_at axs hn hp hle hde h (2 * a) (by omega) hl.1
        (fun p hp' => hax p (by simp only [axesOf, List.mem_append]; rw [e2]; exact Or.inr (Or.inl hp'))) hS'
        (fun y hy => ?_)
      rcases hreg y hy with h1 | h1
      · rw [RegAt] at h1
        rcases h1 with ⟨e3, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨hu', _⟩⟩
        · exact absurd e3 e1
        · exact Or.inl h2
        · exact absurd (under_sib ha node (i := 0) (j := 1) (by omega) (by omega) hu hu') (by omega)
      · exact Or.inr h1
    · have e3 : Hoon.pegF a 3 = 2 * a + 1 := pegF_three a ha
      refine softFits_at axs hn hp hle hde t (2 * a + 1) (by omega) hl.2
        (fun p hp' => hax p (by simp only [axesOf, List.mem_append]; rw [e3]; exact Or.inl hp')) hS'
        (fun y hy => ?_)
      rcases hreg y hy with h1 | h1
      · rw [RegAt] at h1
        rcases h1 with ⟨e4, _⟩ | ⟨_, ⟨hu', _⟩ | ⟨_, h2⟩⟩
        · exact absurd e4 e1
        · exact absurd (under_sib ha node (i := 1) (j := 0) (by omega) (by omega) hu hu') (by omega)
        · exact Or.inl h2
      · exact Or.inr h1
  | Need.lax _ _ _ _, _, _, hl, _, _, _ => by simp [noLax] at hl

/-! ## 3. Along the prefix -/

/-- **The walk along the prefix**: at the axis `x` of the noun of the request, with the prefix `p` still to go
(`pre = (peg x p)`). -/
theorem softFits_path (axs : List (Nat × Nat)) {cn : Need} {node pre : Nat} (hn : node ≠ 0) (hp : 1 ≤ pre)
    (hlc : noLax cn = true) (hax : ∀ p ∈ axesOf cn 1, axs.lookup p.1 = some p.2)
    (hout : ∀ y, y ∉ flattenNeed cn → axs.lookup y = none) :
    ∀ (e : Need) (p x : Nat), 1 ≤ p → 1 ≤ x → pre = Hoon.pegF x p → noLax e = true → (flattenNeed e).Nodup →
    ShapeE cn node e p → PathE cn e p → (∀ y ∈ flattenNeed e, RegAt cn 1 node y ∨ y ∉ flattenNeed cn) →
    softFits axs node pre e x = some true
  | Need.none, _, _, _, _, _, _, _, _, _, _ => rfl
  | Need.this r, p, x, hp1, hx, hpe, hle, hde, hS, hP, hreg => by
    rw [PathE] at hP
    rcases hP with h1 | h1
    · subst h1
      rw [zpeg_one] at hpe
      subst hpe
      rw [ShapeE] at hS
      rcases hS with h | h | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h hn
      · omega
      · exact softFits_at axs hn hp hle hde cn 1 (Nat.le_refl 1) hlc hax h
          (fun y hy => (hreg y hy).imp id (hout y))
      · exact absurd rfl h
    · simp only [softFits, softOk, hout r h1]
  | Need.pair a b, p, x, hp1, hx, hpe, hle, hde, hS, hP, hreg => by
    rw [ShapeE] at hS
    rw [PathE] at hP
    by_cases h1 : p = 1
    · subst h1
      rw [zpeg_one] at hpe
      subst hpe
      rcases hS with h | h | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h hn
      · omega
      · exact softFits_at axs hn hp hle hde cn 1 (Nat.le_refl 1) hlc hax h
          (fun y hy => (hreg y hy).imp id (hout y))
      · exact absurd rfl h
    · have h2 : 2 ≤ p := by omega
      have hm1 : 1 ≤ mas p := by have := mas_ne_zero p h2; omega
      simp only [noLax, Bool.and_eq_true] at hle
      simp only [flattenNeed] at hde
      obtain ⟨d1, d2, _⟩ := List.nodup_append.1 hde
      have hS2 : (cap p = 2 ∧ ShapeE cn node a (mas p)) ∨ (cap p ≠ 2 ∧ ShapeE cn node b (mas p)) := by
        rcases hS with h | h | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h hn
        · omega
        · exact absurd h h1
        · exact h
      have hP2 : (cap p = 2 ∧ (∀ y ∈ flattenNeed b, y ∉ flattenNeed cn) ∧ PathE cn a (mas p)) ∨
          (cap p ≠ 2 ∧ (∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧ PathE cn b (mas p)) := by
        rcases hP with h | ⟨h, _⟩ | ⟨_, _, h⟩
        · exact absurd h h1
        · omega
        · exact h
      rcases hP2 with ⟨hc, hfree, hP'⟩ | ⟨hc, hfree, hP'⟩
      · have hS' : ShapeE cn node a (mas p) := by
          rcases hS2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd hc h
        have e0 : Hoon.pegF 2 (mas p) = p := by have := peg_capmas h2; rw [hc] at this; exact this
        have epe : pre = Hoon.pegF (Hoon.pegF x 2) (mas p) := by
          rw [mpeg_assoc x (by omega) (mas p) hm1, e0]; exact hpe
        have fa := softFits_path axs hn hp hlc hax hout a (mas p) (Hoon.pegF x 2) hm1 (mpeg_pos hx (by omega)) epe
          hle.1 d1 hS' hP' (fun y hy => hreg y (by simp [flattenNeed, hy]))
        have fb := softFits_free axs node pre b (Hoon.pegF x 3) hle.2 (fun y hy => hout y (hfree y hy))
        simp only [softFits, fa, fb, andB]
      · have hS' : ShapeE cn node b (mas p) := by
          rcases hS2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h hc
          · exact h
        have hc3 : cap p = 3 := (cap_23' p h2).resolve_left hc
        have e0 : Hoon.pegF 3 (mas p) = p := by have := peg_capmas h2; rw [hc3] at this; exact this
        have epe : pre = Hoon.pegF (Hoon.pegF x 3) (mas p) := by
          rw [mpeg_assoc x (by omega) (mas p) hm1, e0]; exact hpe
        have fb := softFits_path axs hn hp hlc hax hout b (mas p) (Hoon.pegF x 3) hm1 (mpeg_pos hx (by omega)) epe
          hle.2 d2 hS' hP' (fun y hy => hreg y (by simp [flattenNeed, hy]))
        have fa := softFits_free axs node pre a (Hoon.pegF x 2) hle.1 (fun y hy => hout y (hfree y hy))
        simp only [softFits, fa, fb, andB]
  | Need.both r a b, p, x, hp1, hx, hpe, hle, hde, hS, hP, hreg => by
    rw [PathE] at hP
    subst hP
    rw [zpeg_one] at hpe
    subst hpe
    rw [ShapeE] at hS
    rcases hS with h | h | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h hn
    · omega
    · exact softFits_at axs hn hp hle hde cn 1 (Nat.le_refl 1) hlc hax h
        (fun y hy => (hreg y hy).imp id (hout y))
    · exact absurd rfl h
  | Need.lax _ _ _ _, _, _, _, _, _, hle, _, _, _, _ => by simp [noLax] at hle

/-! ## 4. The lemma -/

/-- **(FITS) FROM THE THREE CLAUSES OF AN ENTRY**: a need `e` that meets `EntR` at the part (`node`, `pre`)
against the callee's need `cn`, holds no `%lax`, names no register twice, fits
(`+soft-fits` says yes against the axes of `cn`), when `cn` holds no `%lax` and names no register twice. -/
theorem entR_softFits {cn e : Need} {node pre : Nat} {axs : List (Nat × Nat)} (hE : EntR cn node e pre)
    (hle : noLax e = true) (hlc : noLax cn = true) (hdc : (flattenNeed cn).Nodup)
    (hde : (flattenNeed e).Nodup) (hax : softAxes cn 1 [] = some axs) :
    softFits axs node pre e 1 = some true := by
  rw [softAxes_eq cn 1 [] hlc, List.append_nil] at hax
  cases hax
  have hout : ∀ y, y ∉ flattenNeed cn → (axesOf cn 1).lookup y = none := fun y hy => by
    have := axesOf_lookup_none cn 1 y hy []
    simpa using this
  have hin : ∀ p ∈ axesOf cn 1, (axesOf cn 1).lookup p.1 = some p.2 := fun p hp' => by
    have := axesOf_lookup_mem cn 1 p.1 p.2 hdc hp' []
    simpa using this
  by_cases hn : node = 0
  · subst hn
    exact softFits_free _ _ _ e 1 hle (fun y hy => hout y (by
      rcases hE.regs y hy with h | h
      · exact absurd (RegAt.ge cn 1 0 y h) (by omega)
      · exact h))
  · by_cases hp : pre = 0
    · subst hp
      exact softFits_free _ _ _ e 1 hle (fun y hy => hout y (PathE.zero_off hE.path y hy))
    · exact softFits_path _ hn (by omega) hlc hin hout e pre 1 (by omega) (Nat.le_refl 1)
        (zpeg_left pre (by omega)).symm hle hde hE.shape hE.path hE.regs

/-! ## 5. The records of the walks

(REQ-FITS) of a state: every recorded request of every open call fits.  The two record walks (`WkS`: the gates
of `+kern` and `+collapse-lazy-atom`; `WkM`: `+mede`) keep it, from the clauses of the entries they walk (`ShQ`)
and the field `rfit`. -/

/-- `+soft-axes` returns only for a need with no `%lax`. -/
theorem softAxes_noLax : ∀ (ned : Need) (axe : Nat) (m axs : List (Nat × Nat)),
    softAxes ned axe m = some axs → noLax ned = true
  | Need.none, _, _, _, _ => rfl
  | Need.this _, _, _, _, _ => rfl
  | Need.lax _ _ _ _, _, _, _, h => by simp [softAxes] at h
  | Need.pair h t, axe, m, axs, hs => by
    simp only [softAxes] at hs
    cases h1 : softAxes h (Hoon.pegF axe 2) m with
    | none => rw [h1] at hs; cases hs
    | some m1 =>
      rw [h1] at hs
      have hs' : softAxes t (Hoon.pegF axe 3) m1 = some axs := hs
      simp [noLax, softAxes_noLax h _ _ _ h1, softAxes_noLax t _ _ _ hs']
  | Need.both r h t, axe, m, axs, hs => by
    simp only [softAxes] at hs
    cases h1 : softAxes h (Hoon.pegF axe 2) ((r, axe) :: m) with
    | none => rw [h1] at hs; cases hs
    | some m1 =>
      rw [h1] at hs
      have hs' : softAxes t (Hoon.pegF axe 3) m1 = some axs := hs
      simp [noLax, softAxes_noLax h _ _ _ h1, softAxes_noLax t _ _ _ hs']

/-- **(REQ-FITS)** of a recorded request of a call: `+soft-fits` accepts it against the axes of the callee's
need (the field `fits` of the finish track's `RetGap`, for one request). -/
def ReqFit (c : SoftCall) (x : Nat × Need × Nat × Nat) : Prop :=
  ∀ axs, softAxes c.ned 1 [] = some axs → softFits axs x.2.2.1 x.2.2.2 x.2.1 1 = some true

/-- **(REQ-FITS)**: every recorded request of every open call fits. -/
def ReqFitAll (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ x ∈ c.req, ReqFit c x

theorem regsOf_nodup_mem : ∀ {L : List Req}, (regsOf L).Nodup → ∀ q ∈ L, (flattenNeed q.sur.ned).Nodup
  | [], _, q, hq => by cases hq
  | a :: L, h, q, hq => by
    have h' : (flattenNeed a.sur.ned ++ regsOf L).Nodup := by simpa [regsOf] using h
    obtain ⟨h1, h2, _⟩ := List.nodup_append.1 h'
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h1
    · exact regsOf_nodup_mem h2 q hq

/-- The axes of the need of an open call know no register at or above `re-gen`. -/
theorem axs_new {s : GenSf TM} (hok : StOK s) {o : Nat} {c : SoftCall} (hc : HoonMap.get s.soft o = some c)
    {axs : List (Nat × Nat)} (hax : softAxes c.ned 1 [] = some axs) : ∀ r, s.g.re ≤ r → axs.lookup r = none := by
  intro r hr
  rw [softAxes_eq c.ned 1 [] (softAxes_noLax _ _ _ _ hax), List.append_nil] at hax
  cases hax
  have := axesOf_lookup_none c.ned 1 r (fun hm => by have := (hok.soft.regs o c hc).1 r hm; omega) []
  simpa using this

/-- **An entry at a soft label fits**: from its three clauses (`ShQ`), against the axes of the need of its
call. -/
theorem ShQ.fits {s : GenSf TM} {q : Req} (h : ShQ s q) (hok : StOK s) (hq : (flattenNeed q.sur.ned).Nodup)
    {p : SoftPart} (hp : HoonMap.get s.sofp q.o = some p) {c : SoftCall} (hc : HoonMap.get s.soft p.o = some c)
    {axs : List (Nat × Nat)} (hax : softAxes c.ned 1 [] = some axs) :
    softFits axs p.node p.pre q.sur.ned 1 = some true :=
  entR_softFits (h p hp c hc).1 (h p hp c hc).2 (softAxes_noLax _ _ _ _ hax) (hok.dom.shape p.o c hc).nodup hq hax

/-- **The records of a walk of the gates fit** (`+kern`, `+collapse-lazy-atom`). -/
theorem WkS.fitsNew {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hsh : ∀ q ∈ L, ShQ s q)
    (hok : StOK s) (hnd : (regsOf L).Nodup) :
    ∀ x c, HoonMap.get s.soft x = some c → ∀ q ∈ R x, ReqFit c q := fun x c hc q hq axs hax =>
  w.rfit x axs (axs_new hok hc hax) (fun q0 hq0 p hp ho =>
    (hsh q0 hq0).fits hok (regsOf_nodup_mem hnd q0 hq0) hp (by rw [ho]; exact hc) hax) q hq

/-- **A walk of the gates keeps (REQ-FITS).** -/
theorem WkS.reqFit {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hsh : ∀ q ∈ L, ShQ s q)
    (hok : StOK s) (hnd : (regsOf L).Nodup) (h0 : ReqFitAll s) : ReqFitAll s' := by
  intro x c' hc' q hq
  obtain ⟨e0, he0, rfl⟩ := w.soft_some hc'
  rcases List.mem_append.1 hq with hq | hq
  · exact w.fitsNew hsh hok hnd x e0 he0 q hq
  · exact h0 x e0 he0 q hq

/-- **The records of the walk of `+mede` fit.** -/
theorem WkM.fitsNew {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R) (hsh : ∀ q ∈ L, ShQ s q)
    (hok : StOK s) (hnd : (regsOf L).Nodup) :
    ∀ x c, HoonMap.get s.soft x = some c → ∀ q ∈ R x, ReqFit c q := fun x c hc q hq axs hax =>
  w.rfit x axs (axs_new hok hc hax) (fun q0 hq0 p hp ho =>
    (hsh q0 hq0).fits hok (regsOf_nodup_mem hnd q0 hq0) hp (by rw [ho]; exact hc) hax) q hq

/-- **The walk of `+mede` keeps (REQ-FITS).** -/
theorem WkM.reqFit {N : Nat} {s s' : GenSf TM} {L : List Req} {K : Nat → List Pole}
    {H KB : Nat → List (Nat × Noun)} {R : Nat → List Rec} (w : WkM N s s' L K H KB R) (hsh : ∀ q ∈ L, ShQ s q)
    (hok : StOK s) (hnd : (regsOf L).Nodup) (h0 : ReqFitAll s) : ReqFitAll s' := by
  intro x c' hc' q hq
  obtain ⟨e0, he0, rfl⟩ := w.soft_some hc'
  rcases List.mem_append.1 hq with hq | hq
  · exact w.fitsNew hsh hok hnd x e0 he0 q hq
  · exact h0 x e0 he0 q hq

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.softAxes_eq
#print axioms Formalization.SkaModel.RunSpec.softFits_free
#print axioms Formalization.SkaModel.RunSpec.softFits_at
#print axioms Formalization.SkaModel.RunSpec.softFits_path
#print axioms Formalization.SkaModel.RunSpec.entR_softFits
#print axioms Formalization.SkaModel.RunSpec.WkS.reqFit
#print axioms Formalization.SkaModel.RunSpec.WkM.reqFit

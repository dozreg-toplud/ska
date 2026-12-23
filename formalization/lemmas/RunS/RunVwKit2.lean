import lemmas.RunS.RunVwKit
import lemmas.RunS.RunNext

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The kit of (LIVE-REL), third part: a region put anew, a front replaced, fills moved (track V, run three, 2026-12-23)

Run one and two have `LiveRel.then`, `LiveRel.same`, `LiveRel.emitOf`, `LiveRel.front`.  This file has the lemmas
that the other site kinds are instances of.  On any graph:

* **`Live.region`**, the master lemma: the blocks at the labels of a region `C` are put anew (new blocks, a cut
  block and its chain, a head block that got a request, the blocks of a call); with a certificate `Av` on the
  region (what may be live at each of its blocks: closed along the jumps inside the region, covering the reads, and
  covering what was live before at the targets outside), what is live behind is `Av` on the region, and outside it
  was live before or is `Av` of a region block that the block reaches.  No path is named at a site: the two
  hypotheses on the jumps that leave the region are local.
* **`Live.grow`**: a step that keeps the labels, where each block reads no more (up to a set `N`) and defines no
  less: what is live behind was live before or is of `N`.  Site kinds: a `cond` write, a change of the entry list
  with the code the same, a recorded request (`N`: its source).
* `gFrom_congr`: reach along jumps that go where old jumps went.
* **`Live.swapFront`**, **`LiveRel.swap`**: the front of a block replaced (`P ++ B` becomes `Q ++ B`): the view form
  of "ops in front" (`P`: the fills of the entries of the goal's need at the block; `Q`: the fills of the entries
  of the need handed back at it, then the ops put in front of the raw block), which `Live.front` of run two is the
  case `P = []` of.
* `blk_sandwich`: the block hypotheses of `Live.grow` for two blocks `P ++ B ++ Q` and `P' ++ B ++ Q'` whose
  fronts and ends read nothing (fills).

On the view:

* `entOwnL`, `entSoftL` with their membership lemmas; `viewE_ne`, `viewE_zero`: the view of a list of entries
  unfolded at a label.
* **`viewE_congr`**: a `cond` write (and any step that keeps the blocks, the calls and the soft labels) that
  renames no register a block or a request names leaves the view the same; with `LiveRel.same` it is the site
  kind "the view the same".
* **`Live.viewE_ents`**, **`LiveRel.ents`**: a change of the entry list with the code the same (`+soft-split`,
  `+soft-into`, `+soft-from`, the halves of a `%pair` need): when every fill of the view before is a fill of the
  view behind at the same block (a fill at the end of a head block may move to the front of it), nothing new is
  live.
* **`FlightApart.keep`**: the side condition `FlightApart` of the field, kept along a call.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## 1. The region lemma -/

/-- **(K-REGION)**: the blocks at the labels of `C` are put anew; `Av` is a certificate of what may be live at
them.  Outside the region what is live was live before, or is `Av` of a region block that the block reaches. -/
theorem Live.region {G G' : BG} (C : Nat → Prop) (Av : Nat → Nat → Prop)
    (hout : ∀ k, ¬ C k → G' k = G k)
    (hread : ∀ k b', C k → G' k = some b' → ∀ i r, ReadAt b' i r →
      Av k r ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst)
    (hin : ∀ k b' j, C k → G' k = some b' → j ∈ getJmps b'.fin → C j.there → ∀ r, Av j.there r →
      Av k r ∨ r ∈ blockDefs b')
    (hexit : ∀ k b' j, C k → G' k = some b' → j ∈ getJmps b'.fin → ¬ C j.there →
      (∀ c, C c → ¬ GFrom G' j.there c) ∧ ∀ r, Live G j.there r → Av k r ∨ r ∈ blockDefs b')
    {k r : Nat} (h : Live G' k r) :
    (C k → Av k r) ∧ (¬ C k → Live G k r ∨ ∃ c, C c ∧ GFrom G' k c ∧ Av c r) := by
  classical
  have hS : Scope G' (fun k r => (C k ∧ Av k r) ∨
      (¬ C k ∧ (Live G k r ∨ ∃ c, C c ∧ GFrom G' k c ∧ Av c r))) := by
    refine ⟨fun o b j hb hj r hr => ?_, fun o b i r hb hr => ?_⟩
    · by_cases hC : C o
      · rcases hr with ⟨hCj, ha⟩ | ⟨hnCj, hl | ⟨c, hc, hg, _⟩⟩
        · rcases hin o b j hC hb hj hCj r ha with h1 | h1
          · exact Or.inl (Or.inl ⟨hC, h1⟩)
          · exact Or.inr h1
        · rcases (hexit o b j hC hb hj hnCj).2 r hl with h1 | h1
          · exact Or.inl (Or.inl ⟨hC, h1⟩)
          · exact Or.inr h1
        · exact absurd hg ((hexit o b j hC hb hj hnCj).1 c hc)
      · have hb0 : G o = some b := by rw [← hout o hC]; exact hb
        rcases hr with ⟨hCj, ha⟩ | ⟨hnCj, hl | ⟨c, hc, hg, ha⟩⟩
        · exact Or.inl (Or.inr ⟨hC, Or.inr ⟨j.there, hCj, GFrom.step hb hj (GFrom.refl _), ha⟩⟩)
        · rcases (Live.scope G).edge o b j hb0 hj r hl with h1 | h1
          · exact Or.inl (Or.inr ⟨hC, Or.inl h1⟩)
          · exact Or.inr h1
        · exact Or.inl (Or.inr ⟨hC, Or.inr ⟨c, hc, GFrom.step hb hj hg, ha⟩⟩)
    · by_cases hC : C o
      · rcases hread o b hC hb i r hr with h1 | h1
        · exact Or.inl (Or.inl ⟨hC, h1⟩)
        · exact Or.inr h1
      · have hb0 : G o = some b := by rw [← hout o hC]; exact hb
        rcases (Live.scope G).read o b i r hb0 hr with h1 | h1
        · exact Or.inl (Or.inr ⟨hC, Or.inl h1⟩)
        · exact Or.inr h1
  have key := Live.le hS h
  exact ⟨fun hC => key.elim (fun x => x.2) (fun x => absurd hC x.1),
    fun hC => key.elim (fun x => absurd x.1 hC) (fun x => x.2)⟩

/-! ## 2. A step that keeps the labels: no more reads, no fewer definitions -/

/-- **(K-GROW)**: every block behind stands at the label of a block before, jumps where that one jumped, defines
what it defined, and reads (before a definition) only what it read, or registers of `N`. -/
theorem Live.grow {G G' : BG} (N : Nat → Prop)
    (h : ∀ k b', G' k = some b' → ∃ b, G k = some b ∧
      (∀ j ∈ getJmps b'.fin, ∃ j0 ∈ getJmps b.fin, j0.there = j.there) ∧
      (∀ r ∈ blockDefs b, r ∈ blockDefs b') ∧
      ∀ i r, ReadAt b' i r → N r ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst ∨
        ∃ i0, ReadAt b i0 r ∧ (r ∈ b.par → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst) ∧
          (r ∈ (b.body.take i0).filterMap aliasDst → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst))
    {k r : Nat} (hl : Live G' k r) : Live G k r ∨ N r := by
  have hS : Scope G' (fun k r => Live G k r ∨ N r) := by
    refine ⟨fun o b' j hb' hj r hr => ?_, fun o b' i r hb' hr => ?_⟩
    · obtain ⟨b, hb, hjm, hd, _⟩ := h o b' hb'
      rcases hr with hl | hn
      · obtain ⟨j0, hj0, e⟩ := hjm j hj
        rcases (Live.scope G).edge o b j0 hb hj0 r (by rw [e]; exact hl) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (hd r h1)
      · exact Or.inl (Or.inr hn)
    · obtain ⟨b, hb, _, _, hrd⟩ := h o b' hb'
      rcases hrd i r hr with hn | hp | hd | ⟨i0, hr0, hp0, hd0⟩
      · exact Or.inl (Or.inr hn)
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr hd)
      · rcases (Live.scope G).read o b i0 r hb hr0 with h1 | h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (hp0 h1)
        · exact Or.inr (hd0 h1)
  exact Live.le hS hl

/-- Reach along jumps that go where the jumps of another graph go. -/
theorem gFrom_congr {G G' : BG}
    (h : ∀ k b', G' k = some b' → ∃ b, G k = some b ∧
      ∀ j ∈ getJmps b'.fin, ∃ j0 ∈ getJmps b.fin, j0.there = j.there)
    {x z : Nat} (hg : GFrom G' x z) : GFrom G x z := by
  induction hg with
  | refl x => exact GFrom.refl x
  | step hb hj _ ih =>
    obtain ⟨b, hb0, hjj⟩ := h _ _ hb
    obtain ⟨j0, hj0, e⟩ := hjj _ hj
    exact GFrom.step hb0 hj0 (by rw [e]; exact ih)

/-! ## 3. The front of a block replaced -/

/-- Ops put in front of a block keep what was live at it, but for what they define. -/
theorem Live.front_keep {G G0 : BG} {o : Nat} {b : Blob} {P : List Pole} (hsame : ∀ k, k ≠ o → G k = G0 k)
    (hb0 : G0 o = some b) (hb : G o = some ⟨b.par, P ++ b.body, b.fin⟩)
    (hacy : ∀ j ∈ getJmps b.fin, ¬ GFrom G0 j.there o) {r : Nat} (h : Live G0 o r) :
    Live G o r ∨ r ∈ P.filterMap aliasDst := by
  by_cases hP : r ∈ P.filterMap aliasDst
  · exact Or.inr hP
  · left
    rcases Live.inv h hb0 with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hl, hd⟩
    · have hr' : ReadAt ⟨b.par, P ++ b.body, b.fin⟩ (i + P.length) r := by
        have h0 : ReadAt ⟨b.par, ([] : List Pole) ++ b.body, b.fin⟩ i r := hr
        rcases readAt_prefV h0 with ⟨op, hop, _⟩ | ⟨_, hq⟩
        · simp at hop
        · simpa using hq P
      refine Live.read hb hr' hp ?_
      show r ∉ ((P ++ b.body).take (i + P.length)).filterMap aliasDst
      rw [take_app_ge (Nat.le_add_left _ _), Nat.add_sub_cancel, List.filterMap_append]
      intro hm
      rcases List.mem_append.1 hm with h1 | h1
      · exact hP h1
      · exact hd h1
    · have hl' : Live G j.there r :=
        (Live.under (T := fun k => k = o) (fun k hk => hsame k hk)
          (fun t ht => by rw [ht]; exact hacy j hj)).2 hl
      refine Live.edge hb hj hl' ?_
      show r ∉ b.par ++ (P ++ b.body).filterMap aliasDst
      rw [List.filterMap_append]
      intro hm
      rcases List.mem_append.1 hm with h1 | h1
      · exact hd (List.mem_append_left _ h1)
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact hP h2
        · exact hd (List.mem_append_right _ h2)

/-- (K-SWAP) with the graph in between (the block at `o` without a front) given. -/
theorem Live.swapFront_aux {G G' G0 : BG} {o : Nat} {par : List Nat} {P Q B : List Pole} {fin : Termin}
    (h0 : G0 o = some ⟨par, B, fin⟩) (hne : ∀ k, k ≠ o → G0 k = G k)
    (hsame : ∀ k, k ≠ o → G' k = G k) (hb : G o = some ⟨par, P ++ B, fin⟩)
    (hb' : G' o = some ⟨par, Q ++ B, fin⟩) (hacy : ∀ j ∈ getJmps fin, ¬ GFrom G j.there o) {r : Nat}
    (h : Live G' o r) :
    (∃ i op, Q[i]? = some op ∧ r ∈ aliasReads op ∧ r ∉ par ∧ r ∉ (Q.take i).filterMap aliasDst) ∨
      ((Live G o r ∨ r ∈ P.filterMap aliasDst) ∧ r ∉ Q.filterMap aliasDst) := by
  have hacy0 : ∀ j ∈ getJmps fin, ¬ GFrom G0 j.there o := fun j hj hg =>
    hacy j hj (gFrom_congr (fun k b' hk => by
      by_cases e : k = o
      · rw [e, h0] at hk
        cases hk
        exact ⟨⟨par, P ++ B, fin⟩, e ▸ hb, fun j hj => ⟨j, hj, rfl⟩⟩
      · rw [hne k e] at hk
        exact ⟨b', hk, fun j hj => ⟨j, hj, rfl⟩⟩) hg)
  rcases Live.front (G := G0) (G' := G') (b := ⟨par, B, fin⟩) (K := Q)
      (fun k hk => by rw [hsame k hk, hne k hk]) h0 hb' hacy0 h with h1 | ⟨hl, hk⟩
  · exact Or.inl h1
  · exact Or.inr ⟨Live.front_keep (G := G) (G0 := G0) (b := ⟨par, B, fin⟩) (P := P)
      (fun k hk => (hne k hk).symm) h0 hb hacy0 hl, hk⟩

/-- **(K-SWAP)**: the front `P` of the block at `o` replaced by `Q`: what is live at `o` behind is read by `Q`
before `Q` defines it, or was live there before or defined by `P`, and is not defined by `Q`. -/
theorem Live.swapFront {G G' : BG} {o : Nat} {par : List Nat} {P Q B : List Pole} {fin : Termin}
    (hsame : ∀ k, k ≠ o → G' k = G k) (hb : G o = some ⟨par, P ++ B, fin⟩)
    (hb' : G' o = some ⟨par, Q ++ B, fin⟩) (hacy : ∀ j ∈ getJmps fin, ¬ GFrom G j.there o) {r : Nat}
    (h : Live G' o r) :
    (∃ i op, Q[i]? = some op ∧ r ∈ aliasReads op ∧ r ∉ par ∧ r ∉ (Q.take i).filterMap aliasDst) ∨
      ((Live G o r ∨ r ∈ P.filterMap aliasDst) ∧ r ∉ Q.filterMap aliasDst) :=
  Live.swapFront_aux (G0 := fun k => if k = o then some (⟨par, B, fin⟩ : Blob) else G k) (if_pos rfl)
    (fun k hk => if_neg hk) hsame hb hb' hacy h

/-- **(K-SWAP): (LIVE-REL) of a step that replaces the front of the goal's target** `t` (`P`: the fills of the
entries of the goal's need at `t`; `Q`: the fills of the entries of the need handed back at `t`, then the ops put
in front of the raw block), handing back the same target with the registers `s'`. -/
theorem LiveRel.swap {G G' : BG} {t : Nat} {par : List Nat} {P Q B : List Pole} {fin : Termin} {gs s' : List Nat}
    (hsame : ∀ k, k ≠ t → G' k = G k) (hb : G t = some ⟨par, P ++ B, fin⟩)
    (hb' : G' t = some ⟨par, Q ++ B, fin⟩) (hacy : ∀ j ∈ getJmps fin, ¬ GFrom G j.there t)
    (hread : ∀ i op r, Q[i]? = some op → r ∈ aliasReads op → r ∉ par → r ∉ (Q.take i).filterMap aliasDst →
      r ∈ s')
    (hP : ∀ r ∈ P.filterMap aliasDst, r ∈ Q.filterMap aliasDst ∨ r ∈ s')
    (hdef : ∀ r ∈ gs, r ∉ Q.filterMap aliasDst → r ∈ s') : LiveRel G G' [t] gs [t] s' := by
  intro h' hh' r hr
  have e : h' = t := by simpa using hh'
  subst e
  rcases Live.swapFront hsame hb hb' hacy hr with ⟨i, op, hop, hro, hp, hd⟩ | ⟨hl | hp, hk⟩
  · exact Or.inl (hread i op r hop hro hp hd)
  · by_cases hg : r ∈ gs
    · exact Or.inl (hdef r hg hk)
    · exact Or.inr ⟨hg, h', List.mem_singleton.2 rfl, hl⟩
  · exact (hP r hp).elim (fun h1 => absurd h1 hk) Or.inl

/-! ## 4. Two blocks with the same middle -/

theorem take_left_le {α : Type} : ∀ {l₁ l₂ : List α} {m : Nat}, m ≤ l₁.length → (l₁ ++ l₂).take m = l₁.take m
  | _, _, 0, _ => by simp
  | [], _, m + 1, h => by simp at h
  | a :: l, l₂, m + 1, h => by
    have h' : m ≤ l.length := by simpa using h
    simp [List.take_succ_cons, take_left_le h']

theorem take_mid {α : Type} {X B Y : List α} {m : Nat} (hm : m ≤ B.length) :
    (X ++ B ++ Y).take (X.length + m) = X ++ B.take m := by
  rw [List.append_assoc, take_app_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left, take_left_le hm]

theorem getElem?_mid {α : Type} {X B Y : List α} {i : Nat} {a : α} (h : (X ++ B ++ Y)[i]? = some a) :
    X[i]? = some a ∨ (∃ m, i = X.length + m ∧ B[m]? = some a) ∨ ∃ m : Nat, Y[m]? = some a := by
  rw [List.append_assoc] at h
  rcases Nat.lt_or_ge i X.length with hi | hi
  · rw [List.getElem?_append_left hi] at h
    exact Or.inl h
  · rw [List.getElem?_append_right hi] at h
    rcases Nat.lt_or_ge (i - X.length) B.length with hm | hm
    · rw [List.getElem?_append_left hm] at h
      exact Or.inr (Or.inl ⟨i - X.length, by omega, h⟩)
    · rw [List.getElem?_append_right hm] at h
      exact Or.inr (Or.inr ⟨_, h⟩)

theorem getElem?_mid_B {α : Type} {X B Y : List α} {m : Nat} {a : α} (h : B[m]? = some a) :
    (X ++ B ++ Y)[X.length + m]? = some a ∧ m < B.length := by
  have hm : m < B.length := by
    rcases Nat.lt_or_ge m B.length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at h; cases h
  refine ⟨?_, hm⟩
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hm]
  exact h

/-- **The block hypotheses of `Live.grow` for two blocks with the same middle** `B`, whose fronts `P'` and ends
`Q'` behind read nothing: the block behind defines what the block before defined when the front before is within
the front behind and the end before within the block behind; and a read behind is a read before, at a place with
no more definitions in front. -/
theorem blk_sandwich {par : List Nat} {P P' B Q Q' : List Pole} {fin : Termin}
    (hP' : ∀ op ∈ P', aliasReads op = []) (hQ' : ∀ op ∈ Q', aliasReads op = [])
    (hP : ∀ r ∈ P.filterMap aliasDst, r ∈ P'.filterMap aliasDst)
    (hQ : ∀ r ∈ Q.filterMap aliasDst,
      r ∈ P'.filterMap aliasDst ∨ r ∈ B.filterMap aliasDst ∨ r ∈ Q'.filterMap aliasDst) :
    (∀ r ∈ blockDefs ⟨par, P ++ B ++ Q, fin⟩, r ∈ blockDefs ⟨par, P' ++ B ++ Q', fin⟩) ∧
    ∀ i r, ReadAt ⟨par, P' ++ B ++ Q', fin⟩ i r →
      ∃ i0, ReadAt ⟨par, P ++ B ++ Q, fin⟩ i0 r ∧
        (r ∈ ((P ++ B ++ Q).take i0).filterMap aliasDst → r ∈ ((P' ++ B ++ Q').take i).filterMap aliasDst) := by
  have hbody : ∀ r, r ∈ (P ++ B ++ Q).filterMap aliasDst → r ∈ (P' ++ B ++ Q').filterMap aliasDst := by
    intro r hr
    simp only [List.filterMap_append, List.mem_append] at hr ⊢
    rcases hr with (h | h) | h
    · exact Or.inl (Or.inl (hP r h))
    · exact Or.inl (Or.inr h)
    · rcases hQ r h with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  constructor
  · intro r hr
    have hr' : r ∈ par ++ (P ++ B ++ Q).filterMap aliasDst := hr
    show r ∈ par ++ (P' ++ B ++ Q').filterMap aliasDst
    rcases List.mem_append.1 hr' with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (hbody r h)
  · intro i r hr
    rw [readAt_iffV] at hr
    rcases hr with ⟨op, hop, hro⟩ | ⟨hi, hrf⟩
    · have hop' : (P' ++ B ++ Q')[i]? = some op := hop
      rcases getElem?_mid hop' with h1 | ⟨m, rfl, hm⟩ | ⟨m, hm⟩
      · rw [hP' op (List.mem_of_getElem? h1)] at hro; cases hro
      · obtain ⟨hget, hmB⟩ := getElem?_mid_B (X := P) (Y := Q) hm
        refine ⟨P.length + m, readAt_iffV.2 (Or.inl ⟨op, hget, hro⟩), fun hd => ?_⟩
        rw [take_mid (Nat.le_of_lt hmB), List.filterMap_append] at hd ⊢
        rcases List.mem_append.1 hd with h | h
        · exact List.mem_append_left _ (hP r h)
        · exact List.mem_append_right _ h
      · rw [hQ' op (List.mem_of_getElem? hm)] at hro; cases hro
    · have hi' : i = (P' ++ B ++ Q').length := hi
      refine ⟨(P ++ B ++ Q).length, readAt_iffV.2 (Or.inr ⟨rfl, hrf⟩), fun hd => ?_⟩
      rw [List.take_length] at hd
      rw [hi', List.take_length]
      exact hbody r hd

/-! ## 5. The view of a list of entries, unfolded -/

/-- The registers of the entries of the list at block `k`, filled in front of the block. -/
def entOwnL (ents : List (LazyEnt LS)) (s : GenSf TM) (k : Nat) : List Nat :=
  entOwn ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s k

/-- The registers of the entries of the list at a soft label of a call whose head block is `k`. -/
def entSoftL (ents : List (LazyEnt LS)) (s : GenSf TM) (k : Nat) : List Nat :=
  entSoft ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s k

theorem mem_entOwnL {ents : List (LazyEnt LS)} {s : GenSf TM} {k x : Nat} :
    x ∈ entOwnL ents s k ↔ ∃ e ∈ ents, softHome s e.o = none ∧ e.o = k ∧ x ∈ flattenNeed e.sure.ned := by
  unfold entOwnL entOwn
  simp only [List.mem_flatMap, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, h1, h2⟩, hx⟩
    exact ⟨e, he, h1, h2, hx⟩
  · rintro ⟨e, he, h1, h2, hx⟩
    exact ⟨e, ⟨he, h1, h2⟩, hx⟩

theorem mem_entSoftL {ents : List (LazyEnt LS)} {s : GenSf TM} {k x : Nat} :
    x ∈ entSoftL ents s k ↔ ∃ e ∈ ents, softHome s e.o = some k ∧ x ∈ flattenNeed e.sure.ned := by
  unfold entSoftL entSoft
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, h1⟩, hx⟩
    exact ⟨e, he, h1, hx⟩
  · rintro ⟨e, he, h1, hx⟩
    exact ⟨e, ⟨he, h1⟩, hx⟩

theorem viewE_zero (ents : List (LazyEnt LS)) (s : GenSf TM) : viewE ents s 0 = none := by
  unfold viewE noZero
  rw [if_pos rfl]

theorem viewE_ne (ents : List (LazyEnt LS)) (s : GenSf TM) {k : Nat} (hk : k ≠ 0) :
    viewE ents s k = (HoonMap.get s.g.blocks k).map fun b =>
      ⟨b.par.map (unproxy s.g.cond),
        fillOps (entOwnL ents s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
          fillOps (entSoftL ents s k),
        renFin (unproxy s.g.cond) b.fin⟩ := by
  unfold viewE noZero
  rw [if_neg hk]
  unfold preViewN
  rw [if_neg hk]
  rfl

/-! ## 6. The view the same: a `cond` write -/

/-- **(K-SAME-VIEW)**: a step that keeps the blocks, the calls and the soft labels, and renames no register that a
block or a request names (a `cond` write on a register that nothing names yet), leaves the view the same. -/
theorem viewE_congr {ents : List (LazyEnt LS)} {s s' : GenSf TM} (hbl : s'.g.blocks = s.g.blocks)
    (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp)
    (hu : ∀ k b, HoonMap.get s.g.blocks k = some b →
      (∀ x ∈ b.par, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      (∀ p ∈ b.body ++ reqOps s.soft k, ∀ x ∈ Opt.poleRegs p, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      ∀ x ∈ Opt.finRegs b.fin, unproxy s'.g.cond x = unproxy s.g.cond x) :
    viewE ents s' = viewE ents s := by
  funext k
  by_cases hk : k = 0
  · rw [hk, viewE_zero, viewE_zero]
  · have e1 : entOwnL ents s' k = entOwnL ents s k := by
      unfold entOwnL entOwn softHome
      rw [hso, hsp]
    have e2 : entSoftL ents s' k = entSoftL ents s k := by
      unfold entSoftL entSoft softHome
      rw [hso, hsp]
    rw [viewE_ne ents s' hk, viewE_ne ents s hk, hbl, hso, e1, e2]
    cases hraw : HoonMap.get s.g.blocks k with
    | none => rfl
    | some b =>
      obtain ⟨h1, h2, h3⟩ := hu k b hraw
      simp only [Option.map_some]
      rw [List.map_congr_left h1, List.map_congr_left (fun p hp => renPole_congr _ _ p (h2 p hp)),
        renFin_congr _ _ _ h3]

/-- (LIVE-REL) of a step that leaves the view the same, handing back a head of the goal with at least the
registers of the goal's sure need. -/
theorem LiveRel.sameView {ents : List (LazyEnt LS)} {s s' : GenSf TM} {H gs H' sr : List Nat}
    (e : viewE ents s' = viewE ents s) (hH : ∀ h' ∈ H', h' ∈ H) (hs : ∀ r ∈ gs, r ∈ sr) :
    LiveRel (viewE ents s) (viewE ents s') H gs H' sr :=
  LiveRel.same (fun k r h => by rw [e] at h; exact h) hH hs

/-! ## 7. A change of the entry list with the code the same -/

/-- **(K-ENTS)**: the blocks, the proxies and the calls are the same; every fill of the view before is a fill of
the view behind at the same block (a fill in front stays in front; a fill at the end of a head block stays there
or moves to the front).  Then nothing is live behind that was not live before. -/
theorem Live.viewE_ents {ents ents' : List (LazyEnt LS)} {s s' : GenSf TM} (hbl : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (hown : ∀ k x, x ∈ entOwnL ents s k → x ∈ entOwnL ents' s' k)
    (hsoft : ∀ k x, x ∈ entSoftL ents s k → x ∈ entOwnL ents' s' k ∨ x ∈ entSoftL ents' s' k)
    {k r : Nat} (h : Live (viewE ents' s') k r) : Live (viewE ents s) k r := by
  have key : ∀ k b', viewE ents' s' k = some b' → ∃ b, viewE ents s k = some b ∧
      (∀ j ∈ getJmps b'.fin, ∃ j0 ∈ getJmps b.fin, j0.there = j.there) ∧
      (∀ r ∈ blockDefs b, r ∈ blockDefs b') ∧
      ∀ i r, ReadAt b' i r → False ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst ∨
        ∃ i0, ReadAt b i0 r ∧ (r ∈ b.par → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst) ∧
          (r ∈ (b.body.take i0).filterMap aliasDst → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst) := by
    intro k b' hb'
    by_cases hk : k = 0
    · rw [hk, viewE_zero] at hb'; cases hb'
    · rw [viewE_ne ents' s' hk, hbl, hc, hso] at hb'
      cases hraw : HoonMap.get s.g.blocks k with
      | none => rw [hraw] at hb'; cases hb'
      | some b =>
        rw [hraw] at hb'
        simp only [Option.map_some, Option.some.injEq] at hb'
        subst hb'
        obtain ⟨hd, hr⟩ := blk_sandwich (par := b.par.map (unproxy s.g.cond))
          (P := fillOps (entOwnL ents s k)) (P' := fillOps (entOwnL ents' s' k))
          (B := (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)))
          (Q := fillOps (entSoftL ents s k)) (Q' := fillOps (entSoftL ents' s' k))
          (fin := renFin (unproxy s.g.cond) b.fin) (fun op h => fillOps_reads h) (fun op h => fillOps_reads h)
          (by rw [fillOps_dst, fillOps_dst]; exact hown k)
          (by
            rw [fillOps_dst, fillOps_dst, fillOps_dst]
            intro r hr
            rcases hsoft k r hr with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h))
        refine ⟨⟨b.par.map (unproxy s.g.cond),
          fillOps (entOwnL ents s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
            fillOps (entSoftL ents s k), renFin (unproxy s.g.cond) b.fin⟩,
          by rw [viewE_ne ents s hk, hraw]; rfl, fun j hj => ⟨j, hj, rfl⟩, hd, fun i r hr0 => ?_⟩
        obtain ⟨i0, h1, h2⟩ := hr i r hr0
        exact Or.inr (Or.inr (Or.inr ⟨i0, h1, fun hp => Or.inl hp, fun hx => Or.inr (h2 hx)⟩))
  rcases Live.grow (fun _ => False) key h with h1 | h1
  · exact h1
  · exact h1.elim

/-- **(K-ENTS): (LIVE-REL) of a change of the entry list with the code the same**, handing back heads of the
goal with at least the registers of the goal's sure need. -/
theorem LiveRel.ents {ents ents' : List (LazyEnt LS)} {s s' : GenSf TM} {H gs H' sr : List Nat}
    (hbl : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (hown : ∀ k x, x ∈ entOwnL ents s k → x ∈ entOwnL ents' s' k)
    (hsoft : ∀ k x, x ∈ entSoftL ents s k → x ∈ entOwnL ents' s' k ∨ x ∈ entSoftL ents' s' k)
    (hH : ∀ h' ∈ H', h' ∈ H) (hs : ∀ r ∈ gs, r ∈ sr) :
    LiveRel (viewE ents s) (viewE ents' s') H gs H' sr :=
  LiveRel.same (fun k r h => Live.viewE_ents hbl hc hso hown hsoft h) hH hs

/-! ## 8. `FlightApart` along a call -/

/-- **`FlightApart` is kept along a call**: an entry of the need handed back is at a new label (the entries in
flight are below `bo-gen`) or at the label of an entry of the goal's need (`PostN0.ent`), and an old label that is
soft behind was soft before (the walk names new labels only: `+soft-name` takes the label from `bo-gen`). -/
theorem FlightApart.keep {sa sb : GenSf TM} {laz : Lazy LS} {nex : NextL LS} {F : List (LazyEnt LS)}
    (hA : FlightApart sa laz F) (hF : FlightOK sa F)
    (hent : ∀ q ∈ nex.laz.ents, sa.g.bo ≤ q.o ∨ ∃ e ∈ laz.ents, e.o = q.o)
    (hsp : ∀ l, l < sa.g.bo → (HoonMap.get sb.sofp l).isSome = true → (HoonMap.get sa.sofp l).isSome = true) :
    FlightApart sb nex.laz F := by
  intro q hq hs e he heq
  have hlt : q.o < sa.g.bo := heq ▸ hF e he
  rcases hent q hq with h | ⟨g, hg, hgo⟩
  · omega
  · exact hA g hg (by rw [hgo]; exact hsp q.o hlt hs) e he (heq.trans hgo.symm)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.Live.region
#print axioms Formalization.SkaModel.Total.Live.grow
#print axioms Formalization.SkaModel.Total.Live.swapFront
#print axioms Formalization.SkaModel.Total.LiveRel.swap
#print axioms Formalization.SkaModel.Total.blk_sandwich
#print axioms Formalization.SkaModel.Total.viewE_congr
#print axioms Formalization.SkaModel.Total.Live.viewE_ents
#print axioms Formalization.SkaModel.Total.LiveRel.ents
#print axioms Formalization.SkaModel.Total.FlightApart.keep

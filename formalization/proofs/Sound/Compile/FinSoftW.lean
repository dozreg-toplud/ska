import proofs.Sound.Compile.FinWhole

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SOFT): the walk of `+coerce-soft`

`coerceSoftW np ned req kon` (the model of the walk of `+coerce-soft`, `proofs/Model/Ska/CoerceSoftArm.lean`) walks
the pessimized shape `np` and the need `ned` of the code together and answers the entry need `nd`, the requests and
the conses: a request `(r, n)` says that the register `r` of `nd` holds a noun that the code wants taken apart by
the need `n`; the conses make, of the parts of `nd`, a noun that the code wants whole and the entry need has in
parts alone (`+whole-need`), and move it to the code's register.  This file is the law of the walk alone
(`coerceSoftW_spec`, `WSpec`); no block is read here.

* The walk changes `re-gen` only.
* Every register of `nd` is a register of `ned` or a new one; they are apart; `nd` has no `%lax`.
* The source of a request is a new register of `nd`; the registers of its need are registers of `ned` and none
  of `nd`.
* The conses name registers of `ned` and new ones.
* The meaning (`semK`, `sem2`), with `Holds` of `proofs/Sound/Run/RunJoin.lean` and `applyReqs` (the requests
  honoured in the order they were made: read the source, fill the need).  The requests run first (the tries), the
  conses behind them (the block in front of the code).  On a store that holds the parts of a noun by `nd`: if the
  requests all go through, then on every store that holds the noun by `nd` and has what the requests filled, the
  conses return and the store holds the parts of the noun by `ned`; the conses write new registers and registers
  of `ned` only, none of `nd`.  And the requests all go through when the noun fits `ned`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. The requests honoured in order -/

/-- The requests of `+coerce-soft` honoured one after another: the noun in the source is read and the need is
filled with it.  `none` when a source is empty or a noun does not fit its need. -/
def applyReqs : List (Nat × Need) → Regs → Option Regs
  | [], M => some M
  | p :: rest, M => (read p.1 M).bind fun vr => (fillNeed whole p.2 vr M).bind (applyReqs rest)

theorem applyReqs_cons (p : Nat × Need) (rest : List (Nat × Need)) (M : Regs) :
    applyReqs (p :: rest) M = (read p.1 M).bind fun vr => (fillNeed whole p.2 vr M).bind (applyReqs rest) := rfl

theorem applyReqs_append : ∀ (l1 l2 : List (Nat × Need)) (M : Regs),
    applyReqs (l1 ++ l2) M = (applyReqs l1 M).bind (applyReqs l2)
  | [], l2, M => rfl
  | p :: l1, l2, M => by
    rw [List.cons_append, applyReqs_cons, applyReqs_cons]
    cases read p.1 M with
    | none => rfl
    | some vr =>
      show (fillNeed whole p.2 vr M).bind (applyReqs (l1 ++ l2)) =
        ((fillNeed whole p.2 vr M).bind (applyReqs l1)).bind (applyReqs l2)
      cases fillNeed whole p.2 vr M with
      | none => rfl
      | some M1 => exact applyReqs_append l1 l2 M1

/-- The requests leave the store as it is outside the registers of their needs. -/
theorem applyReqs_frame : ∀ (l : List (Nat × Need)) (M E : Regs), applyReqs l M = some E →
    ∀ x, (∀ p ∈ l, x ∉ flattenNeed p.2) → HoonMap.get E x = HoonMap.get M x
  | [], M, E, h, x, _ => by
    have h' : some M = some E := h
    cases h'; rfl
  | p :: l, M, E, h, x, hx => by
    rw [applyReqs_cons] at h
    cases e1 : read p.1 M with
    | none => rw [e1] at h; cases h
    | some vr =>
      rw [e1] at h
      have h' : (fillNeed whole p.2 vr M).bind (applyReqs l) = some E := h
      cases e2 : fillNeed whole p.2 vr M with
      | none => rw [e2] at h'; cases h'
      | some M1 =>
        rw [e2] at h'
        have h'' : applyReqs l M1 = some E := h'
        rw [applyReqs_frame l M1 E h'' x (fun q hq => hx q (List.mem_cons_of_mem _ hq)),
          fillNeed_get whole p.2 vr M M1 e2 x (hx p (List.mem_cons_self ..))]

/-! ## 2. The law of the walk -/

/-- **What the walk of `+coerce-soft` answers**: from the state `g` and the need `ned` of the code, the entry
need `nd`, the requests `new` it made (the last made first), the conses `kon` it made (in order) and the state
`g1`. -/
structure WSpec (g : Gen TM) (ned nd : Need) (new : List (Nat × Need)) (kon : List Pole) (g1 : Gen TM) : Prop where
  /-- Only `re-gen` moves. -/
  gen : ∃ n, g1 = { g with re := n }
  re_le : g.re ≤ g1.re
  /-- A register of the entry need is a register of the code's need or a new one. -/
  regs : ∀ x ∈ flattenNeed nd, x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g1.re)
  nodup : (flattenNeed nd).Nodup
  nolax : noLax nd = true
  /-- The source of a request is a new register of the entry need. -/
  src : ∀ p ∈ new, g.re ≤ p.1 ∧ p.1 < g1.re ∧ p.1 ∈ flattenNeed nd
  /-- The registers of the need of a request are registers of the code's need, and none of the entry need. -/
  sub : ∀ p ∈ new, ∀ x ∈ flattenNeed p.2, x ∈ flattenNeed ned ∧ x ∉ flattenNeed nd
  /-- The conses name registers of the code's need and new ones. -/
  konr : ∀ p ∈ kon, ∀ x ∈ Opt.poleRegs p, x < g1.re ∧ (x ∈ flattenNeed ned ∨ g.re ≤ x)
  /-- Every cons is a `%con`, or the `%mov` of a consed noun to the register of the code. -/
  konk : ∀ p ∈ kon, (∃ a b d, p = Pole.con a b d) ∨ (∃ s d, p = Pole.mov s d)
  /-- Where the requests go through (`E`), on a store `F` that holds the noun by the entry need and has what the
  requests filled, the conses return and the store holds the parts by the code's need; the conses write no
  register of the entry need, and outside the code's need only new ones. -/
  semK : ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (v : Noun) (M E F : Regs),
    Holds nd v M → applyReqs new.reverse M = some E → Holds nd v F →
    (∀ x ∈ flattenNeed ned, HoonMap.get F x = HoonMap.get E x) →
    ∃ F2, runOps O scry st F tr kon = some (Tone.zero (A 0), F2, tr, st) ∧ Holds ned v F2 ∧
      ∀ x, (x ∈ flattenNeed nd ∨ (x ∉ flattenNeed ned ∧ (x < g.re ∨ g1.re ≤ x))) →
        HoonMap.get F2 x = HoonMap.get F x
  /-- They go through when the noun fits the code's need. -/
  sem2 : ∀ (v : Noun) (M : Regs), Holds nd v M → fits ned v = true → (applyReqs new.reverse M).isSome = true

/-- With no cons: the store that has what the requests filled holds the parts by the code's need. -/
theorem semK_nil {g g1 : Gen TM} {ned nd : Need} {new : List (Nat × Need)}
    (sem1 : ∀ (v : Noun) (M E : Regs), Holds nd v M → applyReqs new.reverse M = some E → Holds ned v E)
    {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (v : Noun) (M E F : Regs)
    (hM : Holds nd v M) (hE : applyReqs new.reverse M = some E) (hF : Holds nd v F)
    (hFE : ∀ x ∈ flattenNeed ned, HoonMap.get F x = HoonMap.get E x) :
    ∃ F2, runOps O scry st F tr [] = some (Tone.zero (A 0), F2, tr, st) ∧ Holds ned v F2 ∧
      ∀ x, (x ∈ flattenNeed nd ∨ (x ∉ flattenNeed ned ∧ (x < g.re ∨ g1.re ≤ x))) →
        HoonMap.get F2 x = HoonMap.get F x :=
  ⟨F, runOpsNil O scry st F tr, Holds.congr ned v E F hFE (sem1 v M E hM hE), fun _ _ => rfl⟩

theorem WSpec.none (g : Gen TM) : WSpec g Need.none Need.none [] [] g where
  gen := ⟨g.re, rfl⟩
  re_le := Nat.le_refl _
  regs := fun x hx => by simp [flattenNeed] at hx
  nodup := by simp [flattenNeed]
  nolax := rfl
  src := fun p hp => by cases hp
  sub := fun p hp => by cases hp
  konr := fun p hp => nomatch hp
  konk := fun p hp => nomatch hp
  semK := fun O scry st tr v M E F hM hE hF hFE =>
    semK_nil (fun v M E _ _ => Holds.none v E) O scry st tr v M E F hM hE hF hFE
  sem2 := fun v M _ _ => rfl

theorem WSpec.this (g : Gen TM) (r : Nat) : WSpec g (Need.this r) (Need.this r) [] [] g where
  gen := ⟨g.re, rfl⟩
  re_le := Nat.le_refl _
  regs := fun x hx => Or.inl hx
  nodup := by simp [flattenNeed]
  nolax := rfl
  src := fun p hp => by cases hp
  sub := fun p hp => by cases hp
  konr := fun p hp => nomatch hp
  konk := fun p hp => nomatch hp
  semK := fun O scry st tr v M E F hM hE hF hFE =>
    semK_nil (fun v M E hM hE => by
      have h' : some M = some E := hE
      cases h'; exact hM) O scry st tr v M E F hM hE hF hFE
  sem2 := fun v M _ _ => rfl

theorem WSpec.fresh (g : Gen TM) : WSpec g Need.none (Need.this g.re) [] [] { g with re := g.re + 1 } where
  gen := ⟨g.re + 1, rfl⟩
  re_le := Nat.le_succ _
  regs := fun x hx => by
    have e : x = g.re := by simpa [flattenNeed] using hx
    exact Or.inr ⟨by rw [e]; exact Nat.le_refl _, by rw [e]; exact Nat.lt_succ_self _⟩
  nodup := by simp [flattenNeed]
  nolax := rfl
  src := fun p hp => by cases hp
  sub := fun p hp => by cases hp
  konr := fun p hp => nomatch hp
  konk := fun p hp => nomatch hp
  semK := fun O scry st tr v M E F hM hE hF hFE =>
    semK_nil (fun v M E _ _ => Holds.none v E) O scry st tr v M E F hM hE hF hFE
  sem2 := fun v M _ _ => rfl

/-- The one place a request is made: the shape wants the noun whole and the code wants parts of it. -/
theorem WSpec.ask (g : Gen TM) (n : Need) (hn : ∀ x ∈ flattenNeed n, x < g.re) (hnd : (flattenNeed n).Nodup) :
    WSpec g n (Need.this g.re) [(g.re, n)] [] { g with re := g.re + 1 } where
  gen := ⟨g.re + 1, rfl⟩
  re_le := Nat.le_succ _
  regs := fun x hx => by
    have e : x = g.re := by simpa [flattenNeed] using hx
    exact Or.inr ⟨by rw [e]; exact Nat.le_refl _, by rw [e]; exact Nat.lt_succ_self _⟩
  nodup := by simp [flattenNeed]
  nolax := rfl
  src := fun p hp => by
    have e : p = (g.re, n) := by simpa using hp
    rw [e]
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _, by simp [flattenNeed]⟩
  sub := fun p hp x hx => by
    have e : p = (g.re, n) := by simpa using hp
    rw [e] at hx
    refine ⟨hx, fun hin => ?_⟩
    have e' : x = g.re := by simpa [flattenNeed] using hin
    exact absurd (hn x hx) (by rw [e']; exact Nat.lt_irrefl _)
  konr := fun p hp => nomatch hp
  konk := fun p hp => nomatch hp
  semK := fun O scry st tr v M E F hM hE hF hFE =>
    semK_nil (fun v M E hM hE => by
      have hr : read g.re M = some v := by
        have hg : HoonMap.get M g.re = some (some v) := Holds.this_iff.1 hM
        simp [read, hg]
      have hE' : (read g.re M).bind (fun vr => (fillNeed whole n vr M).bind (applyReqs [])) = some E := hE
      rw [hr] at hE'
      have hE'' : (fillNeed whole n v M).bind (applyReqs []) = some E := hE'
      cases e : fillNeed whole n v M with
      | none => rw [e] at hE''; cases hE''
      | some M1 =>
        rw [e] at hE''
        have h' : some M1 = some E := hE''
        cases h'
        exact holds_fill whole n v M _ e hnd) O scry st tr v M E F hM hE hF hFE
  sem2 := fun v M hM hf => by
    have hr : read g.re M = some v := by
      have hg : HoonMap.get M g.re = some (some v) := Holds.this_iff.1 hM
      simp [read, hg]
    show ((read g.re M).bind (fun vr => (fillNeed whole n vr M).bind (applyReqs []))).isSome = true
    rw [hr]
    show ((fillNeed whole n v M).bind (applyReqs [])).isSome = true
    have hs := fillNeed_isSome whole n v M
    rw [hf] at hs
    cases e : fillNeed whole n v M with
    | none => rw [e] at hs; cases hs
    | some M1 => rfl

/-- **A `%pair` of the shape over a `%pair` of the code's need**: the two walks one after the other.  The
requests of the head run, then those of the tail; then the conses of the head, then those of the tail. -/
theorem WSpec.pair {g g1 g2 : Gen TM} {h t hed tel : Need} {new1 new2 : List (Nat × Need)} {k1 k2 : List Pole}
    (W1 : WSpec g h hed new1 k1 g1) (W2 : WSpec g1 t tel new2 k2 g2)
    (hh : ∀ r ∈ flattenNeed h, r < g.re) (ht : ∀ r ∈ flattenNeed t, r < g.re)
    (hd : ∀ x ∈ flattenNeed h, x ∉ flattenNeed t) :
    WSpec g (Need.pair h t) (Need.pair hed tel) (new2 ++ new1) (k1 ++ k2) g2 := by
  have hle1 := W1.re_le
  have hle2 := W2.re_le
  -- a register of the tail's entry need is no register of the head's part of the code's need
  have tel_h : ∀ x ∈ flattenNeed tel, x ∉ flattenNeed h := fun x hx hin => by
    rcases W2.regs x hx with h' | h'
    · exact hd x hin h'
    · have := hh x hin; omega
  have hed_t : ∀ x ∈ flattenNeed hed, x ∉ flattenNeed t := fun x hx hin => by
    rcases W1.regs x hx with h' | h'
    · exact hd x h' hin
    · have := ht x hin; omega
  have hedlt : ∀ x ∈ flattenNeed hed, x < g1.re := fun x hx =>
    (W1.regs x hx).elim (fun c => Nat.lt_of_lt_of_le (hh x c) hle1) (fun c => c.2)
  have tel_out : ∀ x ∈ flattenNeed tel, x < g.re ∨ g1.re ≤ x := fun x hx =>
    (W2.regs x hx).elim (fun c => Or.inl (ht x c)) (fun c => Or.inr c.1)
  -- the tail's entry need is held across the requests of the head
  have keep : ∀ (b : Noun) (M E1 : Regs), Holds tel b M → applyReqs new1.reverse M = some E1 → Holds tel b E1 :=
    fun b M E1 H2 e1 => Holds.congr tel b M E1 (fun x hx => applyReqs_frame _ M E1 e1 x
      (fun p hp hin => tel_h x hx (W1.sub p (List.mem_reverse.1 hp) x hin).1)) H2
  refine
    { gen := ?_, re_le := Nat.le_trans hle1 hle2, regs := ?_, nodup := ?_, nolax := ?_, src := ?_, sub := ?_,
      konr := ?_, konk := ?_, semK := ?_, sem2 := ?_ }
  · obtain ⟨n1, e1⟩ := W1.gen
    obtain ⟨n2, e2⟩ := W2.gen
    exact ⟨n2, by rw [e2, e1]⟩
  · intro x hx
    rcases List.mem_append.1 hx with h' | h'
    · rcases W1.regs x h' with h'' | h''
      · exact Or.inl (List.mem_append_left _ h'')
      · exact Or.inr ⟨h''.1, by omega⟩
    · rcases W2.regs x h' with h'' | h''
      · exact Or.inl (List.mem_append_right _ h'')
      · exact Or.inr ⟨by omega, h''.2⟩
  · show (flattenNeed hed ++ flattenNeed tel).Nodup
    refine List.nodup_append.2 ⟨W1.nodup, W2.nodup, fun x hx y hy e => ?_⟩
    subst e
    rcases W1.regs x hx with h' | h'
    · exact tel_h x hy h'
    · rcases W2.regs x hy with h'' | h''
      · have := ht x h''; omega
      · omega
  · show (noLax hed && noLax tel) = true
    rw [W1.nolax, W2.nolax]; rfl
  · intro p hp
    rcases List.mem_append.1 hp with h' | h'
    · obtain ⟨a, b, c⟩ := W2.src p h'
      exact ⟨by omega, b, List.mem_append_right _ c⟩
    · obtain ⟨a, b, c⟩ := W1.src p h'
      exact ⟨a, by omega, List.mem_append_left _ c⟩
  · intro p hp x hx
    rcases List.mem_append.1 hp with h' | h'
    · obtain ⟨a, b⟩ := W2.sub p h' x hx
      refine ⟨List.mem_append_right _ a, fun hin => ?_⟩
      rcases List.mem_append.1 hin with c | c
      · exact hed_t x c a
      · exact b c
    · obtain ⟨a, b⟩ := W1.sub p h' x hx
      refine ⟨List.mem_append_left _ a, fun hin => ?_⟩
      rcases List.mem_append.1 hin with c | c
      · exact b c
      · exact tel_h x c a
  · intro o ho x hx
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨c1, c2⟩ := W1.konr o ho x hx
      exact ⟨Nat.lt_of_lt_of_le c1 hle2, c2.imp mem_pair_left id⟩
    · obtain ⟨c1, c2⟩ := W2.konr o ho x hx
      exact ⟨c1, c2.imp mem_pair_right (fun c => Nat.le_trans hle1 c)⟩
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact W1.konk o ho
    · exact W2.konk o ho
  · intro σ O scry st tr v M E F hM hE hF hFE
    obtain ⟨a, b, rfl, H1, H2⟩ := Holds.pair_inv hM
    have hF' : Holds hed a F ∧ Holds tel b F := hF
    rw [List.reverse_append, applyReqs_append] at hE
    cases e1 : applyReqs new1.reverse M with
    | none => rw [e1] at hE; cases hE
    | some E1 =>
      rw [e1] at hE
      have hE' : applyReqs new2.reverse E1 = some E := hE
      -- the registers of the head's part of the code's need are untouched by the requests of the tail
      have hEh : ∀ x ∈ flattenNeed h, HoonMap.get E x = HoonMap.get E1 x := fun x hx =>
        applyReqs_frame _ E1 E hE' x (fun p hp hin => hd x hx (W2.sub p (List.mem_reverse.1 hp) x hin).1)
      obtain ⟨F1, r1, A1, fr1⟩ := W1.semK O scry st tr a M E1 F H1 e1 hF'.1
        (fun x hx => (hFE x (mem_pair_left hx)).trans (hEh x hx))
      -- the conses of the head write nothing of the tail
      have fr1t : ∀ x, x ∈ flattenNeed tel ∨ x ∈ flattenNeed t → HoonMap.get F1 x = HoonMap.get F x := by
        intro x hx
        rcases hx with hx | hx
        · exact fr1 x (Or.inr ⟨tel_h x hx, tel_out x hx⟩)
        · exact fr1 x (Or.inr ⟨fun hin => hd x hin hx, Or.inl (ht x hx)⟩)
      have H2F1 : Holds tel b F1 := Holds.congr tel b F F1 (fun x hx => fr1t x (Or.inl hx)) hF'.2
      obtain ⟨F2, r2, A2, fr2⟩ := W2.semK O scry st tr b E1 E F1 (keep b M E1 H2 e1) hE' H2F1
        (fun x hx => (fr1t x (Or.inr hx)).trans (hFE x (mem_pair_right hx)))
      have A1' : Holds h a F2 := Holds.congr h a F1 F2
        (fun x hx => fr2 x (Or.inr ⟨fun hin => hd x hx hin, Or.inl (Nat.lt_of_lt_of_le (hh x hx) hle1)⟩)) A1
      refine ⟨F2, ?_, ⟨A1', A2⟩, fun x hx => ?_⟩
      · rw [runOps_seq r1 _ (plainOps_kon W2.konk).head]
        exact r2
      · rcases hx with hx | ⟨hn, hr⟩
        · rcases List.mem_append.1 hx with c | c
          · rw [fr2 x (Or.inr ⟨hed_t x c, Or.inl (hedlt x c)⟩), fr1 x (Or.inl c)]
          · rw [fr2 x (Or.inl c), fr1t x (Or.inl c)]
        · have hnh : x ∉ flattenNeed h := fun c => hn (mem_pair_left c)
          have hnt : x ∉ flattenNeed t := fun c => hn (mem_pair_right c)
          rw [fr2 x (Or.inr ⟨hnt, by omega⟩), fr1 x (Or.inr ⟨hnh, by omega⟩)]
  · intro v M hM hf
    obtain ⟨a, b, rfl, H1, H2⟩ := Holds.pair_inv hM
    have hf' : (fits h a && fits t b) = true := hf
    rw [Bool.and_eq_true] at hf'
    rw [List.reverse_append, applyReqs_append]
    have s1 := W1.sem2 a M H1 hf'.1
    cases e1 : applyReqs new1.reverse M with
    | none => rw [e1] at s1; cases s1
    | some E1 => exact W2.sem2 b E1 (keep b M E1 H2 e1) hf'.2

/-- **The spec moved to another need of the code and another entry need** over the same requests and conses:
the frame of the cases of the walk that are not `%pair` over `%pair`. -/
theorem WSpec.wrap {g g' g2 : Gen TM} {nedp ned ndp nd : Need} {new : List (Nat × Need)} {kon : List Pole}
    (W : WSpec g' nedp ndp new kon g2) (hg : ∃ n, g' = { g with re := n }) (hre : g.re ≤ g'.re)
    (hreg : ∀ x ∈ flattenNeed nd, x ∈ flattenNeed ndp ∨ x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re))
    (hsup : ∀ x ∈ flattenNeed ndp, x ∈ flattenNeed nd)
    (hsub : ∀ x ∈ flattenNeed nedp, x ∈ flattenNeed ned)
    (hnd : (flattenNeed nd).Nodup) (hnl : noLax nd = true)
    (hfree : ∀ x ∈ flattenNeed nd, x ∉ flattenNeed ndp → x ∉ flattenNeed nedp)
    (hlow : ∀ x ∈ flattenNeed nd, x ∉ flattenNeed ndp → x < g'.re)
    (hH : ∀ v M, Holds nd v M → Holds ndp v M)
    (hs1 : ∀ v F F2, Holds nd v F → Holds nedp v F2 →
      (∀ x, x ∉ flattenNeed nedp → x < g'.re → HoonMap.get F2 x = HoonMap.get F x) → Holds ned v F2)
    (hs2 : ∀ v M, Holds nd v M → fits ned v = true → fits nedp v = true) :
    WSpec g ned nd new kon g2 where
  gen := by
    obtain ⟨n, e⟩ := hg
    obtain ⟨n2, e2⟩ := W.gen
    exact ⟨n2, by rw [e2, e]⟩
  re_le := Nat.le_trans hre W.re_le
  regs := fun x hx => by
    rcases hreg x hx with h | h | h
    · rcases W.regs x h with h' | h'
      · exact Or.inl (hsub x h')
      · exact Or.inr ⟨Nat.le_trans hre h'.1, h'.2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h.1, Nat.lt_of_lt_of_le h.2 W.re_le⟩
  nodup := hnd
  nolax := hnl
  src := fun p hp => ⟨Nat.le_trans hre (W.src p hp).1, (W.src p hp).2.1, hsup _ (W.src p hp).2.2⟩
  sub := fun p hp x hx => ⟨hsub x (W.sub p hp x hx).1, fun hin => by
    by_cases h : x ∈ flattenNeed ndp
    · exact (W.sub p hp x hx).2 h
    · exact hfree x hin h (W.sub p hp x hx).1⟩
  konr := fun p hp x hx => ⟨(W.konr p hp x hx).1, (W.konr p hp x hx).2.imp (hsub x) (fun c => Nat.le_trans hre c)⟩
  konk := W.konk
  semK := fun O scry st tr v M E F hM hE hF hFE => by
    obtain ⟨F2, r2, A, fr⟩ := W.semK O scry st tr v M E F (hH v M hM) hE (hH v F hF)
      (fun x hx => hFE x (hsub x hx))
    refine ⟨F2, r2, hs1 v F F2 hF A (fun x hx hlt => fr x (Or.inr ⟨hx, Or.inl hlt⟩)), fun x hx => ?_⟩
    rcases hx with hx | ⟨hn, hr⟩
    · by_cases c : x ∈ flattenNeed ndp
      · exact fr x (Or.inl c)
      · exact fr x (Or.inr ⟨hfree x hx c, Or.inl (hlow x hx c)⟩)
    · exact fr x (Or.inr ⟨fun c => hn (hsub x c), hr.imp (fun c => Nat.lt_of_lt_of_le c hre) id⟩)
  sem2 := fun v M hM hf => W.sem2 v M (hH v M hM) (hs2 v M hM hf)

/-- **A `%both` of the shape**: the entry need keeps the whole noun in `r` (a register of the code's need, or a
new one) over the parts of a `%pair`. -/
theorem WSpec.both {g g' g2 : Gen TM} {nedp ned hed tel : Need} {new : List (Nat × Need)} {kon : List Pole}
    {r : Nat}
    (W : WSpec g' nedp (Need.pair hed tel) new kon g2) (hg : ∃ n, g' = { g with re := n }) (hre : g.re ≤ g'.re)
    (hr : r ∈ flattenNeed ned ∨ (g.re ≤ r ∧ r < g'.re))
    (hrn : r ∉ flattenNeed nedp) (hrlt : r < g'.re)
    (hsub : ∀ x ∈ flattenNeed nedp, x ∈ flattenNeed ned)
    (hs1 : ∀ a b E, Holds nedp (Noun.cell a b) E → HoonMap.get E r = some (some (Noun.cell a b)) →
      Holds ned (Noun.cell a b) E)
    (hs2 : ∀ a b, fits ned (Noun.cell a b) = true → fits nedp (Noun.cell a b) = true) :
    WSpec g ned (Need.both r hed tel) new kon g2 := by
  have hrk : r ∉ flattenNeed (Need.pair hed tel) := fun hin => by
    rcases W.regs r hin with h' | h'
    · exact hrn h'
    · omega
  refine W.wrap hg hre (fun x hx => ?_) (fun x hx => List.mem_cons_of_mem _ hx) hsub
    (List.nodup_cons.2 ⟨hrk, W.nodup⟩) W.nolax (fun x hx hn => ?_) (fun x hx hn => ?_) (fun v M hM => ?_)
    (fun v F F2 hF hp hfr => ?_) (fun v M hM hf => ?_)
  · rcases List.mem_cons.1 hx with e | h'
    · rw [e]
      rcases hr with h'' | h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr h'')
    · exact Or.inl h'
  · rcases List.mem_cons.1 hx with e | h'
    · rw [e]; exact hrn
    · exact absurd h' hn
  · rcases List.mem_cons.1 hx with e | h'
    · rw [e]; exact hrlt
    · exact absurd h' hn
  · obtain ⟨a, b, rfl, _, H1, H2⟩ := Holds.both_inv hM
    exact ⟨H1, H2⟩
  · obtain ⟨a, b, rfl, hr', _, _⟩ := Holds.both_inv hF
    exact hs1 a b F2 hp (by rw [hfr r hrn hrlt]; exact hr')
  · obtain ⟨a, b, rfl, _, _, _⟩ := Holds.both_inv hM
    exact hs2 a b hf

/-- **A cell of the shape against a whole register `r` of the code**: the entry need has the noun in parts
alone, `+whole-need` conses it (`K`), and the consed noun is moved to `r`. -/
theorem WSpec.cons {g g2 g3 : Gen TM} {ned h t hed tel bh bt : Need} {new : List (Nat × Need)}
    {kon ops : List Pole} {r w : Nat}
    (W : WSpec g (Need.pair h t) (Need.pair hed tel) new kon g2)
    (K : KonSem g2 g3 (Need.pair hed tel) (Need.both w bh bt) ops)
    (hfl : flattenNeed ned = r :: flattenNeed (Need.pair h t))
    (hr : r ∉ flattenNeed (Need.pair h t)) (hlt : ∀ x ∈ flattenNeed ned, x < g.re)
    (hs1 : ∀ a b X, Holds (Need.pair h t) (Noun.cell a b) X → HoonMap.get X r = some (some (Noun.cell a b)) →
      Holds ned (Noun.cell a b) X)
    (hs2 : ∀ a b, fits ned (Noun.cell a b) = true → fits (Need.pair h t) (Noun.cell a b) = true) :
    WSpec g ned (Need.pair hed tel) new (kon ++ ops ++ [Pole.mov w r]) g3 := by
  have hle := W.re_le
  have hle2 := K.re_le
  have hrn : r ∈ flattenNeed ned := by rw [hfl]; exact List.mem_cons_self ..
  have hsub : ∀ x ∈ flattenNeed (Need.pair h t), x ∈ flattenNeed ned := fun x hx => by
    rw [hfl]; exact List.mem_cons_of_mem _ hx
  have hrlt : r < g.re := hlt r hrn
  have hndlt : ∀ x ∈ flattenNeed (Need.pair hed tel), x < g2.re := fun x hx =>
    (W.regs x hx).elim (fun c => Nat.lt_of_lt_of_le (hlt x (hsub x c)) hle) (fun c => c.2)
  have hrnd : r ∉ flattenNeed (Need.pair hed tel) := fun c =>
    (W.regs r c).elim hr (fun d => absurd hrlt (Nat.not_lt.2 d.1))
  have hw : w ∈ flattenNeed (Need.both w bh bt) := List.mem_cons_self ..
  have hwlt : w < g3.re := (K.regsB w hw).elim (fun c => Nat.lt_of_lt_of_le (hndlt w c) hle2) (fun c => c.2)
  have hwin : w ∈ flattenNeed ned ∨ g.re ≤ w := (K.regsB w hw).elim
    (fun c => (W.regs w c).imp (hsub w) (fun d => d.1)) (fun c => Or.inr (Nat.le_trans hle c.1))
  refine
    { gen := ?_, re_le := Nat.le_trans hle hle2, regs := ?_, nodup := W.nodup, nolax := W.nolax, src := ?_,
      sub := ?_, konr := ?_, konk := ?_, semK := ?_, sem2 := ?_ }
  · obtain ⟨n, e⟩ := W.gen
    obtain ⟨n3, e3⟩ := K.gen
    exact ⟨n3, by rw [e3, e]⟩
  · exact fun x hx => (W.regs x hx).imp (hsub x) (fun c => ⟨c.1, Nat.lt_of_lt_of_le c.2 hle2⟩)
  · exact fun p hp => ⟨(W.src p hp).1, Nat.lt_of_lt_of_le (W.src p hp).2.1 hle2, (W.src p hp).2.2⟩
  · exact fun p hp x hx => ⟨hsub x (W.sub p hp x hx).1, (W.sub p hp x hx).2⟩
  · intro o ho x hx
    rcases List.mem_append.1 ho with ho | ho
    · rcases List.mem_append.1 ho with ho | ho
      · obtain ⟨c1, c2⟩ := W.konr o ho x hx
        exact ⟨Nat.lt_of_lt_of_le c1 hle2, c2.imp (hsub x) id⟩
      · obtain ⟨c1, c2⟩ := K.regs o ho x hx
        refine ⟨c1, ?_⟩
        rcases c2 with c | c
        · exact (W.regs x c).imp (hsub x) (fun d => d.1)
        · exact Or.inr (Nat.le_trans hle c)
    · have e : o = Pole.mov w r := List.mem_singleton.1 ho
      subst e
      simp [Opt.poleRegs] at hx
      rcases hx with e | e
      · rw [e]; exact ⟨hwlt, hwin⟩
      · rw [e]; exact ⟨Nat.lt_of_lt_of_le hrlt (Nat.le_trans hle hle2), Or.inl hrn⟩
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · rcases List.mem_append.1 ho with ho | ho
      · exact W.konk o ho
      · obtain ⟨a, b, d, e⟩ := K.kind o ho
        exact Or.inl ⟨a, b, d, e⟩
    · exact Or.inr ⟨w, r, List.mem_singleton.1 ho⟩
  · intro σ O scry st tr v M E F hM hE hF hFE
    obtain ⟨a, b, rfl, _, _⟩ := Holds.pair_inv hM
    obtain ⟨F1, r1, A1, fr1⟩ := W.semK O scry st tr _ M E F hM hE hF (fun x hx => hFE x (hsub x hx))
    have hF1 : Holds (Need.pair hed tel) (Noun.cell a b) F1 :=
      Holds.congr _ _ F F1 (fun x hx => fr1 x (Or.inl hx)) hF
    obtain ⟨F2, r2, fr2, A2⟩ := K.sem O scry st tr _ F1 hF1
    have hgw : HoonMap.get F2 w = some (some (Noun.cell a b)) := A2.1
    refine ⟨HoonMap.put F2 r (some (Noun.cell a b)), ?_, ?_, fun x hx => ?_⟩
    · exact runOps_snoc_mov r (by rw [runOps_seq r1 _ K.plain.head]; exact r2) hgw
    · refine hs1 a b _ (Holds.congr _ _ F1 _ (fun x hx => ?_) A1) (by rw [HoonMap.get_put, ite_eq_left rfl])
      have hxr : x ≠ r := fun e => hr (e ▸ hx)
      rw [HoonMap.get_put, ite_eq_right hxr, fr2 x (Or.inl (Nat.lt_of_lt_of_le (hlt x (hsub x hx)) hle))]
    · have hxr : x ≠ r := by
        rcases hx with c | c
        · exact fun e => hrnd (e ▸ c)
        · exact fun e => c.1 (e ▸ hrn)
      rw [HoonMap.get_put, ite_eq_right hxr]
      rcases hx with c | ⟨hn, hrr⟩
      · rw [fr2 x (Or.inl (hndlt x c)), fr1 x (Or.inl c)]
      · rw [fr2 x (by omega), fr1 x (Or.inr ⟨fun c => hn (hsub x c), by omega⟩)]
  · intro v M hM hf
    obtain ⟨a, b, rfl, _, _⟩ := Holds.pair_inv hM
    exact W.sem2 _ M hM (hs2 a b hf)

/-! ## 3. The walk -/

/-- The end of the walk at a cell with no cons: the node `mk` of the two halves. -/
def tailPlain (mk : Need → Need → Need) (hed tel : Need) (r2 : List (Nat × Need)) (k2 : List Pole) :
    CM TM (Need × List (Nat × Need) × List Pole) :=
  if hed = Need.none ∧ tel = Need.none then crashM else pure (mk hed tel, r2, k2)

/-- The end of the walk at a cell of the shape against a whole register `w0` of the code: `+whole-need` of the
cell of the entry need, and the move of the consed noun. -/
def tailCons (w0 : Nat) (hed tel : Need) (r2 : List (Nat × Need)) (k2 : List Pole) :
    CM TM (Need × List (Nat × Need) × List Pole) :=
  if hed = Need.none ∧ tel = Need.none then crashM else do
    let (bot, ops) ← wholeNeed (Need.pair hed tel)
    match bot with
    | Need.both r _ _ => pure (Need.pair hed tel, r2, k2 ++ ops ++ [Pole.mov r w0])
    | _ => crashM

theorem tailPlain_inv {mk : Need → Need → Need} {hed tel : Need} {r2 : List (Nat × Need)} {k2 : List Pole}
    {g g2 : Gen TM} {nd : Need} {req' : List (Nat × Need)} {kon' : List Pole}
    (h : tailPlain mk hed tel r2 k2 g = some ((nd, req', kon'), g2)) :
    nd = mk hed tel ∧ req' = r2 ∧ kon' = k2 ∧ g2 = g := by
  unfold tailPlain at h
  by_cases c : hed = Need.none ∧ tel = Need.none
  · rw [ite_eq_left c] at h; cases h
  · rw [ite_eq_right c] at h
    have e : some ((mk hed tel, r2, k2), g) = some ((nd, req', kon'), g2) := h
    cases e
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem tailCons_inv {w0 : Nat} {hed tel : Need} {r2 : List (Nat × Need)} {k2 : List Pole}
    {g g3 : Gen TM} {nd : Need} {req' : List (Nat × Need)} {kon' : List Pole}
    (h : tailCons w0 hed tel r2 k2 g = some ((nd, req', kon'), g3)) :
    ∃ w bh bt ops, wholeNeed (Need.pair hed tel) g = some ((Need.both w bh bt, ops), g3) ∧
      nd = Need.pair hed tel ∧ req' = r2 ∧ kon' = k2 ++ ops ++ [Pole.mov w w0] := by
  unfold tailCons at h
  by_cases c : hed = Need.none ∧ tel = Need.none
  · rw [ite_eq_left c] at h; cases h
  · rw [ite_eq_right c] at h
    obtain ⟨⟨bot, ops⟩, g1, hw, h⟩ := bindC_some h
    cases bot with
    | both w bh bt =>
      have e : some ((Need.pair hed tel, r2, k2 ++ ops ++ [Pole.mov w w0]), g1) = some ((nd, req', kon'), g3) := h
      cases e
      exact ⟨w, bh, bt, ops, hw, rfl, rfl, rfl⟩
    | none => cases h
    | this _ => cases h
    | pair _ _ => cases h
    | lax _ _ _ _ => cases h

/-- The two walks of a `%pair` or a `%both` of the shape (`go` of `coerceSoftW`), `F` what is made of them. -/
theorem coerceSoftW_go {p q : NeedOrd} {h t : Need} {req : List (Nat × Need)} {kon : List Pole} {g g2 : Gen TM}
    {α : Type} {F : Need → Need → List (Nat × Need) → List Pole → CM TM α} {out : α}
    (hrun : (do
        let (hed, req1, kon1) ← coerceSoftW p h req kon
        let (tel, req2, kon2) ← coerceSoftW q t req1 kon1
        F hed tel req2 kon2 : CM TM α) g = some (out, g2))
    (ihp : ∀ (req : List (Nat × Need)) (kon : List Pole) (g g1 : Gen TM) (nd : Need) (req' : List (Nat × Need))
      (kon' : List Pole), coerceSoftW p h req kon g = some ((nd, req', kon'), g1) →
      (∀ r ∈ flattenNeed h, r < g.re) → (flattenNeed h).Nodup →
      ∃ new newk, req' = new ++ req ∧ kon' = kon ++ newk ∧ WSpec g h nd new newk g1)
    (ihq : ∀ (req : List (Nat × Need)) (kon : List Pole) (g g1 : Gen TM) (nd : Need) (req' : List (Nat × Need))
      (kon' : List Pole), coerceSoftW q t req kon g = some ((nd, req', kon'), g1) →
      (∀ r ∈ flattenNeed t, r < g.re) → (flattenNeed t).Nodup →
      ∃ new newk, req' = new ++ req ∧ kon' = kon ++ newk ∧ WSpec g t nd new newk g1)
    (hh : ∀ r ∈ flattenNeed h, r < g.re) (ht : ∀ r ∈ flattenNeed t, r < g.re)
    (hnh : (flattenNeed h).Nodup) (hnt : (flattenNeed t).Nodup)
    (hd : ∀ x ∈ flattenNeed h, x ∉ flattenNeed t) :
    ∃ hed tel new newk g1, WSpec g (Need.pair h t) (Need.pair hed tel) new newk g1 ∧
      F hed tel (new ++ req) (kon ++ newk) g1 = some (out, g2) := by
  obtain ⟨⟨hed, req1, kon1⟩, g1, e1, hrun⟩ := bindC_some hrun
  obtain ⟨⟨tel, req2, kon2⟩, g2', e2, hrun⟩ := bindC_some hrun
  obtain ⟨new1, k1, rfl, rfl, W1⟩ := ihp req kon g g1 hed req1 kon1 e1 hh hnh
  obtain ⟨new2, k2, rfl, rfl, W2⟩ := ihq (new1 ++ req) (kon ++ k1) g1 g2' tel req2 kon2 e2
    (fun r hr => Nat.lt_of_lt_of_le (ht r hr) W1.re_le) hnt
  refine ⟨hed, tel, new2 ++ new1, k1 ++ k2, g2', WSpec.pair W1 W2 hh ht hd, ?_⟩
  have ea : (new2 ++ new1) ++ req = new2 ++ (new1 ++ req) := List.append_assoc _ _ _
  have eb : kon ++ (k1 ++ k2) = (kon ++ k1) ++ k2 := (List.append_assoc _ _ _).symm
  rw [ea, eb]
  exact hrun

/-- **The law of the walk of `+coerce-soft`**: from a need of the code whose registers are apart and below
`re-gen`, the requests made are put in front of those handed in, the conses made behind those handed in, and
`WSpec` holds of them. -/
theorem coerceSoftW_spec : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (kon : List Pole)
    (g g1 : Gen TM) (nd : Need) (req' : List (Nat × Need)) (kon' : List Pole),
    coerceSoftW np ned req kon g = some ((nd, req', kon'), g1) →
    (∀ r ∈ flattenNeed ned, r < g.re) → (flattenNeed ned).Nodup →
    ∃ new newk, req' = new ++ req ∧ kon' = kon ++ newk ∧ WSpec g ned nd new newk g1
  | NeedOrd.none, ned, req, kon, g, g1, nd, req', kon', h, _, _ => by
    by_cases e : ned = Need.none
    · subst e
      have h' : some ((Need.none, req, kon), g) = some ((nd, req', kon'), g1) := h
      cases h'
      exact ⟨[], [], rfl, (List.append_nil _).symm, WSpec.none g⟩
    · simp [coerceSoftW, e, crashM] at h
  | NeedOrd.lax _ _, ned, req, kon, g, g1, nd, req', kon', h, _, _ => by simp [coerceSoftW, crashM] at h
  | NeedOrd.this, ned, req, kon, g, g1, nd, req', kon', h, hlt, hnd => by
    cases ned with
    | this r =>
      have h' : some ((Need.this r, req, kon), g) = some ((nd, req', kon'), g1) := h
      cases h'
      exact ⟨[], [], rfl, (List.append_nil _).symm, WSpec.this g r⟩
    | none =>
      have h' : some ((Need.this g.re, req, kon), { g with re := g.re + 1 }) = some ((nd, req', kon'), g1) := h
      cases h'
      exact ⟨[], [], rfl, (List.append_nil _).symm, WSpec.fresh g⟩
    | pair a b =>
      have h' : some ((Need.this g.re, (g.re, Need.pair a b) :: req, kon), { g with re := g.re + 1 }) =
        some ((nd, req', kon'), g1) := h
      cases h'
      exact ⟨[(g.re, Need.pair a b)], [], rfl, (List.append_nil _).symm, WSpec.ask g _ hlt hnd⟩
    | both r a b =>
      have h' : some ((Need.this g.re, (g.re, Need.both r a b) :: req, kon), { g with re := g.re + 1 }) =
        some ((nd, req', kon'), g1) := h
      cases h'
      exact ⟨[(g.re, Need.both r a b)], [], rfl, (List.append_nil _).symm, WSpec.ask g _ hlt hnd⟩
    | lax x r a b =>
      have h' : some ((Need.this g.re, (g.re, Need.lax x r a b) :: req, kon), { g with re := g.re + 1 }) =
        some ((nd, req', kon'), g1) := h
      cases h'
      exact ⟨[(g.re, Need.lax x r a b)], [], rfl, (List.append_nil _).symm, WSpec.ask g _ hlt hnd⟩
  | NeedOrd.pair p q, ned, req, kon, g, g1, nd, req', kon', h, hlt, hnd => by
    cases ned with
    | none =>
      obtain ⟨hed, tel, new, newk, g2, W, htail⟩ := coerceSoftW_go (F := tailPlain Need.pair) h
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec p Need.none req kon g g1 nd req' kon')
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec q Need.none req kon g g1 nd req' kon')
        (fun r hr => by simp [flattenNeed] at hr) (fun r hr => by simp [flattenNeed] at hr)
        (by simp [flattenNeed]) (by simp [flattenNeed]) (fun x hx => by simp [flattenNeed] at hx)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv htail
      refine ⟨new, newk, rfl, rfl, W.wrap ⟨g.re, rfl⟩ (Nat.le_refl _) (fun x hx => Or.inl hx) (fun x hx => hx)
        (fun x hx => by simp [flattenNeed] at hx) W.nodup W.nolax (fun x hx hn => absurd hx hn)
        (fun x hx hn => absurd hx hn) (fun v M hM => hM) (fun v F F2 _ _ _ => Holds.none v F2)
        (fun v M hM _ => ?_)⟩
      obtain ⟨a, b, rfl, _, _⟩ := Holds.pair_inv hM
      rfl
    | pair a b =>
      have hnd' : (flattenNeed a ++ flattenNeed b).Nodup := hnd
      obtain ⟨na, nb, hdj⟩ := List.nodup_append.1 hnd'
      obtain ⟨hed, tel, new, newk, g2, W, htail⟩ := coerceSoftW_go (F := tailPlain Need.pair) h
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec p a req kon g g1 nd req' kon')
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec q b req kon g g1 nd req' kon')
        (fun r hr => hlt r (mem_pair_left hr)) (fun r hr => hlt r (mem_pair_right hr)) na nb
        (fun x hx hy => hdj x hx x hy rfl)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv htail
      exact ⟨new, newk, rfl, rfl, W⟩
    | this r =>
      obtain ⟨hed, tel, new, newk, g2, W, htail⟩ := coerceSoftW_go (F := tailCons r) h
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec p Need.none req kon g g1 nd req' kon')
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec q Need.none req kon g g1 nd req' kon')
        (fun r hr => by simp [flattenNeed] at hr) (fun r hr => by simp [flattenNeed] at hr)
        (by simp [flattenNeed]) (by simp [flattenNeed]) (fun x hx => by simp [flattenNeed] at hx)
      obtain ⟨w, bh, bt, ops, hwn, rfl, rfl, rfl⟩ := tailCons_inv htail
      have K := wholeNeed_sem _ g2 g1 _ ops hwn (fun x hx =>
        (W.regs x hx).elim (fun c => by simp [flattenNeed] at c) (fun c => c.2))
      exact ⟨new, newk ++ ops ++ [Pole.mov w r], rfl, by simp only [List.append_assoc],
        W.cons K rfl (by simp [flattenNeed]) hlt (fun a b X _ hr => hr) (fun a b _ => rfl)⟩
    | both r a b =>
      have hnd' : (r :: (flattenNeed a ++ flattenNeed b)).Nodup := hnd
      obtain ⟨hr, hab⟩ := List.nodup_cons.1 hnd'
      obtain ⟨na, nb, hdj⟩ := List.nodup_append.1 hab
      have hlt' : ∀ x ∈ flattenNeed (Need.pair a b), x < g.re := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      obtain ⟨hed, tel, new, newk, g2, W, htail⟩ := coerceSoftW_go (F := tailCons r) h
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec p a req kon g g1 nd req' kon')
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec q b req kon g g1 nd req' kon')
        (fun x hx => hlt' x (mem_pair_left hx)) (fun x hx => hlt' x (mem_pair_right hx)) na nb
        (fun x hx hy => hdj x hx x hy rfl)
      obtain ⟨w, bh, bt, ops, hwn, rfl, rfl, rfl⟩ := tailCons_inv htail
      have K := wholeNeed_sem _ g2 g1 _ ops hwn (fun x hx =>
        (W.regs x hx).elim (fun c => Nat.lt_of_lt_of_le (hlt' x c) W.re_le) (fun c => c.2))
      exact ⟨new, newk ++ ops ++ [Pole.mov w r], rfl, by simp only [List.append_assoc],
        W.cons K rfl hr hlt (fun x y X hp hr' => ⟨hr', hp.1, hp.2⟩) (fun x y hf => hf)⟩
    | lax x r a b => simp [coerceSoftW, crashM] at h
  | NeedOrd.both p q, ned, req, kon, g, g1, nd, req', kon', h, hlt, hnd => by
    cases ned with
    | none =>
      obtain ⟨hed, tel, new, newk, g2, W, htail⟩ := coerceSoftW_go (F := tailPlain (Need.both g.re))
        (g := { g with re := g.re + 1 }) h
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec p Need.none req kon g g1 nd req' kon')
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec q Need.none req kon g g1 nd req' kon')
        (fun r hr => by simp [flattenNeed] at hr) (fun r hr => by simp [flattenNeed] at hr)
        (by simp [flattenNeed]) (by simp [flattenNeed]) (fun x hx => by simp [flattenNeed] at hx)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv htail
      exact ⟨new, newk, rfl, rfl, W.both ⟨g.re + 1, rfl⟩ (Nat.le_succ _)
        (Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
        (by simp [flattenNeed]) (Nat.lt_succ_self _) (fun x hx => by simp [flattenNeed] at hx)
        (fun a b E _ _ => trivial) (fun a b _ => rfl)⟩
    | this r =>
      obtain ⟨hed, tel, new, newk, g2, W, htail⟩ := coerceSoftW_go (F := tailPlain (Need.both r)) h
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec p Need.none req kon g g1 nd req' kon')
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec q Need.none req kon g g1 nd req' kon')
        (fun r hr => by simp [flattenNeed] at hr) (fun r hr => by simp [flattenNeed] at hr)
        (by simp [flattenNeed]) (by simp [flattenNeed]) (fun x hx => by simp [flattenNeed] at hx)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv htail
      exact ⟨new, newk, rfl, rfl, W.both ⟨g.re, rfl⟩ (Nat.le_refl _) (Or.inl (by simp [flattenNeed]))
        (by simp [flattenNeed]) (hlt r (by simp [flattenNeed])) (fun x hx => by simp [flattenNeed] at hx)
        (fun a b E _ hr => hr) (fun a b _ => rfl)⟩
    | pair a b =>
      have hnd' : (flattenNeed a ++ flattenNeed b).Nodup := hnd
      obtain ⟨na, nb, hdj⟩ := List.nodup_append.1 hnd'
      obtain ⟨hed, tel, new, newk, g2, W, htail⟩ := coerceSoftW_go (F := tailPlain (Need.both g.re))
        (g := { g with re := g.re + 1 }) h
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec p a req kon g g1 nd req' kon')
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec q b req kon g g1 nd req' kon')
        (fun r hr => Nat.lt_succ_of_lt (hlt r (mem_pair_left hr)))
        (fun r hr => Nat.lt_succ_of_lt (hlt r (mem_pair_right hr))) na nb
        (fun x hx hy => hdj x hx x hy rfl)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv htail
      exact ⟨new, newk, rfl, rfl, W.both ⟨g.re + 1, rfl⟩ (Nat.le_succ _)
        (Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
        (fun hin => Nat.lt_irrefl _ (hlt _ hin)) (Nat.lt_succ_self _) (fun x hx => hx)
        (fun a b E hp _ => hp) (fun a b hf => hf)⟩
    | both r a b =>
      have hnd' : (r :: (flattenNeed a ++ flattenNeed b)).Nodup := hnd
      obtain ⟨hr, hab⟩ := List.nodup_cons.1 hnd'
      obtain ⟨na, nb, hdj⟩ := List.nodup_append.1 hab
      obtain ⟨hed, tel, new, newk, g2, W, htail⟩ := coerceSoftW_go (F := tailPlain (Need.both r)) h
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec p a req kon g g1 nd req' kon')
        (fun req kon g g1 nd req' kon' => coerceSoftW_spec q b req kon g g1 nd req' kon')
        (fun x hx => hlt x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
        (fun x hx => hlt x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) na nb
        (fun x hx hy => hdj x hx x hy rfl)
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tailPlain_inv htail
      exact ⟨new, newk, rfl, rfl, W.both ⟨g.re, rfl⟩ (Nat.le_refl _) (Or.inl (List.mem_cons_self ..)) hr
        (hlt r (List.mem_cons_self ..)) (fun x hx => List.mem_cons_of_mem _ hx)
        (fun a b E hp hr' => ⟨hr', hp.1, hp.2⟩) (fun a b hf => hf)⟩
    | lax x r a b => simp [coerceSoftW, crashM] at h

end Formalization.SkaModel.RunSpec

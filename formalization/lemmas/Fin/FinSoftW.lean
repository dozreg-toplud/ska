import lemmas.Fin.FinOk4

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SOFT), part one: the walk of `+coerce-soft` (track FIN, run three, 2026-12-17)

`coerceSoftW np ned req` (the model of Hoon lines 6679 to 6726, `Run/Model/Ska/CoerceSoftArm.lean`) walks the
pessimized shape `np` and the need `ned` of the code together and answers the entry need `nd` and the requests:
a request `(r, n)` says that the register `r` of `nd` holds a noun that the code wants taken apart by the need
`n`.  This file is the law of the walk alone (`coerceSoftW_spec`, `WSpec`); no block is read here.

* The walk changes `re-gen` only.
* Every register of `nd` is a register of `ned` or a new one; they are apart; `nd` has no `%lax`.
* The source of a request is a new register of `nd`; the registers of its need are registers of `ned` and none
  of `nd`.
* The meaning (`sem1`, `sem2`), with `Holds` of `RunS/RunJoin.lean` and `applyReqs` (the requests honoured in the
  order they were made: read the source, fill the need): on a store that holds the parts of a noun by `nd`, if
  the requests all go through the store holds the parts of the noun by `ned`; and they all go through when the
  noun fits `ned`. -/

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
need `nd`, the requests `new` it made (the last made first) and the state `g1`. -/
structure WSpec (g : Gen TM) (ned nd : Need) (new : List (Nat × Need)) (g1 : Gen TM) : Prop where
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
  /-- Where the requests go through, the store holds the parts by the code's need. -/
  sem1 : ∀ (v : Noun) (M E : Regs), Holds nd v M → applyReqs new.reverse M = some E → Holds ned v E
  /-- They go through when the noun fits the code's need. -/
  sem2 : ∀ (v : Noun) (M : Regs), Holds nd v M → fits ned v = true → (applyReqs new.reverse M).isSome = true

theorem WSpec.none (g : Gen TM) : WSpec g Need.none Need.none [] g where
  gen := ⟨g.re, rfl⟩
  re_le := Nat.le_refl _
  regs := fun x hx => by simp [flattenNeed] at hx
  nodup := by simp [flattenNeed]
  nolax := rfl
  src := fun p hp => by cases hp
  sub := fun p hp => by cases hp
  sem1 := fun v M E _ _ => Holds.none v E
  sem2 := fun v M _ _ => rfl

theorem WSpec.this (g : Gen TM) (r : Nat) : WSpec g (Need.this r) (Need.this r) [] g where
  gen := ⟨g.re, rfl⟩
  re_le := Nat.le_refl _
  regs := fun x hx => Or.inl hx
  nodup := by simp [flattenNeed]
  nolax := rfl
  src := fun p hp => by cases hp
  sub := fun p hp => by cases hp
  sem1 := fun v M E hM hE => by
    have h' : some M = some E := hE
    cases h'; exact hM
  sem2 := fun v M _ _ => rfl

theorem WSpec.fresh (g : Gen TM) : WSpec g Need.none (Need.this g.re) [] { g with re := g.re + 1 } where
  gen := ⟨g.re + 1, rfl⟩
  re_le := Nat.le_succ _
  regs := fun x hx => by
    have e : x = g.re := by simpa [flattenNeed] using hx
    exact Or.inr ⟨by rw [e]; exact Nat.le_refl _, by rw [e]; exact Nat.lt_succ_self _⟩
  nodup := by simp [flattenNeed]
  nolax := rfl
  src := fun p hp => by cases hp
  sub := fun p hp => by cases hp
  sem1 := fun v M E _ _ => Holds.none v E
  sem2 := fun v M _ _ => rfl

/-- The one place a request is made: the shape wants the noun whole and the code wants parts of it. -/
theorem WSpec.ask (g : Gen TM) (n : Need) (hn : ∀ x ∈ flattenNeed n, x < g.re) (hnd : (flattenNeed n).Nodup) :
    WSpec g n (Need.this g.re) [(g.re, n)] { g with re := g.re + 1 } where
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
  sem1 := fun v M E hM hE => by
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
      exact holds_fill whole n v M _ e hnd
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

/-- **A `%pair` of the shape over a `%pair` of the code's need**: the two walks one after the other. -/
theorem WSpec.pair {g g1 g2 : Gen TM} {h t hed tel : Need} {new1 new2 : List (Nat × Need)}
    (W1 : WSpec g h hed new1 g1) (W2 : WSpec g1 t tel new2 g2)
    (hh : ∀ r ∈ flattenNeed h, r < g.re) (ht : ∀ r ∈ flattenNeed t, r < g.re)
    (hd : ∀ x ∈ flattenNeed h, x ∉ flattenNeed t) :
    WSpec g (Need.pair h t) (Need.pair hed tel) (new2 ++ new1) g2 := by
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
  -- the tail's entry need is held across the requests of the head
  have keep : ∀ (b : Noun) (M E1 : Regs), Holds tel b M → applyReqs new1.reverse M = some E1 → Holds tel b E1 :=
    fun b M E1 H2 e1 => Holds.congr tel b M E1 (fun x hx => applyReqs_frame _ M E1 e1 x
      (fun p hp hin => tel_h x hx (W1.sub p (List.mem_reverse.1 hp) x hin).1)) H2
  refine
    { gen := ?_, re_le := Nat.le_trans hle1 hle2, regs := ?_, nodup := ?_, nolax := ?_, src := ?_, sub := ?_,
      sem1 := ?_, sem2 := ?_ }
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
  · intro v M E hM hE
    obtain ⟨a, b, rfl, H1, H2⟩ := Holds.pair_inv hM
    rw [List.reverse_append, applyReqs_append] at hE
    cases e1 : applyReqs new1.reverse M with
    | none => rw [e1] at hE; cases hE
    | some E1 =>
      rw [e1] at hE
      have hE' : applyReqs new2.reverse E1 = some E := hE
      have A1 : Holds h a E1 := W1.sem1 a M E1 H1 e1
      have A2 : Holds t b E := W2.sem1 b E1 E (keep b M E1 H2 e1) hE'
      have A1' : Holds h a E := Holds.congr h a E1 E (fun x hx => applyReqs_frame _ E1 E hE' x
        (fun p hp hin => hd x hx (W2.sub p (List.mem_reverse.1 hp) x hin).1)) A1
      exact ⟨A1', A2⟩
  · intro v M hM hf
    obtain ⟨a, b, rfl, H1, H2⟩ := Holds.pair_inv hM
    have hf' : (fits h a && fits t b) = true := hf
    rw [Bool.and_eq_true] at hf'
    rw [List.reverse_append, applyReqs_append]
    have s1 := W1.sem2 a M H1 hf'.1
    cases e1 : applyReqs new1.reverse M with
    | none => rw [e1] at s1; cases s1
    | some E1 => exact W2.sem2 b E1 (keep b M E1 H2 e1) hf'.2

/-- **The spec moved to another need of the code and another entry need** over the same requests: the frame of
the cases of the walk that are not `%pair` over `%pair`. -/
theorem WSpec.wrap {g g' g2 : Gen TM} {nedp ned ndp nd : Need} {new : List (Nat × Need)}
    (W : WSpec g' nedp ndp new g2) (hg : ∃ n, g' = { g with re := n }) (hre : g.re ≤ g'.re)
    (hreg : ∀ x ∈ flattenNeed nd, x ∈ flattenNeed ndp ∨ x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re))
    (hsup : ∀ x ∈ flattenNeed ndp, x ∈ flattenNeed nd)
    (hsub : ∀ x ∈ flattenNeed nedp, x ∈ flattenNeed ned)
    (hnd : (flattenNeed nd).Nodup) (hnl : noLax nd = true)
    (hfree : ∀ x ∈ flattenNeed nd, x ∉ flattenNeed ndp → x ∉ flattenNeed nedp)
    (hH : ∀ v M, Holds nd v M → Holds ndp v M)
    (hs1 : ∀ v M E, Holds nd v M → Holds nedp v E →
      (∀ x, x ∉ flattenNeed nedp → HoonMap.get E x = HoonMap.get M x) → Holds ned v E)
    (hs2 : ∀ v M, Holds nd v M → fits ned v = true → fits nedp v = true) :
    WSpec g ned nd new g2 where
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
  sem1 := fun v M E hM hE => hs1 v M E hM (W.sem1 v M E (hH v M hM) hE)
    (fun x hx => applyReqs_frame _ M E hE x (fun p hp hin => hx (W.sub p (List.mem_reverse.1 hp) x hin).1))
  sem2 := fun v M hM hf => W.sem2 v M (hH v M hM) (hs2 v M hM hf)

/-- **A `%both` of the shape**: the entry need keeps the whole noun in `r` (a register of the code's need, or a
new one) over the parts of a `%pair`. -/
theorem WSpec.both {g g' g2 : Gen TM} {nedp ned hed tel : Need} {new : List (Nat × Need)} {r : Nat}
    (W : WSpec g' nedp (Need.pair hed tel) new g2) (hg : ∃ n, g' = { g with re := n }) (hre : g.re ≤ g'.re)
    (hr : r ∈ flattenNeed ned ∨ (g.re ≤ r ∧ r < g'.re))
    (hrn : r ∉ flattenNeed nedp) (hrlt : r < g'.re)
    (hsub : ∀ x ∈ flattenNeed nedp, x ∈ flattenNeed ned)
    (hs1 : ∀ a b E, Holds nedp (Noun.cell a b) E → HoonMap.get E r = some (some (Noun.cell a b)) →
      Holds ned (Noun.cell a b) E)
    (hs2 : ∀ a b, fits ned (Noun.cell a b) = true → fits nedp (Noun.cell a b) = true) :
    WSpec g ned (Need.both r hed tel) new g2 := by
  have hrk : r ∉ flattenNeed (Need.pair hed tel) := fun hin => by
    rcases W.regs r hin with h' | h'
    · exact hrn h'
    · omega
  refine W.wrap hg hre (fun x hx => ?_) (fun x hx => List.mem_cons_of_mem _ hx) hsub
    (List.nodup_cons.2 ⟨hrk, W.nodup⟩) W.nolax (fun x hx hn => ?_) (fun v M hM => ?_) (fun v M E hM hp hfr => ?_)
    (fun v M hM hf => ?_)
  · rcases List.mem_cons.1 hx with e | h'
    · rw [e]
      rcases hr with h'' | h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr h'')
    · exact Or.inl h'
  · rcases List.mem_cons.1 hx with e | h'
    · rw [e]; exact hrn
    · exact absurd h' hn
  · obtain ⟨a, b, rfl, _, H1, H2⟩ := Holds.both_inv hM
    exact ⟨H1, H2⟩
  · obtain ⟨a, b, rfl, hr', _, _⟩ := Holds.both_inv hM
    exact hs1 a b E hp (by rw [hfr r hrn]; exact hr')
  · obtain ⟨a, b, rfl, _, _, _⟩ := Holds.both_inv hM
    exact hs2 a b hf

/-! ## 3. The walk -/

/-- The two walks of a `%pair` or a `%both` of the shape (`go` of `coerceSoftW`), `mk` the node made. -/
theorem coerceSoftW_go {p q : NeedOrd} {h t : Need} {req : List (Nat × Need)} {g g2 : Gen TM}
    {mk : Need → Need → Need} {nd : Need} {req' : List (Nat × Need)}
    (hrun : (do
        let (hed, req1) ← coerceSoftW p h req
        let (tel, req2) ← coerceSoftW q t req1
        if hed = Need.none ∧ tel = Need.none then crashM else pure (mk hed tel, req2) :
          CM TM (Need × List (Nat × Need))) g = some ((nd, req'), g2))
    (ihp : ∀ (req : List (Nat × Need)) (g g1 : Gen TM) (nd : Need) (req' : List (Nat × Need)),
      coerceSoftW p h req g = some ((nd, req'), g1) → (∀ r ∈ flattenNeed h, r < g.re) → (flattenNeed h).Nodup →
      ∃ new, req' = new ++ req ∧ WSpec g h nd new g1)
    (ihq : ∀ (req : List (Nat × Need)) (g g1 : Gen TM) (nd : Need) (req' : List (Nat × Need)),
      coerceSoftW q t req g = some ((nd, req'), g1) → (∀ r ∈ flattenNeed t, r < g.re) → (flattenNeed t).Nodup →
      ∃ new, req' = new ++ req ∧ WSpec g t nd new g1)
    (hh : ∀ r ∈ flattenNeed h, r < g.re) (ht : ∀ r ∈ flattenNeed t, r < g.re)
    (hnh : (flattenNeed h).Nodup) (hnt : (flattenNeed t).Nodup)
    (hd : ∀ x ∈ flattenNeed h, x ∉ flattenNeed t) :
    ∃ hed tel new, nd = mk hed tel ∧ req' = new ++ req ∧
      WSpec g (Need.pair h t) (Need.pair hed tel) new g2 := by
  obtain ⟨⟨hed, req1⟩, g1, e1, hrun⟩ := bindC_some hrun
  obtain ⟨⟨tel, req2⟩, g2', e2, hrun⟩ := bindC_some hrun
  obtain ⟨new1, rfl, W1⟩ := ihp req g g1 hed req1 e1 hh hnh
  obtain ⟨new2, rfl, W2⟩ := ihq (new1 ++ req) g1 g2' tel req2 e2
    (fun r hr => Nat.lt_of_lt_of_le (ht r hr) W1.re_le) hnt
  by_cases c : hed = Need.none ∧ tel = Need.none
  · have hrun' : (crashM : CM TM (Need × List (Nat × Need))) g2' = some ((nd, req'), g2) := by
      simpa [c] using hrun
    cases hrun'
  · have hrun' : some ((mk hed tel, new2 ++ (new1 ++ req)), g2') = some ((nd, req'), g2) := by
      have h0 : (if hed = Need.none ∧ tel = Need.none then crashM else pure (mk hed tel, new2 ++ (new1 ++ req)) :
        CM TM (Need × List (Nat × Need))) g2' = some ((nd, req'), g2) := hrun
      rw [if_neg c] at h0
      exact h0
    cases hrun'
    exact ⟨hed, tel, new2 ++ new1, rfl, (List.append_assoc _ _ _).symm, WSpec.pair W1 W2 hh ht hd⟩

theorem mem_pair_left {h t : Need} {x : Nat} (hx : x ∈ flattenNeed h) : x ∈ flattenNeed (Need.pair h t) :=
  List.mem_append_left _ hx

theorem mem_pair_right {h t : Need} {x : Nat} (hx : x ∈ flattenNeed t) : x ∈ flattenNeed (Need.pair h t) :=
  List.mem_append_right _ hx

/-- **The law of the walk of `+coerce-soft`**: from a need of the code whose registers are apart and below
`re-gen`, the requests made are put in front of those handed in, and `WSpec` holds of them. -/
theorem coerceSoftW_spec : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g g1 : Gen TM) (nd : Need)
    (req' : List (Nat × Need)), coerceSoftW np ned req g = some ((nd, req'), g1) →
    (∀ r ∈ flattenNeed ned, r < g.re) → (flattenNeed ned).Nodup →
    ∃ new, req' = new ++ req ∧ WSpec g ned nd new g1
  | NeedOrd.none, ned, req, g, g1, nd, req', h, _, _ => by
    by_cases e : ned = Need.none
    · subst e
      have h' : some ((Need.none, req), g) = some ((nd, req'), g1) := h
      cases h'
      exact ⟨[], rfl, WSpec.none g⟩
    · simp [coerceSoftW, e, crashM] at h
  | NeedOrd.lax _ _, ned, req, g, g1, nd, req', h, _, _ => by simp [coerceSoftW, crashM] at h
  | NeedOrd.this, ned, req, g, g1, nd, req', h, hlt, hnd => by
    cases ned with
    | this r =>
      have h' : some ((Need.this r, req), g) = some ((nd, req'), g1) := h
      cases h'
      exact ⟨[], rfl, WSpec.this g r⟩
    | none =>
      have h' : some ((Need.this g.re, req), { g with re := g.re + 1 }) = some ((nd, req'), g1) := h
      cases h'
      exact ⟨[], rfl, WSpec.fresh g⟩
    | pair a b =>
      have h' : some ((Need.this g.re, (g.re, Need.pair a b) :: req), { g with re := g.re + 1 }) =
        some ((nd, req'), g1) := h
      cases h'
      exact ⟨[(g.re, Need.pair a b)], rfl, WSpec.ask g _ hlt hnd⟩
    | both r a b =>
      have h' : some ((Need.this g.re, (g.re, Need.both r a b) :: req), { g with re := g.re + 1 }) =
        some ((nd, req'), g1) := h
      cases h'
      exact ⟨[(g.re, Need.both r a b)], rfl, WSpec.ask g _ hlt hnd⟩
    | lax x r a b =>
      have h' : some ((Need.this g.re, (g.re, Need.lax x r a b) :: req), { g with re := g.re + 1 }) =
        some ((nd, req'), g1) := h
      cases h'
      exact ⟨[(g.re, Need.lax x r a b)], rfl, WSpec.ask g _ hlt hnd⟩
  | NeedOrd.pair p q, ned, req, g, g1, nd, req', h, hlt, hnd => by
    cases ned with
    | none =>
      obtain ⟨hed, tel, new, rfl, rfl, W⟩ := coerceSoftW_go (mk := Need.pair) h
        (fun req g g1 nd req' => coerceSoftW_spec p Need.none req g g1 nd req')
        (fun req g g1 nd req' => coerceSoftW_spec q Need.none req g g1 nd req')
        (fun r hr => by simp [flattenNeed] at hr) (fun r hr => by simp [flattenNeed] at hr)
        (by simp [flattenNeed]) (by simp [flattenNeed]) (fun x hx => by simp [flattenNeed] at hx)
      refine ⟨new, rfl, W.wrap ⟨g.re, rfl⟩ (Nat.le_refl _) (fun x hx => Or.inl hx) (fun x hx => hx)
        (fun x hx => by simp [flattenNeed] at hx) W.nodup W.nolax (fun x hx hn => absurd hx hn)
        (fun v M hM => hM) (fun v M E _ _ _ => Holds.none v E) (fun v M hM _ => ?_)⟩
      obtain ⟨a, b, rfl, _, _⟩ := Holds.pair_inv hM
      rfl
    | pair a b =>
      have hnd' : (flattenNeed a ++ flattenNeed b).Nodup := hnd
      obtain ⟨na, nb, hdj⟩ := List.nodup_append.1 hnd'
      obtain ⟨hed, tel, new, rfl, rfl, W⟩ := coerceSoftW_go (mk := Need.pair) h
        (fun req g g1 nd req' => coerceSoftW_spec p a req g g1 nd req')
        (fun req g g1 nd req' => coerceSoftW_spec q b req g g1 nd req')
        (fun r hr => hlt r (mem_pair_left hr)) (fun r hr => hlt r (mem_pair_right hr)) na nb
        (fun x hx hy => hdj x hx x hy rfl)
      exact ⟨new, rfl, W⟩
    | this r => simp [coerceSoftW, crashM] at h
    | both r a b => simp [coerceSoftW, crashM] at h
    | lax x r a b => simp [coerceSoftW, crashM] at h
  | NeedOrd.both p q, ned, req, g, g1, nd, req', h, hlt, hnd => by
    cases ned with
    | none =>
      obtain ⟨hed, tel, new, rfl, rfl, W⟩ := coerceSoftW_go (mk := Need.both g.re) (g := { g with re := g.re + 1 }) h
        (fun req g g1 nd req' => coerceSoftW_spec p Need.none req g g1 nd req')
        (fun req g g1 nd req' => coerceSoftW_spec q Need.none req g g1 nd req')
        (fun r hr => by simp [flattenNeed] at hr) (fun r hr => by simp [flattenNeed] at hr)
        (by simp [flattenNeed]) (by simp [flattenNeed]) (fun x hx => by simp [flattenNeed] at hx)
      exact ⟨new, rfl, W.both ⟨g.re + 1, rfl⟩ (Nat.le_succ _) (Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
        (by simp [flattenNeed]) (Nat.lt_succ_self _) (fun x hx => by simp [flattenNeed] at hx)
        (fun a b E _ _ => trivial) (fun a b _ => rfl)⟩
    | this r =>
      obtain ⟨hed, tel, new, rfl, rfl, W⟩ := coerceSoftW_go (mk := Need.both r) h
        (fun req g g1 nd req' => coerceSoftW_spec p Need.none req g g1 nd req')
        (fun req g g1 nd req' => coerceSoftW_spec q Need.none req g g1 nd req')
        (fun r hr => by simp [flattenNeed] at hr) (fun r hr => by simp [flattenNeed] at hr)
        (by simp [flattenNeed]) (by simp [flattenNeed]) (fun x hx => by simp [flattenNeed] at hx)
      exact ⟨new, rfl, W.both ⟨g.re, rfl⟩ (Nat.le_refl _) (Or.inl (by simp [flattenNeed]))
        (by simp [flattenNeed]) (hlt r (by simp [flattenNeed])) (fun x hx => by simp [flattenNeed] at hx)
        (fun a b E _ hr => hr) (fun a b _ => rfl)⟩
    | pair a b =>
      have hnd' : (flattenNeed a ++ flattenNeed b).Nodup := hnd
      obtain ⟨na, nb, hdj⟩ := List.nodup_append.1 hnd'
      obtain ⟨hed, tel, new, rfl, rfl, W⟩ := coerceSoftW_go (mk := Need.both g.re) (g := { g with re := g.re + 1 }) h
        (fun req g g1 nd req' => coerceSoftW_spec p a req g g1 nd req')
        (fun req g g1 nd req' => coerceSoftW_spec q b req g g1 nd req')
        (fun r hr => Nat.lt_succ_of_lt (hlt r (mem_pair_left hr)))
        (fun r hr => Nat.lt_succ_of_lt (hlt r (mem_pair_right hr))) na nb
        (fun x hx hy => hdj x hx x hy rfl)
      exact ⟨new, rfl, W.both ⟨g.re + 1, rfl⟩ (Nat.le_succ _) (Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
        (fun hin => Nat.lt_irrefl _ (hlt _ hin)) (Nat.lt_succ_self _) (fun x hx => hx)
        (fun a b E hp _ => hp) (fun a b hf => hf)⟩
    | both r a b =>
      have hnd' : (r :: (flattenNeed a ++ flattenNeed b)).Nodup := hnd
      obtain ⟨hr, hab⟩ := List.nodup_cons.1 hnd'
      obtain ⟨na, nb, hdj⟩ := List.nodup_append.1 hab
      obtain ⟨hed, tel, new, rfl, rfl, W⟩ := coerceSoftW_go (mk := Need.both r) h
        (fun req g g1 nd req' => coerceSoftW_spec p a req g g1 nd req')
        (fun req g g1 nd req' => coerceSoftW_spec q b req g g1 nd req')
        (fun x hx => hlt x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
        (fun x hx => hlt x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) na nb
        (fun x hx hy => hdj x hx x hy rfl)
      exact ⟨new, rfl, W.both ⟨g.re, rfl⟩ (Nat.le_refl _) (Or.inl (List.mem_cons_self ..)) hr
        (hlt r (List.mem_cons_self ..)) (fun x hx => List.mem_cons_of_mem _ hx)
        (fun a b E hp hr' => ⟨hr', hp.1, hp.2⟩) (fun a b hf => hf)⟩
    | lax x r a b => simp [coerceSoftW, crashM] at h

end Formalization.SkaModel.RunSpec

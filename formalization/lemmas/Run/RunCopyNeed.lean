import lemmas.Run.RunKern

/-! # The law of `+copy-need-make-ops` (track RN1, 2026-12-10)

`+copy-need-make-ops` (Hoon line 6640) merges two sure needs: the merged need has the registers of one of the
two needs at each place, and a move fills the register of the other.

1. `copyNeed_sem`: **the law of `+copy-need-make-ops`**.  On a store where the registers of the merged need hold
   the parts of a noun, the ops return, the registers of both needs hold its parts after, and nothing else
   changes (`CopyDo`); the merged need takes apart exactly the cells that either need does (`fits`).
2. `copy_entry`: **the entry of a block where two needs were merged**: the request of the merged need and then
   the moves, against the requests of the two needs.  Facts about `index` and `seen` of `+copy-lazy`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- Goals about which register is in which need: membership in the lists of registers, and the counters. -/
macro "regs_tac" : tactic => `(tactic|
  (try simp only [flattenNeed, Opt.poleRegs, List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.mem_singleton, List.nodup_nil, List.not_mem_nil, List.append_nil, List.nil_append] at *
   grind))

/-- Goals about which register an op of `+copy-need-make-ops` defines. -/
macro "cov_tac" : tactic => `(tactic|
  (simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Opt.aliasDst]
   regs_tac))

/-! ## 1. `+copy-need-make-ops` -/

/-- The noun has the cells that the need takes apart. -/
def fits : Need → Noun → Bool
  | Need.none, _ => true
  | Need.this _, _ => true
  | Need.pair p q, Noun.cell a b => fits p a && fits q b
  | Need.pair _ _, Noun.atom _ => false
  | Need.both _ h t, Noun.cell a b => fits h a && fits t b
  | Need.both _ _ _, Noun.atom _ => false

theorem fits_none (v : Noun) : fits Need.none v = true := by cases v <;> rfl

theorem fits_this (r : Nat) (v : Noun) : fits (Need.this r) v = true := by cases v <;> rfl

/-- A need can be filled from a noun exactly when the noun has its cells. -/
theorem fillNeed_fits : ∀ (n : Need) (v : Noun) (m : Regs), (fillNeed n v m).isSome = fits n v
  | Need.none, v, m => by rw [fillNeed_none, fits_none]; rfl
  | Need.this r, v, m => by rw [fillNeed_this, fits_this]; rfl
  | Need.pair p q, Noun.cell a b, m => by
    have h1 := fillNeed_fits p a m
    simp only [fillNeed, fits]
    cases e : fillNeed p a m with
    | none => rw [e] at h1; rw [← h1]; rfl
    | some m1 =>
      rw [e] at h1; rw [← h1]
      show (fillNeed q b m1).isSome = (true && fits q b)
      rw [fillNeed_fits q b m1]; rfl
  | Need.pair _ _, Noun.atom _, _ => rfl
  | Need.both r h t, Noun.cell a b, m => by
    have h1 := fillNeed_fits h a (HoonMap.put m r (some (Noun.cell a b)))
    simp only [fillNeed, fits]
    cases e : fillNeed h a (HoonMap.put m r (some (Noun.cell a b))) with
    | none => rw [e] at h1; rw [← h1]; rfl
    | some m1 =>
      rw [e] at h1; rw [← h1]
      show (fillNeed t b m1).isSome = (true && fits t b)
      rw [fillNeed_fits t b m1]; rfl
  | Need.both _ _ _, Noun.atom _, _ => rfl

theorem Holds.none (v : Noun) (m : Regs) : Holds Need.none v m := by cases v <;> trivial

theorem Holds.this_iff {r : Nat} {v : Noun} {m : Regs} :
    Holds (Need.this r) v m ↔ HoonMap.get m r = some (some v) := by cases v <;> exact Iff.rfl

/-- Registers that hold the parts of a noun still do after a put elsewhere. -/
theorem Holds.put {n : Need} {v : Noun} {m : Regs} (h : Holds n v m) {d : Nat} (hd : d ∉ flattenNeed n)
    (u : Option Noun) : Holds n v (HoonMap.put m d u) :=
  Holds.congr n v m _ (fun x hx => by
    rw [HoonMap.get_put, if_neg (fun (e : x = d) => hd (by rw [← e]; exact hx))]) h

theorem Holds.both_inv {x : Nat} {h t : Need} {v : Noun} {m : Regs} (hh : Holds (Need.both x h t) v m) :
    ∃ a b, v = Noun.cell a b ∧ HoonMap.get m x = some (some v) ∧ Holds h a m ∧ Holds t b m := by
  cases v with
  | atom _ => exact hh.elim
  | cell a b => exact ⟨a, b, rfl, hh.1, hh.2.1, hh.2.2⟩

theorem Holds.pair_inv {p q : Need} {v : Noun} {m : Regs} (hh : Holds (Need.pair p q) v m) :
    ∃ a b, v = Noun.cell a b ∧ Holds p a m ∧ Holds q b m := by
  cases v with
  | atom _ => exact hh.elim
  | cell a b => exact ⟨a, b, rfl, hh.1, hh.2⟩

/-- Two stores whose registers of a need hold the parts of one noun agree on those registers. -/
theorem Holds.get_eq : ∀ (n : Need) (v : Noun) (m m' : Regs), Holds n v m → Holds n v m' →
    ∀ x ∈ flattenNeed n, HoonMap.get m' x = HoonMap.get m x
  | Need.none, _, _, _, _, _, x, hx => by simp [flattenNeed] at hx
  | Need.this r, v, m, m', h, h', x, hx => by
    simp only [flattenNeed, List.mem_singleton] at hx
    subst hx
    rw [Holds.this_iff.1 h, Holds.this_iff.1 h']
  | Need.pair p q, Noun.cell a b, m, m', h, h', x, hx => by
    simp only [flattenNeed, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Holds.get_eq p a m m' h.1 h'.1 x hx
    · exact Holds.get_eq q b m m' h.2 h'.2 x hx
  | Need.pair _ _, Noun.atom _, _, _, h, _, _, _ => h.elim
  | Need.both r hd tl, Noun.cell a b, m, m', h, h', x, hx => by
    simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · subst hx; rw [h.1, h'.1]
    · exact Holds.get_eq hd a m m' h.2.1 h'.2.1 x hx
    · exact Holds.get_eq tl b m m' h.2.2 h'.2.2 x hx
  | Need.both _ _ _, Noun.atom _, _, _, h, _, _, _ => h.elim

theorem runOps_mov_last (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (s d : Nat) (m : Regs) (v : Noun)
    (h : HoonMap.get m s = some (some v)) :
    runOps O scry st m tr [Pole.mov s d] = some (Tone.zero (A 0), HoonMap.put m d (some v), tr, st) := by
  rw [runOps_mov O scry st tr s d [] m v (by simp [read, h])]; rfl

/-- The ops `K` on a store where the registers of `n` hold the parts of a noun: they return, the registers of
`l` and of `r` hold its parts after, and no other register changes. -/
def CopyDo (l r n : Need) (K : List Pole) : Prop :=
  ∀ (σ : Type) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (v : Noun) (m : Regs), Holds n v m →
    ∃ m3, runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st) ∧ Holds l v m3 ∧ Holds r v m3 ∧
      ∀ x, x ∉ flattenNeed l → x ∉ flattenNeed r → HoonMap.get m3 x = HoonMap.get m x

/-- One move from a register of `n` that holds the noun. -/
theorem copyDo_mov {l r n : Need} {s d : Nat}
    (hs : ∀ v m, Holds n v m → HoonMap.get m s = some (some v))
    (hl : ∀ v m, Holds n v m → Holds l v (HoonMap.put m d (some v)))
    (hr : ∀ v m, Holds n v m → Holds r v (HoonMap.put m d (some v)))
    (hd : d ∈ flattenNeed l ∨ d ∈ flattenNeed r) : CopyDo l r n [Pole.mov s d] := by
  intro σ O scry st tr v m h
  refine ⟨_, runOps_mov_last O scry st tr s d m v (hs v m h), hl v m h, hr v m h, fun x hx hx' => ?_⟩
  rw [HoonMap.get_put, if_neg]
  intro e; subst e
  rcases hd with hd | hd
  · exact hx hd
  · exact hx' hd

/-- The ops of the two halves: those of the tail run first. -/
theorem copyDo_parts {hl hr tl tr a b : Need} {Ka Kb : List Pole} (ha : CopyDo hl hr a Ka)
    (hb : CopyDo tl tr b Kb) (d1 : ∀ x ∈ flattenNeed a, x ∉ flattenNeed tl ∧ x ∉ flattenNeed tr)
    (d2 : ∀ x, x ∈ flattenNeed tl ∨ x ∈ flattenNeed tr → x ∉ flattenNeed hl ∧ x ∉ flattenNeed hr)
    (σ : Type) (O : Oracle σ) (scry : Noun) (st : σ) (tr' : Trace) (va vb : Noun) (m : Regs) (h1 : Holds a va m)
    (h2 : Holds b vb m) :
    ∃ m3, runOps O scry st m tr' (Kb ++ Ka) = some (Tone.zero (A 0), m3, tr', st) ∧ Holds hl va m3 ∧
      Holds hr va m3 ∧ Holds tl vb m3 ∧ Holds tr vb m3 ∧
      ∀ x, x ∉ flattenNeed hl → x ∉ flattenNeed hr → x ∉ flattenNeed tl → x ∉ flattenNeed tr →
        HoonMap.get m3 x = HoonMap.get m x := by
  obtain ⟨mb, rb, htl, htr, fb⟩ := hb σ O scry st tr' vb m h2
  have h1b : Holds a va mb := Holds.congr a va m mb (fun x hx => fb x (d1 x hx).1 (d1 x hx).2) h1
  obtain ⟨ma, ra, hhl, hhr, fa⟩ := ha σ O scry st tr' va mb h1b
  refine ⟨ma, ?_, hhl, hhr,
    Holds.congr tl vb mb ma (fun x hx => fa x (d2 x (Or.inl hx)).1 (d2 x (Or.inl hx)).2) htl,
    Holds.congr tr vb mb ma (fun x hx => fa x (d2 x (Or.inr hx)).1 (d2 x (Or.inr hx)).2) htr,
    fun x h1 h2 h3 h4 => by rw [fa x h1 h2, fb x h3 h4]⟩
  rw [runOps_append, rb]
  exact ra

/-- What `+copy-need-make-ops` gives from the needs `l` and `r`: the need `n` and the ops `K`, from the state `g`
to `g'`. -/
structure CopyOut (g g' : Gen TM) (l r n : Need) (K : List Pole) : Prop where
  rest : g' = { g with re := g'.re }
  re_le : g.re ≤ g'.re
  /-- the registers of `n` are registers of `l`, of `r`, or new; none twice -/
  regs : ∀ x ∈ flattenNeed n, x ∈ flattenNeed l ∨ x ∈ flattenNeed r ∨ (g.re ≤ x ∧ x < g'.re)
  nodup : (flattenNeed n).Nodup
  kregs : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed l ∨ x ∈ flattenNeed r ∨ (g.re ≤ x ∧ x < g'.re)
  absent : n = Need.none → l = Need.none ∧ r = Need.none
  /-- `n` takes apart the cells that `l` or `r` does -/
  fits : ∀ v, fits n v = (fits l v && fits r v)
  sem : CopyDo l r n K
  /-- every register of `l` and of `r` is a register of `n` or the destination of an op -/
  cov : ∀ x, x ∈ flattenNeed l ∨ x ∈ flattenNeed r → x ∈ flattenNeed n ∨ x ∈ K.filterMap Opt.aliasDst

/-- No two pairs of `%none`s meet: there the Hoon's `+cons-need` (line 6642) would drop a cell that both needs
take apart.  (A need of the compiler has no pair of two `%none`s at all.) -/
def PairOK : Need → Need → Prop
  | Need.pair pl ql, Need.pair pr qr =>
      ¬(pl = Need.none ∧ pr = Need.none ∧ ql = Need.none ∧ qr = Need.none) ∧ PairOK pl pr ∧ PairOK ql qr
  | Need.both _ hl tl, Need.both _ hr tr => PairOK hl hr ∧ PairOK tl tr
  | Need.both _ hl tl, Need.pair p q => PairOK hl p ∧ PairOK tl q
  | Need.pair pl ql, Need.both _ h t => PairOK pl h ∧ PairOK ql t
  | _, _ => True

theorem copyOut_left_none (g : Gen TM) (r : Need) (hnd : (flattenNeed r).Nodup) :
    CopyOut g g Need.none r r [] :=
  { rest := rfl
    re_le := Nat.le_refl _
    regs := fun x hx => Or.inr (Or.inl hx)
    nodup := hnd
    kregs := fun p hp => by cases hp
    absent := fun h => ⟨rfl, h⟩
    fits := fun v => by rw [fits_none]; rfl
    sem := fun σ O scry st tr v m h => ⟨m, rfl, Holds.none v m, h, fun _ _ _ => rfl⟩
    cov := fun x hx => Or.inl (hx.elim (fun h => by simp [flattenNeed] at h) id) }

theorem copyOut_right_none (g : Gen TM) (l : Need) (hnd : (flattenNeed l).Nodup) :
    CopyOut g g l Need.none l [] :=
  { rest := rfl
    re_le := Nat.le_refl _
    regs := fun x hx => Or.inl hx
    nodup := hnd
    kregs := fun p hp => by cases hp
    absent := fun h => ⟨h, rfl⟩
    fits := fun v => by rw [fits_none, Bool.and_true]
    sem := fun σ O scry st tr v m h => ⟨m, rfl, h, Holds.none v m, fun _ _ _ => rfl⟩
    cov := fun x hx => Or.inl (hx.elim id (fun h => by simp [flattenNeed] at h)) }

theorem fits_and4 (a b c d : Bool) : ((a && b) && (c && d)) = ((a && c) && (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

set_option maxHeartbeats 1600000 in
/-- **The law of `+copy-need-make-ops`** (Hoon line 6620), for two needs on registers of the state, none named
twice. -/
theorem copyNeed_sem : ∀ (l r : Need) (ops : List Pole) (g g' : Gen TM) (n : Need) (ops' : List Pole),
    copyNeed l r ops g = some ((n, ops'), g') → PairOK l r → (flattenNeed l ++ flattenNeed r).Nodup →
    (∀ x ∈ flattenNeed l ++ flattenNeed r, x < g.re) → ∃ K, ops' = K ++ ops ∧ CopyOut g g' l r n K
  | Need.none, r, ops, g, g', n, ops', h, _, hnd, _ => by
    have h' : some ((r, ops), g) = some ((n, ops'), g') := by rw [← h]; cases r <;> rfl
    cases h'
    exact ⟨[], rfl, copyOut_left_none g _ (by simpa [flattenNeed] using hnd)⟩
  | Need.this rl, Need.none, ops, g, g', n, ops', h, _, hnd, _ => by
    rw [copyNeed_none] at h; cases h
    exact ⟨[], rfl, copyOut_right_none g _ (by simpa [flattenNeed] using hnd)⟩
  | Need.pair p q, Need.none, ops, g, g', n, ops', h, _, hnd, _ => by
    rw [copyNeed_none] at h; cases h
    exact ⟨[], rfl, copyOut_right_none g _ (by simpa [flattenNeed] using hnd)⟩
  | Need.both x hd tl, Need.none, ops, g, g', n, ops', h, _, hnd, _ => by
    rw [copyNeed_none] at h; cases h
    exact ⟨[], rfl, copyOut_right_none g _ (by simpa [flattenNeed] using hnd)⟩
  | Need.this rl, Need.this rr, ops, g, g', n, ops', h, _, hnd, hlt => by
    have h' : some ((Need.this rl, Pole.mov rl rr :: ops), g) = some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov rl rr], rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this, fits_this]; rfl), copyDo_mov (fun v m hh => Holds.this_iff.1 hh)
        (fun v m hh => Holds.this_iff.2 ?_) (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, if_pos rfl]))
        (Or.inr (by simp [flattenNeed])),
      fun y hy => by cov_tac⟩
    · regs_tac
    · regs_tac
    · intro p hp x hx; cases hp with
      | head => regs_tac
      | tail _ hp => cases hp
    · rw [HoonMap.get_put, if_neg (by regs_tac)]; exact Holds.this_iff.1 hh
  | Need.this rl, Need.both x hd tl, ops, g, g', n, ops', h, _, hnd, hlt => by
    have h' : some ((Need.both x hd tl, Pole.mov x rl :: ops), g) = some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov x rl], rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this]; rfl), copyDo_mov (fun v m hh => (by obtain ⟨a, b, _, h1, _⟩ := hh.both_inv; exact h1))
        (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, if_pos rfl]))
        (fun v m hh => hh.put ?_ _) (Or.inl (by simp [flattenNeed])),
      fun y hy => by cov_tac⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy; cases hp with
      | head => regs_tac
      | tail _ hp => cases hp
    · regs_tac
  | Need.this rl, Need.pair p q, ops, g, g', n, ops', h, _, hnd, hlt => by
    have h' : some ((Need.both g.re p q, Pole.mov g.re rl :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov g.re rl], rfl, rfl, Nat.le_succ _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this]; cases v <;> rfl),
      copyDo_mov (fun v m hh => (by obtain ⟨a, b, _, h1, _⟩ := hh.both_inv; exact h1))
        (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, if_pos rfl]))
        (fun v m hh => ?_) (Or.inl (by simp [flattenNeed])),
      fun y hy => by cov_tac⟩
    · show ∀ y ∈ flattenNeed (Need.both g.re p q), _ ∨ _ ∨ (g.re ≤ y ∧ y < g.re + 1)
      regs_tac
    · regs_tac
    · intro p' hp y hy
      show _ ∨ _ ∨ (g.re ≤ y ∧ y < g.re + 1)
      cases hp with
      | head => regs_tac
      | tail _ hp => cases hp
    · obtain ⟨a, b, rfl, _, h2, h3⟩ := hh.both_inv
      exact Holds.put (n := Need.pair p q) (v := Noun.cell a b) ⟨h2, h3⟩ (by regs_tac) _
  | Need.both x hd tl, Need.this rr, ops, g, g', n, ops', h, _, hnd, hlt => by
    have h' : some ((Need.both x hd tl, Pole.mov x rr :: ops), g) = some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov x rr], rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this, Bool.and_true]),
      copyDo_mov (fun v m hh => (by obtain ⟨a, b, _, h1, _⟩ := hh.both_inv; exact h1))
        (fun v m hh => hh.put ?_ _) (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, if_pos rfl]))
        (Or.inr (by simp [flattenNeed])),
      fun y hy => by cov_tac⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy; cases hp with
      | head => regs_tac
      | tail _ hp => cases hp
    · regs_tac
  | Need.pair p q, Need.this rr, ops, g, g', n, ops', h, _, hnd, hlt => by
    have h' : some ((Need.both g.re p q, Pole.mov g.re rr :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov g.re rr], rfl, rfl, Nat.le_succ _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this, Bool.and_true]; cases v <;> rfl),
      copyDo_mov (fun v m hh => (by obtain ⟨a, b, _, h1, _⟩ := hh.both_inv; exact h1))
        (fun v m hh => ?_) (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, if_pos rfl]))
        (Or.inr (by simp [flattenNeed])),
      fun y hy => by cov_tac⟩
    · show ∀ y ∈ flattenNeed (Need.both g.re p q), _ ∨ _ ∨ (g.re ≤ y ∧ y < g.re + 1)
      regs_tac
    · regs_tac
    · intro p' hp y hy
      show _ ∨ _ ∨ (g.re ≤ y ∧ y < g.re + 1)
      cases hp with
      | head => regs_tac
      | tail _ hp => cases hp
    · obtain ⟨a, b, rfl, _, h2, h3⟩ := hh.both_inv
      exact Holds.put (n := Need.pair p q) (v := Noun.cell a b) ⟨h2, h3⟩ (by regs_tac) _
  | Need.both rl hl tl, Need.both x hr tr, ops, g, g', n, ops', h, hpo, hnd, hlt => by
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨Ka, rfl, ra, rea, rga, nda, kra, _, fa, sa, ca⟩ := copyNeed_sem hl hr _ g g1 a ops1 h1 hpo.1
      (by regs_tac) (by regs_tac)
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, _, fb, sb, cb⟩ := copyNeed_sem tl tr _ g1 g' b _ h2 hpo.2
      (by regs_tac) (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) rea)
    refine ⟨Kb ++ Ka ++ [Pole.mov x rl], by simp, by rw [rb, ra], Nat.le_trans rea reb, ?_, ?_, ?_,
      fun e => (by cases e), fun v => ?_, ?_, fun y hy => by have := ca y; have := cb y; cov_tac⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with (hp | hp) | hp
      · have := krb p hp y hy; regs_tac
      · have := kra p hp y hy; regs_tac
      · subst hp; regs_tac
    · cases v with
      | atom _ => rfl
      | cell va vb => simp only [fits]; rw [fa, fb, fits_and4]
    · intro σ O scry st tr' v m hh
      obtain ⟨va, vb, rfl, hx, hA, hB⟩ := hh.both_inv
      obtain ⟨m3, hrun, k1, k2, k3, k4, hfr⟩ := copyDo_parts sa sb (fun y hy => by have := rga y hy; regs_tac)
        (fun y hy => by regs_tac) σ O scry st tr' va vb m hA hB
      have hx3 : HoonMap.get m3 x = some (some (Noun.cell va vb)) := by
        rw [hfr x (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]; exact hx
      refine ⟨HoonMap.put m3 rl (some (Noun.cell va vb)), ?_, ⟨by rw [HoonMap.get_put, if_pos rfl],
        k1.put (by regs_tac) _, k3.put (by regs_tac) _⟩, ⟨?_, k2.put (by regs_tac) _, k4.put (by regs_tac) _⟩,
        fun y hy hy' => ?_⟩
      · rw [runOps_append, hrun]
        exact runOps_mov_last O scry st tr' x rl m3 _ hx3
      · rw [HoonMap.get_put, if_neg (by regs_tac)]; exact hx3
      · rw [HoonMap.get_put, if_neg (by regs_tac),
          hfr y (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]
  | Need.both rl hl tl, Need.pair p q, ops, g, g', n, ops', h, hpo, hnd, hlt => by
    obtain ⟨x, g0, h0, h⟩ := bindC_some h
    have e0 : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (x, g0) := h0
    cases e0
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl q y.2 >>= fun z => pure (Need.both g.re y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both g.re a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨Ka, rfl, ra, rea, rga, nda, kra, _, fa, sa, ca⟩ := copyNeed_sem hl p _ _ g1 a ops1 h1 hpo.1
      (by regs_tac) (fun y hy => Nat.lt_succ_of_lt (hlt y (by regs_tac)))
    have rea' : g.re + 1 ≤ g1.re := rea
    have rga' : ∀ y ∈ flattenNeed a, y ∈ flattenNeed hl ∨ y ∈ flattenNeed p ∨ (g.re + 1 ≤ y ∧ y < g1.re) := rga
    have kra' : ∀ p' ∈ Ka, ∀ y ∈ Opt.poleRegs p', y ∈ flattenNeed hl ∨ y ∈ flattenNeed p ∨
        (g.re + 1 ≤ y ∧ y < g1.re) := kra
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, _, fb, sb, cb⟩ := copyNeed_sem tl q _ g1 g' b _ h2 hpo.2
      (by regs_tac) (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) (by omega))
    refine ⟨Kb ++ Ka ++ [Pole.mov g.re rl], by simp, by rw [rb, ra], by omega, ?_, ?_, ?_,
      fun e => (by cases e), fun v => ?_, ?_, fun y hy => by have := ca y; have := cb y; cov_tac⟩
    · regs_tac
    · regs_tac
    · intro p' hp y hy
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with (hp | hp) | hp
      · have := krb p' hp y hy; regs_tac
      · have := kra' p' hp y hy; regs_tac
      · subst hp; regs_tac
    · cases v with
      | atom _ => rfl
      | cell va vb => simp only [fits]; rw [fa, fb, fits_and4]
    · intro σ O scry st tr' v m hh
      obtain ⟨va, vb, rfl, hx, hA, hB⟩ := hh.both_inv
      obtain ⟨m3, hrun, k1, k2, k3, k4, hfr⟩ := copyDo_parts sa sb (fun y hy => by have := rga' y hy; regs_tac)
        (fun y hy => by regs_tac) σ O scry st tr' va vb m hA hB
      have hx3 : HoonMap.get m3 g.re = some (some (Noun.cell va vb)) := by
        rw [hfr g.re (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]; exact hx
      refine ⟨HoonMap.put m3 rl (some (Noun.cell va vb)), ?_, ⟨by rw [HoonMap.get_put, if_pos rfl],
        k1.put (by regs_tac) _, k3.put (by regs_tac) _⟩, ⟨k2.put (by regs_tac) _, k4.put (by regs_tac) _⟩,
        fun y hy hy' => ?_⟩
      · rw [runOps_append, hrun]
        exact runOps_mov_last O scry st tr' g.re rl m3 _ hx3
      · rw [HoonMap.get_put, if_neg (by regs_tac),
          hfr y (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]
  | Need.pair pl ql, Need.pair pr qr, ops, g, g', n, ops', h, hpo, hnd, hlt => by
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql qr y.2 >>= fun z => pure (consNeed y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((consNeed a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨Ka, rfl, ra, rea, rga, nda, kra, aba, fa, sa, ca⟩ := copyNeed_sem pl pr _ g g1 a ops1 h1 hpo.2.1
      (by regs_tac) (by regs_tac)
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, abb, fb, sb, cb⟩ := copyNeed_sem ql qr _ g1 g' b _ h2 hpo.2.2
      (by regs_tac) (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) rea)
    have hc : consNeed a b = Need.pair a b := by
      unfold consNeed
      rw [if_neg]
      rintro ⟨e1, e2⟩
      exact hpo.1 ⟨(aba e1).1, (aba e1).2, (abb e2).1, (abb e2).2⟩
    rw [hc]
    refine ⟨Kb ++ Ka, by simp, by rw [rb, ra], Nat.le_trans rea reb, ?_, ?_, ?_,
      fun e => (by cases e), fun v => ?_, ?_, fun y hy => by have := ca y; have := cb y; cov_tac⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · have := krb p hp y hy; regs_tac
      · have := kra p hp y hy; regs_tac
    · cases v with
      | atom _ => rfl
      | cell va vb => simp only [fits]; rw [fa, fb, fits_and4]
    · intro σ O scry st tr' v m hh
      obtain ⟨va, vb, rfl, hA, hB⟩ := hh.pair_inv
      obtain ⟨m3, hrun, k1, k2, k3, k4, hfr⟩ := copyDo_parts sa sb (fun y hy => by have := rga y hy; regs_tac)
        (fun y hy => by regs_tac) σ O scry st tr' va vb m hA hB
      exact ⟨m3, hrun, ⟨k1, k3⟩, ⟨k2, k4⟩, fun y hy hy' =>
        hfr y (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)⟩
  | Need.pair pl ql, Need.both x hr tr, ops, g, g', n, ops', h, hpo, hnd, hlt => by
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨Ka, rfl, ra, rea, rga, nda, kra, _, fa, sa, ca⟩ := copyNeed_sem pl hr _ g g1 a ops1 h1 hpo.1
      (by regs_tac) (by regs_tac)
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, _, fb, sb, cb⟩ := copyNeed_sem ql tr _ g1 g' b _ h2 hpo.2
      (by regs_tac) (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) rea)
    refine ⟨Kb ++ Ka, by simp, by rw [rb, ra], Nat.le_trans rea reb, ?_, ?_, ?_,
      fun e => (by cases e), fun v => ?_, ?_, fun y hy => by have := ca y; have := cb y; cov_tac⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · have := krb p hp y hy; regs_tac
      · have := kra p hp y hy; regs_tac
    · cases v with
      | atom _ => rfl
      | cell va vb => simp only [fits]; rw [fa, fb, fits_and4]
    · intro σ O scry st tr' v m hh
      obtain ⟨va, vb, rfl, hx, hA, hB⟩ := hh.both_inv
      obtain ⟨m3, hrun, k1, k2, k3, k4, hfr⟩ := copyDo_parts sa sb (fun y hy => by have := rga y hy; regs_tac)
        (fun y hy => by regs_tac) σ O scry st tr' va vb m hA hB
      refine ⟨m3, hrun, ⟨k1, k3⟩, ⟨?_, k2, k4⟩, fun y hy hy' =>
        hfr y (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)⟩
      rw [hfr x (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]; exact hx

/-! ## 2. The entry of a block where two needs were merged -/

theorem get_index_none {α : Type} (key : α → Nat) (k : Nat) : ∀ (l : List α) (acc : TM α),
    (∀ e ∈ l, key e ≠ k) → HoonMap.get (l.foldl (fun m e => HoonMap.put m (key e) e) acc) k = HoonMap.get acc k
  | [], _, _ => rfl
  | a :: l, acc, h => by
    rw [List.foldl_cons, get_index_none key k l _ (fun e he => h e (by simp [he])), HoonMap.get_put,
      if_neg (fun e => h a (by simp) e.symm)]

theorem seen_false {α : Type} (key : α → Nat) (l : List α) (k : Nat) (h : ∀ e ∈ l, key e ≠ k) :
    seen (S := LS) key l k = false := by
  simp only [seen, decide_eq_false_iff_not, mem_foldl_put, List.mem_map]
  rintro (⟨e, he, hee⟩ | h')
  · exact h e he hee
  · exact HoonSet.mem_empty _ h'

/-- The `spin` over the bonds of `first` when none of them is in the index: nothing is merged. -/
theorem mergeBonds_none (idx : TM (Nat × Lazy LS)) : ∀ (f : List (Nat × Lazy LS)) (g : Gen TM),
    (∀ e ∈ f, HoonMap.get idx e.1 = none) → mergeBonds idx f g = some (f, g)
  | [], _, _ => rfl
  | (ob, l) :: rest, g, h => by
    have h1 : HoonMap.get idx ob = none := h (ob, l) (by simp)
    have h2 := mergeBonds_none idx rest g (fun e he => h e (by simp [he]))
    simp [mergeBonds, h1, h2, bind, StateT.bind, pure, StateT.pure]

/-- `all` over the union of two sets of axes. -/
theorem all_uni (a b : LS) (p : Nat → Bool) :
    (HoonSet.toList (HoonSet.uni a b)).all p = ((HoonSet.toList a).all p && (HoonSet.toList b).all p) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.and_eq_true, HoonSet.mem_uni]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

/-- **The entry of the block of `+copy`**: the request of the merged need, the requests `RS` (apart from the
needs in registers), then the moves, against the requests of the two needs and `RS`. -/
theorem copy_entry {g g' : Gen TM} {l r n : Need} {K : List Pole} (C : CopyOut g g' l r n K)
    (hnd : (flattenNeed l ++ flattenNeed r).Nodup) (hlt : ∀ x ∈ flattenNeed l ++ flattenNeed r, x < g.re)
    (lok1 lok2 : LS) (v : Noun) (o : Nat) (RS : List Req)
    (hap : ∀ q ∈ RS, ∀ x ∈ flattenNeed q.sur.ned, x < g.re ∧ x ∉ flattenNeed l ∧ x ∉ flattenNeed r)
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (a a' : Regs) (hA : Agree g.re a a') :
    EntryRel O scry g.re (fun _ => True) K st tr
      (fills a (⟨o, ⟨l, lok1⟩, v⟩ :: ⟨o, ⟨r, lok2⟩, v⟩ :: RS)) a' (⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v⟩ :: RS) := by
  obtain ⟨_, rea, rgn, ndn, _, _, fn, sem⟩ := C
  have e1 : fills a (⟨o, ⟨l, lok1⟩, v⟩ :: ⟨o, ⟨r, lok2⟩, v⟩ :: RS) =
      (fills a RS).bind (fills · [⟨o, ⟨l, lok1⟩, v⟩, ⟨o, ⟨r, lok2⟩, v⟩]) := by
    rw [← fills_append]
    exact fills_swap [⟨o, ⟨l, lok1⟩, v⟩, ⟨o, ⟨r, lok2⟩, v⟩] RS a (fun q hq e he x hx hx' => by
      have := hap e he x hx'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact this.2.1 hx
      · exact this.2.2 hx)
  have e2 : fills a' (⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v⟩ :: RS) =
      (fills a' RS).bind (fillReq · ⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v⟩) := by
    have := fills_swap [⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v⟩] RS a' (fun q hq e he x hx hx' => by
      have := hap e he x hx'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      rcases rgn x hx with h | h | h
      · exact this.2.1 h
      · exact this.2.2 h
      · omega)
    rw [List.singleton_append] at this
    rw [this, fills_append]
    congr 1; funext y; exact fills_one y _
  have hR := FRel.fills RS hA
  unfold EntryRel
  rw [e1, e2]
  cases ey : fills a RS with
  | none =>
    rw [ey] at hR
    rw [FRel.none_left hR]
    exact Or.inl rfl
  | some y =>
    cases ey' : fills a' RS with
    | none => rw [ey, ey'] at hR; exact hR.elim
    | some y' =>
      rw [ey, ey'] at hR
      have hAy : Agree g.re y y' := hR
      simp only [Option.bind_some, fills_cons, fills_nil]
      have hq1 : fillReq y ⟨o, ⟨l, lok1⟩, v⟩ =
          if (HoonSet.toList lok1).all (fun x => (slot? x v).isSome) then fillNeed l v y else none := rfl
      have hq2 : ∀ z, fillReq z ⟨o, ⟨r, lok2⟩, v⟩ =
          if (HoonSet.toList lok2).all (fun x => (slot? x v).isSome) then fillNeed r v z else none := fun _ => rfl
      have hqm : fillReq y' ⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v⟩ =
          if ((HoonSet.toList lok1).all (fun x => (slot? x v).isSome) &&
            (HoonSet.toList lok2).all (fun x => (slot? x v).isSome)) then fillNeed n v y' else none := by
        show (if (HoonSet.toList (HoonSet.uni lok1 lok2)).all (fun x => (slot? x v).isSome) then _ else _) = _
        rw [all_uni]
      rw [hq1, hqm]
      have fl := fillNeed_fits l v y
      have fm := fillNeed_fits n v y'
      rw [fn v] at fm
      cases c1 : (HoonSet.toList lok1).all (fun x => (slot? x v).isSome) with
      | false => exact Or.inl rfl
      | true =>
        simp only [if_true, Bool.true_and]
        cases el : fillNeed l v y with
        | none =>
          rw [el] at fl
          rw [← fl] at fm
          simp only [Option.isSome_none, Bool.false_and] at fm
          left
          cases c2 : (HoonSet.toList lok2).all (fun x => (slot? x v).isSome) with
          | false => rfl
          | true =>
            simp only [if_true]
            cases en : fillNeed n v y' with
            | none => rfl
            | some z => rw [en] at fm; cases fm
        | some y1 =>
          rw [el] at fl
          have fr := fillNeed_fits r v y1
          simp only [Option.bind_some]
          rw [hq2 y1]
          cases c2 : (HoonSet.toList lok2).all (fun x => (slot? x v).isSome) with
          | false => exact Or.inl rfl
          | true =>
            simp only [if_true]
            rw [← fl, ← fr] at fm
            simp only [Option.isSome_some, Bool.true_and] at fm
            cases er : fillNeed r v y1 with
            | none =>
              rw [er] at fm
              left
              cases en : fillNeed n v y' with
              | none => rfl
              | some z => rw [en] at fm; cases fm
            | some m2 =>
              rw [er] at fm
              cases en : fillNeed n v y' with
              | none => rw [en] at fm; cases fm
              | some m2' =>
                have hn : Holds n v m2' := holds_fill n v y' m2' en ndn
                obtain ⟨m3, hrun, hl3, hr3, hfr⟩ := sem σ O scry st tr v m2' hn
                have hnd' := hnd
                rw [List.nodup_append] at hnd'
                have hl2 : Holds l v m2 := Holds.congr l v y1 m2 (fun x hx =>
                  fillNeed_get r v y1 m2 er x (fun hx' => hnd'.2.2 x hx x hx' rfl))
                  (holds_fill l v y y1 el hnd'.1)
                have hr2 : Holds r v m2 := holds_fill r v y1 m2 er hnd'.2.1
                refine ⟨m2', m3, rfl, hrun, fun x hx => ?_, trivial⟩
                by_cases hxl : x ∈ flattenNeed l
                · exact Holds.get_eq l v m2 m3 hl2 hl3 x hxl
                · by_cases hxr : x ∈ flattenNeed r
                  · exact Holds.get_eq r v m2 m3 hr2 hr3 x hxr
                  · have hxn : x ∉ flattenNeed n := fun hxn => by
                      rcases rgn x hxn with h | h | h
                      · exact hxl h
                      · exact hxr h
                      · omega
                    rw [hfr x hxl hxr, fillNeed_get n v y' m2' en x hxn, hAy x hx,
                      fillNeed_get r v y1 m2 er x hxr, fillNeed_get l v y y1 el x hxl]

end Formalization.SkaModel.RunSpec

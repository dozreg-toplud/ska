import lemmas.Run.RunKern

/-! # The law of `+copy` (track RN1, 2026-12-10)

`+copy` (Hoon line 6589) merges a second need into the need of a `next`: a new block that hops to the target of
the `next`, with the moves of `+copy-need-make-ops` (line 6620) in front.  The merged sure need has the registers
of one of the two needs at each place, and a move fills the register of the other.

1. `copyNeed_sem`: **the law of `+copy-need-make-ops`**.  On a store where the registers of the merged need hold
   the parts of a noun, the ops return, the registers of both needs hold its parts after, and nothing else
   changes (`CopyDo`); the merged need takes apart exactly the cells that either need does (`fits`).
2. `copyLazyL_apart`, `copy_entry`: `+copy-lazy` where no block holds an entry of both needs; the entry of the
   block of `+copy`.
3. `copy_law`: **the law of `+copy`**, where no block holds an entry of both needs: the run of the new code from
   the new block under the merged need is the run of the old code from the target under both needs.
4. `last_law`: **the last step of `%6`** (`sixLast`): `+copy`, or a hop, `+lazy-shut` (`+kern`) and `+copy`.  It
   hands back what `+copy` does (`CopyPost`).  `twin_sixLast`: the step reading `soft.gen` is that step.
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

/-! ## 2. `+copy-lazy` where no block holds an entry of both needs -/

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

/-- The need that `+copy-lazy` hands back where no block holds an entry of both needs: the merged sure need `n`,
the forks and the bonds of the second need after those of the first. -/
def copyLaz (n : Need) (first second : Lazy LS) : Lazy LS :=
  mk ⟨n, HoonSet.uni first.sure.lok second.sure.lok⟩ (first.fork ++ second.fork) (first.bond ++ second.bond)

/-- **`+copy-lazy`** (Hoon line 6333) where no fork and no bond of the one need is at a block of the other: the
sure needs are merged, the forks and the bonds of the second need follow those of the first. -/
theorem copyLazyL_apart (o : Nat) (first second : Lazy LS) (g : Gen TM)
    (hf : ∀ e ∈ first.fork, ∀ e' ∈ second.fork, e.1.1 ≠ e'.1.1)
    (hb : ∀ e ∈ first.bond, ∀ e' ∈ second.bond, e.1 ≠ e'.1) :
    copyLazyL o first second g =
      (copyNeed first.sure.ned second.sure.ned [] >>= fun x => addOps o x.2 >>= fun _ =>
        pure (copyLaz x.1 first second) : CM TM (Lazy LS)) g := by
  obtain ⟨s1, f1, b1⟩ := first
  have hf : ∀ e ∈ f1, ∀ e' ∈ second.fork, e.1.1 ≠ e'.1.1 := hf
  have hb : ∀ e ∈ b1, ∀ e' ∈ second.bond, e.1 ≠ e'.1 := hb
  show copyLazyL o (mk s1 f1 b1) second g =
      (copyNeed s1.ned second.sure.ned [] >>= fun x => addOps o x.2 >>= fun _ =>
        pure (mk ⟨x.1, HoonSet.uni s1.lok second.sure.lok⟩ (f1 ++ second.fork) (b1 ++ second.bond)) :
          CM TM (Lazy LS)) g
  unfold copyLazyL
  generalize second.fork = f2 at hf ⊢
  generalize second.bond = b2 at hb ⊢
  have hm : ∀ g' : Gen TM,
      mergeForks (index (Map := TM) (fun e : ForkE LS => e.1.1) f2) f1 g' = some (f1, g') :=
    fun g' => mergeForks_none _ f1 g' (fun e he => by
      unfold index
      rw [get_index_none _ _ f2 _ (fun e' he' => (hf e he e' he').symm)]; exact HoonMap.get_empty _)
  have hfl : f2.filter (fun e => !(seen (S := LS) (fun e : ForkE LS => e.1.1) f1 e.1.1)) = f2 :=
    List.filter_eq_self.2 (fun e' he' => by rw [seen_false _ f1 _ (fun e he => hf e he e' he')]; rfl)
  have hmb : ∀ g' : Gen TM,
      mergeBonds (index (Map := TM) (fun e : Nat × Lazy LS => e.1) b2) b1 g' = some (b1, g') :=
    fun g' => mergeBonds_none _ b1 g' (fun e he => by
      unfold index
      rw [get_index_none _ _ b2 _ (fun e' he' => (hb e he e' he').symm)]; exact HoonMap.get_empty _)
  have hbl : b2.filter (fun e => !(seen (S := LS) (fun e : Nat × Lazy LS => e.1) b1 e.1)) = b2 :=
    List.filter_eq_self.2 (fun e' he' => by rw [seen_false _ b1 _ (fun e he => hb e he e' he')]; rfl)
  have hF : ∀ g' : Gen TM, (if f2.isEmpty = true then pure f1 else if f1.isEmpty = true then pure f2 else do
      let merged ← mergeForks (index (Map := TM) (fun e : ForkE LS => e.1.1) f2) f1
      pure (merged ++ f2.filter fun e => !(seen (S := LS) (fun e : ForkE LS => e.1.1) f1 e.1.1)) :
        CM TM (List (ForkE LS))) g' = some (f1 ++ f2, g') := by
    intro g'
    cases f2 with
    | nil => simp [pure, StateT.pure]
    | cons c f2' =>
      cases f1 with
      | nil => simp [pure, StateT.pure]
      | cons a f1' => simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, bind, StateT.bind, hm, hfl]; rfl
  have hB : ∀ g' : Gen TM, (if b2.isEmpty = true then pure b1 else if b1.isEmpty = true then pure b2 else do
      let merged ← mergeBonds (index (Map := TM) (fun e : Nat × Lazy LS => e.1) b2) b1
      pure (merged ++ b2.filter fun e => !(seen (S := LS) (fun e : Nat × Lazy LS => e.1) b1 e.1)) :
        CM TM (List (Nat × Lazy LS))) g' = some (b1 ++ b2, g') := by
    intro g'
    cases b2 with
    | nil => simp [pure, StateT.pure]
    | cons c b2' =>
      cases b1 with
      | nil => simp [pure, StateT.pure]
      | cons a b1' => simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, bind, StateT.bind, hmb, hbl]; rfl
  have hF' := funext hF
  have hB' := funext hB
  rw [hF', hB']
  rfl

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

/-! ## 3. The law of `+copy` -/

theorem aboutBonds_append (v : Noun) : ∀ (a b : List (Nat × Lazy LS)),
    aboutBonds v (a ++ b) = aboutBonds v a ++ aboutBonds v b
  | [], _ => by simp [aboutBonds]
  | (o, l) :: rest, b => by
    simp only [List.cons_append, aboutBonds, aboutBonds_append v rest b, List.append_assoc]

/-- The block of a bond of a need is the block of one of its entries. -/
theorem bond_key_mem (v : Noun) : ∀ (bd : List (Nat × Lazy LS)) (e : Nat × Lazy LS), e ∈ bd →
    ∃ q ∈ aboutBonds v bd, q.o = e.1
  | [], _, h => by cases h
  | (o, l) :: rest, e, h => by
    simp only [List.mem_cons] at h
    rcases h with h | h
    · refine ⟨⟨o, l.sure, v⟩, ?_, by rw [h]⟩
      simp [aboutBonds, about_eq]
    · obtain ⟨q, hq, hqo⟩ := bond_key_mem v rest e h
      exact ⟨q, by simp [aboutBonds, hq], hqo⟩

theorem entries_copyLaz (v : Noun) (n : Need) (l1 l2 : Lazy LS) : entries v (copyLaz n l1 l2) =
    (aboutForks v l1.fork ++ aboutForks v l2.fork) ++ (aboutBonds v l1.bond ++ aboutBonds v l2.bond) := by
  show aboutForks v (l1.fork ++ l2.fork) ++ aboutBonds v (l1.bond ++ l2.bond) = _
  rw [aboutForks_append, aboutBonds_append]

theorem mem_entries_copyLaz {v : Noun} {n : Need} {l1 l2 : Lazy LS} {q : Req}
    (h : q ∈ entries v (copyLaz n l1 l2)) : q ∈ entries v l1 ∨ q ∈ entries v l2 := by
  rw [entries_copyLaz] at h
  simp only [List.mem_append] at h
  simp only [entries, List.mem_append]
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- The registers of the merged need are named once. -/
theorem nodup_copy {Nn L1 F1 B1 L2 F2 B2 : List Nat} {N N' : Nat}
    (hnd : ((L1 ++ (F1 ++ B1)) ++ (L2 ++ (F2 ++ B2))).Nodup) (hN : Nn.Nodup)
    (hreg : ∀ x ∈ Nn, x ∈ L1 ∨ x ∈ L2 ∨ (N ≤ x ∧ x < N'))
    (hlt : ∀ x ∈ (L1 ++ (F1 ++ B1)) ++ (L2 ++ (F2 ++ B2)), x < N) :
    (Nn ++ ((F1 ++ F2) ++ (B1 ++ B2))).Nodup := by
  simp only [List.nodup_append, List.mem_append] at *
  grind

theorem filter_at_cons (o : Nat) (sr : Sure LS) (v : Noun) (l : List Req) :
    ((⟨o, sr, v⟩ : Req) :: l).filter (·.o == o) = ⟨o, sr, v⟩ :: l.filter (·.o == o) :=
  filter_cons_eq ⟨o, sr, v⟩ l

/-- **The requests of the two needs and of the merged need**, with the riders and the other frames, at the block
`o` of `+copy`: away from `o` they do the same to every store; at `o` they are the sure parts in front of the
same list. -/
theorem copy_reqs (o : Nat) (v : Noun) (l1 l2 : Lazy LS) (n : Need) (rs : List (Lazy LS × Noun)) (F : List Req)
    (hnd : (lazyRegs l1 ++ lazyRegs l2).Nodup)
    (h1 : ∀ q ∈ entries v l1, q.o ≠ o) (h2 : ∀ q ∈ entries v l2, q.o ≠ o) :
    (∀ x, x ≠ o → ∀ m, fills m ((riders o ((l1, v) :: (l2, v) :: rs) ++ F).filter (·.o == x)) =
        fills m ((riders o ((copyLaz n l1 l2, v) :: rs) ++ F).filter (·.o == x))) ∧
    (riders o ((l1, v) :: (l2, v) :: rs) ++ F).filter (·.o == o) =
      ⟨o, l1.sure, v⟩ :: ⟨o, l2.sure, v⟩ :: ((riders o rs).filter (·.o == o) ++ F.filter (·.o == o)) ∧
    (riders o ((copyLaz n l1 l2, v) :: rs) ++ F).filter (·.o == o) =
      ⟨o, ⟨n, HoonSet.uni l1.sure.lok l2.sure.lok⟩, v⟩ ::
        ((riders o rs).filter (·.o == o) ++ F.filter (·.o == o)) := by
  have z1 : (entries v l1).filter (·.o == o) = [] := filter_o_nil h1
  have z2 : (entries v l2).filter (·.o == o) = [] := filter_o_nil h2
  have z3 : (entries v (copyLaz n l1 l2)).filter (·.o == o) = [] := filter_o_nil (fun q hq => by
    rcases mem_entries_copyLaz hq with h | h
    · exact h1 q h
    · exact h2 q h)
  have hap : Apart (aboutBonds v l1.bond) (aboutForks v l2.fork) := fun q hq e he x hx hx' =>
    (List.nodup_append.1 hnd).2.2 x (entries_regs (l := l1) (v := v) (by simp [entries, hq]) x hx) x
      (entries_regs (l := l2) (v := v) (by simp [entries, he]) x hx') rfl
  have hEE : ReqEq (entries v l1 ++ entries v l2) (entries v (copyLaz n l1 l2)) := by
    rw [entries_copyLaz]
    show ReqEq ((aboutForks v l1.fork ++ aboutBonds v l1.bond) ++ (aboutForks v l2.fork ++ aboutBonds v l2.bond)) _
    rw [List.append_assoc, List.append_assoc]
    exact (ReqEq.refl _).append (ReqEq.swap3 _ hap)
  refine ⟨fun x hx m => ?_, ?_, ?_⟩
  · have e1 : (riders o ((l1, v) :: (l2, v) :: rs) ++ F).filter (·.o == x) =
        ((entries v l1 ++ entries v l2) ++ (riders o rs ++ F)).filter (·.o == x) := by
      rw [riders_cons, riders_cons, about_eq, about_eq]
      simp [List.filter_append, List.filter_cons, Ne.symm hx]
    have e2 : (riders o ((copyLaz n l1 l2, v) :: rs) ++ F).filter (·.o == x) =
        (entries v (copyLaz n l1 l2) ++ (riders o rs ++ F)).filter (·.o == x) := by
      rw [riders_cons, about_eq]
      simp [List.filter_append, List.filter_cons, Ne.symm hx]
    rw [e1, e2]
    exact (hEE.append (ReqEq.refl (riders o rs ++ F))) x m
  · rw [riders_cons, riders_cons, about_eq, about_eq]
    simp only [List.cons_append, List.filter_append, filter_at_cons, z1, z2, List.nil_append]
  · rw [riders_cons, about_eq]
    show (((⟨o, ⟨n, HoonSet.uni l1.sure.lok l2.sure.lok⟩, v⟩ : Req) :: entries v (copyLaz n l1 l2)) ++
      riders o rs ++ F).filter (·.o == o) = _
    simp only [List.cons_append, List.filter_append, filter_at_cons, z3, List.nil_append]

/-- What `+copy` may assume of the `next` and of the second need in the state `s`: the `next` is a goal of the
state (`GoalN`), the blocks of the entries of the second need exist, its registers are below `re-gen`, none is
named twice or by the need of the `next`, none is a proxy; no block holds an entry of both needs; `PairOK`. -/
structure CopyPre (s : GenSf TM) (first : NextL LS) (second : Lazy LS) : Prop where
  goal : GoalN s first.laz first.th
  ent : ∀ q ∈ entries (A 0) second, (HoonMap.get (unpM s.g) q.o).isSome = true
  regs : ∀ r ∈ lazyRegs second, r < s.g.re
  nodup : (lazyRegs first.laz ++ lazyRegs second).Nodup
  ncond : ∀ r ∈ lazyRegs second, HoonMap.get s.g.cond r = none
  keys : ∀ q ∈ entries (A 0) first.laz, ∀ e ∈ entries (A 0) second, q.o ≠ e.o
  pair : PairOK first.laz.sure.ned second.sure.ned

/-- What `+copy` hands back, from the state `s` to `s'` with `nex`. -/
structure CopyPost (s s' : GenSf TM) (first : NextL LS) (second : Lazy LS) (nex : NextL LS) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  bo_le : s.g.bo ≤ s'.g.bo
  re_le : s.g.re ≤ s'.g.re
  tags : s'.g.tags = s.g.tags
  /-- frame: an old block that holds no entry of the second need has the same open code -/
  frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) second, q.o ≠ x) →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every old block stays, with its parameters -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par
  /-- `then.nex` is a new block without parameters, jumped to without arguments -/
  th_args : nex.th.args = []
  th_new : s.g.bo ≤ nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM s'.g) nex.th.there = some b ∧ b.par = []
  /-- the entries of the need handed back are at blocks of entries of the two needs -/
  ent : ∀ q ∈ entries (A 0) nex.laz, (HoonMap.get (unpM s'.g) q.o).isSome = true ∧
    ∃ e, (e ∈ entries (A 0) first.laz ∨ e ∈ entries (A 0) second) ∧ e.o = q.o
  /-- its registers are new or those of the two needs, none twice, none a proxy -/
  regs : ∀ x ∈ lazyRegs nex.laz, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second)
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ x ∈ lazyRegs nex.laz, HoonMap.get s'.g.cond x = none
  /-- a proxy of the state after is one of the state before, or a new register whose tag is the tag of the block
  of an entry of the second need -/
  cond : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re ≤ k ∧ ∃ q ∈ entries (A 0) second, HoonMap.get s.g.tags q.o = some e.2)
  /-- (RUN): the new code from the new block under the need handed back, against the old code from the target
  of the `next` under both needs -/
  run : ∀ {σ : Type} (w : World σ) (v : Noun) (rs : List (Lazy LS × Noun)),
    WOld w s (first.laz :: second :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) →
    RidersApart ((first.laz, A 0) :: (second, A 0) :: rs) →
    Run w s' nex.th (riders nex.th.there ((nex.laz, v) :: rs)) =
      Run w s first.th (riders first.th.there ((first.laz, v) :: (second, v) :: rs))

/-- The entries of the two needs and of the riders are at old blocks. -/
theorem CopyPre.ridersE_lt {s : GenSf TM} {first : NextL LS} {second : Lazy LS} (C : CopyPre s first second)
    (hok : StOK s) {rs : List (Lazy LS × Noun)} (hN : NeedsOK s (rs.map (·.1))) (v : Noun) :
    ∀ q ∈ ridersE ((first.laz, v) :: (second, v) :: rs), q.o < s.g.bo := by
  intro q hq
  rw [ridersE_cons, ridersE_cons] at hq
  rcases List.mem_append.1 hq with h | h
  · obtain ⟨q', hq', ho, _⟩ := entries_o h
    rw [← ho]; exact unpM_lt hok (C.goal.ent q' hq')
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨q', hq', ho, _⟩ := entries_o h
      rw [← ho]; exact unpM_lt hok (C.ent q' hq')
    · exact hN.ridersE_lt hok q h

/-- The registers of the sure parts of the two needs are below `re-gen`. -/
theorem CopyPre.sure_lt {s : GenSf TM} {first : NextL LS} {second : Lazy LS} (C : CopyPre s first second) :
    ∀ x ∈ flattenNeed first.laz.sure.ned ++ flattenNeed second.sure.ned, x < s.g.re := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · exact C.goal.regs x (mem_lazyRegs.2 (Or.inl hx))
  · exact C.regs x (mem_lazyRegs.2 (Or.inl hx))

/-- None of them is named twice. -/
theorem CopyPre.sure_nodup {s : GenSf TM} {first : NextL LS} {second : Lazy LS} (C : CopyPre s first second) :
    (flattenNeed first.laz.sure.ned ++ flattenNeed second.sure.ned).Nodup := by
  refine List.Nodup.sublist (List.Sublist.append ?_ ?_) C.nodup
  · rw [lazyRegs_eq]; exact List.sublist_append_left _ _
  · rw [lazyRegs_eq]; exact List.sublist_append_left _ _

/-- **The steps of `+copy`** where no block holds an entry of both needs: a new block that hops to the `then` of
the `next`, the ops `ops` of `+copy-need-make-ops` in front of it, and the need `copyLaz` at it. -/
theorem copy_steps {s : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS} {g' : Gen TM}
    (h : copyL first second s.g = some (nex, g')) (hok : StOK s) (C : CopyPre s first second) :
    ∃ n ops ga, nex = ⟨copyLaz n first.laz second, jmp0 s.g.bo⟩ ∧
      CopyOut (hopS s first.th).g ga first.laz.sure.ned second.sure.ned n ops ∧ ga.re ≤ g'.re ∧
      Prep (at1 s.g.bo ops) (hopS s first.th).g g' := by
  unfold copyL at h
  obtain ⟨o, g1, he, h⟩ := bindC_some h
  rw [(liftS_soft (emit_eq s _ hok.nodrop)).2] at he
  cases he
  obtain ⟨laz, g2, hl, h⟩ := bindC_some h
  have hkf : ∀ e ∈ first.laz.fork, ∀ e' ∈ second.fork, e.1.1 ≠ e'.1.1 := fun e he e' he' hee => by
    obtain ⟨q, hq, hqo⟩ := fork_key_mem (A 0) _ e he
    obtain ⟨q', hq', hqo'⟩ := fork_key_mem (A 0) _ e' he'
    exact C.keys q (by simp [entries, hq]) q' (by simp [entries, hq']) (by rw [hqo, hqo', hee])
  have hkb : ∀ e ∈ first.laz.bond, ∀ e' ∈ second.bond, e.1 ≠ e'.1 := fun e he e' he' hee => by
    obtain ⟨q, hq, hqo⟩ := bond_key_mem (A 0) _ e he
    obtain ⟨q', hq', hqo'⟩ := bond_key_mem (A 0) _ e' he'
    exact C.keys q (by simp [entries, hq]) q' (by simp [entries, hq']) (by rw [hqo, hqo', hee])
  rw [copyLazyL_apart _ _ _ _ hkf hkb] at hl
  obtain ⟨⟨n, ops⟩, ga, hcn, hl⟩ := bindC_some hl
  obtain ⟨u, gb, hao, hl⟩ := bindC_some hl
  have hl' : some (copyLaz n first.laz second, gb) = some (laz, g2) := hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨e1, e2⟩ := hl'
  subst e1; subst e2
  have h' : some ((⟨copyLaz n first.laz second, jmp0 s.g.bo⟩ : NextL LS), gb) = some (nex, g') := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨e1, e2⟩ := h'
  subst e1; subst e2
  -- `+copy-need-make-ops`
  obtain ⟨K, hK, CO⟩ := copyNeed_sem _ _ [] _ ga n ops hcn C.pair C.sure_nodup C.sure_lt
  rw [List.append_nil] at hK
  subst hK
  have hdg : ga.drop = false := by rw [CO.rest]; exact hok.nodrop
  have P1 : Prep (fun _ => []) (hopS s first.th).g ga := by rw [CO.rest]; exact Prep.re _ _ CO.re_le
  have P2 := prep_addOps ga gb s.g.bo ops hdg hao
  exact ⟨n, ops, ga, rfl, CO, P2.re_le, (P1.trans P2).of_eq (fun x => List.append_nil _)⟩

set_option maxHeartbeats 800000 in
/-- **The law of `+copy`** (Hoon line 6589), in a state with no soft call open, where no block holds an entry of
both needs. -/
theorem copy_law {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (copyL first second) s = some (nex, s')) (hsf : softFree s = true) (hok : StOK s)
    (C : CopyPre s first second) : CopyPost s s' first second nex := by
  obtain ⟨gb, sf'⟩ := s'
  obtain ⟨hsoft, hc⟩ := liftS_soft h
  simp only at hsoft hc
  subst hsoft
  clear h
  obtain ⟨bt, hbt, hpar⟩ := C.goal.th_blk
  have ht : first.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hlr := C.sure_lt
  have hndlr := C.sure_nodup
  obtain ⟨n, ops, ga, rfl, CO, hre2, P⟩ := copy_steps hc hok C
  -- the states
  have hok1 : StOK (hopS s first.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, C.goal.th_args])
  have hre1 : s.g.re ≤ ga.re := CO.re_le
  have hcK : ∀ x, ∀ p ∈ at1 s.g.bo ops x, ∀ r ∈ Opt.poleRegs p, r ∈ flattenNeed first.laz.sure.ned ∨
      r ∈ flattenNeed second.sure.ned ∨ (s.g.re ≤ r ∧ r < ga.re) := fun x p hp r hr => by
    unfold at1 at hp
    by_cases hx : x = s.g.bo
    · rw [if_pos hx] at hp; exact CO.kregs p hp r hr
    · rw [if_neg hx] at hp; cases hp
  have hunp := unpM_prep P (fun x p hp r hr => by
    show HoonMap.get s.g.cond r = none
    rcases hcK x p hp r hr with h | h | h
    · exact C.goal.ncond r (mem_lazyRegs.2 (Or.inl h))
    · exact C.ncond r (mem_lazyRegs.2 (Or.inl h))
    · exact cond_none_of_ge hok h.1)
  have hok' : StOK ⟨gb, s.soft⟩ := StOK_prep hok1 P (fun x p hp r hr => by
    rcases hcK x p hp r hr with h | h | h
    · have := hlr r (List.mem_append_left _ h); omega
    · have := hlr r (List.mem_append_right _ h); omega
    · omega)
  have hbo : gb.bo = s.g.bo + 1 := congrArg (fun g : Gen TM => g.bo) P.rest
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  have htg : gb.tags = s.g.tags := by
    have e := congrArg (fun g : Gen TM => g.tags) P.rest; exact e
  have U1 : ∀ x, HoonMap.get (unpM (hopS s first.th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop first.th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have frm : ∀ x, x ≠ s.g.bo → HoonMap.get (unpM gb) x = HoonMap.get (unpM s.g) x := fun x hx => by
    rw [hunp x, U1, if_neg hx]
    cases HoonMap.get (unpM s.g) x with
    | none => rfl
    | some b =>
      show some (⟨b.par, at1 s.g.bo ops x ++ b.body, b.fin⟩ : Blob) = some b
      rw [show at1 s.g.bo ops x = [] from if_neg hx]; rfl
  have b1 : ∀ v' q, q ∈ entries v' first.laz → q.o < s.g.bo := fun v' q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    rw [← ho]; exact unpM_lt hok (C.goal.ent q' hq')
  have b2 : ∀ v' q, q ∈ entries v' second → q.o < s.g.bo := fun v' q hq => by
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    rw [← ho]; exact unpM_lt hok (C.ent q' hq')
  have hregs : ∀ x ∈ lazyRegs (copyLaz n first.laz second), x < gb.re ∧
      (s.g.re ≤ x ∨ x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second) := fun x hx => by
    rcases mem_lazyRegs.1 hx with h | ⟨q, hq, h⟩
    · rcases CO.regs x h with h | h | h
      · have := hlr x (List.mem_append_left _ h)
        exact ⟨by omega, Or.inr (Or.inl (mem_lazyRegs.2 (Or.inl h)))⟩
      · have := hlr x (List.mem_append_right _ h)
        exact ⟨by omega, Or.inr (Or.inr (mem_lazyRegs.2 (Or.inl h)))⟩
      · exact ⟨by omega, Or.inl h.1⟩
    · rcases mem_entries_copyLaz hq with hq | hq
      · have hm := entries_regs hq x h
        have := C.goal.regs x hm
        exact ⟨by omega, Or.inr (Or.inl hm)⟩
      · have hm := entries_regs hq x h
        have := C.regs x hm
        exact ⟨by omega, Or.inr (Or.inr hm)⟩
  refine ⟨hok', rfl, by show s.g.bo ≤ gb.bo; omega, by show s.g.re ≤ gb.re; omega, htg,
    fun x hx _ => frm x (Nat.ne_of_lt hx), fun x b hb => ⟨b, ?_, rfl⟩, rfl, Nat.le_refl _, ?_, ?_, hregs, ?_, ?_,
    fun k e hke => Or.inl (by rw [← hcd]; exact hke), ?_⟩
  · rw [← hb]; exact frm x (Nat.ne_of_lt (unpM_lt hok (by rw [hb]; rfl)))
  · exact ⟨_, by show HoonMap.get (unpM gb) s.g.bo = _; rw [hunp, U1, if_pos rfl]; rfl, rfl⟩
  · -- the entries of the need handed back
    intro q hq
    rcases mem_entries_copyLaz hq with h | h
    · refine ⟨?_, q, Or.inl h, rfl⟩
      show (HoonMap.get (unpM gb) q.o).isSome = true
      rw [frm q.o (Nat.ne_of_lt (b1 _ q h))]; exact C.goal.ent q h
    · refine ⟨?_, q, Or.inr h, rfl⟩
      show (HoonMap.get (unpM gb) q.o).isSome = true
      rw [frm q.o (Nat.ne_of_lt (b2 _ q h))]; exact C.ent q h
  · -- none twice
    have e : lazyRegs (copyLaz n first.laz second) = flattenNeed n ++
        ((regsOf (aboutForks (A 0) first.laz.fork) ++ regsOf (aboutForks (A 0) second.fork)) ++
          (regsOf (aboutBonds (A 0) first.laz.bond) ++ regsOf (aboutBonds (A 0) second.bond))) := by
      rw [lazyRegs_eq]
      show flattenNeed n ++ (regsOf (aboutForks (A 0) (first.laz.fork ++ second.fork)) ++
        regsOf (aboutBonds (A 0) (first.laz.bond ++ second.bond))) = _
      rw [aboutForks_append, aboutBonds_append, regsOf_append, regsOf_append]
    have hnd := C.nodup
    have hlt : ∀ x ∈ lazyRegs first.laz ++ lazyRegs second, x < s.g.re := fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact C.goal.regs x h
      · exact C.regs x h
    rw [lazyRegs_eq first.laz, lazyRegs_eq second] at hnd hlt
    show (lazyRegs (copyLaz n first.laz second)).Nodup
    rw [e]
    exact nodup_copy hnd CO.nodup CO.regs hlt
  · -- none a proxy
    intro x hx
    show HoonMap.get gb.cond x = none
    rw [hcd]
    rcases (hregs x hx).2 with h | h | h
    · exact cond_none_of_ge hok h
    · exact C.goal.ncond x h
    · exact C.ncond x h
  · -- (RUN)
    intro σ w v rs hW hN hRA
    have hRA' : RidersApart ((first.laz, v) :: (second, v) :: rs) :=
      (ridersApart_iff ((first.laz, v) :: (second, v) :: rs)).2
        ((ridersApart_iff ((first.laz, A 0) :: (second, A 0) :: rs)).1 hRA)
    obtain ⟨hR1, hRt⟩ := List.pairwise_cons.1 hRA
    obtain ⟨hR2, _⟩ := List.pairwise_cons.1 hRt
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    rw [← hop_law hsf hok first.th C.goal.th_args ⟨bt, hbt, hpar⟩ w _ hRA' (C.ridersE_lt hok hN v) bF]
    obtain ⟨R1, R2, R3⟩ := copy_reqs s.g.bo v first.laz second n rs w.frames C.nodup
      (fun q hq => Nat.ne_of_lt (b1 v q hq)) (fun q hq => Nat.ne_of_lt (b2 v q hq))
    have hap : ∀ q ∈ (riders s.g.bo rs).filter (·.o == s.g.bo) ++ w.frames.filter (·.o == s.g.bo),
        ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ flattenNeed first.laz.sure.ned ∧
          x ∉ flattenNeed second.sure.ned := by
      intro q hq x hx
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨r, hr, hreg⟩ := riders_regs (List.mem_filter.1 hq).1
        have hxr := hreg x hx
        refine ⟨(hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x hxr, fun h => ?_, fun h => ?_⟩
        · exact hR1 r (List.mem_cons_of_mem _ hr) x (mem_lazyRegs.2 (Or.inl h)) hxr
        · exact hR2 r hr x (mem_lazyRegs.2 (Or.inl h)) hxr
      · obtain ⟨_, hfr⟩ := hW.frames q (List.mem_filter.1 hq).1
        obtain ⟨hlt, hno⟩ := hfr x hx
        exact ⟨hlt, fun h => hno first.laz (by simp) (mem_lazyRegs.2 (Or.inl h)),
          fun h => hno second (by simp) (mem_lazyRegs.2 (Or.inl h))⟩
    show Run w ⟨gb, s.soft⟩ (jmp0 s.g.bo) (riders s.g.bo ((copyLaz n first.laz second, v) :: rs)) =
      Run w (hopS s first.th) (jmp0 s.g.bo) (riders s.g.bo ((first.laz, v) :: (second, v) :: rs))
    refine Run_prep (s := hopS s first.th) (s' := ⟨gb, s.soft⟩) hsf hsf hok1 (Stable.true _) (at1 s.g.bo ops)
      hunp s.g.bo ⟨renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop first.th⟩, by rw [U1, if_pos rfl], rfl⟩ w _ _
      (fun x hx st tr a a' hA _ => ?_) ?_
    · rw [show at1 s.g.bo ops x = [] from if_neg hx]
      exact entryRel_same w.O (A 0) st tr (R1 x hx a) hA
    · rw [show at1 s.g.bo ops s.g.bo = ops from if_pos rfl, R2, R3]
      exact copy_entry CO hndlr hlr first.laz.sure.lok second.sure.lok v s.g.bo _ hap w.O (A 0) w.st w.trace
        w.store w.store (Agree.refl _ _)

/-! ## 4. The last step of the case `%6`: `+copy`, or a hop, `+lazy-shut` and `+copy` -/

theorem isSoft_noSoft {s : GenSf TM} (h : softFree s = true) : s.isSoft = noSoft := by
  funext o; simp [GenSf.isSoft, noSoft, get_soft_of_softFree h o]

/-- A test of `soft.gen` between two steps that are steps of `CM`. -/
theorem Twin.ite_soft {α : Type} (c : (Nat → Bool) → Bool) {X Y : CMS TM α} {X0 Y0 : CM TM α} (hX : Twin X X0)
    (hY : Twin Y Y0) : Twin (Comp.withSoft fun sf => if c sf then X else Y) (if c noSoft then X0 else Y0) := by
  intro s a s' h hsf
  have h' : (if c s.isSoft = true then X else Y) s = some (a, s') := h
  by_cases hc : c s.isSoft = true
  · rw [if_pos hc] at h'
    obtain ⟨hs, e, e0⟩ := hX s a s' h' hsf
    rw [isSoft_noSoft hs] at hc
    exact ⟨hs, e, by rw [if_pos hc]; exact e0⟩
  · rw [if_neg hc] at h'
    obtain ⟨hs, e, e0⟩ := hY s a s' h' hsf
    rw [isSoft_noSoft hs] at hc
    exact ⟨hs, e, by rw [if_neg hc]; exact e0⟩

/-- A step that is a step of `CM`, as a lifted step, when no soft call is open after it. -/
theorem Twin.toLift {α : Type} {f : CMS TM α} {f0 : CM TM α} (h : Twin f f0) {s s' : GenSf TM} {a : α}
    (hf : f s = some (a, s')) (hsf : softFree s' = true) : softFree s = true ∧ liftS f0 s = some (a, s') := by
  obtain ⟨h1, h2, h3⟩ := h s a s' hf hsf
  refine ⟨h1, ?_⟩
  show (f0 s.g).map (fun p => (p.1, (⟨p.2, s.soft⟩ : GenSf TM))) = some (a, s')
  rw [h3, ← h2]; rfl

/-- `+lazy-shut` reading `soft.gen`. -/
theorem twin_lazyShut (o : Nat) (laz : Lazy LS) : Twin (lazyShutS o laz) (lazyShut o laz) :=
  Twin.ite_soft (fun sf => !(lazyBig (softLess sf laz))) (Twin.pure laz)
    (Twin.bind (twin_kern o laz) (fun _ => Twin.pure _))

/-- **The last step of the case `%6`** (Hoon lines 4280 to 4285): `+copy` of the need of the branches into the
`next` of the test, or, when that need is big, a hop block, `+lazy-shut` at it, and `+copy` of what is left. -/
def sixLast (first : NextL LS) (lazy : Lazy LS) : CM TM (NextL LS) :=
  if !(lazyBig (softLess noSoft lazy)) then copyL first lazy else do
    let o ← emit ⟨[], [], Termin.hop first.th⟩
    let lazy ← lazyShut o lazy
    copyL ⟨first.laz, jmp0 o⟩ lazy

/-- The same, reading `soft.gen`. -/
def sixLastS (first : NextL LS) (lazy : Lazy LS) : CMS TM (NextL LS) :=
  Comp.withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL first lazy) else do
    let o ← liftS (emit ⟨[], [], Termin.hop first.th⟩)
    let lazy ← lazyShutS o lazy
    liftS (copyL ⟨first.laz, jmp0 o⟩ lazy)

theorem twin_sixLast (first : NextL LS) (lazy : Lazy LS) : Twin (sixLastS first lazy) (sixLast first lazy) :=
  Twin.ite_soft (fun sf => !(lazyBig (softLess sf lazy))) (Twin.lift _)
    (Twin.bind (Twin.lift _) fun o => Twin.bind (twin_lazyShut o lazy) fun _ => Twin.lift _)

theorem pairOK_this (l : Need) (r : Nat) : PairOK l (Need.this r) := by cases l <;> simp [PairOK]

theorem pairOK_none (l : Need) : PairOK l Need.none := by cases l <;> simp [PairOK]

theorem mem_regs_this {x r : Nat} (h : x ∈ lazyRegs (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS))) : x = r := by
  rw [lazyRegs_ofSure] at h
  simpa [flattenNeed] using h

set_option maxHeartbeats 800000 in
/-- **The steps of the last step of `%6`**: `+copy`, or the hop block, `+kern` at it (the two are `+kerf` of the
need of the branches at the `then` of the test) and `+copy` of the one register that is left. -/
theorem last_steps {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (sixLast first second) s = some (nex, s')) (hsf : softFree s = true) (hok : StOK s)
    (C : CopyPre s first second) :
    liftS (copyL first second) s = some (nex, s') ∨
    ∃ r gb1, kern s.g.bo second (hopS s first.th).g = some (r, gb1) ∧
      KerfPost s ⟨gb1, s.soft⟩ second first.th s.g.bo r ∧
      CopyPre ⟨gb1, s.soft⟩ ⟨first.laz, jmp0 s.g.bo⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩) ∧
      liftS (copyL ⟨first.laz, jmp0 s.g.bo⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩)) ⟨gb1, s.soft⟩ =
        some (nex, s') := by
  unfold sixLast at h
  by_cases hbig : (!(lazyBig (softLess noSoft second))) = true
  · rw [if_pos hbig] at h; exact Or.inl h
  rw [if_neg hbig, liftS_bind] at h
  -- the steps: the hop block, `+kern` at it, `+copy`
  obtain ⟨o, s1, he, h⟩ := bind_some h
  rw [emit_eq s _ hok.nodrop] at he
  cases he
  rw [liftS_bind] at h
  obtain ⟨laz2, s2, hsh, h⟩ := bind_some h
  unfold lazyShut at hsh
  rw [if_neg hbig, liftS_bind] at hsh
  obtain ⟨r, s2', hk, hsh⟩ := bind_some hsh
  simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
  obtain ⟨rfl, rfl⟩ := hsh
  obtain ⟨gb1, hk0, rfl⟩ := liftS_some hk
  have hnd := List.nodup_append.1 C.nodup
  -- the hop block and `+kern` at it are `+kerf` of the `next` of the second need at the target
  have KF := kerf_steps hk0 hsf hok ⟨C.goal.th_args, C.goal.th_blk, C.ent, C.regs, hnd.2.1, C.ncond⟩
  have hr : r = s.g.re := KF.r_eq
  have hre1 : s.g.re < gb1.re := KF.re_lt
  have hbo1 : gb1.bo = s.g.bo + 1 := KF.bo
  have keep1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true → (HoonMap.get (unpM gb1) x).isSome = true :=
    fun x hx => by
      cases hb : HoonMap.get (unpM s.g) x with
      | none => rw [hb] at hx; cases hx
      | some b =>
        obtain ⟨K, hK⟩ := KF.keep x b hb
        show (HoonMap.get (unpM (⟨gb1, s.soft⟩ : GenSf TM).g) x).isSome = true
        rw [hK]; rfl
  have nc1 : ∀ x, x < s.g.re → HoonMap.get s.g.cond x = none → HoonMap.get gb1.cond x = none := fun x hx hn => by
    cases e : HoonMap.get gb1.cond x with
    | none => rfl
    | some c =>
      rcases KF.cond x c e with h | h
      · rw [hn] at h; cases h
      · have h1 := h.1
        omega
  have noent2 : ∀ q, q ∈ entries (A 0) (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) → False :=
    fun q hq => by cases hq
  have C2 : CopyPre ⟨gb1, s.soft⟩ ⟨first.laz, jmp0 s.g.bo⟩ (ofSure ⟨Need.this r, HoonSet.empty⟩) := by
    refine ⟨⟨rfl, KF.blk, fun q hq => keep1 _ (C.goal.ent q hq),
      fun x hx => by have := C.goal.regs x hx; show x < gb1.re; omega, hnd.1,
      fun x hx => nc1 x (C.goal.regs x hx) (C.goal.ncond x hx)⟩, fun q hq => (noent2 q hq).elim, ?_, ?_, ?_,
      fun q _ e he => (noent2 e he).elim, pairOK_this _ _⟩
    · intro x hx
      have := mem_regs_this hx
      show x < gb1.re; omega
    · refine List.nodup_append.2 ⟨hnd.1, by rw [lazyRegs_ofSure]; simp [flattenNeed], fun a ha b hb e => ?_⟩
      have := mem_regs_this hb
      have := C.goal.regs a ha; omega
    · intro x hx
      rw [mem_regs_this hx]; exact KF.ncond
  exact Or.inr ⟨r, gb1, hk0, KF, C2, h⟩

set_option maxHeartbeats 800000 in
/-- **The law of the last step of `%6`**: what `+copy` hands back (`CopyPost`), on both branches of the size
test.  In the branch of `+lazy-shut` the need of the branches is met from one register by `+kern` at the hop
block, and the register rides in its place. -/
theorem last_law {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (h : liftS (sixLast first second) s = some (nex, s')) (hsf : softFree s = true) (hok : StOK s)
    (C : CopyPre s first second) : CopyPost s s' first second nex := by
  rcases last_steps h hsf hok C with h | ⟨r, gb1, hk0, KF, C2, h⟩
  · exact copy_law h hsf hok C
  have hnd := List.nodup_append.1 C.nodup
  have hr : r = s.g.re := KF.r_eq
  have hre1 : s.g.re < gb1.re := KF.re_lt
  have hbo1 : gb1.bo = s.g.bo + 1 := KF.bo
  have keep1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true → (HoonMap.get (unpM gb1) x).isSome = true :=
    fun x hx => by
      cases hb : HoonMap.get (unpM s.g) x with
      | none => rw [hb] at hx; cases hx
      | some b =>
        obtain ⟨K, hK⟩ := KF.keep x b hb
        show (HoonMap.get (unpM (⟨gb1, s.soft⟩ : GenSf TM).g) x).isSome = true
        rw [hK]; rfl
  have noent2 : ∀ q, q ∈ entries (A 0) (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure LS)) → False :=
    fun q hq => by cases hq
  have L := copy_law h hsf KF.ok C2
  have hbo' : gb1.bo ≤ s'.g.bo := L.bo_le
  have hre' : gb1.re ≤ s'.g.re := L.re_le
  have hth : gb1.bo ≤ nex.th.there := L.th_new
  refine ⟨L.ok, L.soft, by omega, by omega, L.tags.trans KF.tags, ?_, ?_, L.th_args, by omega, L.th_blk, ?_, ?_,
    L.nodup, L.ncond, ?_, ?_⟩
  · -- frame
    intro x hx hno
    rw [L.frame x (by show x < gb1.bo; omega) (fun q hq => (noent2 q hq).elim)]
    exact KF.frame x hx hno
  · -- every old block stays
    intro x b hb
    obtain ⟨K, hK⟩ := KF.keep x b hb
    obtain ⟨b', hb', hp'⟩ := L.keep x _ hK
    exact ⟨b', hb', hp'⟩
  · -- the entries
    intro q hq
    obtain ⟨hex, e, he, heo⟩ := L.ent q hq
    rcases he with he | he
    · exact ⟨hex, e, Or.inl he, heo⟩
    · exact (noent2 e he).elim
  · -- the registers
    intro x hx
    obtain ⟨hlt, h⟩ := L.regs x hx
    refine ⟨hlt, ?_⟩
    rcases h with h | h | h
    · have h' : gb1.re ≤ x := h
      exact Or.inl (by omega)
    · exact Or.inr (Or.inl h)
    · have := mem_regs_this h
      exact Or.inl (by omega)
  · -- the proxies
    intro k e hke
    rcases L.cond k e hke with h | ⟨_, q, hq, _⟩
    · rcases KF.cond k e h with h' | ⟨hlt, q, hq, htag⟩
      · exact Or.inl h'
      · exact Or.inr ⟨Nat.le_of_lt hlt, q, hq, htag⟩
    · exact (noent2 q hq).elim
  · -- (RUN): `+copy` of `[%this r]`, the two needs in the other order, `+kerf`
    intro σ w v rs hW hN hRA
    obtain ⟨hR1, hRt⟩ := List.pairwise_cons.1 hRA
    obtain ⟨hR2, hRr⟩ := List.pairwise_cons.1 hRt
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s.g.re := fun l hl => (hN l hl).1
    -- the world and the riders in the state after `+kerf`
    have hW2 : WOld w ⟨gb1, s.soft⟩ (first.laz :: ofSure ⟨Need.this r, HoonSet.empty⟩ :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; show k < gb1.re; omega, fun q hq => ?_⟩
      obtain ⟨hqo, hqr⟩ := hW.frames q hq
      refine ⟨by show q.o < gb1.bo; omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hqr x hx
      refine ⟨by show x < gb1.re; omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; exact hxl first.laz (by simp)
      · rw [hl]; intro hm
        have := mem_regs_this hm; omega
      · exact hxl l (by simp [hl])
    have hN2 : NeedsOK ⟨gb1, s.soft⟩ (rs.map (·.1)) := fun l hl =>
      ⟨fun x hx => by have := rlt l hl x hx; show x < gb1.re; omega, fun q hq => keep1 _ ((hN l hl).2 q hq)⟩
    have hRA2 : RidersApart ((first.laz, A 0) :: (ofSure ⟨Need.this r, HoonSet.empty⟩, A 0) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'
            have := mem_regs_this hx'
            have := C.goal.regs x hx; omega
          · exact hR1 a (List.mem_cons_of_mem _ ha) x hx hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          have := mem_regs_this hx
          have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega, hRr⟩⟩
    -- the world and the riders of `+kerf`: the first need rides
    have hWk : WOld w s (second :: ((first.laz, v) :: rs).map (·.1)) := by
      refine ⟨hW.store, fun q hq => ?_⟩
      obtain ⟨hqo, hqr⟩ := hW.frames q hq
      refine ⟨hqo, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hqr x hx
      refine ⟨hx0, fun l hl => ?_⟩
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl | hl
      · rw [hl]; exact hxl second (by simp)
      · rw [hl]; exact hxl first.laz (by simp)
      · exact hxl l (by simp [hl])
    have hNk : NeedsOK s (((first.laz, v) :: rs).map (·.1)) := by
      intro l hl
      simp only [List.map_cons, List.mem_cons] at hl
      rcases hl with hl | hl
      · rw [hl]; exact ⟨C.goal.regs, C.goal.ent⟩
      · exact hN l hl
    have hRAk : RidersApart ((second, A 0) :: (first.laz, v) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
          simp only [List.mem_cons] at ha
          rcases ha with ha | ha
          · rw [ha] at hx'; exact hR1 (second, A 0) (by simp) x hx' hx
          · exact hR2 a ha x hx hx',
        List.pairwise_cons.2 ⟨fun a ha x hx hx' => hR1 a (List.mem_cons_of_mem _ ha) x hx hx', hRr⟩⟩
    rw [L.run w v rs hW2 hN2 hRA2]
    show Run w ⟨gb1, s.soft⟩ (jmp0 s.g.bo)
        (riders s.g.bo ((first.laz, v) :: (ofSure ⟨Need.this r, HoonSet.empty⟩, v) :: rs)) =
      Run w s first.th (riders first.th.there ((first.laz, v) :: (second, v) :: rs))
    rw [Run_reqEq (s := ⟨gb1, s.soft⟩) hsf w _ (riders_swap s.g.bo first.laz v
        (ofSure ⟨Need.this r, HoonSet.empty⟩) v rs (fun x hx hx' => by
          have := mem_regs_this hx'
          have := C.goal.regs x hx; omega)),
      Run_reqEq hsf w _ (riders_swap first.th.there first.laz v second v rs
        (fun x hx hx' => hnd.2.2 x hx x hx' rfl))]
    exact KF.run w v ((first.laz, v) :: rs) hWk hNk hRAk

end Formalization.SkaModel.RunSpec

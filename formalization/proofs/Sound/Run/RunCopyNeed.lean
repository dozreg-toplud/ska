import proofs.Sound.Run.RunKern

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of `+copy-need-make-ops`

`+copy-need-make-ops` merges two sure needs: the merged need has the registers of one of the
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

/-- Goals that no op of `+copy-need-make-ops` defines a register of the merged need. -/
macro "ndst_tac" : tactic => `(tactic|
  (try simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Opt.aliasDst] at *
   regs_tac))

/-! ## 1. `+copy-need-make-ops` -/

theorem fits_none (v : Noun) : fits Need.none v = true := by cases v <;> rfl

theorem fits_this (r : Nat) (v : Noun) : fits (Need.this r) v = true := by cases v <;> rfl

theorem fits_lax (g r : Nat) (h t : Need) (v : Noun) : fits (Need.lax g r h t) v = true := by cases v <;> rfl

/-- A need of the inside of a `%lax` part is also a need outside one. -/
theorem laxIn_mono : ∀ (n : Need), laxIn true n = true → laxIn false n = true
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.pair _ _, h => by simp [laxIn] at h
  | Need.both _ _ _, h => by simp [laxIn] at h
  | Need.lax _ _ _ _, h => h

/-- A need of the inside of a `%lax` part names no part of a noun. -/
theorem fits_inner : ∀ (n : Need) (v : Noun), laxIn true n = true → fits n v = true
  | Need.none, v, _ => fits_none v
  | Need.this r, v, _ => fits_this r v
  | Need.pair _ _, _, h => by simp [laxIn] at h
  | Need.both _ _ _, _, h => by simp [laxIn] at h
  | Need.lax g r h t, v, _ => fits_lax g r h t v

theorem laxIn_lax {i : Bool} {g r : Nat} {h t : Need} (hh : laxIn i (Need.lax g r h t) = true) :
    laxIn true h = true ∧ laxIn true t = true := by
  simpa [laxIn] using hh

theorem laxIn_pair {p q : Need} (hh : laxIn false (Need.pair p q) = true) :
    laxIn false p = true ∧ laxIn false q = true := by
  simpa [laxIn] using hh

theorem laxIn_both {x : Nat} {h t : Need} (hh : laxIn false (Need.both x h t) = true) :
    laxIn false h = true ∧ laxIn false t = true := by
  simpa [laxIn] using hh

theorem runOps_mov_last (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (s d : Nat) (m : Regs) (v : Noun)
    (h : HoonMap.get m s = some (some v)) :
    runOps O scry st m tr [Pole.mov s d] = some (Tone.zero (A 0), HoonMap.put m d (some v), tr, st) := by
  rw [runOps_mov O scry st tr s d [] m v (by simp [read, h]), runOps_nil]

theorem read_of_get {m : Regs} {x : Nat} {v : Noun} (h : HoonMap.get m x = some (some v)) : read x m = some v := by
  simp [read, h]

theorem Holds.none (v : Noun) (m : Regs) : Holds Need.none v m := by cases v <;> trivial

theorem Holds.this_iff {r : Nat} {v : Noun} {m : Regs} :
    Holds (Need.this r) v m ↔ HoonMap.get m r = some (some v) := by cases v <;> exact Iff.rfl

/-- Registers that hold the parts of a noun still do after a put elsewhere. -/
theorem Holds.put {n : Need} {v : Noun} {m : Regs} (h : Holds n v m) {d : Nat} (hd : d ∉ flattenNeed n)
    (u : Option Noun) : Holds n v (HoonMap.put m d u) :=
  Holds.congr n v m _ (fun x hx => by
    rw [HoonMap.get_put, ite_eq_right (fun (e : x = d) => hd (by rw [← e]; exact hx))]) h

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

/-- A `%lax` part is held: (LAX). -/
theorem Holds.lax_iff {g r : Nat} {h t : Need} {v : Noun} {m : Regs} :
    Holds (Need.lax g r h t) v m ↔ Defd (g :: r :: (flattenNeed h ++ flattenNeed t)) m ∧
      ((HoonMap.get m g = some (some (A 0)) ∧ HoonMap.get m r = some (some v)) ∨
        (HoonMap.get m g = some (some (A 1)) ∧ ∃ a b, v = Noun.cell a b ∧ Holds h a m ∧ Holds t b m)) := by
  cases v with
  | atom k =>
    constructor
    · intro hh; exact ⟨hh.1, Or.inl hh.2⟩
    · rintro ⟨hd, hc⟩
      rcases hc with hc | ⟨_, a, b, e, _⟩
      · exact ⟨hd, hc⟩
      · cases e
  | cell a b =>
    constructor
    · intro hh
      refine ⟨hh.1, hh.2.elim Or.inl (fun w => Or.inr ⟨w.1, a, b, rfl, w.2⟩)⟩
    · rintro ⟨hd, hc⟩
      rcases hc with hc | ⟨hg, a', b', e, h1, h2⟩
      · exact ⟨hd, Or.inl hc⟩
      · cases e; exact ⟨hd, Or.inr ⟨hg, h1, h2⟩⟩

/-- A `%lax` part met whole is held. -/
theorem holds_whole (d : Nat → Noun) (g r : Nat) (h t : Need) (v : Noun) (m : Regs)
    (hnd : (g :: r :: (flattenNeed h ++ flattenNeed t)).Nodup) :
    Holds (Need.lax g r h t) v (fillWhole d g r h t v m) := by
  obtain ⟨a, b, _⟩ := fillWhole_vals d g r h t v m hnd
  exact Holds.lax_iff.2 ⟨fillWhole_defd d g r h t v m hnd, Or.inl ⟨a, b⟩⟩

/-! ### Moves and immediates that read the merged need -/

/-- A move from a register of `S` into a register of `D`, or an immediate into a register of `D`. -/
def LopIn (S D : List Nat) : Pole → Prop
  | Pole.mov s d => s ∈ S ∧ d ∈ D
  | Pole.imm _ d => d ∈ D
  | _ => False

theorem lop_one {S D : List Nat} {p : Pole} (h : LopIn S D p) : ∀ q ∈ [p], LopIn S D q := by
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq; exact h

theorem LopIn.mono {S D S' D' : List Nat} {p : Pole} (h : LopIn S D p) (hS : ∀ y ∈ S, y ∈ S')
    (hD : ∀ y ∈ D, y ∈ D') : LopIn S' D' p := by
  cases p <;> first | exact h.elim | exact ⟨hS _ h.1, hD _ h.2⟩ | exact hD _ h

theorem lop_app {S D : List Nat} {K1 K2 : List Pole} (h1 : ∀ p ∈ K1, LopIn S D p) (h2 : ∀ p ∈ K2, LopIn S D p) :
    ∀ p ∈ K1 ++ K2, LopIn S D p := fun p hp => (List.mem_append.1 hp).elim (h1 p) (h2 p)

theorem lop_parts {S D Sa Da Sb Db : List Nat} {Ka Kb : List Pole} (la : ∀ p ∈ Ka, LopIn Sa Da p)
    (lb : ∀ p ∈ Kb, LopIn Sb Db p) (h1 : ∀ y ∈ Sa, y ∈ S) (h2 : ∀ y ∈ Da, y ∈ D) (h3 : ∀ y ∈ Sb, y ∈ S)
    (h4 : ∀ y ∈ Db, y ∈ D) : ∀ p ∈ Kb ++ Ka, LopIn S D p :=
  lop_app (fun p hp => (lb p hp).mono h3 h4) (fun p hp => (la p hp).mono h1 h2)

theorem lop_dst {S D : List Nat} : ∀ {K : List Pole}, (∀ p ∈ K, LopIn S D p) → ∀ x ∈ K.filterMap Opt.aliasDst, x ∈ D
  | [], _, x, hx => by cases hx
  | p :: K, h, x, hx => by
    have hp := h p (by simp)
    have hK : ∀ q ∈ K, LopIn S D q := fun q hq => h q (by simp [hq])
    cases p with
    | mov s d =>
      simp only [List.filterMap_cons, Opt.aliasDst, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp.2
      · exact lop_dst hK x hx
    | imm n d =>
      simp only [List.filterMap_cons, Opt.aliasDst, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact lop_dst hK x hx
    | _ => exact hp.elim

/-- Moves and immediates are plain ops. -/
theorem lop_plain {S D : List Nat} {K : List Pole} (h : ∀ p ∈ K, LopIn S D p) : PlainOps K := by
  intro p hp
  have hl := h p hp
  cases p <;> first | rfl | exact hl.elim

/-- **Moves and immediates that read registers which hold nouns**: they run, every register that held a noun
holds one after, every destination holds one, and no other register changes. -/
theorem lopS_defd {S D : List Nat} : ∀ (K : List Pole) (m : Regs), Defd S m → (∀ p ∈ K, LopIn S D p) →
    ∃ a, lopS K m = some a ∧ (∀ x, (∃ u, HoonMap.get m x = some (some u)) → ∃ u, HoonMap.get a x = some (some u)) ∧
      (∀ x ∈ K.filterMap Opt.aliasDst, ∃ u, HoonMap.get a x = some (some u)) ∧
      ∀ x, x ∉ K.filterMap Opt.aliasDst → HoonMap.get a x = HoonMap.get m x
  | [], m, _, _ => ⟨m, rfl, fun _ h => h, fun x hx => (by cases hx), fun _ _ => rfl⟩
  | p :: K, m, hd, h => by
    have hp := h p (by simp)
    have hK : ∀ q ∈ K, LopIn S D q := fun q hq => h q (by simp [hq])
    have step : ∀ (d : Nat) (u : Noun), lopS K (HoonMap.put m d (some u)) = lopS (p :: K) m →
        Opt.aliasDst p = some d →
        ∃ a, lopS (p :: K) m = some a ∧
          (∀ x, (∃ u, HoonMap.get m x = some (some u)) → ∃ u, HoonMap.get a x = some (some u)) ∧
          (∀ x ∈ (p :: K).filterMap Opt.aliasDst, ∃ u, HoonMap.get a x = some (some u)) ∧
          ∀ x, x ∉ (p :: K).filterMap Opt.aliasDst → HoonMap.get a x = HoonMap.get m x := by
      intro d u e ed
      have hput : ∀ x, (∃ w, HoonMap.get m x = some (some w)) →
          ∃ w, HoonMap.get (HoonMap.put m d (some u)) x = some (some w) := by
        intro x hx
        rw [HoonMap.get_put]
        by_cases hxd : x = d
        · rw [ite_eq_left hxd]; exact ⟨u, rfl⟩
        · rw [ite_eq_right hxd]; exact hx
      obtain ⟨a, ea, k1, k2, k3⟩ := lopS_defd K (HoonMap.put m d (some u)) (fun x hx => hput x (hd x hx)) hK
      refine ⟨a, by rw [← e]; exact ea, fun x hx => k1 x (hput x hx), fun x hx => ?_, fun x hx => ?_⟩
      · simp only [List.filterMap_cons, ed, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact k1 x ⟨u, by rw [HoonMap.get_put, ite_eq_left rfl]⟩
        · exact k2 x hx
      · simp only [List.filterMap_cons, ed, List.mem_cons, not_or] at hx
        rw [k3 x hx.2, HoonMap.get_put, ite_eq_right hx.1]
    cases p with
    | mov s d =>
      obtain ⟨u, hu⟩ := hd s hp.1
      exact step d u (by simp only [lopS, read_of_get hu, Option.bind_some]) rfl
    | imm n d => exact step d n rfl rfl
    | _ => exact hp.elim

/-- **Moves and immediates that read only registers of `S`**: what the registers of `S` and the destinations hold
after depends only on what the registers of `S` held. -/
theorem lopS_srcs {S D : List Nat} : ∀ (K : List Pole) (T : Nat → Prop) (m1 m2 a : Regs),
    (∀ x ∈ S, T x) → (∀ x, T x → HoonMap.get m1 x = HoonMap.get m2 x) → (∀ p ∈ K, LopIn S D p) → lopS K m1 = some a →
    ∃ b, lopS K m2 = some b ∧ ∀ x, (T x ∨ x ∈ K.filterMap Opt.aliasDst) → HoonMap.get a x = HoonMap.get b x
  | [], T, m1, m2, a, _, hT, _, h => by
    cases h
    exact ⟨m2, rfl, fun x hx => hx.elim (hT x) (fun h => by cases h)⟩
  | p :: K, T, m1, m2, a, hS, hT, h, ha => by
    have hp := h p (by simp)
    have hK : ∀ q ∈ K, LopIn S D q := fun q hq => h q (by simp [hq])
    have step : ∀ (d : Nat) (u : Noun), lopS K (HoonMap.put m1 d (some u)) = some a →
        lopS K (HoonMap.put m2 d (some u)) = lopS (p :: K) m2 → Opt.aliasDst p = some d →
        ∃ b, lopS (p :: K) m2 = some b ∧
          ∀ x, (T x ∨ x ∈ (p :: K).filterMap Opt.aliasDst) → HoonMap.get a x = HoonMap.get b x := by
      intro d u e1 e2 ed
      obtain ⟨b, eb, hb⟩ := lopS_srcs K (fun x => T x ∨ x = d) (HoonMap.put m1 d (some u)) (HoonMap.put m2 d (some u)) a
        (fun x hx => Or.inl (hS x hx)) (fun x hx => by
          rw [HoonMap.get_put, HoonMap.get_put]
          by_cases hxd : x = d
          · rw [ite_eq_left hxd, ite_eq_left hxd]
          · rw [ite_eq_right hxd, ite_eq_right hxd]; exact hT x (hx.elim id (fun e => (hxd e).elim))) hK e1
      refine ⟨b, by rw [← e2]; exact eb, fun x hx => hb x ?_⟩
      simp only [List.filterMap_cons, ed, List.mem_cons] at hx
      rcases hx with hx | hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    cases p with
    | mov s d =>
      have es : read s m1 = read s m2 := read_congr (hT s (hS s hp.1))
      simp only [lopS] at ha
      cases e : read s m1 with
      | none => rw [e] at ha; cases ha
      | some u =>
        rw [e] at ha
        exact step d u ha (by simp only [lopS, ← es, e, Option.bind_some]) rfl
    | imm n d => exact step d n ha rfl rfl
    | _ => exact hp.elim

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
  rw [HoonMap.get_put, ite_eq_right]
  intro e; subst e
  rcases hd with hd | hd
  · exact hx hd
  · exact hx' hd

/-- The ops of the two halves: those of the tail run first. -/
theorem copyDo_parts {hl hr tl tr a b : Need} {Ka Kb : List Pole} (ha : CopyDo hl hr a Ka)
    (hb : CopyDo tl tr b Kb) (hKb : PlainOps Kb)
    (d1 : ∀ x ∈ flattenNeed a, x ∉ flattenNeed tl ∧ x ∉ flattenNeed tr)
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
  rw [runOps_append_end O scry Kb hKb.ends, rb]
  exact ra

/-- One op defines no register twice. -/
theorem dnd_single (p : Pole) : ([p].filterMap Opt.aliasDst).Nodup := by
  cases h : Opt.aliasDst p <;> simp [List.filterMap_cons, h]

/-- The ops of two halves that define registers of lists apart. -/
theorem dnd_two {Da Db : List Nat} {Ka Kb : List Pole} (na : (Ka.filterMap Opt.aliasDst).Nodup)
    (nb : (Kb.filterMap Opt.aliasDst).Nodup) (la : ∀ x ∈ Ka.filterMap Opt.aliasDst, x ∈ Da)
    (lb : ∀ x ∈ Kb.filterMap Opt.aliasDst, x ∈ Db) (hab : ∀ x ∈ Da, x ∉ Db) :
    ((Kb ++ Ka).filterMap Opt.aliasDst).Nodup := by
  rw [List.filterMap_append]
  exact List.nodup_append.2 ⟨nb, na, fun x hx y hy e => hab y (la y hy) (e ▸ lb x hx)⟩

/-- The ops of two halves and ops after them. -/
theorem dnd_three {Da Db D0 : List Nat} {Ka Kb K0 : List Pole} (na : (Ka.filterMap Opt.aliasDst).Nodup)
    (nb : (Kb.filterMap Opt.aliasDst).Nodup) (n0 : (K0.filterMap Opt.aliasDst).Nodup)
    (la : ∀ x ∈ Ka.filterMap Opt.aliasDst, x ∈ Da) (lb : ∀ x ∈ Kb.filterMap Opt.aliasDst, x ∈ Db)
    (l0 : ∀ x ∈ K0.filterMap Opt.aliasDst, x ∈ D0) (hab : ∀ x ∈ Da, x ∉ Db)
    (h0 : ∀ x ∈ D0, x ∉ Da ∧ x ∉ Db) : ((Kb ++ Ka ++ K0).filterMap Opt.aliasDst).Nodup := by
  rw [List.filterMap_append]
  refine List.nodup_append.2 ⟨dnd_two na nb la lb hab, n0, fun x hx y hy e => ?_⟩
  subst e
  rw [List.filterMap_append] at hx
  rcases List.mem_append.1 hx with h | h
  · exact (h0 x (l0 x hy)).2 (lb x h)
  · exact (h0 x (l0 x hy)).1 (la x h)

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
  /-- the ops are moves from registers of `n` and immediates, into registers of `l` and `r` -/
  lop : ∀ p ∈ K, LopIn (flattenNeed n) (flattenNeed l ++ flattenNeed r) p
  /-- (ONCE): no op defines a register of `n` -/
  ndst : ∀ x ∈ flattenNeed n, x ∉ K.filterMap Opt.aliasDst
  /-- (RAW-ONCE): no two ops define one register -/
  dnd : (K.filterMap Opt.aliasDst).Nodup

/-- The ops of `+copy-need` are plain ops. -/
theorem CopyOut.plain {g g' : Gen TM} {l r n : Need} {K : List Pole} (C : CopyOut g g' l r n K) : PlainOps K :=
  lop_plain C.lop

/-- The two needs the other way round. -/
theorem CopyOut.swap {g g' : Gen TM} {l r n : Need} {K : List Pole} (C : CopyOut g g' l r n K) :
    CopyOut g g' r l n K :=
  { rest := C.rest
    re_le := C.re_le
    regs := fun x hx => (C.regs x hx).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))
    nodup := C.nodup
    kregs := fun p hp x hx =>
      (C.kregs p hp x hx).elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))
    absent := fun e => ⟨(C.absent e).2, (C.absent e).1⟩
    fits := fun v => by rw [C.fits v, Bool.and_comm]
    sem := fun σ O scry st tr v m h => by
      obtain ⟨m3, a, b, c, d⟩ := C.sem σ O scry st tr v m h
      exact ⟨m3, a, c, b, fun x hx hx' => d x hx' hx⟩
    cov := fun x hx => C.cov x hx.symm
    lop := fun p hp => (C.lop p hp).mono (fun _ h => h) (fun y hy => by
      rcases List.mem_append.1 hy with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h)
    ndst := C.ndst
    dnd := C.dnd }

/-- No two pairs of `%none`s meet: there the Hoon's `+cons-need` would drop a cell that both needs
take apart.  (A need of the compiler has no pair of two `%none`s at all.) -/
def PairOK : Need → Need → Prop
  | Need.pair pl ql, Need.pair pr qr =>
      ¬(pl = Need.none ∧ pr = Need.none ∧ ql = Need.none ∧ qr = Need.none) ∧ PairOK pl pr ∧ PairOK ql qr
  | Need.both _ hl tl, Need.both _ hr tr => PairOK hl hr ∧ PairOK tl tr
  | Need.both _ hl tl, Need.pair p q => PairOK hl p ∧ PairOK tl q
  | Need.pair pl ql, Need.both _ h t => PairOK pl h ∧ PairOK ql t
  | _, _ => True

/-- A need of the inside of a `%lax` part meets `PairOK` with every need. -/
theorem pairOK_inner {x y : Need} (h : laxIn true x = true) : PairOK x y := by
  cases x with
  | none => cases y <;> simp [PairOK]
  | this _ => cases y <;> simp [PairOK]
  | pair _ _ => simp [laxIn] at h
  | both _ _ _ => simp [laxIn] at h
  | lax _ _ _ _ => cases y <;> simp [PairOK]

theorem dst_laxWhole (x g r : Nat) (h t : Need) :
    (laxWholeOps x g r h t).filterMap Opt.aliasDst = r :: g :: (flattenNeed h ++ flattenNeed t) := by
  have e : ∀ L : List Nat, (L.map fun y => Pole.imm (A 0) y).filterMap Opt.aliasDst = L := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons, List.filterMap_cons, Opt.aliasDst, ih]
  unfold laxWholeOps
  simp only [List.filterMap_cons, Opt.aliasDst, e]

theorem lop_laxWhole {S D : List Nat} {x g r : Nat} {h t : Need} (hx : x ∈ S)
    (hD : ∀ y ∈ g :: r :: (flattenNeed h ++ flattenNeed t), y ∈ D) : ∀ p ∈ laxWholeOps x g r h t, LopIn S D p := by
  intro p hp
  simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨y, hy, rfl⟩
  · exact ⟨hx, hD r (by simp)⟩
  · exact hD g (by simp)
  · exact hD y (by simp only [List.mem_cons]; exact Or.inr (Or.inr hy))

/-- **`+lax-whole` against a need that holds the noun in the register `x`**: the `%lax` part is met whole. -/
theorem copyDo_laxWhole {n : Need} {x gl rl : Nat} {hl tl : Need}
    (hndl : (gl :: rl :: (flattenNeed hl ++ flattenNeed tl)).Nodup)
    (hx : ∀ v m, Holds n v m → HoonMap.get m x = some (some v))
    (hn : ∀ y ∈ flattenNeed n, y ∉ gl :: rl :: (flattenNeed hl ++ flattenNeed tl)) :
    CopyDo (Need.lax gl rl hl tl) n n (laxWholeOps x gl rl hl tl) := by
  intro σ O scry st tr v m hh
  have hgr : gl ≠ rl := fun e => (List.nodup_cons.1 hndl).1 (by simp [e])
  have e := lopS_laxWhole x gl rl hl tl m v (read_of_get (hx v m hh)) hgr
  exact ⟨_, runOps_lopS O scry st tr _ m _ e, holds_whole _ gl rl hl tl v m hndl,
    Holds.congr n v m _ (fun y hy => fillWhole_get _ gl rl hl tl v m y (hn y hy)) hh,
    fun y hy _ => fillWhole_get _ gl rl hl tl v m y hy⟩

theorem copyOut_left_none (g : Gen TM) (r : Need) (hnd : (flattenNeed r).Nodup) :
    CopyOut g g Need.none r r [] :=
  { rest := rfl
    re_le := Nat.le_refl _
    regs := fun x hx => Or.inr (Or.inl hx)
    nodup := hnd
    kregs := fun p hp => by cases hp
    absent := fun h => ⟨rfl, h⟩
    fits := fun v => by rw [fits_none]; rfl
    sem := fun σ O scry st tr v m h => ⟨m, runOps_nil O scry st m tr, Holds.none v m, h, fun _ _ _ => rfl⟩
    cov := fun x hx => Or.inl (hx.elim (fun h => by simp [flattenNeed] at h) id)
    lop := fun p hp => by cases hp
    ndst := fun x _ hx => by cases hx
    dnd := List.nodup_nil }

theorem copyOut_right_none (g : Gen TM) (l : Need) (hnd : (flattenNeed l).Nodup) :
    CopyOut g g l Need.none l [] :=
  { rest := rfl
    re_le := Nat.le_refl _
    regs := fun x hx => Or.inl hx
    nodup := hnd
    kregs := fun p hp => by cases hp
    absent := fun h => ⟨h, rfl⟩
    fits := fun v => by rw [fits_none, Bool.and_true]
    sem := fun σ O scry st tr v m h => ⟨m, runOps_nil O scry st m tr, h, Holds.none v m, fun _ _ _ => rfl⟩
    cov := fun x hx => Or.inl (hx.elim id (fun h => by simp [flattenNeed] at h))
    lop := fun p hp => by cases hp
    ndst := fun x _ hx => by cases hx
    dnd := List.nodup_nil }

theorem fits_and4 (a b c d : Bool) : ((a && b) && (c && d)) = ((a && c) && (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The statement of `copyNeed_sem` at two needs.  A branch of its proof that is a lemma of its own takes the law at
the smaller needs in this form. -/
private def CopyNeedSem (l r : Need) : Prop :=
  ∀ (ops : List Pole) (g g' : Gen TM) (n : Need) (ops' : List Pole),
    copyNeed l r ops g = some ((n, ops'), g') → PairOK l r → laxIn false l = true → laxIn false r = true →
    (flattenNeed l ++ flattenNeed r).Nodup →
    (∀ x ∈ flattenNeed l ++ flattenNeed r, x < g.re) → ∃ K, ops' = K ++ ops ∧ CopyOut g g' l r n K

set_option maxHeartbeats 1600000 in
/-- The branch of `copyNeed_sem` at `%both` on the left and `%both` on the right, from the law at the two heads
(`ihh`) and at the two tails (`iht`). -/
private theorem copyNeed_sem_both_both {rl : Nat} {hl tl : Need} {x : Nat} {hr tr : Need}
    (ihh : CopyNeedSem hl hr) (iht : CopyNeedSem tl tr) :
    CopyNeedSem (Need.both rl hl tl) (Need.both x hr tr) := by
    intro ops g g' n ops' h hpo hli hri hnd hlt
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨Ka, rfl, ra, rea, rga, nda, kra, _, fa, sa, ca, la, da, dda⟩ := ihh _ g g1 a ops1 h1 hpo.1 (laxIn_both hli).1 (laxIn_both hri).1
      (by regs_tac) (by regs_tac)
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, _, fb, sb, cb, lb, db, ddb⟩ := iht _ g1 g' b _ h2 hpo.2 (laxIn_both hli).2 (laxIn_both hri).2
      (by regs_tac) (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) rea)
    refine ⟨Kb ++ Ka ++ [Pole.mov x rl], by simp, by rw [rb, ra], Nat.le_trans rea reb, ?_, ?_, ?_,
      fun e => (by cases e), fun v => ?_, ?_, fun y hy => by have := ca y; have := cb y; cov_tac,
      lop_app (lop_parts la lb (fun y hy => by regs_tac) (fun y hy => by regs_tac)
        (fun y hy => by regs_tac) (fun y hy => by regs_tac)) (lop_one (by simp [LopIn, flattenNeed])),
      fun y hy hd => by
        have := da y; have := db y; have := lop_dst la y; have := lop_dst lb y; have := rga y; have := rgb y
        have := hlt y; ndst_tac,
      dnd_three (D0 := [rl]) dda ddb (dnd_single _) (lop_dst la) (lop_dst lb)
        (fun y hy => by simpa [Opt.aliasDst] using hy) (fun y hy => by regs_tac) (fun y hy => by regs_tac)⟩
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
      obtain ⟨m3, hrun, k1, k2, k3, k4, hfr⟩ := copyDo_parts sa sb (lop_plain lb) (fun y hy => by have := rga y hy; regs_tac)
        (fun y hy => by regs_tac) σ O scry st tr' va vb m hA hB
      have hx3 : HoonMap.get m3 x = some (some (Noun.cell va vb)) := by
        rw [hfr x (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]; exact hx
      refine ⟨HoonMap.put m3 rl (some (Noun.cell va vb)), ?_, ⟨by rw [HoonMap.get_put, ite_eq_left rfl],
        k1.put (by regs_tac) _, k3.put (by regs_tac) _⟩, ⟨?_, k2.put (by regs_tac) _, k4.put (by regs_tac) _⟩,
        fun y hy hy' => ?_⟩
      · rw [runOps_append _ _ _ rfl, hrun]
        exact runOps_mov_last O scry st tr' x rl m3 _ hx3
      · rw [HoonMap.get_put, ite_eq_right (by regs_tac)]; exact hx3
      · rw [HoonMap.get_put, ite_eq_right (by regs_tac),
          hfr y (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]

set_option maxHeartbeats 1600000 in
/-- The branch of `copyNeed_sem` at `%both` on the left and a cell of two needs on the right, from the law at the two heads
(`ihh`) and at the two tails (`iht`). -/
private theorem copyNeed_sem_both_pair {rl : Nat} {hl tl p q : Need}
    (ihh : CopyNeedSem hl p) (iht : CopyNeedSem tl q) :
    CopyNeedSem (Need.both rl hl tl) (Need.pair p q) := by
    intro ops g g' n ops' h hpo hli hri hnd hlt
    simp only [copyNeed] at h
    obtain ⟨x, g0, h0, h⟩ := bindC_some h
    have e0 : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (x, g0) := h0
    cases e0
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl q y.2 >>= fun z => pure (Need.both g.re y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both g.re a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨Ka, rfl, ra, rea, rga, nda, kra, _, fa, sa, ca, la, da, dda⟩ := ihh _ _ g1 a ops1 h1 hpo.1 (laxIn_both hli).1 (laxIn_pair hri).1
      (by regs_tac) (fun y hy => Nat.lt_succ_of_lt (hlt y (by regs_tac)))
    have rea' : g.re + 1 ≤ g1.re := rea
    have rga' : ∀ y ∈ flattenNeed a, y ∈ flattenNeed hl ∨ y ∈ flattenNeed p ∨ (g.re + 1 ≤ y ∧ y < g1.re) := rga
    have kra' : ∀ p' ∈ Ka, ∀ y ∈ Opt.poleRegs p', y ∈ flattenNeed hl ∨ y ∈ flattenNeed p ∨
        (g.re + 1 ≤ y ∧ y < g1.re) := kra
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, _, fb, sb, cb, lb, db, ddb⟩ := iht _ g1 g' b _ h2 hpo.2 (laxIn_both hli).2 (laxIn_pair hri).2
      (by regs_tac) (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) (by omega))
    refine ⟨Kb ++ Ka ++ [Pole.mov g.re rl], by simp, by rw [rb, ra], by omega, ?_, ?_, ?_,
      fun e => (by cases e), fun v => ?_, ?_, fun y hy => by have := ca y; have := cb y; cov_tac,
      lop_app (lop_parts la lb (fun y hy => by regs_tac) (fun y hy => by regs_tac)
        (fun y hy => by regs_tac) (fun y hy => by regs_tac)) (lop_one (by simp [LopIn, flattenNeed])),
      fun y hy hd => by
        have := da y; have := db y; have := lop_dst la y; have := lop_dst lb y; have := rga y; have := rgb y
        have := hlt y; ndst_tac,
      dnd_three (D0 := [rl]) dda ddb (dnd_single _) (lop_dst la) (lop_dst lb)
        (fun y hy => by simpa [Opt.aliasDst] using hy) (fun y hy => by regs_tac) (fun y hy => by regs_tac)⟩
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
      obtain ⟨m3, hrun, k1, k2, k3, k4, hfr⟩ := copyDo_parts sa sb (lop_plain lb) (fun y hy => by have := rga' y hy; regs_tac)
        (fun y hy => by regs_tac) σ O scry st tr' va vb m hA hB
      have hx3 : HoonMap.get m3 g.re = some (some (Noun.cell va vb)) := by
        rw [hfr g.re (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]; exact hx
      refine ⟨HoonMap.put m3 rl (some (Noun.cell va vb)), ?_, ⟨by rw [HoonMap.get_put, ite_eq_left rfl],
        k1.put (by regs_tac) _, k3.put (by regs_tac) _⟩, ⟨k2.put (by regs_tac) _, k4.put (by regs_tac) _⟩,
        fun y hy hy' => ?_⟩
      · rw [runOps_append _ _ _ rfl, hrun]
        exact runOps_mov_last O scry st tr' g.re rl m3 _ hx3
      · rw [HoonMap.get_put, ite_eq_right (by regs_tac),
          hfr y (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]

set_option maxHeartbeats 1600000 in
/-- The branch of `copyNeed_sem` at a cell of two needs on the left and a cell of two needs on the right, from the law at the two heads
(`ihh`) and at the two tails (`iht`). -/
private theorem copyNeed_sem_pair_pair {pl ql pr qr : Need}
    (ihh : CopyNeedSem pl pr) (iht : CopyNeedSem ql qr) :
    CopyNeedSem (Need.pair pl ql) (Need.pair pr qr) := by
    intro ops g g' n ops' h hpo hli hri hnd hlt
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql qr y.2 >>= fun z => pure (consNeed y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((consNeed a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨Ka, rfl, ra, rea, rga, nda, kra, aba, fa, sa, ca, la, da, dda⟩ := ihh _ g g1 a ops1 h1 hpo.2.1 (laxIn_pair hli).1 (laxIn_pair hri).1
      (by regs_tac) (by regs_tac)
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, abb, fb, sb, cb, lb, db, ddb⟩ := iht _ g1 g' b _ h2 hpo.2.2 (laxIn_pair hli).2 (laxIn_pair hri).2
      (by regs_tac) (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) rea)
    have hc : consNeed a b = Need.pair a b := by
      unfold consNeed
      rw [ite_eq_right]
      rintro ⟨e1, e2⟩
      exact hpo.1 ⟨(aba e1).1, (aba e1).2, (abb e2).1, (abb e2).2⟩
    rw [hc]
    refine ⟨Kb ++ Ka, by simp, by rw [rb, ra], Nat.le_trans rea reb, ?_, ?_, ?_,
      fun e => (by cases e), fun v => ?_, ?_, fun y hy => by have := ca y; have := cb y; cov_tac,
      lop_parts la lb (fun y hy => by regs_tac) (fun y hy => by regs_tac)
        (fun y hy => by regs_tac) (fun y hy => by regs_tac),
      fun y hy hd => by
        have := da y; have := db y; have := lop_dst la y; have := lop_dst lb y; have := rga y; have := rgb y
        have := hlt y; ndst_tac,
      dnd_two dda ddb (lop_dst la) (lop_dst lb) (fun y hy => by regs_tac)⟩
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
      obtain ⟨m3, hrun, k1, k2, k3, k4, hfr⟩ := copyDo_parts sa sb (lop_plain lb) (fun y hy => by have := rga y hy; regs_tac)
        (fun y hy => by regs_tac) σ O scry st tr' va vb m hA hB
      exact ⟨m3, hrun, ⟨k1, k3⟩, ⟨k2, k4⟩, fun y hy hy' =>
        hfr y (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)⟩

set_option maxHeartbeats 1600000 in
/-- The branch of `copyNeed_sem` at a cell of two needs on the left and `%both` on the right, from the law at the two heads
(`ihh`) and at the two tails (`iht`). -/
private theorem copyNeed_sem_pair_both {pl ql : Need} {x : Nat} {hr tr : Need}
    (ihh : CopyNeedSem pl hr) (iht : CopyNeedSem ql tr) :
    CopyNeedSem (Need.pair pl ql) (Need.both x hr tr) := by
    intro ops g g' n ops' h hpo hli hri hnd hlt
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨Ka, rfl, ra, rea, rga, nda, kra, _, fa, sa, ca, la, da, dda⟩ := ihh _ g g1 a ops1 h1 hpo.1 (laxIn_pair hli).1 (laxIn_both hri).1
      (by regs_tac) (by regs_tac)
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, _, fb, sb, cb, lb, db, ddb⟩ := iht _ g1 g' b _ h2 hpo.2 (laxIn_pair hli).2 (laxIn_both hri).2
      (by regs_tac) (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) rea)
    refine ⟨Kb ++ Ka, by simp, by rw [rb, ra], Nat.le_trans rea reb, ?_, ?_, ?_,
      fun e => (by cases e), fun v => ?_, ?_, fun y hy => by have := ca y; have := cb y; cov_tac,
      lop_parts la lb (fun y hy => by regs_tac) (fun y hy => by regs_tac)
        (fun y hy => by regs_tac) (fun y hy => by regs_tac),
      fun y hy hd => by
        have := da y; have := db y; have := lop_dst la y; have := lop_dst lb y; have := rga y; have := rgb y
        have := hlt y; ndst_tac,
      dnd_two dda ddb (lop_dst la) (lop_dst lb) (fun y hy => by regs_tac)⟩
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
      obtain ⟨m3, hrun, k1, k2, k3, k4, hfr⟩ := copyDo_parts sa sb (lop_plain lb) (fun y hy => by have := rga y hy; regs_tac)
        (fun y hy => by regs_tac) σ O scry st tr' va vb m hA hB
      refine ⟨m3, hrun, ⟨k1, k3⟩, ⟨?_, k2, k4⟩, fun y hy hy' =>
        hfr y (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)⟩
      rw [hfr x (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]; exact hx

set_option maxHeartbeats 1600000 in
/-- The branch of `copyNeed_sem` at `%lax` on the left and `%lax` on the right, from the law at the two heads
(`ihh`) and at the two tails (`iht`). -/
private theorem copyNeed_sem_lax_lax {gl rl : Nat} {hl tl : Need} {gr rr : Nat} {hr tr : Need}
    (ihh : CopyNeedSem hl hr) (iht : CopyNeedSem tl tr) :
    CopyNeedSem (Need.lax gl rl hl tl) (Need.lax gr rr hr tr) := by
    intro ops g g' n ops' h _ hli hri hnd hlt
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.lax gl rl a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨hil, hit⟩ := laxIn_lax hli
    obtain ⟨hir, hiu⟩ := laxIn_lax hri
    obtain ⟨Ka, hKa, ra, rea, rga, nda, kra, _, fa, sa, ca, la, da, dda⟩ := ihh _ g g1 a ops1 h1
      (pairOK_inner hil) (laxIn_mono _ hil) (laxIn_mono _ hir) (by regs_tac) (by regs_tac)
    subst hKa
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, _, fb, sb, cb, lb, db, ddb⟩ := iht _ g1 g' b _ h2
      (pairOK_inner hit) (laxIn_mono _ hit) (laxIn_mono _ hiu) (by regs_tac)
      (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) rea)
    have hlop0 : ∀ p ∈ Kb ++ Ka, LopIn (flattenNeed a ++ flattenNeed b)
        ((flattenNeed hl ++ flattenNeed hr) ++ (flattenNeed tl ++ flattenNeed tr)) p :=
      lop_parts la lb (fun y hy => List.mem_append_left _ hy) (fun y hy => List.mem_append_left _ hy)
        (fun y hy => List.mem_append_right _ hy) (fun y hy => List.mem_append_right _ hy)
    refine ⟨Kb ++ Ka ++ [Pole.mov gl gr, Pole.mov rl rr], by simp, by rw [rb, ra], Nat.le_trans rea reb, ?_, ?_, ?_,
      fun e => (by cases e), fun v => (by rw [fits_lax, fits_lax, fits_lax]; rfl), ?_,
      fun y hy => by have := ca y; have := cb y; cov_tac, ?_, ?_,
      dnd_three (D0 := [gr, rr]) dda ddb (by cov_tac) (lop_dst la) (lop_dst lb)
        (fun y hy => by simpa [Opt.aliasDst] using hy) (fun y hy => by regs_tac) (fun y hy => by regs_tac)⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with (hp | hp) | hp | hp
      · have := krb p hp y hy; regs_tac
      · have := kra p hp y hy; regs_tac
      · subst hp; regs_tac
      · subst hp; regs_tac
    · intro σ O scry st tr' v m hh
      obtain ⟨hdf, hcase⟩ := Holds.lax_iff.1 hh
      -- the ops of the halves, on registers that hold nouns
      obtain ⟨m0, e0, k1, k2, k3⟩ := lopS_defd (Kb ++ Ka) m
        (fun x hx => hdf x (by simp only [List.mem_cons]; exact Or.inr (Or.inr hx))) hlop0
      have hfr0 : ∀ x, x ∉ flattenNeed hl → x ∉ flattenNeed hr → x ∉ flattenNeed tl → x ∉ flattenNeed tr →
          HoonMap.get m0 x = HoonMap.get m x := fun x a1 a2 a3 a4 => k3 x (fun hin => by
        have := lop_dst hlop0 x hin
        simp only [List.mem_append] at this
        rcases this with (h | h) | (h | h) <;> contradiction)
      have hdef0 : ∀ x, x ∈ flattenNeed hl ∨ x ∈ flattenNeed hr ∨ x ∈ flattenNeed tl ∨ x ∈ flattenNeed tr →
          ∃ u, HoonMap.get m0 x = some (some u) := by
        intro x hx
        have hc : x ∈ flattenNeed a ∨ x ∈ flattenNeed b ∨ x ∈ (Kb ++ Ka).filterMap Opt.aliasDst := by
          simp only [List.filterMap_append, List.mem_append]
          rcases hx with hx | hx | hx | hx
          · exact (ca x (Or.inl hx)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
          · exact (ca x (Or.inr hx)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
          · exact (cb x (Or.inl hx)).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
          · exact (cb x (Or.inr hx)).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
        rcases hc with h | h | h
        · exact k1 x (hdf x (by simp [h]))
        · exact k1 x (hdf x (by simp [h]))
        · exact k2 x h
      obtain ⟨G, hG⟩ := hdf gl (by simp)
      obtain ⟨R, hR⟩ := hdf rl (by simp)
      have n1 : gl ∉ flattenNeed hl ∧ gl ∉ flattenNeed hr ∧ gl ∉ flattenNeed tl ∧ gl ∉ flattenNeed tr := by regs_tac
      have n2 : rl ∉ flattenNeed hl ∧ rl ∉ flattenNeed hr ∧ rl ∉ flattenNeed tl ∧ rl ∉ flattenNeed tr := by regs_tac
      have n3 : gr ∉ flattenNeed hl ∧ gr ∉ flattenNeed hr ∧ gr ∉ flattenNeed tl ∧ gr ∉ flattenNeed tr := by regs_tac
      have n4 : rr ∉ flattenNeed hl ∧ rr ∉ flattenNeed hr ∧ rr ∉ flattenNeed tl ∧ rr ∉ flattenNeed tr := by regs_tac
      have n5 : gl ≠ gr ∧ gl ≠ rr ∧ rl ≠ gr ∧ rl ≠ rr ∧ gr ≠ rr ∧ gl ≠ rl := by regs_tac
      have hG0 : HoonMap.get m0 gl = some (some G) := by rw [hfr0 gl n1.1 n1.2.1 n1.2.2.1 n1.2.2.2]; exact hG
      have hR0 : HoonMap.get m0 rl = some (some R) := by rw [hfr0 rl n2.1 n2.2.1 n2.2.2.1 n2.2.2.2]; exact hR
      have e1 : lopS [Pole.mov gl gr, Pole.mov rl rr] m0 =
          some (HoonMap.put (HoonMap.put m0 gr (some G)) rr (some R)) := by
        show (read gl m0).bind (fun v => (read rl (HoonMap.put m0 gr (some v))).bind fun w =>
          some (HoonMap.put (HoonMap.put m0 gr (some v)) rr (some w))) = _
        rw [read_of_get hG0]
        show (read rl (HoonMap.put m0 gr (some G))).bind _ = _
        rw [read_put_ne m0 rl gr _ n5.2.2.1, read_of_get hR0]; rfl
      have erun : lopS (Kb ++ Ka ++ [Pole.mov gl gr, Pole.mov rl rr]) m =
          some (HoonMap.put (HoonMap.put m0 gr (some G)) rr (some R)) := by
        rw [lopS_append, e0]; exact e1
      have hget3 : ∀ x, x ≠ gr → x ≠ rr →
          HoonMap.get (HoonMap.put (HoonMap.put m0 gr (some G)) rr (some R)) x = HoonMap.get m0 x :=
        fun x h1 h2 => by rw [HoonMap.get_put, ite_eq_right h2, HoonMap.get_put, ite_eq_right h1]
      have hgr3 : HoonMap.get (HoonMap.put (HoonMap.put m0 gr (some G)) rr (some R)) gr = some (some G) := by
        rw [HoonMap.get_put, ite_eq_right n5.2.2.2.2.1, HoonMap.get_put, ite_eq_left rfl]
      have hrr3 : HoonMap.get (HoonMap.put (HoonMap.put m0 gr (some G)) rr (some R)) rr = some (some R) := by
        rw [HoonMap.get_put, ite_eq_left rfl]
      have hdef3 : ∀ x, (∃ u, HoonMap.get m0 x = some (some u)) →
          ∃ u, HoonMap.get (HoonMap.put (HoonMap.put m0 gr (some G)) rr (some R)) x = some (some u) := by
        intro x hx
        by_cases h2 : x = rr
        · subst h2; exact ⟨R, hrr3⟩
        · by_cases h1 : x = gr
          · subst h1; exact ⟨G, hgr3⟩
          · rw [hget3 x h1 h2]; exact hx
      have hparts : ∀ va vb, Holds a va m → Holds b vb m →
          Holds hl va m0 ∧ Holds hr va m0 ∧ Holds tl vb m0 ∧ Holds tr vb m0 := by
        intro va vb c3 c4
        obtain ⟨m0', hrun0, q1, q2, q3, q4, _⟩ := copyDo_parts sa sb (lop_plain lb) (fun y hy => by have := rga y hy; regs_tac)
          (fun y hy => by regs_tac) σ O scry st tr' va vb m c3 c4
        have := runOps_lopS O scry st tr' (Kb ++ Ka) m m0 e0
        rw [hrun0] at this
        cases this
        exact ⟨q1, q2, q3, q4⟩
      refine ⟨_, runOps_lopS O scry st tr' _ m _ erun, ?_, ?_, fun x hx hx' => ?_⟩
      · refine Holds.lax_iff.2 ⟨fun x hx => hdef3 x ?_, ?_⟩
        · simp only [List.mem_cons, List.mem_append] at hx
          rcases hx with rfl | rfl | hx | hx
          · exact ⟨G, hG0⟩
          · exact ⟨R, hR0⟩
          · exact hdef0 x (Or.inl hx)
          · exact hdef0 x (Or.inr (Or.inr (Or.inl hx)))
        · rcases hcase with ⟨c1, c2⟩ | ⟨c1, va, vb, rfl, c3, c4⟩
          · exact Or.inl ⟨by rw [hget3 gl n5.1 n5.2.1, hG0, ← hG]; exact c1,
              by rw [hget3 rl n5.2.2.1 n5.2.2.2.1, hR0, ← hR]; exact c2⟩
          · obtain ⟨q1, q2, q3, q4⟩ := hparts va vb c3 c4
            exact Or.inr ⟨by rw [hget3 gl n5.1 n5.2.1, hG0, ← hG]; exact c1, va, vb, rfl,
              (q1.put n3.1 _).put n4.1 _, (q3.put n3.2.2.1 _).put n4.2.2.1 _⟩
      · refine Holds.lax_iff.2 ⟨fun x hx => ?_, ?_⟩
        · simp only [List.mem_cons, List.mem_append] at hx
          rcases hx with rfl | rfl | hx | hx
          · exact ⟨G, hgr3⟩
          · exact ⟨R, hrr3⟩
          · exact hdef3 x (hdef0 x (Or.inr (Or.inl hx)))
          · exact hdef3 x (hdef0 x (Or.inr (Or.inr (Or.inr hx))))
        · rcases hcase with ⟨c1, c2⟩ | ⟨c1, va, vb, rfl, c3, c4⟩
          · exact Or.inl ⟨by rw [hgr3, ← hG]; exact c1, by rw [hrr3, ← hR]; exact c2⟩
          · obtain ⟨q1, q2, q3, q4⟩ := hparts va vb c3 c4
            exact Or.inr ⟨by rw [hgr3, ← hG]; exact c1, va, vb, rfl,
              (q2.put n3.2.1 _).put n4.2.1 _, (q4.put n3.2.2.2 _).put n4.2.2.2 _⟩
      · rw [hget3 x (by regs_tac) (by regs_tac), hfr0 x (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]
    · refine lop_app (fun p hp => (hlop0 p hp).mono (fun y hy => by regs_tac) (fun y hy => by regs_tac)) ?_
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [LopIn, flattenNeed]
    · intro y hy hd
      have := da y; have := db y; have := lop_dst la y; have := lop_dst lb y; have := rga y; have := rgb y
      have := hlt y; ndst_tac

set_option maxHeartbeats 1600000 in
/-- The branch of `copyNeed_sem` at `%lax` on the left and a cell of two needs on the right, from the law at the two heads
(`ihh`) and at the two tails (`iht`). -/
private theorem copyNeed_sem_lax_pair {gl rl : Nat} {hl tl p q : Need}
    (ihh : CopyNeedSem hl p) (iht : CopyNeedSem tl q) :
    CopyNeedSem (Need.lax gl rl hl tl) (Need.pair p q) := by
    intro ops g g' n ops' h _ hli hri hnd hlt
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.pair a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    obtain ⟨hil, hit⟩ := laxIn_lax hli
    obtain ⟨hip, hiq⟩ := laxIn_pair hri
    obtain ⟨Ka, hKa, ra, rea, rga, nda, kra, _, fa, sa, ca, la, da, dda⟩ := ihh _ g g1 a ops1 h1
      (pairOK_inner hil) (laxIn_mono _ hil) hip (by regs_tac) (by regs_tac)
    subst hKa
    obtain ⟨Kb, rfl, rb, reb, rgb, ndb, krb, _, fb, sb, cb, lb, db, ddb⟩ := iht _ g1 g' b _ h2
      (pairOK_inner hit) (laxIn_mono _ hit) hiq (by regs_tac)
      (fun y hy => Nat.lt_of_lt_of_le (hlt y (by regs_tac)) rea)
    refine ⟨Kb ++ Ka ++ [Pole.imm (A 1) gl, Pole.imm (A 0) rl], by simp [laxPartsOps], by rw [rb, ra],
      Nat.le_trans rea reb, ?_, ?_, ?_, fun e => (by cases e), fun v => ?_, ?_,
      fun y hy => by have := ca y; have := cb y; cov_tac, ?_, ?_,
      dnd_three (D0 := [gl, rl]) dda ddb (by cov_tac) (lop_dst la) (lop_dst lb)
        (fun y hy => by simpa [Opt.aliasDst] using hy) (fun y hy => by regs_tac) (fun y hy => by regs_tac)⟩
    · regs_tac
    · regs_tac
    · intro p' hp y hy
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with (hp | hp) | hp | hp
      · have := krb p' hp y hy; regs_tac
      · have := kra p' hp y hy; regs_tac
      · subst hp; regs_tac
      · subst hp; regs_tac
    · cases v with
      | atom _ => rfl
      | cell va vb =>
        simp only [RunSpec.fits]
        rw [fa, fb, fits_inner hl va hil, fits_inner tl vb hit]
        simp
    · intro σ O scry st tr' v m hh
      obtain ⟨va, vb, rfl, hA, hB⟩ := hh.pair_inv
      obtain ⟨m0, hrun, k1, k2, k3, k4, hfr⟩ := copyDo_parts sa sb (lop_plain lb) (fun y hy => by have := rga y hy; regs_tac)
        (fun y hy => by regs_tac) σ O scry st tr' va vb m hA hB
      have n1 : gl ∉ flattenNeed hl ∧ gl ∉ flattenNeed p ∧ gl ∉ flattenNeed tl ∧ gl ∉ flattenNeed q := by regs_tac
      have n2 : rl ∉ flattenNeed hl ∧ rl ∉ flattenNeed p ∧ rl ∉ flattenNeed tl ∧ rl ∉ flattenNeed q := by regs_tac
      have n3 : gl ≠ rl := by regs_tac
      have q1 : Holds hl va (HoonMap.put (HoonMap.put m0 gl (some (A 1))) rl (some (A 0))) :=
        (k1.put n1.1 _).put n2.1 _
      have q3 : Holds tl vb (HoonMap.put (HoonMap.put m0 gl (some (A 1))) rl (some (A 0))) :=
        (k3.put n1.2.2.1 _).put n2.2.2.1 _
      have eg : HoonMap.get (HoonMap.put (HoonMap.put m0 gl (some (A 1))) rl (some (A 0))) gl = some (some (A 1)) := by
        rw [HoonMap.get_put, ite_eq_right n3, HoonMap.get_put, ite_eq_left rfl]
      have er : HoonMap.get (HoonMap.put (HoonMap.put m0 gl (some (A 1))) rl (some (A 0))) rl = some (some (A 0)) := by
        rw [HoonMap.get_put, ite_eq_left rfl]
      refine ⟨HoonMap.put (HoonMap.put m0 gl (some (A 1))) rl (some (A 0)), ?_, ?_,
        ⟨(k2.put n1.2.1 _).put n2.2.1 _, (k4.put n1.2.2.2 _).put n2.2.2.2 _⟩, fun y hy hy' => ?_⟩
      · rw [runOps_append _ _ _ rfl, hrun]
        exact runOps_lopS O scry st tr' [Pole.imm (A 1) gl, Pole.imm (A 0) rl] m0 _ rfl
      · refine Holds.lax_iff.2 ⟨fun x hx => ?_, Or.inr ⟨eg, va, vb, rfl, q1, q3⟩⟩
        simp only [List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | rfl | hx | hx
        · exact ⟨_, eg⟩
        · exact ⟨_, er⟩
        · exact Holds.defd hl va _ q1 x hx
        · exact Holds.defd tl vb _ q3 x hx
      · rw [HoonMap.get_put, ite_eq_right (by regs_tac), HoonMap.get_put, ite_eq_right (by regs_tac),
          hfr y (by regs_tac) (by regs_tac) (by regs_tac) (by regs_tac)]
    · refine lop_app (lop_parts la lb (fun y hy => by regs_tac) (fun y hy => by regs_tac)
        (fun y hy => by regs_tac) (fun y hy => by regs_tac)) ?_
      intro p' hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [LopIn, flattenNeed]
    · intro y hy hd
      have := da y; have := db y; have := lop_dst la y; have := lop_dst lb y; have := rga y; have := rgb y
      have := hlt y; ndst_tac

set_option maxHeartbeats 1600000 in
/-- **The law of `+copy-need-make-ops`**, for two needs on registers of the state, none named
twice. -/
theorem copyNeed_sem : ∀ (l r : Need) (ops : List Pole) (g g' : Gen TM) (n : Need) (ops' : List Pole),
    copyNeed l r ops g = some ((n, ops'), g') → PairOK l r → laxIn false l = true → laxIn false r = true →
    (flattenNeed l ++ flattenNeed r).Nodup →
    (∀ x ∈ flattenNeed l ++ flattenNeed r, x < g.re) → ∃ K, ops' = K ++ ops ∧ CopyOut g g' l r n K
  | Need.none, r, ops, g, g', n, ops', h, _, _, _, hnd, _ => by
    have h' : some ((r, ops), g) = some ((n, ops'), g') := by
      rw [← h]; cases r <;> simp [copyNeed, pure, StateT.pure]
    cases h'
    exact ⟨[], rfl, copyOut_left_none g _ (by simpa [flattenNeed] using hnd)⟩
  | Need.this rl, Need.none, ops, g, g', n, ops', h, _, _, _, hnd, _ => by
    rw [copyNeed_none] at h; cases h
    exact ⟨[], rfl, copyOut_right_none g _ (by simpa [flattenNeed] using hnd)⟩
  | Need.pair p q, Need.none, ops, g, g', n, ops', h, _, _, _, hnd, _ => by
    rw [copyNeed_none] at h; cases h
    exact ⟨[], rfl, copyOut_right_none g _ (by simpa [flattenNeed] using hnd)⟩
  | Need.both x hd tl, Need.none, ops, g, g', n, ops', h, _, _, _, hnd, _ => by
    rw [copyNeed_none] at h; cases h
    exact ⟨[], rfl, copyOut_right_none g _ (by simpa [flattenNeed] using hnd)⟩
  | Need.lax gl rl hl tl, Need.none, ops, g, g', n, ops', h, _, _, _, hnd, _ => by
    rw [copyNeed_none] at h; cases h
    exact ⟨[], rfl, copyOut_right_none g _ (by simpa [flattenNeed] using hnd)⟩
  | Need.this rl, Need.this rr, ops, g, g', n, ops', h, _, _, _, hnd, hlt => by
    simp only [copyNeed] at h
    have h' : some ((Need.this rl, Pole.mov rl rr :: ops), g) = some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov rl rr], rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this, fits_this]; rfl), copyDo_mov (fun v m hh => Holds.this_iff.1 hh)
        (fun v m hh => Holds.this_iff.2 ?_) (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, ite_eq_left rfl]))
        (Or.inr (by simp [flattenNeed])),
      fun y hy => by cov_tac, lop_one (by simp [LopIn, flattenNeed]),
      fun y hy hd => by have := hlt y; ndst_tac, dnd_single _⟩
    · regs_tac
    · regs_tac
    · intro p hp x hx; cases hp with
      | head => regs_tac
      | tail _ hp => cases hp
    · rw [HoonMap.get_put, ite_eq_right (by regs_tac)]; exact Holds.this_iff.1 hh
  | Need.this rl, Need.both x hd tl, ops, g, g', n, ops', h, _, _, _, hnd, hlt => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd tl, Pole.mov x rl :: ops), g) = some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov x rl], rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this]; rfl), copyDo_mov (fun v m hh => (by obtain ⟨a, b, _, h1, _⟩ := hh.both_inv; exact h1))
        (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, ite_eq_left rfl]))
        (fun v m hh => hh.put ?_ _) (Or.inl (by simp [flattenNeed])),
      fun y hy => by cov_tac, lop_one (by simp [LopIn, flattenNeed]),
      fun y hy hd => by have := hlt y; ndst_tac, dnd_single _⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy; cases hp with
      | head => regs_tac
      | tail _ hp => cases hp
    · regs_tac
  | Need.this rl, Need.pair p q, ops, g, g', n, ops', h, _, _, _, hnd, hlt => by
    simp only [copyNeed] at h
    have h' : some ((Need.both g.re p q, Pole.mov g.re rl :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov g.re rl], rfl, rfl, Nat.le_succ _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this]; cases v <;> rfl),
      copyDo_mov (fun v m hh => (by obtain ⟨a, b, _, h1, _⟩ := hh.both_inv; exact h1))
        (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, ite_eq_left rfl]))
        (fun v m hh => ?_) (Or.inl (by simp [flattenNeed])),
      fun y hy => by cov_tac, lop_one (by simp [LopIn, flattenNeed]),
      fun y hy hd => by have := hlt y; ndst_tac, dnd_single _⟩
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
  | Need.both x hd tl, Need.this rr, ops, g, g', n, ops', h, _, _, _, hnd, hlt => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd tl, Pole.mov x rr :: ops), g) = some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov x rr], rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this, Bool.and_true]),
      copyDo_mov (fun v m hh => (by obtain ⟨a, b, _, h1, _⟩ := hh.both_inv; exact h1))
        (fun v m hh => hh.put ?_ _) (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, ite_eq_left rfl]))
        (Or.inr (by simp [flattenNeed])),
      fun y hy => by cov_tac, lop_one (by simp [LopIn, flattenNeed]),
      fun y hy hd => by have := hlt y; ndst_tac, dnd_single _⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy; cases hp with
      | head => regs_tac
      | tail _ hp => cases hp
    · regs_tac
  | Need.pair p q, Need.this rr, ops, g, g', n, ops', h, _, _, _, hnd, hlt => by
    simp only [copyNeed] at h
    have h' : some ((Need.both g.re p q, Pole.mov g.re rr :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'
    refine ⟨[Pole.mov g.re rr], rfl, rfl, Nat.le_succ _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this, Bool.and_true]; cases v <;> rfl),
      copyDo_mov (fun v m hh => (by obtain ⟨a, b, _, h1, _⟩ := hh.both_inv; exact h1))
        (fun v m hh => ?_) (fun v m hh => Holds.this_iff.2 (by rw [HoonMap.get_put, ite_eq_left rfl]))
        (Or.inr (by simp [flattenNeed])),
      fun y hy => by cov_tac, lop_one (by simp [LopIn, flattenNeed]),
      fun y hy hd => by have := hlt y; ndst_tac, dnd_single _⟩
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
  | Need.both rl hl tl, Need.both x hr tr, ops, g, g', n, ops', h, hpo, hli, hri, hnd, hlt =>
    copyNeed_sem_both_both (copyNeed_sem hl hr) (copyNeed_sem tl tr) ops g g' n ops' h hpo hli hri hnd hlt
  | Need.both rl hl tl, Need.pair p q, ops, g, g', n, ops', h, hpo, hli, hri, hnd, hlt =>
    copyNeed_sem_both_pair (copyNeed_sem hl p) (copyNeed_sem tl q) ops g g' n ops' h hpo hli hri hnd hlt
  | Need.pair pl ql, Need.pair pr qr, ops, g, g', n, ops', h, hpo, hli, hri, hnd, hlt =>
    copyNeed_sem_pair_pair (copyNeed_sem pl pr) (copyNeed_sem ql qr) ops g g' n ops' h hpo hli hri hnd hlt
  | Need.pair pl ql, Need.both x hr tr, ops, g, g', n, ops', h, hpo, hli, hri, hnd, hlt =>
    copyNeed_sem_pair_both (copyNeed_sem pl hr) (copyNeed_sem ql tr) ops g g' n ops' h hpo hli hri hnd hlt
  -- a `%lax` part on both sides: the flag and the register are copied, the halves are merged
  | Need.lax gl rl hl tl, Need.lax gr rr hr tr, ops, g, g', n, ops', h, hpo, hli, hri, hnd, hlt =>
    copyNeed_sem_lax_lax (copyNeed_sem hl hr) (copyNeed_sem tl tr) ops g g' n ops' h hpo hli hri hnd hlt
  -- a `%lax` part on the right alone: the two sides change places
  | Need.this x, Need.lax gr rr hr tr, ops, g, g', n, ops', h, _, hli, hri, hnd, hlt => by
    have e : copyNeed (Map := TM) (Need.this x) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.this x) ops := by simp only [copyNeed]
    rw [e] at h
    obtain ⟨K, hK, C⟩ := copyNeed_sem (Need.lax gr rr hr tr) (Need.this x) ops g g' n ops' h (by simp [PairOK])
      hri hli (by regs_tac) (by regs_tac)
    exact ⟨K, hK, C.swap⟩
  | Need.both x hd tl, Need.lax gr rr hr tr, ops, g, g', n, ops', h, _, hli, hri, hnd, hlt => by
    have e : copyNeed (Map := TM) (Need.both x hd tl) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.both x hd tl) ops := by simp only [copyNeed]
    rw [e] at h
    obtain ⟨K, hK, C⟩ := copyNeed_sem (Need.lax gr rr hr tr) (Need.both x hd tl) ops g g' n ops' h (by simp [PairOK])
      hri hli (by regs_tac) (by regs_tac)
    exact ⟨K, hK, C.swap⟩
  | Need.pair p q, Need.lax gr rr hr tr, ops, g, g', n, ops', h, _, hli, hri, hnd, hlt => by
    have e : copyNeed (Map := TM) (Need.pair p q) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.pair p q) ops := by simp only [copyNeed]
    rw [e] at h
    obtain ⟨K, hK, C⟩ := copyNeed_sem (Need.lax gr rr hr tr) (Need.pair p q) ops g g' n ops' h (by simp [PairOK])
      hri hli (by regs_tac) (by regs_tac)
    exact ⟨K, hK, C.swap⟩
  -- a `%lax` part against a noun wanted whole: `+lax-whole`
  | Need.lax gl rl hl tl, Need.this x, ops, g, g', n, ops', h, _, _, _, hnd, hlt => by
    simp only [copyNeed] at h
    have h' : some ((Need.this x, laxWholeOps x gl rl hl tl ++ ops), g) = some ((n, ops'), g') := h
    cases h'
    have hndl : (gl :: rl :: (flattenNeed hl ++ flattenNeed tl)).Nodup := by regs_tac
    have hxl : ∀ y ∈ flattenNeed (Need.this x), y ∉ gl :: rl :: (flattenNeed hl ++ flattenNeed tl) := by regs_tac
    refine ⟨laxWholeOps x gl rl hl tl, rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_this, fits_lax]; rfl),
      copyDo_laxWhole hndl (fun v m hh => Holds.this_iff.1 hh) hxl, ?_,
      lop_laxWhole (by simp [flattenNeed]) (fun y hy => List.mem_append_left _ hy),
      fun y hy hd => hxl y hy (by rw [dst_laxWhole] at hd; simpa [List.mem_cons, or_comm, or_left_comm] using hd),
      by rw [dst_laxWhole]; regs_tac⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy
      rcases regs_laxWhole x gl rl hl tl p hp y hy with rfl | h
      · exact Or.inr (Or.inl (by simp [flattenNeed]))
      · exact Or.inl h
    · intro y hy
      rw [dst_laxWhole]
      regs_tac
  | Need.lax gl rl hl tl, Need.both x hd td, ops, g, g', n, ops', h, _, _, _, hnd, hlt => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd td, laxWholeOps x gl rl hl tl ++ ops), g) = some ((n, ops'), g') := h
    cases h'
    have hndl : (gl :: rl :: (flattenNeed hl ++ flattenNeed tl)).Nodup := by regs_tac
    have hxl : ∀ y ∈ flattenNeed (Need.both x hd td), y ∉ gl :: rl :: (flattenNeed hl ++ flattenNeed tl) := by
      regs_tac
    refine ⟨laxWholeOps x gl rl hl tl, rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, fun e => (by cases e),
      fun v => (by rw [fits_lax, Bool.true_and]),
      copyDo_laxWhole hndl (fun v m hh => (by obtain ⟨a, b, _, h1, _⟩ := hh.both_inv; exact h1)) hxl, ?_,
      lop_laxWhole (by simp [flattenNeed]) (fun y hy => List.mem_append_left _ hy),
      fun y hy hd => hxl y hy (by rw [dst_laxWhole] at hd; simpa [List.mem_cons, or_comm, or_left_comm] using hd),
      by rw [dst_laxWhole]; regs_tac⟩
    · regs_tac
    · regs_tac
    · intro p hp y hy
      rcases regs_laxWhole x gl rl hl tl p hp y hy with rfl | h
      · exact Or.inr (Or.inl (by simp [flattenNeed]))
      · exact Or.inl h
    · intro y hy
      rw [dst_laxWhole]
      regs_tac
  -- a `%lax` part against a pair: `+lax-parts`, and the halves are merged
  | Need.lax gl rl hl tl, Need.pair p q, ops, g, g', n, ops', h, hpo, hli, hri, hnd, hlt =>
    copyNeed_sem_lax_pair (copyNeed_sem hl p) (copyNeed_sem tl q) ops g g' n ops' h hpo hli hri hnd hlt
termination_by l r => (l.size + r.size, if r.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  all_goals simp [Need.size, Need.isLax]
  all_goals omega

/-! ## 2. The entry of a block where two needs were merged -/

theorem get_index_none {α : Type} (key : α → Nat) (k : Nat) : ∀ (l : List α) (acc : TM α),
    (∀ e ∈ l, key e ≠ k) → HoonMap.get (l.foldl (fun m e => HoonMap.put m (key e) e) acc) k = HoonMap.get acc k
  | [], _, _ => rfl
  | a :: l, acc, h => by
    rw [List.foldl_cons, get_index_none key k l _ (fun e he => h e (by simp [he])), HoonMap.get_put,
      ite_eq_right (fun e => h a (by simp) e.symm)]

theorem seen_false {α : Type} (key : α → Nat) (l : List α) (k : Nat) (h : ∀ e ∈ l, key e ≠ k) :
    seen (S := LS) key l k = false := by
  simp only [seen, decide_eq_false_iff_not, mem_foldl_put, List.mem_map]
  rintro (⟨e, he, hee⟩ | h')
  · exact h e he hee
  · exact HoonSet.mem_empty _ h'

/-- `all` over the union of two sets of axes. -/
theorem all_uni (a b : LS) (p : Nat → Bool) :
    (HoonSet.toList (HoonSet.uni a b)).all p = ((HoonSet.toList a).all p && (HoonSet.toList b).all p) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.and_eq_true, HoonSet.mem_uni]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem rests_rel (d : Nat → Noun) (rs : List Nat) (m1 m2 : Regs) (x : Nat)
    (h : x ∈ rs ∨ HoonMap.get m1 x = HoonMap.get m2 x) :
    HoonMap.get (rests d rs m1) x = HoonMap.get (rests d rs m2) x := by
  by_cases hin : x ∈ rs
  · rw [rests_get_mem d rs m1 x hin, rests_get_mem d rs m2 x hin]
  · rw [rests_get d rs m1 x hin, rests_get d rs m2 x hin]
    exact h.elim (fun h => (hin h).elim) id

theorem fillWhole_rel (d : Nat → Noun) (g r : Nat) (h t : Need) (v : Noun) (m1 m2 : Regs) (x : Nat)
    (hx : x ∈ g :: r :: (flattenNeed h ++ flattenNeed t) ∨ HoonMap.get m1 x = HoonMap.get m2 x) :
    HoonMap.get (fillWhole d g r h t v m1) x = HoonMap.get (fillWhole d g r h t v m2) x := by
  unfold fillWhole
  apply rests_rel
  by_cases hin : x ∈ flattenNeed h ++ flattenNeed t
  · exact Or.inl hin
  · right
    rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put, HoonMap.get_put]
    by_cases hr : x = r
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]
      by_cases hg : x = g
      · rw [ite_eq_left hg, ite_eq_left hg]
      · rw [ite_eq_right hg, ite_eq_right hg]
        rcases hx with hx | hx
        · simp only [List.mem_cons] at hx
          rcases hx with hx | hx | hx
          · exact (hg hx).elim
          · exact (hr hx).elim
          · exact (hin hx).elim
        · exact hx

/-- **Two fills of one need in one form**: a register of the need holds the same after both, and so does a
register that held the same before. -/
theorem fillNeed_rel (f : Form) : ∀ (n : Need) (v : Noun) (m1 m2 a1 a2 : Regs),
    fillNeed f n v m1 = some a1 → fillNeed f n v m2 = some a2 →
    ∀ x, (x ∈ flattenNeed n ∨ HoonMap.get m1 x = HoonMap.get m2 x) → HoonMap.get a1 x = HoonMap.get a2 x
  | Need.none, v, m1, m2, a1, a2, h1, h2 => fun x hx => by
    rw [fillNeed_none] at h1 h2
    cases h1; cases h2
    exact hx.elim (fun h => by simp [flattenNeed] at h) id
  | Need.this r, v, m1, m2, a1, a2, h1, h2 => fun x hx => by
    rw [fillNeed_this] at h1 h2
    cases h1; cases h2
    rw [HoonMap.get_put, HoonMap.get_put]
    by_cases hr : x = r
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]
      exact hx.elim (fun h => by simp [flattenNeed] at h; exact (hr h).elim) id
  | Need.pair p q, Noun.cell a b, m1, m2, a1, a2, h1, h2 => fun x hx => by
    simp only [fillNeed] at h1 h2
    cases e1 : fillNeed f p a m1 with
    | none => rw [e1] at h1; cases h1
    | some b1 =>
      cases e2 : fillNeed f p a m2 with
      | none => rw [e2] at h2; cases h2
      | some b2 =>
        rw [e1] at h1; rw [e2] at h2
        refine fillNeed_rel f q b b1 b2 a1 a2 h1 h2 x ?_
        by_cases hq : x ∈ flattenNeed q
        · exact Or.inl hq
        · refine Or.inr (fillNeed_rel f p a m1 m2 b1 b2 e1 e2 x ?_)
          rcases hx with hx | hx
          · simp only [flattenNeed, List.mem_append] at hx
            exact hx.elim Or.inl (fun h => (hq h).elim)
          · exact Or.inr hx
  | Need.pair _ _, Noun.atom _, _, _, _, _, h1, _ => by simp [fillNeed] at h1
  | Need.both r hd tl, Noun.cell a b, m1, m2, a1, a2, h1, h2 => fun x hx => by
    simp only [fillNeed] at h1 h2
    cases e1 : fillNeed f hd a (HoonMap.put m1 r (some (Noun.cell a b))) with
    | none => rw [e1] at h1; cases h1
    | some b1 =>
      cases e2 : fillNeed f hd a (HoonMap.put m2 r (some (Noun.cell a b))) with
      | none => rw [e2] at h2; cases h2
      | some b2 =>
        rw [e1] at h1; rw [e2] at h2
        refine fillNeed_rel f tl b b1 b2 a1 a2 h1 h2 x ?_
        by_cases hq : x ∈ flattenNeed tl
        · exact Or.inl hq
        · refine Or.inr (fillNeed_rel f hd a _ _ b1 b2 e1 e2 x ?_)
          by_cases hh : x ∈ flattenNeed hd
          · exact Or.inl hh
          · right
            rw [HoonMap.get_put, HoonMap.get_put]
            by_cases hr : x = r
            · rw [ite_eq_left hr, ite_eq_left hr]
            · rw [ite_eq_right hr, ite_eq_right hr]
              rcases hx with hx | hx
              · simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
                rcases hx with hx | hx | hx
                · exact (hr hx).elim
                · exact (hh hx).elim
                · exact (hq hx).elim
              · exact hx
  | Need.both _ _ _, Noun.atom _, _, _, _, _, h1, _ => by simp [fillNeed] at h1
  | Need.lax g r hd tl, Noun.atom k, m1, m2, a1, a2, h1, h2 => fun x hx => by
    have h1' : some (fillWhole f.rest g r hd tl (Noun.atom k) m1) = some a1 := h1
    have h2' : some (fillWhole f.rest g r hd tl (Noun.atom k) m2) = some a2 := h2
    cases h1'; cases h2'
    exact fillWhole_rel _ g r hd tl _ m1 m2 x hx
  | Need.lax g r hd tl, Noun.cell a b, m1, m2, a1, a2, h1, h2 => fun x hx => by
    rw [fillNeed_lax_cell] at h1 h2
    by_cases hc : f.isWhole g = true ∨ ¬(fits hd a = true ∧ fits tl b = true)
    · rw [ite_eq_left hc] at h1 h2
      cases h1; cases h2
      exact fillWhole_rel _ g r hd tl _ m1 m2 x hx
    · rw [ite_eq_right hc] at h1 h2
      cases e1 : fillNeed f hd a (HoonMap.put (HoonMap.put m1 g (some (A 1))) r (some (f.rest r))) with
      | none => rw [e1] at h1; cases h1
      | some b1 =>
        cases e2 : fillNeed f hd a (HoonMap.put (HoonMap.put m2 g (some (A 1))) r (some (f.rest r))) with
        | none => rw [e2] at h2; cases h2
        | some b2 =>
          rw [e1] at h1; rw [e2] at h2
          refine fillNeed_rel f tl b b1 b2 a1 a2 h1 h2 x ?_
          by_cases hq : x ∈ flattenNeed tl
          · exact Or.inl hq
          · refine Or.inr (fillNeed_rel f hd a _ _ b1 b2 e1 e2 x ?_)
            by_cases hh : x ∈ flattenNeed hd
            · exact Or.inl hh
            · right
              rw [HoonMap.get_put, HoonMap.get_put, HoonMap.get_put, HoonMap.get_put]
              by_cases hr : x = r
              · rw [ite_eq_left hr, ite_eq_left hr]
              · rw [ite_eq_right hr, ite_eq_right hr]
                by_cases hg : x = g
                · rw [ite_eq_left hg, ite_eq_left hg]
                · rw [ite_eq_right hg, ite_eq_right hg]
                  rcases hx with hx | hx
                  · simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
                    rcases hx with hx | hx | hx | hx
                    · exact (hg hx).elim
                    · exact (hr hx).elim
                    · exact (hh hx).elim
                    · exact (hq hx).elim
                  · exact hx

theorem formOf_congr {m m' : Regs} {x : Nat} (h : HoonMap.get m x = HoonMap.get m' x) :
    (formOf m).isWhole x = (formOf m').isWhole x ∧ (formOf m).rest x = (formOf m').rest x := by
  show decide (HoonMap.get m x = some (some (A 0))) = decide (HoonMap.get m' x = some (some (A 0))) ∧
    (match HoonMap.get m x with | some (some u) => u | _ => A 0) =
    (match HoonMap.get m' x with | some (some u) => u | _ => A 0)
  rw [h]
  exact ⟨rfl, rfl⟩

/-- **The form of the two needs that `+copy-need-make-ops` merged**, when the merged need `n` is met in the form
`f` with the noun `v`: the form that the registers show after the ops `K`.  It is a function of the need, the ops
and the noun, and not of the store on which the request is honoured. -/
def copyForm (f : Form) (n : Need) (K : List Pole) (v : Noun) : Form :=
  match (fillNeed f n v HoonMap.empty).bind (lopS K) with
  | some m => formOf m
  | Option.none => whole

/-- **The entry of the block of `+copy`**: the request of the merged need in the form `f`, the requests `RS`
(apart from the needs in registers), then the moves, against the requests of the two needs in the form
`copyForm` and `RS`. -/
theorem copy_entry {g g' : Gen TM} {l r n : Need} {K : List Pole} (C : CopyOut g g' l r n K)
    (hnd : (flattenNeed l ++ flattenNeed r).Nodup) (hlt : ∀ x ∈ flattenNeed l ++ flattenNeed r, x < g.re)
    (lok1 lok2 : LS) (v : Noun) (o : Nat) (f : Form) (RS : List Req)
    (hap : ∀ q ∈ RS, ∀ x ∈ flattenNeed q.sur.ned, x < g.re ∧ x ∉ flattenNeed l ∧ x ∉ flattenNeed r)
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (a a' : Regs) (hA : Agree g.re a a') :
    EntryRel O scry g.re (fun _ => True) K st tr
      (fills a (⟨o, ⟨l, lok1⟩, v, copyForm f n K v⟩ :: ⟨o, ⟨r, lok2⟩, v, copyForm f n K v⟩ :: RS)) a'
      (⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v, f⟩ :: RS) := by
  obtain ⟨_, rea, rgn, ndn, _, _, fn, sem, cov, lop, _⟩ := C
  generalize hF : copyForm f n K v = F
  have e1 : fills a (⟨o, ⟨l, lok1⟩, v, F⟩ :: ⟨o, ⟨r, lok2⟩, v, F⟩ :: RS) =
      (fills a RS).bind (fills · [⟨o, ⟨l, lok1⟩, v, F⟩, ⟨o, ⟨r, lok2⟩, v, F⟩]) := by
    rw [← fills_append]
    exact fills_swap [⟨o, ⟨l, lok1⟩, v, F⟩, ⟨o, ⟨r, lok2⟩, v, F⟩] RS a (fun q hq e he x hx hx' => by
      have := hap e he x hx'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact this.2.1 hx
      · exact this.2.2 hx)
  have e2 : fills a' (⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v, f⟩ :: RS) =
      (fills a' RS).bind (fillReq · ⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v, f⟩) := by
    have := fills_swap [⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v, f⟩] RS a' (fun q hq e he x hx hx' => by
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
      have hq1 : fillReq y ⟨o, ⟨l, lok1⟩, v, F⟩ =
          if (HoonSet.toList lok1).all (fun x => (slot? x v).isSome) then fillNeed F l v y else none := rfl
      have hq2 : ∀ z, fillReq z ⟨o, ⟨r, lok2⟩, v, F⟩ =
          if (HoonSet.toList lok2).all (fun x => (slot? x v).isSome) then fillNeed F r v z else none := fun _ => rfl
      have hqm : fillReq y' ⟨o, ⟨n, HoonSet.uni lok1 lok2⟩, v, f⟩ =
          if ((HoonSet.toList lok1).all (fun x => (slot? x v).isSome) &&
            (HoonSet.toList lok2).all (fun x => (slot? x v).isSome)) then fillNeed f n v y' else none := by
        show (if (HoonSet.toList (HoonSet.uni lok1 lok2)).all (fun x => (slot? x v).isSome) then _ else _) = _
        rw [all_uni]
      rw [hq1, hqm]
      have fl := fillNeed_isSome F l v y
      have fm := fillNeed_isSome f n v y'
      rw [fn v] at fm
      cases c1 : (HoonSet.toList lok1).all (fun x => (slot? x v).isSome) with
      | false => exact Or.inl rfl
      | true =>
        simp only [ite_true, Bool.true_and]
        cases el : fillNeed F l v y with
        | none =>
          rw [el] at fl
          rw [← fl] at fm
          simp only [Option.isSome_none, Bool.false_and] at fm
          left
          cases c2 : (HoonSet.toList lok2).all (fun x => (slot? x v).isSome) with
          | false => rfl
          | true =>
            simp only [ite_true]
            cases en : fillNeed f n v y' with
            | none => rfl
            | some z => rw [en] at fm; cases fm
        | some y1 =>
          rw [el] at fl
          have fr := fillNeed_isSome F r v y1
          simp only [Option.bind_some]
          rw [hq2 y1]
          cases c2 : (HoonSet.toList lok2).all (fun x => (slot? x v).isSome) with
          | false => exact Or.inl rfl
          | true =>
            simp only [ite_true]
            rw [← fl, ← fr] at fm
            simp only [Option.isSome_some, Bool.true_and] at fm
            cases er : fillNeed F r v y1 with
            | none =>
              rw [er] at fm
              left
              cases en : fillNeed f n v y' with
              | none => rfl
              | some z => rw [en] at fm; cases fm
            | some m2 =>
              rw [er] at fm
              cases en : fillNeed f n v y' with
              | none => rw [en] at fm; cases fm
              | some m2' =>
                have hn : Holds n v m2' := holds_fill f n v y' m2' en ndn
                obtain ⟨m3, hrun, hl3, hr3, hfr⟩ := sem σ O scry st tr v m2' hn
                have hnd' := hnd
                rw [List.nodup_append] at hnd'
                -- the ops as a function of the store
                obtain ⟨m3', e3, _, _, _⟩ := lopS_defd K m2' (Holds.defd n v m2' hn) lop
                have := runOps_lopS O scry st tr K m2' m3' e3
                rw [hrun] at this
                cases this
                -- the same on the empty store
                have fe := fillNeed_isSome f n v HoonMap.empty
                rw [← fillNeed_isSome f n v y', en] at fe
                cases e0 : fillNeed f n v HoonMap.empty with
                | none => rw [e0] at fe; cases fe
                | some z0 =>
                  obtain ⟨b0, eb0, hb0⟩ := lopS_srcs K (fun x => x ∈ flattenNeed n) m2' z0 m3 (fun x hx => hx)
                    (fun x hx => fillNeed_rel f n v y' HoonMap.empty m2' z0 en e0 x (Or.inl hx)) lop e3
                  have eF : F = formOf b0 := by
                    rw [← hF]
                    unfold copyForm
                    rw [e0]
                    show (match lopS K z0 with | some m => formOf m | Option.none => whole) = _
                    rw [eb0]
                  have hF3 : ∀ x, x ∈ flattenNeed l ∨ x ∈ flattenNeed r →
                      F.isWhole x = (formOf m3).isWhole x ∧ F.rest x = (formOf m3).rest x := by
                    intro x hx
                    rw [eF]
                    exact formOf_congr (hb0 x (cov x hx)).symm
                  rw [fillNeed_congr F (formOf m3) l v y (fun x hx => hF3 x (Or.inl hx))] at el
                  rw [fillNeed_congr F (formOf m3) r v y1 (fun x hx => hF3 x (Or.inr hx))] at er
                  have gl := holds_form l v m3 y y1 hl3 hnd'.1 el
                  have gr := holds_form r v m3 y1 m2 hr3 hnd'.2.1 er
                  refine ⟨m2', m3, rfl, hrun, fun x hx => ?_, trivial⟩
                  by_cases hxl : x ∈ flattenNeed l
                  · rw [fillNeed_get _ r v y1 m2 er x (fun hx' => hnd'.2.2 x hxl x hx' rfl)]
                    exact (gl x hxl).symm
                  · by_cases hxr : x ∈ flattenNeed r
                    · exact (gr x hxr).symm
                    · have hxn : x ∉ flattenNeed n := fun hxn => by
                        rcases rgn x hxn with h | h | h
                        · exact hxl h
                        · exact hxr h
                        · omega
                      rw [hfr x hxl hxr, fillNeed_get _ n v y' m2' en x hxn, hAy x hx,
                        fillNeed_get _ r v y1 m2 er x hxr, fillNeed_get _ l v y y1 el x hxl]

end Formalization.SkaModel.RunSpec

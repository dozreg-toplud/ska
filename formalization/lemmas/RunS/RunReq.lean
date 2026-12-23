import lemmas.RunS.RunHop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Requests: what a list of them does to a store (track RN1, 2026-12-10)

Facts about `fillReq`, `about` and `riders` of `lemmas/Run/Run.lean`.  Nothing about an arm of the compiler here.

1. Requests on apart registers commute: `fills_swap`.  A request of `*sure` does nothing: `fillReq_bunt`.
2. `about` is the request of the sure part, then the requests of the entries: `about_eq`; the blocks and the needs
   of the requests do not depend on the noun: `about_reV`, `entries_o`.
3. The riders at a block: their sure parts there (`ridersS`), their entries where they are (`ridersE`):
   `riders_at_self`, `riders_at_other`.
4. `fills_shift`: the sure part of a need and the sure parts of the riders, honoured in front of the entries of
   the need at a block, do what (RUN) asks at that block: the need, then the riders.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Requests on apart registers commute -/

theorem put_comm (m : Regs) (a b : Nat) (x y : Option Noun) (h : a ≠ b) :
    HoonMap.put (HoonMap.put m a x) b y = HoonMap.put (HoonMap.put m b y) a x := by
  apply TreapMap.ext
  intro k
  have e : ∀ (m : Regs) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  rw [e, e]
  simp only [HoonMap.get_put]
  by_cases h1 : k = b <;> by_cases h2 : k = a <;> simp_all

theorem rests_put (d : Nat → Noun) (r : Nat) (x : Option Noun) : ∀ (rs : List Nat) (m : Regs), r ∉ rs →
    rests d rs (HoonMap.put m r x) = HoonMap.put (rests d rs m) r x
  | [], _, _ => rfl
  | a :: rs, m, h => by
    have ha : r ≠ a := fun e => h (by simp [e])
    show rests d rs (HoonMap.put (HoonMap.put m r x) a (some (d a))) = HoonMap.put (rests d rs (HoonMap.put m a (some (d a)))) r x
    rw [put_comm m r a x _ ha]
    exact rests_put d r x rs _ (fun e => h (by simp [e]))

theorem fillWhole_put (d : Nat → Noun) (r : Nat) (x : Option Noun) (g r' : Nat) (h t : Need) (v : Noun) (m : Regs)
    (hr : r ∉ flattenNeed (Need.lax g r' h t)) :
    fillWhole d g r' h t v (HoonMap.put m r x) = HoonMap.put (fillWhole d g r' h t v m) r x := by
  have hg : r ≠ g := fun e => hr (by simp [flattenNeed, e])
  have hr' : r ≠ r' := fun e => hr (by simp [flattenNeed, e])
  unfold fillWhole
  rw [put_comm m r g x _ hg, put_comm _ r r' x _ hr']
  exact rests_put d r x _ _ (fun e => hr (by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr e)))

/-- The noun has every part that the need names outside its `%lax` parts. -/
def fits : Need → Noun → Bool
  | Need.none, _ => true
  | Need.this _, _ => true
  | Need.pair p q, Noun.cell a b => fits p a && fits q b
  | Need.pair _ _, Noun.atom _ => false
  | Need.both _ h t, Noun.cell a b => fits h a && fits t b
  | Need.both _ _ _, Noun.atom _ => false
  | Need.lax _ _ _ _, _ => true

/-- A need can be met for a noun exactly when the noun fits it, whatever the form and the store. -/
theorem fillNeed_isSome (f : Form) : ∀ (n : Need) (v : Noun) (m : Regs), (fillNeed f n v m).isSome = fits n v
  | Need.none, _, _ => rfl
  | Need.this _, _, _ => rfl
  | Need.pair p q, Noun.cell a b, m => by
    simp only [fillNeed, fits]
    have hp := fillNeed_isSome f p a m
    cases h1 : fillNeed f p a m with
    | none => rw [h1] at hp; simp [← hp]
    | some m1 =>
      rw [h1] at hp
      simp only [Option.bind_some, ← hp, Option.isSome_some, Bool.true_and]
      exact fillNeed_isSome f q b m1
  | Need.pair _ _, Noun.atom _, _ => rfl
  | Need.both r h t, Noun.cell a b, m => by
    simp only [fillNeed, fits]
    have hp := fillNeed_isSome f h a (HoonMap.put m r (some (Noun.cell a b)))
    cases h1 : fillNeed f h a (HoonMap.put m r (some (Noun.cell a b))) with
    | none => rw [h1] at hp; simp [← hp]
    | some m1 =>
      rw [h1] at hp
      simp only [Option.bind_some, ← hp, Option.isSome_some, Bool.true_and]
      exact fillNeed_isSome f t b m1
  | Need.both _ _ _, Noun.atom _, _ => rfl
  | Need.lax g r h t, Noun.cell a b, m => by
    simp only [fillNeed, fits]
    split
    · rfl
    · split <;> rfl
  | Need.lax _ _ _ _, Noun.atom _, _ => rfl

/-- The `%lax` part about a cell: whole where the form says so or the parts cannot be had, else in parts. -/
theorem fillNeed_lax_cell (f : Form) (g r : Nat) (h t : Need) (a b : Noun) (m : Regs) :
    fillNeed f (Need.lax g r h t) (Noun.cell a b) m =
      if f.isWhole g = true ∨ ¬(fits h a = true ∧ fits t b = true) then some (fillWhole f.rest g r h t (Noun.cell a b) m)
      else (fillNeed f h a (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (f.rest r)))).bind (fillNeed f t b) := by
  simp only [fillNeed]
  by_cases hw : f.isWhole g = true
  · simp [hw]
  · simp only [hw, Bool.false_eq_true, if_false, false_or]
    have hh := fillNeed_isSome f h a (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (f.rest r)))
    cases h1 : fillNeed f h a (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (f.rest r))) with
    | none =>
      rw [h1] at hh
      have : fits h a = false := by rw [← hh]; rfl
      simp [this]
    | some m1 =>
      rw [h1] at hh
      have e1 : fits h a = true := by rw [← hh]; rfl
      have ht := fillNeed_isSome f t b m1
      simp only [Option.bind_some, e1, true_and]
      cases h2 : fillNeed f t b m1 with
      | none =>
        rw [h2] at ht
        have : fits t b = false := by rw [← ht]; rfl
        simp [this]
      | some m2 =>
        rw [h2] at ht
        have : fits t b = true := by rw [← ht]; rfl
        simp [this]

/-- A need whose registers do not hold `r` is filled the same with `r` put before or after. -/
theorem fillNeed_put (f : Form) (r : Nat) (x : Option Noun) :
    ∀ (n : Need) (v : Noun) (m : Regs), r ∉ flattenNeed n →
      fillNeed f n v (HoonMap.put m r x) = (fillNeed f n v m).map (HoonMap.put · r x)
  | Need.none, _, _, _ => by simp [fillNeed]
  | Need.this r', v, m, h => by
    have hr : r ≠ r' := fun e => h (by simp [flattenNeed, e])
    simp only [fillNeed, Option.map_some]
    rw [put_comm m r r' x (some v) hr]
  | Need.pair p q, Noun.cell a b, m, h => by
    have hp : r ∉ flattenNeed p := fun e => h (by simp [flattenNeed, e])
    have hq : r ∉ flattenNeed q := fun e => h (by simp [flattenNeed, e])
    simp only [fillNeed]
    rw [fillNeed_put f r x p a m hp]
    cases fillNeed f p a m with
    | none => rfl
    | some m1 => simp only [Option.map_some, Option.bind_some]; exact fillNeed_put f r x q b m1 hq
  | Need.pair _ _, Noun.atom _, _, _ => by simp [fillNeed]
  | Need.both r' hh t, Noun.cell a b, m, h => by
    have hr : r ≠ r' := fun e => h (by simp [flattenNeed, e])
    have hp : r ∉ flattenNeed hh := fun e => h (by simp [flattenNeed, e])
    have hq : r ∉ flattenNeed t := fun e => h (by simp [flattenNeed, e])
    simp only [fillNeed]
    rw [put_comm m r r' x (some (Noun.cell a b)) hr, fillNeed_put f r x hh a _ hp]
    cases fillNeed f hh a (HoonMap.put m r' (some (Noun.cell a b))) with
    | none => rfl
    | some m1 => simp only [Option.map_some, Option.bind_some]; exact fillNeed_put f r x t b m1 hq
  | Need.both _ _ _, Noun.atom _, _, _ => by simp [fillNeed]
  | Need.lax g r' hh t, Noun.cell a b, m, h => by
    have hg : r ≠ g := fun e => h (by simp [flattenNeed, e])
    have hr : r ≠ r' := fun e => h (by simp [flattenNeed, e])
    have hp : r ∉ flattenNeed hh := fun e => h (by simp [flattenNeed, e])
    have hq : r ∉ flattenNeed t := fun e => h (by simp [flattenNeed, e])
    rw [fillNeed_lax_cell, fillNeed_lax_cell]
    split
    · rw [fillWhole_put _ _ _ _ _ _ _ _ _ h]; rfl
    · rw [put_comm m r g x _ hg, put_comm _ r r' x _ hr, fillNeed_put f r x hh a _ hp]
      cases fillNeed f hh a (HoonMap.put (HoonMap.put m g (some (A 1))) r' (some (f.rest r'))) with
      | none => rfl
      | some m1 => simp only [Option.map_some, Option.bind_some]; exact fillNeed_put f r x t b m1 hq
  | Need.lax g r' hh t, Noun.atom k, m, h => by
    simp only [fillNeed, Option.map_some]
    rw [fillWhole_put _ _ _ _ _ _ _ _ _ h]

/-- A step on stores that commutes with a put on every register of a list commutes with `rests` on it. -/
theorem rests_comm (G : Regs → Option Regs) (d : Nat → Noun) : ∀ (rs : List Nat) (m : Regs),
    (∀ r ∈ rs, ∀ x m, G (HoonMap.put m r x) = (G m).map (HoonMap.put · r x)) →
    G (rests d rs m) = (G m).map (rests d rs)
  | [], m, _ => by
    show G m = (G m).map (rests d [])
    cases G m <;> rfl
  | a :: rs, m, h => by
    show G (rests d rs (HoonMap.put m a (some (d a)))) = (G m).map (rests d (a :: rs))
    rw [rests_comm G d rs _ (fun r hr => h r (by simp [hr])), h a (by simp)]
    cases G m <;> rfl

theorem fillWhole_comm (G : Regs → Option Regs) (d : Nat → Noun) (g r : Nat) (h t : Need) (v : Noun) (m : Regs)
    (hG : ∀ r' ∈ flattenNeed (Need.lax g r h t), ∀ x m, G (HoonMap.put m r' x) = (G m).map (HoonMap.put · r' x)) :
    G (fillWhole d g r h t v m) = (G m).map (fillWhole d g r h t v) := by
  unfold fillWhole
  rw [rests_comm G d _ _ (fun r' hr' => hG r' (by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hr'))),
    hG r (by simp [flattenNeed]), hG g (by simp [flattenNeed])]
  cases G m <;> rfl

/-- A need commutes with a step on stores that commutes with a put on each of its registers. -/
theorem fillNeed_comm (f : Form) (G : Regs → Option Regs) :
    ∀ (n : Need) (v : Noun) (m : Regs),
      (∀ r ∈ flattenNeed n, ∀ x m, G (HoonMap.put m r x) = (G m).map (HoonMap.put · r x)) →
      (fillNeed f n v m).bind G = (G m).bind (fillNeed f n v)
  | Need.none, v, m, _ => by
    simp only [fillNeed, Option.bind_some]
    cases G m <;> simp [fillNeed]
  | Need.this r, v, m, h => by
    simp only [fillNeed, Option.bind_some]
    rw [h r (by simp [flattenNeed])]
    cases G m <;> simp [fillNeed]
  | Need.pair p q, Noun.cell a b, m, h => by
    have hp := fillNeed_comm f G p a m (fun r hr => h r (by simp [flattenNeed, hr]))
    have hq := fun m1 => fillNeed_comm f G q b m1 (fun r hr => h r (by simp [flattenNeed, hr]))
    have e : (fun m' => fillNeed f (Need.pair p q) (Noun.cell a b) m') =
        fun m' => (fillNeed f p a m').bind (fillNeed f q b) := by
      funext m'; simp only [fillNeed]
    show ((fun m' => fillNeed f (Need.pair p q) (Noun.cell a b) m') m).bind G =
      (G m).bind (fun m' => fillNeed f (Need.pair p q) (Noun.cell a b) m')
    rw [e]
    simp only [Option.bind_assoc, hq]
    have := congrArg (fun z => z.bind (fillNeed f q b)) hp
    simp only [Option.bind_assoc] at this
    exact this
  | Need.pair _ _, Noun.atom _, m, _ => by cases G m <;> simp [fillNeed]
  | Need.both r hh t, Noun.cell a b, m, h => by
    have hr := h r (by simp [flattenNeed])
    have hp := fun m0 => fillNeed_comm f G hh a m0 (fun r hr => h r (by simp [flattenNeed, hr]))
    have hq := fun m1 => fillNeed_comm f G t b m1 (fun r hr => h r (by simp [flattenNeed, hr]))
    have e : (fun m' => fillNeed f (Need.both r hh t) (Noun.cell a b) m') =
        fun m' => (fillNeed f hh a (HoonMap.put m' r (some (Noun.cell a b)))).bind (fillNeed f t b) := by
      funext m'; simp only [fillNeed]
    show ((fun m' => fillNeed f (Need.both r hh t) (Noun.cell a b) m') m).bind G =
      (G m).bind (fun m' => fillNeed f (Need.both r hh t) (Noun.cell a b) m')
    rw [e]
    simp only [Option.bind_assoc, hq]
    have := congrArg (fun z => z.bind (fillNeed f t b)) (hp (HoonMap.put m r (some (Noun.cell a b))))
    simp only [Option.bind_assoc] at this
    rw [this, hr]
    cases G m <;> rfl
  | Need.both _ _ _, Noun.atom _, m, _ => by cases G m <;> simp [fillNeed]
  | Need.lax g r hh t, Noun.cell a b, m, h => by
    have e : (fun m' => fillNeed f (Need.lax g r hh t) (Noun.cell a b) m') = fun m' =>
        if f.isWhole g = true ∨ ¬(fits hh a = true ∧ fits t b = true) then some (fillWhole f.rest g r hh t (Noun.cell a b) m')
        else (fillNeed f hh a (HoonMap.put (HoonMap.put m' g (some (A 1))) r (some (f.rest r)))).bind (fillNeed f t b) := by
      funext m'; exact fillNeed_lax_cell f g r hh t a b m'
    show ((fun m' => fillNeed f (Need.lax g r hh t) (Noun.cell a b) m') m).bind G =
      (G m).bind (fun m' => fillNeed f (Need.lax g r hh t) (Noun.cell a b) m')
    rw [e]
    by_cases hw : f.isWhole g = true ∨ ¬(fits hh a = true ∧ fits t b = true)
    · simp only [hw, if_true, Option.bind_some]
      rw [fillWhole_comm G _ g r hh t _ m h]
      cases G m <;> rfl
    · simp only [hw, if_false]
      have hg := h g (by simp [flattenNeed])
      have hr := h r (by simp [flattenNeed])
      have hp := fun m0 => fillNeed_comm f G hh a m0 (fun r hr => h r (by simp [flattenNeed, hr]))
      have hq := fun m1 => fillNeed_comm f G t b m1 (fun r hr => h r (by simp [flattenNeed, hr]))
      simp only [Option.bind_assoc, hq]
      have := congrArg (fun z => z.bind (fillNeed f t b))
        (hp (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (f.rest r))))
      simp only [Option.bind_assoc] at this
      rw [this, hr, hg]
      cases G m <;> rfl
  | Need.lax g r hh t, Noun.atom k, m, h => by
    simp only [fillNeed, Option.bind_some]
    rw [fillWhole_comm G _ g r hh t _ m h]
    cases G m <;> rfl

theorem fillReq_put (q : Req) (r : Nat) (x : Option Noun) (m : Regs) (h : r ∉ flattenNeed q.sur.ned) :
    fillReq (HoonMap.put m r x) q = (fillReq m q).map (HoonMap.put · r x) := by
  unfold fillReq
  split
  · exact fillNeed_put _ r x _ _ m h
  · rfl

theorem fills_put (r : Nat) (x : Option Noun) :
    ∀ (l : List Req) (m : Regs), (∀ q ∈ l, r ∉ flattenNeed q.sur.ned) →
      fills (HoonMap.put m r x) l = (fills m l).map (HoonMap.put · r x)
  | [], _, _ => rfl
  | q :: l, m, h => by
    rw [fills_cons, fills_cons, fillReq_put q r x m (h q (by simp))]
    cases fillReq m q with
    | none => rfl
    | some m1 =>
      simp only [Option.map_some, Option.bind_some]
      exact fills_put r x l m1 (fun q' hq' => h q' (by simp [hq']))

theorem fillReq_comm (G : Regs → Option Regs) (q : Req)
    (hG : ∀ r ∈ flattenNeed q.sur.ned, ∀ x m, G (HoonMap.put m r x) = (G m).map (HoonMap.put · r x)) (m : Regs) :
    (fillReq m q).bind G = (G m).bind (fillReq · q) := by
  by_cases hc : (HoonSet.toList q.sur.lok).all (fun a => (slot? a q.v).isSome) = true
  · have e : (fun m => fillReq m q) = fillNeed q.f q.sur.ned q.v := by funext m; simp [fillReq, hc]
    show ((fun m => fillReq m q) m).bind G = (G m).bind (fun m => fillReq m q)
    rw [e]; exact fillNeed_comm _ G _ _ m hG
  · have e : (fun m => fillReq m q) = fun _ => none := by funext m; simp [fillReq, hc]
    show ((fun m => fillReq m q) m).bind G = (G m).bind (fun m => fillReq m q)
    rw [e]; cases G m <;> rfl

/-- **Two request lists apart in their registers are honoured in either order.** -/
theorem fills_swap : ∀ (R E : List Req) (m : Regs),
    (∀ q ∈ R, ∀ e ∈ E, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned) →
    fills m (R ++ E) = fills m (E ++ R)
  | [], E, m, _ => by simp
  | q :: R, E, m, h => by
    have ih := fun m1 => fills_swap R E m1 (fun q' hq' => h q' (by simp [hq']))
    have hc := fillReq_comm (fun m => fills m E) q
      (fun r hr x m => fills_put r x E m (fun e he => h q (by simp) e he r hr)) m
    rw [List.cons_append, fills_cons]
    simp only [ih, fills_append]
    have := congrArg (fun z => z.bind (fills · R)) hc
    simp only [Option.bind_assoc] at this
    rw [this]
    congr 1

/-- The request of `*sure` does nothing. -/
theorem fillReq_bunt (m : Regs) (o : Nat) (v : Noun) (f : Form) : fillReq m ⟨o, Sure.bunt, v, f⟩ = some m := by
  have h : (HoonSet.toList (Sure.bunt : Sure LS).lok).all (fun a => (slot? a v).isSome) = true := by
    rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a)
  show (if (HoonSet.toList (Sure.bunt : Sure LS).lok).all (fun a => (slot? a v).isSome) then
    fillNeed f (Sure.bunt : Sure LS).ned v m else none) = some m
  rw [if_pos h]; rfl

/-- Requests that do nothing, in front of a list. -/
theorem fills_noop : ∀ (pre l : List Req) (m : Regs), (∀ q ∈ pre, ∀ m, fillReq m q = some m) →
    fills m (pre ++ l) = fills m l
  | [], _, _, _ => rfl
  | q :: pre, l, m, h => by
    rw [List.cons_append, fills_cons, h q (by simp)]
    exact fills_noop pre l m (fun q' hq' => h q' (by simp [hq']))

theorem uni_empty (a : LS) : HoonSet.uni a (HoonSet.empty : LS) = a := by
  cases a
  show (⟨_ ++ []⟩ : LS) = _
  rw [List.append_nil]

/-! ## 2. `about` -/

theorem filter_o_nil {l : List Req} {o : Nat} (h : ∀ q ∈ l, q.o ≠ o) : l.filter (·.o == o) = [] := by
  rw [List.filter_eq_nil_iff]; intro q hq; simpa using h q hq

/-- The requests of a need: its sure part at the block, then its entries. -/
theorem about_eq (v : Noun) (o : Nat) (l : Lazy LS) (f : Form) : about v o l f = ⟨o, l.sure, v, f⟩ :: entries v l f := rfl

/-- A request with another noun and form. -/
def reV (v : Noun) (f : Form) (q : Req) : Req := ⟨q.o, q.sur, v, f⟩

theorem entries_reV (v : Noun) (l : Lazy LS) (f : Form) : entries v l f = (entries (A 0) l whole).map (reV v f) := by
  simp [entries, reV]

theorem about_reV (v : Noun) (o : Nat) (l : Lazy LS) (f : Form) : about v o l f = (about (A 0) o l whole).map (reV v f) := by
  rw [about_eq, about_eq, entries_reV]; rfl

/-- The block and the need of a request of an entry do not depend on the noun. -/
theorem entries_o {v : Noun} {l : Lazy LS} {f : Form} {q : Req} (h : q ∈ entries v l f) :
    ∃ q' ∈ entries (A 0) l whole, q'.o = q.o ∧ q'.sur = q.sur := by
  rw [entries_reV] at h
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h
  exact ⟨q', hq', rfl, rfl⟩

/-- The registers of a need: those of its sure part and those of its entries. -/
theorem mem_lazyRegs {l : Lazy LS} {r : Nat} :
    r ∈ lazyRegs l ↔ r ∈ flattenNeed l.sure.ned ∨ ∃ q ∈ entries (A 0) l whole, r ∈ flattenNeed q.sur.ned := by
  simp [lazyRegs, about_eq]

/-! ## 3. The riders at a block -/

/-- The requests of the entries of the riders. -/
def ridersE (rs : List Rider) : List Req := rs.flatMap fun r => entries r.2.1 r.1 r.2.2

/-- The requests of the sure parts of the riders, at the block `t`. -/
def ridersS (t : Nat) (rs : List Rider) : List Req := rs.map fun r => ⟨t, r.1.sure, r.2.1, r.2.2⟩

theorem riders_cons (t : Nat) (l : Lazy LS) (v : Noun) (f : Form) (rs : List Rider) :
    riders t ((l, v, f) :: rs) = about v t l f ++ riders t rs := by simp [riders]

theorem riders_at_self : ∀ (t : Nat) (rs : List Rider), (∀ q ∈ ridersE rs, q.o ≠ t) →
    (riders t rs).filter (·.o == t) = ridersS t rs
  | _, [], _ => rfl
  | t, (l, v, f) :: rs, h => by
    have h1 : (entries v l f).filter (·.o == t) = [] := filter_o_nil (fun q hq => h q (by simp [ridersE, hq]))
    rw [riders_cons, about_eq, List.cons_append, List.filter_cons, List.filter_append, h1,
      riders_at_self t rs (fun q hq => h q (by
        simp only [ridersE, List.flatMap_cons, List.mem_append]; exact Or.inr hq))]
    simp [ridersS]

theorem riders_at_other : ∀ (t o : Nat) (rs : List Rider), o ≠ t →
    (riders t rs).filter (·.o == o) = (ridersE rs).filter (·.o == o)
  | _, _, [], _ => rfl
  | t, o, (l, v, f) :: rs, h => by
    rw [riders_cons, about_eq, List.cons_append, List.filter_cons, List.filter_append, riders_at_other t o rs h]
    simp [ridersE, List.filter_append, Ne.symm h]

theorem fills_ridersS (o t : Nat) : ∀ (rs : List Rider) (m : Regs),
    fills m (ridersS o rs) = fills m (ridersS t rs)
  | [], _ => rfl
  | r :: rs, m => by
    simp only [ridersS, List.map_cons, fills_cons]
    have e : fillReq m ⟨o, r.1.sure, r.2.1, r.2.2⟩ = fillReq m ⟨t, r.1.sure, r.2.1, r.2.2⟩ := rfl
    rw [e]
    congr 1; funext m'; exact fills_ridersS o t rs m'

/-! ## 4. The shift -/

/-- **The shift.**  A request `q`, then the sure parts of the riders, then requests `E` apart from the riders in
their registers, do to a store what (RUN) asks: `q'` (which does what `q` does), then `E`, then the riders;
requests that do nothing may stand in front and between. -/
theorem fills_shift (m : Regs) (pre mid E : List Req) (q q' : Req) (o t : Nat) (rs : List Rider)
    (hpre : ∀ x ∈ pre, ∀ m, fillReq m x = some m) (hmid : ∀ x ∈ mid, ∀ m, fillReq m x = some m)
    (hq : ∀ m, fillReq m q = fillReq m q')
    (hap : ∀ r ∈ rs, ∀ e ∈ E, ∀ x ∈ flattenNeed r.1.sure.ned, x ∉ flattenNeed e.sur.ned) :
    fills m (pre ++ (q :: (ridersS o rs ++ E))) = fills m (q' :: (E ++ (mid ++ ridersS t rs))) := by
  rw [fills_noop pre _ m hpre, fills_cons, fills_cons, hq]
  congr 1; funext m1
  rw [fills_swap (ridersS o rs) E m1 (fun x hx e he => by
    simp only [ridersS, List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact hap r hr e he)]
  rw [fills_append, fills_append]
  congr 1; funext m2
  rw [fills_noop mid _ m2 hmid]
  exact fills_ridersS o t rs m2

/-! ## 5. Riders with entries at the block -/

/-- The riders are apart: no register of one is a register of another (they are needs of one compile). -/
def RidersApart (rs : List Rider) : Prop :=
  rs.Pairwise fun a b => ∀ x ∈ lazyRegs a.1, x ∉ lazyRegs b.1

/-- At a block `t`, the sure parts of all the riders and then their entries at `t` do what (RUN) writes: each
rider's sure part and then its entries at `t`, rider by rider. -/
theorem fills_riders_at : ∀ (t : Nat) (rs : List Rider) (m : Regs), RidersApart rs →
    fills m (ridersS t rs ++ (ridersE rs).filter (·.o == t)) = fills m ((riders t rs).filter (·.o == t))
  | _, [], _, _ => rfl
  | t, (l, v, f) :: rs, m, h => by
    obtain ⟨hh, ht⟩ := List.pairwise_cons.1 h
    have hE : (ridersE ((l, v, f) :: rs)).filter (·.o == t) =
        (entries v l f).filter (·.o == t) ++ (ridersE rs).filter (·.o == t) := by
      simp [ridersE, List.filter_append]
    have hR : (riders t ((l, v, f) :: rs)).filter (·.o == t) =
        ⟨t, l.sure, v, f⟩ :: ((entries v l f).filter (·.o == t) ++ (riders t rs).filter (·.o == t)) := by
      rw [riders_cons, about_eq]; simp [List.filter_cons, List.filter_append]
    have hS : ridersS t ((l, v, f) :: rs) = ⟨t, l.sure, v, f⟩ :: ridersS t rs := rfl
    rw [hE, hR, hS, List.cons_append, fills_cons, fills_cons]
    congr 1; funext m1
    rw [← List.append_assoc, fills_append, fills_swap (ridersS t rs) _ m1 (fun q hq e he x hx hx' => by
      simp only [ridersS, List.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      obtain ⟨e', he', _, hs⟩ := entries_o (List.mem_filter.1 he).1
      exact hh r hr x (mem_lazyRegs.2 (Or.inr ⟨e', he', by rw [hs]; exact hx'⟩)) (mem_lazyRegs.2 (Or.inl hx))),
      ← fills_append, List.append_assoc, fills_append, fills_append m1 ((entries v l f).filter (·.o == t))]
    congr 1; funext m2
    exact fills_riders_at t rs m2 ht

/-- **The shift, with entries of the riders at the block.**  As `fills_shift`, where the block also has requests
`M` apart from the riders (on the other side `mid`, which does the same), the entries of the riders there, and a
common tail `T`. -/
theorem fills_shift2 (m : Regs) (pre mid M E T : List Req) (q q' : Req) (o t : Nat) (rs : List Rider)
    (hpre : ∀ x ∈ pre, ∀ m, fillReq m x = some m) (hM : ∀ m, fills m mid = fills m M)
    (hq : ∀ m, fillReq m q = fillReq m q') (hpw : RidersApart rs)
    (hap : ∀ r ∈ rs, ∀ e ∈ E ++ M, ∀ x ∈ flattenNeed r.1.sure.ned, x ∉ flattenNeed e.sur.ned) :
    fills m (pre ++ (q :: (ridersS o rs ++ (E ++ (M ++ ((ridersE rs).filter (·.o == t) ++ T)))))) =
      fills m (q' :: (E ++ (mid ++ ((riders t rs).filter (·.o == t) ++ T)))) := by
  rw [fills_noop pre _ m hpre, fills_cons, fills_cons, hq]
  congr 1; funext m1
  rw [← List.append_assoc E M, ← List.append_assoc (ridersS o rs), fills_append,
    fills_swap (ridersS o rs) (E ++ M) m1 (fun x hx e he => by
      simp only [ridersS, List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact hap r hr e he),
    ← fills_append, List.append_assoc, List.append_assoc, fills_append, fills_append m1 E]
  congr 1; funext m2
  rw [fills_append, fills_append m2 mid, hM]
  congr 1; funext m3
  rw [← List.append_assoc, fills_append, fills_append m3 ((riders t rs).filter (·.o == t)),
    ← fills_riders_at t rs m3 hpw, fills_append, fills_append m3 (ridersS t rs), fills_ridersS o t rs m3]

/-! ## The registers of a list of requests -/

/-- The registers that a list of requests names. -/
def regsOf (L : List Req) : List Nat := L.flatMap fun q => flattenNeed q.sur.ned

theorem regsOf_append (L1 L2 : List Req) : regsOf (L1 ++ L2) = regsOf L1 ++ regsOf L2 := by simp [regsOf]

theorem mem_regsOf_left {L1 L2 : List Req} {r : Nat} (h : r ∈ regsOf L1) : r ∈ regsOf (L1 ++ L2) := by
  rw [regsOf_append]; exact List.mem_append.2 (Or.inl h)

theorem mem_regsOf_right {L1 L2 : List Req} {r : Nat} (h : r ∈ regsOf L2) : r ∈ regsOf (L1 ++ L2) := by
  rw [regsOf_append]; exact List.mem_append.2 (Or.inr h)

theorem nodup_regsOf_append {L1 L2 : List Req} (h : (regsOf (L1 ++ L2)).Nodup) :
    (regsOf L1).Nodup ∧ (regsOf L2).Nodup ∧
      ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned := by
  rw [regsOf_append, List.nodup_append] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun q hq e he r hr hr' =>
    h3 r (List.mem_flatMap.2 ⟨q, hq, hr⟩) r (List.mem_flatMap.2 ⟨e, he, hr'⟩) rfl⟩

/-- The registers of the requests of a need are the registers of the need. -/
theorem regsOf_about (v : Noun) (o : Nat) (l : Lazy LS) (f : Form) : regsOf (about v o l f) = lazyRegs l := by
  show regsOf (about v o l f) = regsOf (about (A 0) 0 l whole)
  rw [about_eq, about_eq, entries_reV v]
  unfold regsOf
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_map]
  rfl

end Formalization.SkaModel.RunSpec

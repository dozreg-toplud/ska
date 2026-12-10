import lemmas.Run.RunHop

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

/-- A need whose registers do not hold `r` is filled the same with `r` put before or after. -/
theorem fillNeed_put (r : Nat) (x : Option Noun) :
    ∀ (n : Need) (v : Noun) (m : Regs), r ∉ flattenNeed n →
      fillNeed n v (HoonMap.put m r x) = (fillNeed n v m).map (HoonMap.put · r x)
  | Need.none, _, _, _ => by simp [fillNeed]
  | Need.this r', v, m, h => by
    have hr : r ≠ r' := fun e => h (by simp [flattenNeed, e])
    simp only [fillNeed, Option.map_some]
    rw [put_comm m r r' x (some v) hr]
  | Need.pair p q, Noun.cell a b, m, h => by
    have hp : r ∉ flattenNeed p := fun e => h (by simp [flattenNeed, e])
    have hq : r ∉ flattenNeed q := fun e => h (by simp [flattenNeed, e])
    simp only [fillNeed]
    rw [fillNeed_put r x p a m hp]
    cases fillNeed p a m with
    | none => rfl
    | some m1 => simp only [Option.map_some, Option.bind_some]; exact fillNeed_put r x q b m1 hq
  | Need.pair _ _, Noun.atom _, _, _ => by simp [fillNeed]
  | Need.both r' hh t, Noun.cell a b, m, h => by
    have hr : r ≠ r' := fun e => h (by simp [flattenNeed, e])
    have hp : r ∉ flattenNeed hh := fun e => h (by simp [flattenNeed, e])
    have hq : r ∉ flattenNeed t := fun e => h (by simp [flattenNeed, e])
    simp only [fillNeed]
    rw [put_comm m r r' x (some (Noun.cell a b)) hr, fillNeed_put r x hh a _ hp]
    cases fillNeed hh a (HoonMap.put m r' (some (Noun.cell a b))) with
    | none => rfl
    | some m1 => simp only [Option.map_some, Option.bind_some]; exact fillNeed_put r x t b m1 hq
  | Need.both _ _ _, Noun.atom _, _, _ => by simp [fillNeed]

/-- A need commutes with a step on stores that commutes with a put on each of its registers. -/
theorem fillNeed_comm (G : Regs → Option Regs) :
    ∀ (n : Need) (v : Noun) (m : Regs),
      (∀ r ∈ flattenNeed n, ∀ x m, G (HoonMap.put m r x) = (G m).map (HoonMap.put · r x)) →
      (fillNeed n v m).bind G = (G m).bind (fillNeed n v)
  | Need.none, v, m, _ => by
    simp only [fillNeed, Option.bind_some]
    cases G m <;> simp [fillNeed]
  | Need.this r, v, m, h => by
    simp only [fillNeed, Option.bind_some]
    rw [h r (by simp [flattenNeed])]
    cases G m <;> simp [fillNeed]
  | Need.pair p q, Noun.cell a b, m, h => by
    have hp := fillNeed_comm G p a m (fun r hr => h r (by simp [flattenNeed, hr]))
    have hq := fun m1 => fillNeed_comm G q b m1 (fun r hr => h r (by simp [flattenNeed, hr]))
    have e : (fun m' => fillNeed (Need.pair p q) (Noun.cell a b) m') =
        fun m' => (fillNeed p a m').bind (fillNeed q b) := by
      funext m'; simp only [fillNeed]
    show ((fun m' => fillNeed (Need.pair p q) (Noun.cell a b) m') m).bind G =
      (G m).bind (fun m' => fillNeed (Need.pair p q) (Noun.cell a b) m')
    rw [e]
    simp only [Option.bind_assoc, hq]
    have := congrArg (fun z => z.bind (fillNeed q b)) hp
    simp only [Option.bind_assoc] at this
    exact this
  | Need.pair _ _, Noun.atom _, m, _ => by cases G m <;> simp [fillNeed]
  | Need.both r hh t, Noun.cell a b, m, h => by
    have hr := h r (by simp [flattenNeed])
    have hp := fun m0 => fillNeed_comm G hh a m0 (fun r hr => h r (by simp [flattenNeed, hr]))
    have hq := fun m1 => fillNeed_comm G t b m1 (fun r hr => h r (by simp [flattenNeed, hr]))
    have e : (fun m' => fillNeed (Need.both r hh t) (Noun.cell a b) m') =
        fun m' => (fillNeed hh a (HoonMap.put m' r (some (Noun.cell a b)))).bind (fillNeed t b) := by
      funext m'; simp only [fillNeed]
    show ((fun m' => fillNeed (Need.both r hh t) (Noun.cell a b) m') m).bind G =
      (G m).bind (fun m' => fillNeed (Need.both r hh t) (Noun.cell a b) m')
    rw [e]
    simp only [Option.bind_assoc, hq]
    have := congrArg (fun z => z.bind (fillNeed t b)) (hp (HoonMap.put m r (some (Noun.cell a b))))
    simp only [Option.bind_assoc] at this
    rw [this, hr]
    cases G m <;> rfl
  | Need.both _ _ _, Noun.atom _, m, _ => by cases G m <;> simp [fillNeed]

theorem fillReq_put (q : Req) (r : Nat) (x : Option Noun) (m : Regs) (h : r ∉ flattenNeed q.sur.ned) :
    fillReq (HoonMap.put m r x) q = (fillReq m q).map (HoonMap.put · r x) := by
  unfold fillReq
  split
  · exact fillNeed_put r x _ _ m h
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
  · have e : (fun m => fillReq m q) = fillNeed q.sur.ned q.v := by funext m; simp [fillReq, hc]
    show ((fun m => fillReq m q) m).bind G = (G m).bind (fun m => fillReq m q)
    rw [e]; exact fillNeed_comm G _ _ m hG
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
theorem fillReq_bunt (m : Regs) (o : Nat) (v : Noun) : fillReq m ⟨o, Sure.bunt, v⟩ = some m := by
  have h : (HoonSet.toList (Sure.bunt : Sure LS).lok).all (fun a => (slot? a v).isSome) = true := by
    rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a)
  show (if (HoonSet.toList (Sure.bunt : Sure LS).lok).all (fun a => (slot? a v).isSome) then
    fillNeed (Sure.bunt : Sure LS).ned v m else none) = some m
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
theorem about_eq (v : Noun) (o : Nat) (l : Lazy LS) : about v o l = ⟨o, l.sure, v⟩ :: entries v l := by
  cases l; simp [about, entries, Lazy.sure, Lazy.fork, Lazy.bond]

theorem aboutForks_append (v : Noun) : ∀ (a b : List ((Nat × Lazy LS) × (Nat × Lazy LS))),
    aboutForks v (a ++ b) = aboutForks v a ++ aboutForks v b
  | [], _ => by simp [aboutForks]
  | ((oy, y), (on, n)) :: rest, b => by
    simp only [List.cons_append, aboutForks, aboutForks_append v rest b, List.append_assoc]

/-- A request with another noun. -/
def reV (v : Noun) (q : Req) : Req := ⟨q.o, q.sur, v⟩

mutual
theorem about_reV (v : Noun) : ∀ (o : Nat) (l : Lazy LS), about v o l = (about (A 0) o l).map (reV v)
  | o, mk s fk bd => by
    simp only [about, List.map_cons, List.map_append]
    rw [aboutForks_reV v fk, aboutBonds_reV v bd]; rfl
theorem aboutForks_reV (v : Noun) : ∀ (fk : List ((Nat × Lazy LS) × (Nat × Lazy LS))),
    aboutForks v fk = (aboutForks (A 0) fk).map (reV v)
  | [] => by simp [aboutForks]
  | ((oy, y), (on, n)) :: rest => by
    simp only [aboutForks, List.map_append]
    rw [about_reV v oy y, about_reV v on n, aboutForks_reV v rest]
theorem aboutBonds_reV (v : Noun) : ∀ (bd : List (Nat × Lazy LS)),
    aboutBonds v bd = (aboutBonds (A 0) bd).map (reV v)
  | [] => by simp [aboutBonds]
  | (o, l) :: rest => by
    simp only [aboutBonds, List.map_append]
    rw [about_reV v o l, aboutBonds_reV v rest]
end

theorem entries_reV (v : Noun) (l : Lazy LS) : entries v l = (entries (A 0) l).map (reV v) := by
  simp only [entries, List.map_append]
  rw [aboutForks_reV v, aboutBonds_reV v]

/-- The block and the need of a request of an entry do not depend on the noun. -/
theorem entries_o {v : Noun} {l : Lazy LS} {q : Req} (h : q ∈ entries v l) :
    ∃ q' ∈ entries (A 0) l, q'.o = q.o ∧ q'.sur = q.sur := by
  rw [entries_reV] at h
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h
  exact ⟨q', hq', rfl, rfl⟩

/-- The registers of a need: those of its sure part and those of its entries. -/
theorem mem_lazyRegs {l : Lazy LS} {r : Nat} :
    r ∈ lazyRegs l ↔ r ∈ flattenNeed l.sure.ned ∨ ∃ q ∈ entries (A 0) l, r ∈ flattenNeed q.sur.ned := by
  simp [lazyRegs, about_eq]

/-! ## 3. The riders at a block -/

/-- The requests of the entries of the riders. -/
def ridersE (rs : List (Lazy LS × Noun)) : List Req := rs.flatMap fun r => entries r.2 r.1

/-- The requests of the sure parts of the riders, at the block `t`. -/
def ridersS (t : Nat) (rs : List (Lazy LS × Noun)) : List Req := rs.map fun r => ⟨t, r.1.sure, r.2⟩

theorem riders_cons (t : Nat) (l : Lazy LS) (v : Noun) (rs : List (Lazy LS × Noun)) :
    riders t ((l, v) :: rs) = about v t l ++ riders t rs := by simp [riders]

theorem riders_at_self : ∀ (t : Nat) (rs : List (Lazy LS × Noun)), (∀ q ∈ ridersE rs, q.o ≠ t) →
    (riders t rs).filter (·.o == t) = ridersS t rs
  | _, [], _ => rfl
  | t, (l, v) :: rs, h => by
    have h1 : (entries v l).filter (·.o == t) = [] := filter_o_nil (fun q hq => h q (by simp [ridersE, hq]))
    rw [riders_cons, about_eq, List.cons_append, List.filter_cons, List.filter_append, h1,
      riders_at_self t rs (fun q hq => h q (by
        simp only [ridersE, List.flatMap_cons, List.mem_append]; exact Or.inr hq))]
    simp [ridersS]

theorem riders_at_other : ∀ (t o : Nat) (rs : List (Lazy LS × Noun)), o ≠ t →
    (riders t rs).filter (·.o == o) = (ridersE rs).filter (·.o == o)
  | _, _, [], _ => rfl
  | t, o, (l, v) :: rs, h => by
    rw [riders_cons, about_eq, List.cons_append, List.filter_cons, List.filter_append, riders_at_other t o rs h]
    simp [ridersE, List.filter_append, Ne.symm h]

theorem fills_ridersS (o t : Nat) : ∀ (rs : List (Lazy LS × Noun)) (m : Regs),
    fills m (ridersS o rs) = fills m (ridersS t rs)
  | [], _ => rfl
  | r :: rs, m => by
    simp only [ridersS, List.map_cons, fills_cons]
    have e : fillReq m ⟨o, r.1.sure, r.2⟩ = fillReq m ⟨t, r.1.sure, r.2⟩ := rfl
    rw [e]
    congr 1; funext m'; exact fills_ridersS o t rs m'

/-! ## 4. The shift -/

/-- **The shift.**  A request `q`, then the sure parts of the riders, then requests `E` apart from the riders in
their registers, do to a store what (RUN) asks: `q'` (which does what `q` does), then `E`, then the riders;
requests that do nothing may stand in front and between. -/
theorem fills_shift (m : Regs) (pre mid E : List Req) (q q' : Req) (o t : Nat) (rs : List (Lazy LS × Noun))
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
def RidersApart (rs : List (Lazy LS × Noun)) : Prop :=
  rs.Pairwise fun a b => ∀ x ∈ lazyRegs a.1, x ∉ lazyRegs b.1

/-- At a block `t`, the sure parts of all the riders and then their entries at `t` do what (RUN) writes: each
rider's sure part and then its entries at `t`, rider by rider. -/
theorem fills_riders_at : ∀ (t : Nat) (rs : List (Lazy LS × Noun)) (m : Regs), RidersApart rs →
    fills m (ridersS t rs ++ (ridersE rs).filter (·.o == t)) = fills m ((riders t rs).filter (·.o == t))
  | _, [], _, _ => rfl
  | t, (l, v) :: rs, m, h => by
    obtain ⟨hh, ht⟩ := List.pairwise_cons.1 h
    have hE : (ridersE ((l, v) :: rs)).filter (·.o == t) =
        (entries v l).filter (·.o == t) ++ (ridersE rs).filter (·.o == t) := by
      simp [ridersE, List.filter_append]
    have hR : (riders t ((l, v) :: rs)).filter (·.o == t) =
        ⟨t, l.sure, v⟩ :: ((entries v l).filter (·.o == t) ++ (riders t rs).filter (·.o == t)) := by
      rw [riders_cons, about_eq]; simp [List.filter_cons, List.filter_append]
    have hS : ridersS t ((l, v) :: rs) = ⟨t, l.sure, v⟩ :: ridersS t rs := rfl
    rw [hE, hR, hS, List.cons_append, fills_cons, fills_cons]
    congr 1; funext m1
    rw [← List.append_assoc, fills_append, fills_swap (ridersS t rs) _ m1 (fun q hq e he x hx hx' => by
      simp only [ridersS, List.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      obtain ⟨e', he', _, hs⟩ := entries_o (List.mem_filter.1 he).1
      exact hh r hr x (mem_lazyRegs.2 (Or.inr ⟨e', he', by rw [hs]; exact hx'⟩)) (mem_lazyRegs.2 (Or.inl hx))),
      ← fills_append, List.append_assoc, fills_append, fills_append m1 ((entries v l).filter (·.o == t))]
    congr 1; funext m2
    exact fills_riders_at t rs m2 ht

/-- **The shift, with entries of the riders at the block.**  As `fills_shift`, where the block also has requests
`M` apart from the riders (on the other side `mid`, which does the same), the entries of the riders there, and a
common tail `T`. -/
theorem fills_shift2 (m : Regs) (pre mid M E T : List Req) (q q' : Req) (o t : Nat) (rs : List (Lazy LS × Noun))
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
theorem regsOf_about (v : Noun) (o : Nat) (l : Lazy LS) : regsOf (about v o l) = lazyRegs l := by
  show regsOf (about v o l) = regsOf (about (A 0) 0 l)
  rw [about_eq, about_eq, entries_reV v]
  unfold regsOf
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_map]
  rfl

end Formalization.SkaModel.RunSpec

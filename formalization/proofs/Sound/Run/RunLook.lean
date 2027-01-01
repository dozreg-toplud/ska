import proofs.Sound.Run.RunSim
import proofs.Sound.Run.Looks
import proofs.Sound.Run.RunReq
import proofs.Sound.Analysis.SockFacts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+sure-require-look`

`+sure-require-look` gives the need of a sure part a register at each looked-at axis that the
need does not reach.  Where a look goes into a part `[%lax g r h t]` the noun of that part is taken whole into a
new register `w`, and the arm returns the ops of `+lax-whole` that meet the `%lax` part from `w` (`lop`).  A
request for the sure part checks that the noun has every looked-at axis and fills the need.

The law: **filling the need that `+sure-require-look` returns and then running its ops does what the request
does**, on every noun and in every form `f`: both fail, or both give stores that agree below the old `re-gen`
(the new registers are at or above it).  The request is in the form `turnF f X`: `f`, with the `%lax` parts that
a look went into whole (`X` holds their registers).

* `FRel B`: two results of a fill, both absent or agreeing below `B`.
* `turnF`, `fillNeed_congr`: forms.  `lopS`: moves and immediates on a store, `runOps_lopS`, `lopS_laxWhole`
  (law L1 for `+lax-whole`).
* `lookPath_sem`: one axis.  `lookFold`, `sureRequireLook_eq`: the fold over the looked-at axes as a recursion.
* `sureRequireLook_sem`: the law, with what the arm does to the state (only `re-gen` grows), to the registers of
  the need (the old ones and new ones, none twice) and what registers the ops name.

Imports `proofs/Sound/Analysis/SockFacts.lean` for `slot?_cap` (an axis below a cell) and `proofs/Sound/Analysis/Sock.lean` for
`mas_pos`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}

/-! ## 1. Results of fills, forms -/

/-- Two results of a fill: both absent, or both there and agreeing below `B`. -/
def FRel (B : Nat) : Option Regs → Option Regs → Prop
  | none, none => True
  | some a, some a' => Agree B a a'
  | _, _ => False

theorem FRel.trans {B : Nat} {x y z : Option Regs} (h1 : FRel B x y) (h2 : FRel B y z) : FRel B x z := by
  cases x <;> cases y <;> cases z <;> first | trivial | exact h1.elim | exact h2.elim | exact Agree.trans h1 h2

theorem Agree.le {N N' : Nat} {m m' : Regs} (h : Agree N m m') (hle : N' ≤ N) : Agree N' m m' :=
  fun x hx => h x (Nat.lt_of_lt_of_le hx hle)

theorem FRel.le {B B' : Nat} {x y : Option Regs} (h : FRel B x y) (hle : B' ≤ B) : FRel B' x y := by
  cases x <;> cases y <;> first | trivial | exact h.elim | exact Agree.le h hle

theorem FRel.fillNeed {B : Nat} (f : Form) (n : Need) (v : Noun) {m m' : Regs} (h : Agree B m m') :
    FRel B (fillNeed f n v m) (fillNeed f n v m') := by
  have := fillNeed_agree f n v m m' h
  cases e1 : RunSpec.fillNeed f n v m <;> cases e2 : RunSpec.fillNeed f n v m' <;> rw [e1, e2] at this <;> exact this

theorem FRel.bind {B : Nat} (f : Form) (n : Need) (v : Noun) {x y : Option Regs} (h : FRel B x y) :
    FRel B (x.bind (RunSpec.fillNeed f n v)) (y.bind (RunSpec.fillNeed f n v)) := by
  cases x <;> cases y <;> first | trivial | exact h.elim | exact FRel.fillNeed f n v h

theorem FRel.none_left {B : Nat} {y : Option Regs} (h : FRel B none y) : y = none := by
  cases y with
  | none => rfl
  | some _ => exact h.elim

theorem FRel.none_right {B : Nat} {x : Option Regs} (h : FRel B x none) : x = none := by
  cases x with
  | none => rfl
  | some _ => exact h.elim

theorem FRel.some_left {B : Nat} {a : Regs} {y : Option Regs} (h : FRel B (some a) y) :
    ∃ a', y = some a' ∧ Agree B a a' := by
  cases y with
  | none => exact h.elim
  | some a' => exact ⟨a', rfl, h⟩

theorem ite_bind_none (c : Prop) [Decidable c] (x : Option Regs) (f : Regs → Option Regs) :
    (if c then x else none).bind f = if c then x.bind f else none := by
  split <;> rfl

/-- The form `f` with the `%lax` parts whose flags are in `X` whole, and 0 in the registers of `X`. -/
def turnF (f : Form) (X : List Nat) : Form :=
  ⟨fun g => f.isWhole g || decide (g ∈ X), fun x => if x ∈ X then A 0 else f.rest x⟩

theorem turnF_nil (f : Form) : turnF f [] = f := by
  cases f; simp [turnF]

theorem turnF_turnF (f : Form) (X Y : List Nat) : turnF (turnF f X) Y = turnF f (X ++ Y) := by
  simp only [turnF, Form.mk.injEq]
  constructor <;> funext x <;> by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> simp [h1, h2]

theorem turnF_whole (X : List Nat) : turnF whole X = whole := by
  simp only [turnF, whole, Form.mk.injEq]
  constructor <;> funext x <;> simp

theorem turnF_out (f : Form) (X : List Nat) {x : Nat} (h : x ∉ X) :
    (turnF f X).isWhole x = f.isWhole x ∧ (turnF f X).rest x = f.rest x := by
  simp [turnF, h]

theorem rests_congr (d d' : Nat → Noun) : ∀ (rs : List Nat) (m : Regs), (∀ x ∈ rs, d x = d' x) →
    rests d rs m = rests d' rs m
  | [], _, _ => rfl
  | a :: rs, m, h => by
    show rests d rs (HoonMap.put m a (some (d a))) = rests d' rs (HoonMap.put m a (some (d' a)))
    rw [h a (by simp), rests_congr d d' rs _ (fun x hx => h x (by simp [hx]))]

theorem fillWhole_congr (d d' : Nat → Noun) (g r : Nat) (h t : Need) (v : Noun) (m : Regs)
    (hd : ∀ x ∈ flattenNeed h ++ flattenNeed t, d x = d' x) :
    fillWhole d g r h t v m = fillWhole d' g r h t v m := by
  unfold fillWhole
  exact rests_congr d d' _ _ hd

/-- A need is filled the same in two forms that are the same on its registers. -/
theorem fillNeed_congr (f f' : Form) : ∀ (n : Need) (v : Noun) (m : Regs),
    (∀ x ∈ flattenNeed n, f.isWhole x = f'.isWhole x ∧ f.rest x = f'.rest x) →
    fillNeed f n v m = fillNeed f' n v m
  | Need.none, _, _, _ => by simp [fillNeed]
  | Need.this _, _, _, _ => by simp [fillNeed]
  | Need.pair p q, Noun.cell a b, m, h => by
    simp only [fillNeed]
    rw [fillNeed_congr f f' p a m (fun x hx => h x (by simp [flattenNeed, hx]))]
    cases fillNeed f' p a m with
    | none => rfl
    | some m1 => exact fillNeed_congr f f' q b m1 (fun x hx => h x (by simp [flattenNeed, hx]))
  | Need.pair _ _, Noun.atom _, _, _ => by simp [fillNeed]
  | Need.both r hh t, Noun.cell a b, m, h => by
    simp only [fillNeed]
    rw [fillNeed_congr f f' hh a _ (fun x hx => h x (by simp [flattenNeed, hx]))]
    cases fillNeed f' hh a (HoonMap.put m r (some (Noun.cell a b))) with
    | none => rfl
    | some m1 => exact fillNeed_congr f f' t b m1 (fun x hx => h x (by simp [flattenNeed, hx]))
  | Need.both _ _ _, Noun.atom _, _, _ => by simp [fillNeed]
  | Need.lax g r hh t, Noun.cell a b, m, h => by
    have hW : fillWhole f.rest g r hh t (Noun.cell a b) m = fillWhole f'.rest g r hh t (Noun.cell a b) m :=
      fillWhole_congr _ _ g r hh t _ m (fun x hx => (h x (by
        simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx))).2)
    rw [fillNeed_lax_cell, fillNeed_lax_cell, (h g (by simp [flattenNeed])).1, (h r (by simp [flattenNeed])).2, hW,
      fillNeed_congr f f' hh a _ (fun x hx => h x (by simp [flattenNeed, hx]))]
    split
    · rfl
    · cases fillNeed f' hh a (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (f'.rest r))) with
      | none => rfl
      | some m1 => exact fillNeed_congr f f' t b m1 (fun x hx => h x (by simp [flattenNeed, hx]))
  | Need.lax g r hh t, Noun.atom k, m, h => by
    simp only [fillNeed]
    rw [fillWhole_congr _ _ g r hh t _ m (fun x hx => (h x (by
        simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx))).2)]

/-- A `%lax` part whose flag the form has whole. -/
theorem fillNeed_lax_whole (f : Form) (g r : Nat) (h t : Need) (v : Noun) (m : Regs) (hw : f.isWhole g = true) :
    fillNeed f (Need.lax g r h t) v m = some (fillWhole f.rest g r h t v m) := by
  cases v with
  | atom k => simp [fillNeed]
  | cell a b => rw [fillNeed_lax_cell, ite_eq_left (Or.inl hw)]

/-! ## 2. Moves and immediates on a store -/

theorem read_congr {m m' : Regs} {x : Nat} (h : HoonMap.get m' x = HoonMap.get m x) : read x m' = read x m := by
  unfold read; rw [h]

theorem get_of_read {m : Regs} {x : Nat} {v : Noun} (h : read x m = some v) : HoonMap.get m x = some (some v) := by
  unfold read at h
  split at h
  · cases h; assumption
  · cases h

theorem read_put (m : Regs) (x : Nat) (v : Noun) : read x (HoonMap.put m x (some v)) = some v := by
  simp [read, HoonMap.get_put]

theorem read_put_ne (m : Regs) (x r : Nat) (u : Option Noun) (h : x ≠ r) : read x (HoonMap.put m r u) = read x m :=
  read_congr (by rw [HoonMap.get_put, ite_eq_right h])

/-- What a list of moves and immediates does to a store; `none` where a move reads a register with no noun, and
for any other op. -/
def lopS : List Pole → Regs → Option Regs
  | [], m => some m
  | Pole.imm n d :: K, m => lopS K (HoonMap.put m d (some n))
  | Pole.mov s d :: K, m => (read s m).bind fun v => lopS K (HoonMap.put m d (some v))
  | _ :: _, _ => none

theorem bind_lopS_nil (x : Option Regs) : x.bind (lopS []) = x := by cases x <;> rfl

theorem lopS_append : ∀ (K1 K2 : List Pole) (m : Regs), lopS (K1 ++ K2) m = (lopS K1 m).bind (lopS K2)
  | [], _, _ => rfl
  | p :: K1, K2, m => by
    cases p <;> simp only [List.cons_append, lopS, Option.bind_none, lopS_append K1 K2, Option.bind_assoc]

theorem bind_lopS_append (x : Option Regs) (K1 K2 : List Pole) :
    x.bind (lopS (K1 ++ K2)) = (x.bind (lopS K1)).bind (lopS K2) := by
  cases x with
  | none => rfl
  | some m => exact lopS_append K1 K2 m

theorem runOps_lopS (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) : ∀ (K : List Pole) (m m2 : Regs),
    lopS K m = some m2 → runOps O scry st m tr K = some (Tone.zero (A 0), m2, tr, st)
  | [], m, m2, h => by cases h; exact runOps_nil O scry st m tr
  | p :: K, m, m2, h => by
    cases p with
    | imm n d =>
      simp only [lopS] at h
      have := runOps_lopS O scry st tr K _ m2 h
      simpa [runOps, execPole, localPole, store] using this
    | mov s d =>
      simp only [lopS] at h
      cases e : read s m with
      | none => rw [e] at h; cases h
      | some v =>
        rw [e] at h
        have := runOps_lopS O scry st tr K _ m2 h
        simpa [runOps, execPole, localPole, move, get_of_read e] using this
    | _ => simp [lopS] at h

/-- Moves and immediates that do not name `r` commute with a put on `r`. -/
theorem lopS_put (r : Nat) (x : Option Noun) : ∀ (K : List Pole) (m : Regs),
    (∀ p ∈ K, r ∉ Opt.poleRegs p) → lopS K (HoonMap.put m r x) = (lopS K m).map (HoonMap.put · r x)
  | [], _, _ => rfl
  | p :: K, m, h => by
    have hK : ∀ p ∈ K, r ∉ Opt.poleRegs p := fun p hp => h p (by simp [hp])
    have hp := h p (by simp)
    cases p with
    | imm n d =>
      have hd : r ≠ d := fun e => hp (by simp [Opt.poleRegs, e])
      simp only [lopS]
      rw [put_comm m r d x _ hd]
      exact lopS_put r x K _ hK
    | mov s d =>
      have hs : s ≠ r := fun e => hp (by simp [Opt.poleRegs, e])
      have hd : r ≠ d := fun e => hp (by simp [Opt.poleRegs, e])
      simp only [lopS]
      rw [read_put_ne m s r x hs]
      cases read s m with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        rw [put_comm m r d x _ hd]
        exact lopS_put r x K _ hK
    | _ => simp [lopS]

/-- Moves and immediates on two stores that agree below `N`, where they name registers below `N`. -/
theorem lopS_agree {N : Nat} : ∀ (K : List Pole) (m m' : Regs), Agree N m m' →
    (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < N) → FRel N (lopS K m) (lopS K m')
  | [], _, _, h, _ => h
  | p :: K, m, m', h, hr => by
    have hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < N := fun p hp => hr p (by simp [hp])
    have hp := hr p (by simp)
    cases p with
    | imm n d =>
      simp only [lopS]
      exact lopS_agree K _ _ (h.put d _) hK
    | mov s d =>
      simp only [lopS]
      rw [read_agree h (hp s (by simp [Opt.poleRegs]))]
      cases read s m with
      | none => trivial
      | some v => exact lopS_agree K _ _ (h.put d _) hK
    | _ => simp [lopS, FRel]

theorem FRel.lopS {N : Nat} (K : List Pole) (hr : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < N) {x y : Option Regs}
    (h : FRel N x y) : FRel N (x.bind (RunSpec.lopS K)) (y.bind (RunSpec.lopS K)) := by
  cases x <;> cases y <;> first | trivial | exact h.elim | exact lopS_agree K _ _ h hr

theorem lopS_imms : ∀ (rs : List Nat) (m : Regs),
    lopS (rs.map fun x => Pole.imm (A 0) x) m = some (rests (fun _ => A 0) rs m)
  | [], _ => rfl
  | a :: rs, m => by
    simp only [List.map_cons, lopS]
    exact lopS_imms rs _

/-- **LawA L1 for `+lax-whole`**: its ops meet the part `[%lax g r h t]` with the noun of the source register
whole, with 0 in the flag and in every register of the parts. -/
theorem lopS_laxWhole (w g r : Nat) (h t : Need) (m : Regs) (v : Noun) (hw : read w m = some v) (hgr : g ≠ r) :
    lopS (laxWholeOps w g r h t) m = some (fillWhole (fun _ => A 0) g r h t v m) := by
  unfold laxWholeOps fillWhole
  simp only [lopS, hw, Option.bind_some]
  rw [lopS_imms, put_comm m r g _ _ (Ne.symm hgr)]

theorem regs_laxWhole (w g r : Nat) (h t : Need) : ∀ p ∈ laxWholeOps w g r h t, ∀ x ∈ Opt.poleRegs p,
    x = w ∨ x ∈ flattenNeed (Need.lax g r h t) := by
  intro p hp x hx
  simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨y, hy, rfl⟩
  · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp [flattenNeed])
  · simp only [Opt.poleRegs, List.mem_singleton] at hx
    subst hx; exact Or.inr (by simp [flattenNeed])
  · simp only [Opt.poleRegs, List.mem_singleton] at hx
    subst hx
    exact Or.inr (by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hy))

/-! ## 3. One looked-at axis -/

theorem bindC_some {α β : Type} {x : CM TM α} {f : α → CM TM β} {g : Gen TM} {r : β × Gen TM}
    (h : (x >>= f) g = some r) : ∃ a g1, x g = some (a, g1) ∧ f a g1 = some r := by
  have h' : (x g).bind (fun p => f p.1 p.2) = some r := h
  cases hx : x g with
  | none => rw [hx] at h'; cases h'
  | some p => rw [hx] at h'; exact ⟨p.1, p.2, rfl, h'⟩

/-- Filling `n'` on a noun in the form `f` and running the ops `K` does what filling `n` does in the form
`turnF f X` when the noun has the axis `axe`, and fails otherwise. -/
def LookS (B : Nat) (axe : Nat) (n n' : Need) (K : List Pole) (X : List Nat) : Prop :=
  ∀ (f : Form) (v : Noun) (m m' : Regs), Agree B m m' →
    FRel B (if (slot? axe v).isSome then fillNeed (turnF f X) n v m else none) ((fillNeed f n' v m').bind (lopS K))

theorem permH {α : Type} {x X p F q o : List α} (h : (x ++ X).Perm (p ++ F)) :
    ((o ++ (x ++ q)) ++ X).Perm ((o ++ (p ++ q)) ++ F) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left o ?_
  refine (List.Perm.append_left x List.perm_append_comm).trans ?_
  rw [← List.append_assoc]
  refine (h.append_right q).trans ?_
  rw [List.append_assoc]
  exact List.Perm.append_left p List.perm_append_comm

theorem permT {α : Type} {x X p F q o : List α} (h : (x ++ X).Perm (q ++ F)) :
    ((o ++ (p ++ x)) ++ X).Perm ((o ++ (p ++ q)) ++ F) := by
  simp only [List.append_assoc]
  exact List.Perm.append_left o (List.Perm.append_left p h)

/-- The register of `split3` as a list. -/
def optL : Option Nat → List Nat
  | Option.none => []
  | some r => [r]

/-- The register of `split3` filled. -/
def putO (o : Option Nat) (c : Noun) (m : Regs) : Regs :=
  match o with
  | Option.none => m
  | some r => HoonMap.put m r (some c)

theorem Agree.putO {N : Nat} {m m' : Regs} (h : Agree N m m') (o : Option Nat) (c : Noun) :
    Agree N (putO o c m) (putO o c m') := by
  cases o with
  | none => exact h
  | some r => exact h.put r _

theorem split3_flat (n : Need) (hn : n.isLax = false) :
    flattenNeed n = optL (split3 n).1 ++ (flattenNeed (split3 n).2.1 ++ flattenNeed (split3 n).2.2) := by
  cases n <;> simp [split3, flattenNeed, optL, Need.isLax] at hn ⊢

theorem wrapN_flat (o : Option Nat) (x t : Need) :
    flattenNeed (wrapN o (Need.pair x t)) = optL o ++ (flattenNeed x ++ flattenNeed t) := by
  cases o <;> simp [wrapN, flattenNeed, optL]

theorem wrapN_ne (o : Option Nat) (x t : Need) : wrapN o (Need.pair x t) ≠ Need.none := by
  cases o <;> simp [wrapN]

theorem split3_cell (f : Form) (n : Need) (hn : n.isLax = false) (a b : Noun) (m : Regs) :
    fillNeed f n (Noun.cell a b) m =
      (fillNeed f (split3 n).2.1 a (putO (split3 n).1 (Noun.cell a b) m)).bind (fillNeed f (split3 n).2.2 b) := by
  cases n <;> simp [split3, fillNeed, putO, Need.isLax] at hn ⊢

theorem wrapN_cell (f : Form) (o : Option Nat) (x t : Need) (a b : Noun) (m : Regs) :
    fillNeed f (wrapN o (Need.pair x t)) (Noun.cell a b) m =
      (fillNeed f x a (putO o (Noun.cell a b) m)).bind (fillNeed f t b) := by
  cases o <;> simp [wrapN, fillNeed, putO]

theorem wrapN_atom (f : Form) (o : Option Nat) (x t : Need) (k : Nat) (m : Regs) :
    fillNeed f (wrapN o (Need.pair x t)) (Noun.atom k) m = none := by
  cases o <;> simp [wrapN, fillNeed]

/-- The loop of `+sure-require-look` at an axis below a need that is no `%lax`. -/
theorem lookPath_step (n : Need) (hn : n.isLax = false) (axe : Nat) (h1 : ¬ axe ≤ 1) (lop : List Pole) :
    (lookPath n axe lop : CM TM (Need × List Pole)) =
      (if cap axe = 2 then do
        let (x, lop) ← lookPath (split3 n).2.1 (mas axe) lop
        pure (wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop)
      else do
        let (x, lop) ← lookPath (split3 n).2.2 (mas axe) lop
        pure (wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop)) := by
  cases n <;> first
    | (simp [Need.isLax] at hn; done)
    | (rw [lookPath.eq_def]; simp only [h1, dite_false])

/-- **Induction along `lookPath`.**  To prove `P` of every return of `lookPath n axe lop g`, show it in the four cases the
function has: the axis is reached and the need is empty (a fresh register is made), the axis is reached at any other need,
the need is `%lax` (it is made whole with ops in front of `lop`, then looked into again), and the look goes into the head or
into the tail.  The result is never `%none`, so the two cell cases already state the new need as a pair. -/
theorem lookPath_ind {P : Nat → Need → List Pole → Comp.Gen TM → Need → List Pole → Comp.Gen TM → Prop}
    (empty : ∀ lop g, P 1 Need.none lop g (Need.this g.re) lop { g with re := g.re + 1 })
    (here : ∀ n lop g, n ≠ Need.none → P 1 n lop g n lop g)
    (lax : ∀ axe g0 r h t lop g n' lop' g', 2 ≤ axe →
      P axe (Need.this g.re) (laxWholeOps g.re g0 r h t ++ lop) { g with re := g.re + 1 } n' lop' g' →
      P axe (Need.lax g0 r h t) lop g n' lop' g')
    (head : ∀ axe n lop g x lop' g', 2 ≤ axe → n.isLax = false → cap axe = 2 → x ≠ Need.none →
      P (mas axe) (split3 n).2.1 lop g x lop' g' →
      P axe n lop g (wrapN (split3 n).1 (Need.pair x (split3 n).2.2)) lop' g')
    (tail : ∀ axe n lop g x lop' g', 2 ≤ axe → n.isLax = false → cap axe = 3 → x ≠ Need.none →
      P (mas axe) (split3 n).2.2 lop g x lop' g' →
      P axe n lop g (wrapN (split3 n).1 (Need.pair (split3 n).2.1 x)) lop' g') :
    ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need) (lop' : List Pole),
      lookPath n axe lop g = some ((n', lop'), g') → P axe n lop g n' lop' g' := by
  suffices H : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need) (lop' : List Pole),
      lookPath n axe lop g = some ((n', lop'), g') → n' ≠ Need.none ∧ P axe n lop g n' lop' g' from
    fun axe hax n lop g g' n' lop' h => (H axe hax n lop g g' n' lop' h).2
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    have cells : ∀ n : Need, n.isLax = false → 2 ≤ axe → ∀ lop g g' n' lop', lookPath n axe lop g = some ((n', lop'), g') →
        n' ≠ Need.none ∧ P axe n lop g n' lop' g' := by
      intro n hl h2 lop g g' n' lop' h
      rw [lookPath_step n hl axe (by omega)] at h
      by_cases hc : cap axe = 2
      · simp only [hc, ite_true] at h
        obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
        cases h
        obtain ⟨hne, hP⟩ := ih (mas axe) (mas_lt axe h2) (mas_pos axe h2) _ _ _ _ _ _ hx
        simp only [consNeed, hne, false_and, ite_false]
        exact ⟨wrapN_ne _ _ _, head _ _ _ _ _ _ _ h2 hl hc hne hP⟩
      · simp only [hc, ite_false] at h
        obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
        cases h
        obtain ⟨hne, hP⟩ := ih (mas axe) (mas_lt axe h2) (mas_pos axe h2) _ _ _ _ _ _ hx
        simp only [consNeed, hne, and_false, ite_false]
        exact ⟨wrapN_ne _ _ _, tail _ _ _ _ _ _ _ h2 hl ((cap_cases axe h2).resolve_left hc) hne hP⟩
    intro hax n lop g g' n' lop' h
    by_cases h1 : axe ≤ 1
    · obtain rfl : axe = 1 := by omega
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n <;> cases h <;> refine ⟨by simp, ?_⟩ <;> first | exact empty _ _ | exact here _ _ _ (by simp)
    · have h2 : 2 ≤ axe := by omega
      cases n with
      | lax g0 r hh t =>
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        exact (cells (Need.this g.re) rfl h2 _ _ _ _ _ h).imp id (lax _ _ _ _ _ _ _ _ _ _ h2)
      | _ => exact cells _ rfl h2 _ _ _ _ _ h

/-- **One looked-at axis.**  `+sure-require-look`'s loop for the axis `axe` on the need `n`: only `re-gen` grows,
the result is not `%none`, it puts ops `K` in front of `lop`, the registers of the result are those of `n` without
the registers `X` of the `%lax` parts that the look went into and with new ones `F`, the ops name registers of `X`
and `F`, and filling the result and running `K` does what filling `n` does on a noun that has the axis. -/
theorem lookPath_sem : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    (flattenNeed n).Nodup → (∀ x ∈ flattenNeed n, x < g.re) →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ n' ≠ Need.none ∧
    ∃ (K : List Pole) (X F : List Nat), lop' = K ++ lop ∧ (K = [] → X = []) ∧
      (flattenNeed n' ++ X).Perm (flattenNeed n ++ F) ∧ F.Nodup ∧ (∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧
      (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∈ X ∨ x ∈ F) ∧
      ∀ B, B ≤ g.re → LookS B axe n n' K X
  | axe, hax, n, lop, g, g', n', lop', h, hnd, hlt => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      have triv : ∀ n0 : Need, n0 ≠ Need.none →
          g = { g with re := g.re } ∧ g.re ≤ g.re ∧ n0 ≠ Need.none ∧
          ∃ (K : List Pole) (X F : List Nat), lop = K ++ lop ∧ (K = [] → X = []) ∧
            (flattenNeed n0 ++ X).Perm (flattenNeed n0 ++ F) ∧ F.Nodup ∧ (∀ x ∈ F, g.re ≤ x ∧ x < g.re) ∧
            (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∈ X ∨ x ∈ F) ∧
            ∀ B, B ≤ g.re → LookS B 1 n0 n0 K X := by
        intro n0 hn0
        refine ⟨rfl, Nat.le_refl _, hn0, [], [], [], rfl, fun _ => rfl, List.Perm.refl _, List.nodup_nil,
          by simp, by simp, ?_⟩
        intro B hB f v m m' hA
        simp only [slot?_one, Option.isSome_some, ite_true]
        rw [turnF_nil, bind_lopS_nil]
        exact FRel.fillNeed f _ v hA
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        refine ⟨rfl, Nat.le_succ _, by simp, [], [], [g.re], rfl, fun _ => rfl, by simp [flattenNeed], by simp,
          by simp, by simp, ?_⟩
        intro B hB f v m m' hA
        simp only [slot?_one, Option.isSome_some, ite_true, fillNeed, Option.bind_some, lopS]
        exact hA.put_right _ _ hB
      | this r => cases h; exact triv _ (by simp)
      | pair p q => cases h; exact triv _ (by simp)
      | both r p q => cases h; exact triv _ (by simp)
      | lax g0 r p q => cases h; exact triv _ (by simp)
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hl : n.isLax = true
      · -- a look into a `%lax` part: the noun whole into a new register
        obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop'), g') := h
        obtain ⟨hg, hre, hne, K1, X1, F1, hlop, _, hperm, hF, hFr, hKr, hS⟩ :=
          lookPath_sem axe hax (Need.this g.re) _ _ g' n' lop' h' (by simp [flattenNeed])
            (by intro x hx; simp only [flattenNeed, List.mem_singleton] at hx; subst hx; exact Nat.lt_succ_self _)
        have hre' : g.re + 1 ≤ g'.re := hre
        have hFr' : ∀ x ∈ F1, g.re + 1 ≤ x ∧ x < g'.re := hFr
        have hg' : g' = { g with re := g'.re } := by rw [hg]
        have hperm' : (flattenNeed n' ++ X1).Perm (g.re :: F1) := hperm
        clear hg hre hFr hperm
        have hgr : g0 ≠ r := by
          intro e; subst e
          simp [flattenNeed] at hnd
        refine ⟨hg', by omega, hne, K1 ++ laxWholeOps g.re g0 r hh t,
          X1 ++ flattenNeed (Need.lax g0 r hh t), g.re :: F1, by rw [hlop, List.append_assoc], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e
          have : laxWholeOps g.re g0 r hh t = [] := (List.append_eq_nil_iff.1 e).2
          simp [laxWholeOps] at this
        · rw [← List.append_assoc]
          refine (hperm'.append_right _).trans ?_
          exact List.perm_append_comm
        · rw [List.nodup_cons]
          refine ⟨fun hx => ?_, hF⟩
          have := (hFr' _ hx).1
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨Nat.le_refl _, by omega⟩
          · have := hFr' x hx
            exact ⟨by omega, this.2⟩
        · intro p hp x hx
          rcases List.mem_append.1 hp with hp | hp
          · rcases hKr p hp x hx with hx | hx
            · exact Or.inl (List.mem_append_left _ hx)
            · exact Or.inr (List.mem_cons_of_mem _ hx)
          · rcases regs_laxWhole _ _ _ _ _ p hp x hx with rfl | hx
            · exact Or.inr (by simp)
            · exact Or.inl (List.mem_append_right _ hx)
        · intro B hB f v m m' hA
          have hXg : g0 ∈ X1 ++ flattenNeed (Need.lax g0 r hh t) := List.mem_append_right _ (by simp [flattenNeed])
          have hw : (turnF f (X1 ++ flattenNeed (Need.lax g0 r hh t))).isWhole g0 = true := by
            simp only [turnF, decide_eq_true hXg, Bool.or_true]
          rw [fillNeed_lax_whole _ g0 r hh t v m hw, bind_lopS_append,
            fillWhole_congr _ (fun _ => A 0) g0 r hh t v m (fun x hx => by
              have : x ∈ X1 ++ flattenNeed (Need.lax g0 r hh t) := List.mem_append_right _ (by
                simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx))
              simp only [turnF, ite_eq_left this])]
          have s := hS (g.re + 1) (Nat.le_refl _) f v m' m' (Agree.refl _ _)
          by_cases hsl : (slot? axe v).isSome = true
          · simp only [hsl, ite_true, fillNeed] at s ⊢
            obtain ⟨m1, e1, hA1⟩ := s.some_left
            rw [e1]
            have hr1 : read g.re m1 = some v := by
              rw [read_congr (hA1 g.re (Nat.lt_succ_self _))]; exact read_put _ _ _
            simp only [Option.bind_some]
            rw [lopS_laxWhole g.re g0 r hh t m1 v hr1 hgr]
            refine fillWhole_agree _ g0 r hh t v ?_
            exact Agree.trans (Agree.put_right hA _ _ hB) (hA1.le (by omega))
          · simp only [hsl, Bool.false_eq_true, ite_false] at s ⊢
            rw [FRel.none_left s]
            trivial
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        have hflat := split3_flat n hnl
        rw [hflat] at hnd
        have hlt' : ∀ x ∈ optL (split3 n).1 ++ (flattenNeed (split3 n).2.1 ++ flattenNeed (split3 n).2.2), x < g.re := by
          rw [← hflat]; exact hlt
        obtain ⟨_, hnd2, hd1⟩ := List.nodup_append.1 hnd
        obtain ⟨hndp, hndq, hdpq⟩ := List.nodup_append.1 hnd2
        by_cases hc : cap axe = 2
        · simp only [hc, ite_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          obtain ⟨hg, hre, hne, K, X, F, hlop, hKX, hperm, hF, hFr, hKr, hS⟩ :=
            lookPath_sem (mas axe) hm _ lop g g1 x lop1 hx hndp
              (fun y hy => hlt' y (by simp [hy]))
          have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
          rw [hcons]
          have hXq : ∀ y ∈ X, y ∉ flattenNeed (split3 n).2.2 := by
            intro y hy hq
            rcases List.mem_append.1 (hperm.mem_iff.1 (List.mem_append_right _ hy)) with hp | hf
            · exact hdpq y hp y hq rfl
            · have := (hFr y hf).1
              have := hlt' y (by simp [hq])
              omega
          have hKq : ∀ y ∈ flattenNeed (split3 n).2.2, ∀ p ∈ K, y ∉ Opt.poleRegs p := by
            intro y hq p hp hy
            rcases hKr p hp y hy with hX | hf
            · exact hXq y hX hq
            · have := (hFr y hf).1
              have := hlt' y (by simp [hq])
              omega
          refine ⟨hg, hre, wrapN_ne _ _ _, K, X, F, hlop, hKX, ?_, hF, hFr, hKr, ?_⟩
          · rw [wrapN_flat, hflat]; exact permH hperm
          · intro B hB f v m m' hA
            have hS' := hS B hB f
            cases v with
            | atom k =>
              rw [slot?_cap h2, wrapN_atom]
              trivial
            | cell a b =>
              rw [slot?_cap h2]
              simp only [hc, ite_true]
              rw [wrapN_cell, split3_cell _ n hnl, Option.bind_assoc]
              have hq : (fun m1 => (fillNeed f (split3 n).2.2 b m1).bind (lopS K)) =
                  fun m1 => (lopS K m1).bind (fillNeed f (split3 n).2.2 b) := by
                funext m1
                exact fillNeed_comm f (lopS K) _ b m1 (fun y hy u m2 => lopS_put y u K m2 (hKq y hy))
              have hq2 : fillNeed (turnF f X) (split3 n).2.2 b = fillNeed f (split3 n).2.2 b := by
                funext m1
                exact fillNeed_congr _ _ _ b m1 (fun y hy => turnF_out f X (fun hX => hXq y hX hy))
              rw [hq, ← Option.bind_assoc, hq2, ← ite_bind_none]
              exact FRel.bind f _ b (hS' a _ _ (hA.putO _ _))
        · have hc3 : cap axe = 3 := by rcases cap_cases axe h2 with e | e <;> simp_all
          simp only [hc, ite_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          obtain ⟨hg, hre, hne, K, X, F, hlop, hKX, hperm, hF, hFr, hKr, hS⟩ :=
            lookPath_sem (mas axe) hm _ lop g g1 x lop1 hx hndq
              (fun y hy => hlt' y (by simp [hy]))
          have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
          rw [hcons]
          have hXp : ∀ y ∈ X, y ∉ flattenNeed (split3 n).2.1 := by
            intro y hy hp
            rcases List.mem_append.1 (hperm.mem_iff.1 (List.mem_append_right _ hy)) with hq | hf
            · exact hdpq y hp y hq rfl
            · have := (hFr y hf).1
              have := hlt' y (by simp [hp])
              omega
          refine ⟨hg, hre, wrapN_ne _ _ _, K, X, F, hlop, hKX, ?_, hF, hFr, hKr, ?_⟩
          · rw [wrapN_flat, hflat]; exact permT hperm
          · intro B hB f v m m' hA
            have hS' := hS B hB f
            cases v with
            | atom k =>
              rw [slot?_cap h2, wrapN_atom]
              trivial
            | cell a b =>
              rw [slot?_cap h2]
              simp only [hc, ite_false]
              rw [wrapN_cell, split3_cell _ n hnl, Option.bind_assoc]
              have hp2 : ∀ m1, fillNeed (turnF f X) (split3 n).2.1 a m1 = fillNeed f (split3 n).2.1 a m1 :=
                fun m1 => fillNeed_congr _ _ _ a m1 (fun y hy => turnF_out f X (fun hX => hXp y hX hy))
              rw [hp2]
              have hp := FRel.fillNeed f (split3 n).2.1 a (hA.putO (split3 n).1 (Noun.cell a b))
              cases e1 : fillNeed f (split3 n).2.1 a (putO (split3 n).1 (Noun.cell a b) m) with
              | none =>
                rw [e1] at hp
                rw [FRel.none_left hp]
                simp [FRel]
              | some m1 =>
                rw [e1] at hp
                obtain ⟨m1', e2, hA1⟩ := hp.some_left
                rw [e2]
                have := hS' b m1 m1' hA1
                simp only [Option.bind_some]
                by_cases hsl : (slot? (mas axe) b).isSome = true
                · simpa [hsl] using this
                · simpa [hsl] using this
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

/-- **What the result of one looked-at axis fits**: the nouns that have the axis and fit the need.  (A `%lax`
part that the look goes into fits every noun, and its place in the result is a need of the axis.) -/
theorem lookPath_fits : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Comp.Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    n' ≠ Need.none ∧ ∀ v, fits n' v = ((slot? axe v).isSome && fits n v) := by
  have hcell : ∀ n : Need, n.isLax = false → ∀ a b, fits n (Noun.cell a b) = (fits (split3 n).2.1 a && fits (split3 n).2.2 b) := by
    intro n hl a b; cases n <;> simp [fits, split3, Need.isLax] at hl ⊢
  have hw : ∀ (o : Option Nat) (x t : Need) (a b : Noun),
      fits (wrapN o (Need.pair x t)) (Noun.cell a b) = (fits x a && fits t b) := by
    intro o x t a b; cases o <;> simp [wrapN, fits]
  have hwa : ∀ (o : Option Nat) (x t : Need) (k : Nat), fits (wrapN o (Need.pair x t)) (Noun.atom k) = false := by
    intro o x t k; cases o <;> simp [wrapN, fits]
  apply lookPath_ind
  case empty => exact fun _ _ => ⟨by simp, fun v => by simp [fits, slot?_one]⟩
  case here => exact fun _ _ _ hne => ⟨hne, fun v => by simp [slot?_one]⟩
  case lax => exact fun _ _ _ _ _ _ _ _ _ _ _ ih => ⟨ih.1, fun v => by rw [ih.2 v]; simp [fits]⟩
  case head =>
    refine fun axe n _ _ x _ _ h2 hl hc _ ih => ⟨wrapN_ne _ _ _, fun v => ?_⟩
    cases v with
    | atom k => rw [slot?_cap h2, hwa]; rfl
    | cell a b => rw [slot?_cap h2, hw, ih.2 a, hcell n hl]; simp only [hc, ite_true, Bool.and_assoc]
  case tail =>
    refine fun axe n _ _ x _ _ h2 hl hc _ ih => ⟨wrapN_ne _ _ _, fun v => ?_⟩
    cases v with
    | atom k => rw [slot?_cap h2, hwa]; rfl
    | cell a b =>
      rw [slot?_cap h2, hw, ih.2 b, hcell n hl]
      simp only [hc, show ¬ (3 = 2) by decide, ite_false]
      cases fits (split3 n).2.1 a <;> cases (slot? (mas axe) b).isSome <;> rfl

/-! ## 4. The fold over the looked-at axes -/

/-- One step of the fold of `+sure-require-look`. -/
def lookStep (nl : Need × List Pole) (axe : Nat) : CM TM (Need × List Pole) :=
  if axe = 1 then pure nl else if axe = 0 then fun _ => Option.none else lookPath nl.1 axe nl.2

/-- The fold of `+sure-require-look` as a recursion. -/
def lookFold : List Nat → Need × List Pole → CM TM (Need × List Pole)
  | [], n => pure n
  | a :: l, n => do
    let n1 ← lookStep n a
    lookFold l n1

theorem lookFold_foldl : ∀ (l : List Nat) (acc : CM TM (Need × List Pole)),
    l.foldl (fun acc axe => do
      let (ned, lop) ← acc
      if axe = 1 then pure (ned, lop) else
      if axe = 0 then fun _ => Option.none else
      lookPath ned axe lop) acc =
    (do let n ← acc; lookFold l n)
  | [], acc => by simp [lookFold]
  | a :: l, acc => by
    rw [List.foldl_cons, lookFold_foldl l]
    simp only [lookFold, lookStep, bind_assoc]

theorem sureRequireLook_eq (sur : Sure LS) :
    (sureRequireLook sur : CM TM (Need × List Pole)) = lookFold (looks sur.lok) (sur.ned, []) := by
  unfold sureRequireLook
  rw [lookFold_foldl]
  simp

theorem lookFold_sem : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') → (flattenNeed n).Nodup → (∀ x ∈ flattenNeed n, x < g.re) →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
    ∃ (K : List Pole) (X F : List Nat), lop' = K ++ lop ∧ (K = [] → X = []) ∧
      (flattenNeed n' ++ X).Perm (flattenNeed n ++ F) ∧ F.Nodup ∧ (∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧
      (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∈ X ∨ x ∈ F) ∧
      ∀ B, B ≤ g.re → ∀ (f : Form) (v : Noun) (m m' : Regs), Agree B m m' →
        FRel B (if l.all (fun a => (slot? a v).isSome) then fillNeed (turnF f X) n v m else none)
          ((fillNeed f n' v m').bind (lopS K))
  | [], n, lop, g, g', n', lop', h, _, _ => by
    cases h
    refine ⟨rfl, Nat.le_refl _, [], [], [], rfl, fun _ => rfl, List.Perm.refl _, List.nodup_nil, by simp, by simp, ?_⟩
    intro B _ f v m m' hA
    simp only [List.all_nil, ite_true]
    rw [turnF_nil, bind_lopS_nil]
    exact FRel.fillNeed f _ v hA
  | a :: l, n, lop, g, g', n', lop', h, hnd, hlt => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : g1 = { g with re := g1.re } ∧ g.re ≤ g1.re ∧
        ∃ (K : List Pole) (X F : List Nat), lop1 = K ++ lop ∧ (K = [] → X = []) ∧
          (flattenNeed n1 ++ X).Perm (flattenNeed n ++ F) ∧ F.Nodup ∧ (∀ x ∈ F, g.re ≤ x ∧ x < g1.re) ∧
          (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x ∈ X ∨ x ∈ F) ∧
          ∀ B, B ≤ g.re → LookS B a n n1 K X := by
      unfold lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [ite_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        refine ⟨rfl, Nat.le_refl _, [], [], [], rfl, fun _ => rfl, List.Perm.refl _, List.nodup_nil, by simp,
          by simp, ?_⟩
        intro B _ f v m m' hA
        simp only [slot?_one, Option.isSome_some, ite_true]
        rw [turnF_nil, bind_lopS_nil]
        exact FRel.fillNeed f _ v hA
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, ite_false] at hs
          obtain ⟨e1, e2, _, e4⟩ := lookPath_sem a (by omega) n lop g g1 n1 lop1 hs hnd hlt
          exact ⟨e1, e2, e4⟩
    obtain ⟨hg1, hre1, K1, X1, F1, hlop1, hKX1, hperm1, hF1, hFr1, hKr1, hS1⟩ := step
    have hnd1F : (flattenNeed n ++ F1).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, hF1, fun x hx y hy e => ?_⟩
      have := hlt x hx
      have := (hFr1 y hy).1
      omega
    have hnd1 : (flattenNeed n1).Nodup := (List.nodup_append.1 (hperm1.nodup_iff.2 hnd1F)).1
    have hmem1 : ∀ x, x ∈ flattenNeed n1 ∨ x ∈ X1 → x < g1.re := by
      intro x hx
      rcases List.mem_append.1 (hperm1.mem_iff.1 (List.mem_append.2 hx)) with hx | hx
      · exact Nat.lt_of_lt_of_le (hlt x hx) hre1
      · exact (hFr1 x hx).2
    obtain ⟨hg2, hre2, K2, X2, F2, hlop2, hKX2, hperm2, hF2, hFr2, hKr2, hS2⟩ :=
      lookFold_sem l n1 lop1 g1 g' n' lop' h hnd1 (fun x hx => hmem1 x (Or.inl hx))
    have hK1lt : ∀ p ∈ K1, ∀ x ∈ Opt.poleRegs p, x < g1.re := by
      intro p hp x hx
      rcases hKr1 p hp x hx with hx | hx
      · exact hmem1 x (Or.inr hx)
      · exact (hFr1 x hx).2
    refine ⟨by rw [hg2, hg1], Nat.le_trans hre1 hre2, K2 ++ K1, X2 ++ X1, F1 ++ F2,
      by rw [hlop2, hlop1, List.append_assoc], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      obtain ⟨e2, e1⟩ := List.append_eq_nil_iff.1 e
      rw [hKX2 e2, hKX1 e1]; rfl
    · rw [← List.append_assoc, ← List.append_assoc]
      refine (hperm2.append_right X1).trans ?_
      rw [List.append_assoc (flattenNeed n1)]
      refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
      rw [← List.append_assoc]
      exact hperm1.append_right F2
    · rw [List.nodup_append]
      refine ⟨hF1, hF2, fun x hx y hy e => ?_⟩
      have := (hFr1 x hx).2
      have := (hFr2 y hy).1
      omega
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨(hFr1 x hx).1, Nat.lt_of_lt_of_le (hFr1 x hx).2 hre2⟩
      · exact ⟨Nat.le_trans hre1 (hFr2 x hx).1, (hFr2 x hx).2⟩
    · intro p hp x hx
      rcases List.mem_append.1 hp with hp | hp
      · rcases hKr2 p hp x hx with hx | hx
        · exact Or.inl (List.mem_append_left _ hx)
        · exact Or.inr (List.mem_append_right _ hx)
      · rcases hKr1 p hp x hx with hx | hx
        · exact Or.inl (List.mem_append_right _ hx)
        · exact Or.inr (List.mem_append_left _ hx)
    · intro B hB f v m m' hA
      have s1 := hS1 B hB (turnF f X2) v m m' hA
      have s2 := (FRel.lopS K1 hK1lt (hS2 g1.re (Nat.le_refl _) f v m' m' (Agree.refl _ _))).le
        (Nat.le_trans hB hre1)
      rw [turnF_turnF] at s1
      rw [bind_lopS_append]
      simp only [List.all_cons]
      by_cases hsl : (slot? a v).isSome = true
      · simp only [hsl, ite_true, Bool.true_and] at s1 ⊢
        by_cases hall : (l.all fun a => (slot? a v).isSome) = true
        · simp only [hall, ite_true] at s2 ⊢
          exact s1.trans s2
        · simp only [hall, Bool.false_eq_true, ite_false, Option.bind_none] at s2 ⊢
          rw [FRel.none_left s2]
          trivial
      · simp only [hsl, Bool.false_eq_true, ite_false, Bool.false_and] at s1 ⊢
        have e1 := FRel.none_left s1
        by_cases hall : (l.all fun a => (slot? a v).isSome) = true
        · simp only [hall, ite_true] at s2
          rw [e1] at s2
          rw [FRel.none_left s2]
          trivial
        · simp only [hall, Bool.false_eq_true, ite_false, Option.bind_none] at s2
          rw [FRel.none_left s2]
          trivial

theorem lookFold_fits : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') →
    ∀ v, fits n' v = (l.all (fun a => (slot? a v).isSome) && fits n v)
  | [], n, lop, g, g', n', lop', h => by cases h; intro v; simp
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have ih := lookFold_fits l n1 lop1 g1 g' n' lop' h
    have step : ∀ v, fits n1 v = ((slot? a v).isSome && fits n v) := by
      unfold lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [ite_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        intro v; simp [slot?_one]
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, ite_false] at hs
          exact (lookPath_fits a (by omega) n lop g g1 n1 lop1 hs).2
    intro v
    rw [ih v, step v, List.all_cons]
    cases (slot? a v).isSome <;> cases (l.all fun a => (slot? a v).isSome) <;> simp

/-- **The law of `+sure-require-look`.**  Only `re-gen` grows.  The registers of the need returned are those of
the sure part's need and new ones, none twice, and the ops name such registers.  Filling the need returned in a
form `f` and running the ops does what the request for the sure part does in the form `turnF f X`: both fail, or
the stores agree below the old `re-gen`.  With no ops the form is `f`.  The need returned can be filled exactly
when the request can be honoured. -/
theorem sureRequireLook_sem (sur : Sure LS) (g g' : Gen TM) (ned' : Need) (lop : List Pole)
    (h : sureRequireLook sur g = some ((ned', lop), g')) (hnd : (flattenNeed sur.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (flattenNeed ned').Nodup ∧
    (∀ x ∈ flattenNeed ned', x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g'.re)) ∧
    (∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g'.re)) ∧
    (∀ (o : Nat) (f f' : Form) (v : Noun) (m m' : Regs),
      (fillNeed f ned' v m').isSome = (fillReq m ⟨o, sur, v, f'⟩).isSome) ∧
    ∃ X : List Nat, (lop = [] → X = []) ∧
      ∀ B, B ≤ g.re → ∀ (o : Nat) (f : Form) (v : Noun) (m m' : Regs), Agree B m m' →
        FRel B (fillReq m ⟨o, sur, v, turnF f X⟩) ((fillNeed f ned' v m').bind (lopS lop)) := by
  rw [sureRequireLook_eq] at h
  have hfit := lookFold_fits _ _ _ g g' ned' lop h
  obtain ⟨hg, hre, K, X, F, hlop, hKX, hperm, hF, hFr, hKr, hS⟩ := lookFold_sem _ _ _ g g' ned' lop h hnd hlt
  simp only [all_looks] at hfit hS
  rw [List.append_nil] at hlop
  subst hlop
  have hndF : (flattenNeed sur.ned ++ F).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, hF, fun x hx y hy e => ?_⟩
    have := hlt x hx
    have := (hFr y hy).1
    omega
  have hmem : ∀ x, x ∈ flattenNeed ned' ∨ x ∈ X → x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g'.re) := by
    intro x hx
    rcases List.mem_append.1 (hperm.mem_iff.1 (List.mem_append.2 hx)) with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hFr x hx)
  refine ⟨hg, hre, (List.nodup_append.1 (hperm.nodup_iff.2 hndF)).1, fun x hx => hmem x (Or.inl hx), ?_, ?_, X, hKX, ?_⟩
  · intro p hp x hx
    rcases hKr p hp x hx with hx | hx
    · exact hmem x (Or.inr hx)
    · exact Or.inr (hFr x hx)
  · intro o f f' v m m'
    rw [fillNeed_isSome, hfit v]
    simp only [fillReq]
    split
    · rename_i hall
      rw [fillNeed_isSome, hall]; rfl
    · rename_i hall
      simp only [Bool.not_eq_true] at hall
      rw [hall]; rfl
  · intro B hB o f v m m' hA
    exact hS B hB f v m m' hA

end Formalization.SkaModel.RunSpec

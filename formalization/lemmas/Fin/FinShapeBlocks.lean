import lemmas.Fin.FinShapeAlg
import lemmas.Fin.FinShapeSum

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Related by blocks => `WaySum` (track FIN, run twelve, task 1b)

The invariant that the walk of `+run-shape` against `+run` carries is the relation BY BLOCKS (rows E1g, E7, E8 of the
report): every entry of the `laze` stands against a block of consecutive entries of the lazy need, all of its way
(the forks renamed one to one), whose sure parts unite to its sure part.  This file has the relation on the entries
of `+ways-to-inter1` (`BlkW`) and its consequence at the end of the walk:

* `ways_blk`: two lists of way entries related by blocks give one tree (`waysToI1`), the looks as sets;
* `waySum_of_blocks`: a `laze` and a lazy need with equal sure parts whose entries are related by blocks have one
  way-sum: `WaySum`.

What a block must satisfy is stated as the way-sum reads it (`BlkW.cons`): on EVERY accumulator the block acts as the
union that the `laze` holds (`blk.foldl (uniOrd · ·) acc = uniOrd e.ned acc`).  A block of one entry does so at once;
a block of pieces pairwise apart does so by `blk_acts` (`FinShapeAlg.lean`).
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total

/-- A renaming: one to one. -/
structure Ren1 (R : Nat → Nat → Prop) : Prop where
  fn : ∀ {a b b'}, R a b → R a b' → b = b'
  inj : ∀ {a a' b}, R a b → R a' b → a = a'

/-- Two lists related member by member. -/
inductive F2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : F2 R [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → F2 R l l' → F2 R (a :: l) (b :: l')

theorem F2.nil_left {α β : Type} {R : α → β → Prop} {l' : List β} (h : F2 R [] l') : l' = [] := by
  cases h; rfl

theorem F2.cons_left {α β : Type} {R : α → β → Prop} {a : α} {l : List α} {l' : List β} (h : F2 R (a :: l) l') :
    ∃ b t, l' = b :: t ∧ R a b ∧ F2 R l t := by
  cases h with
  | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

/-- Two ways, the forks renamed, the sides equal. -/
def WayR (R : Nat → Nat → Prop) (w w' : LazyWay) : Prop :=
  F2 (fun a b => R a.1 b.1 ∧ a.2 = b.2) w w'

theorem WayR.length {R : Nat → Nat → Prop} : ∀ {w w' : LazyWay}, WayR R w w' → w.length = w'.length := by
  intro w w' h
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **The relation by blocks** on the entries of `+ways-to-inter1`: an entry on the left against a block of
consecutive entries on the right, of its way, that acts on every accumulator as its need, and holds its looks. -/
inductive BlkW (R : Nat → Nat → Prop) : List (WayEnt LS) → List (WayEnt LS) → Prop
  | nil : BlkW R [] []
  | cons (e : WayEnt LS) (blk : List (WayEnt LS)) {r rs : List (WayEnt LS)} :
      blk ≠ [] → (∀ x ∈ blk, WayR R e.1 x.1) →
      (∀ acc, blk.foldl (fun a x => uniOrd x.2.1 a) acc = uniOrd e.2.1 acc) →
      (∀ y, y ∈ HoonSet.toList e.2.2 ↔ ∃ x ∈ blk, y ∈ HoonSet.toList x.2.2) →
      BlkW R r rs → BlkW R (e :: r) (blk ++ rs)

theorem BlkW.append {R : Nat → Nat → Prop} {a b a' b' : List (WayEnt LS)} (h : BlkW R a b) (h' : BlkW R a' b') :
    BlkW R (a ++ a') (b ++ b') := by
  induction h with
  | nil => exact h'
  | cons e blk hne hw ha hl _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact BlkW.cons e blk hne hw ha hl ih

/-! ## `+ways-to-inter1` as a fold -/

/-- The state of the trap of `+ways-to-inter1`. -/
abbrev WSt := NeedOrd × LS × List Nat × WayKid LS

/-- One entry of the trap. -/
def wstep (s : WSt) (e : WayEnt LS) : WSt :=
  match e.1 with
  | [] => (uniOrd e.2.1 s.1, HoonSet.uni s.2.1 e.2.2, s.2.2.1, s.2.2.2)
  | (f, y) :: tw =>
    (s.1, s.2.1, (if kidHas s.2.2.2 f then s.2.2.1 else f :: s.2.2.1),
      kidPut s.2.2.2 f (if y then ((tw, e.2.1, e.2.2) :: (kidGut s.2.2.2 f).1, (kidGut s.2.2.2 f).2)
        else ((kidGut s.2.2.2 f).1, (tw, e.2.1, e.2.2) :: (kidGut s.2.2.2 f).2)))

theorem waysScan_fold : ∀ (ents : List (WayEnt LS)) (ned : NeedOrd) (lok : LS) (ord : List Nat) (kid : WayKid LS),
    waysScan ents ned lok ord kid = ents.foldl wstep (ned, lok, ord, kid) := by
  intro ents
  induction ents with
  | nil => intro _ _ _ _; rfl
  | cons e r ih =>
    intro ned lok ord kid
    obtain ⟨way, eNed, eLok⟩ := e
    cases way with
    | nil => simp only [waysScan, List.foldl_cons, wstep]; exact ih _ _ _ _
    | cons fy tw =>
      obtain ⟨f, y⟩ := fy
      simp only [waysScan, List.foldl_cons, wstep]; exact ih _ _ _ _

theorem wstep_nil {s : WSt} {e : WayEnt LS} (h : e.1 = []) :
    wstep s e = (uniOrd e.2.1 s.1, HoonSet.uni s.2.1 e.2.2, s.2.2.1, s.2.2.2) := by
  obtain ⟨way, eNed, eLok⟩ := e
  simp only at h
  subst h; rfl

theorem wstep_cons {s : WSt} {e : WayEnt LS} {f : Nat} {y : Bool} {tw : LazyWay} (h : e.1 = (f, y) :: tw) :
    wstep s e = (s.1, s.2.1, (if kidHas s.2.2.2 f then s.2.2.1 else f :: s.2.2.1),
      kidPut s.2.2.2 f (if y then ((tw, e.2.1, e.2.2) :: (kidGut s.2.2.2 f).1, (kidGut s.2.2.2 f).2)
        else ((kidGut s.2.2.2 f).1, (tw, e.2.1, e.2.2) :: (kidGut s.2.2.2 f).2))) := by
  obtain ⟨way, eNed, eLok⟩ := e
  simp only at h
  subst h; rfl

/-! ## The map `kid`, read by key -/

theorem kidHas_put (kid : WayKid LS) (f g : Nat) (v : List (WayEnt LS) × List (WayEnt LS)) :
    kidHas (kidPut kid f v) g = (decide (g = f) || kidHas kid g) := by
  unfold kidPut
  by_cases hh : kidHas kid f = true
  · rw [if_pos hh]
    by_cases e : g = f
    · subst e
      simp only [decide_true, Bool.true_or]
      unfold kidHas at hh ⊢
      rw [List.any_eq_true] at hh ⊢
      obtain ⟨x, hx, hxf⟩ := hh
      exact ⟨(g, v), List.mem_map.2 ⟨x, hx, by rw [if_pos hxf]⟩, by simp⟩
    · simp only [e, decide_false, Bool.false_or]
      unfold kidHas
      rw [List.any_map]
      congr 1
      funext x
      by_cases hx : (x.1 == f) = true
      · have hx' : x.1 = f := by simpa using hx
        simp [hx', Ne.symm e, e]
      · have hx' : ¬ x.1 = f := by simpa using hx
        simp [hx']
  · rw [if_neg hh]
    simp only [kidHas, List.any_cons]
    by_cases e : g = f
    · subst e; simp
    · simp [e, Ne.symm e]

theorem kidGut_put (kid : WayKid LS) (f g : Nat) (v : List (WayEnt LS) × List (WayEnt LS)) :
    kidGut (kidPut kid f v) g = if g = f then v else kidGut kid g := by
  unfold kidPut
  by_cases hh : kidHas kid f = true
  · rw [if_pos hh]
    unfold kidGut
    have hp : ∀ x : Nat × List (WayEnt LS) × List (WayEnt LS),
        ((if (x.1 == f) = true then (f, v) else x).1 == g) = (x.1 == g) := by
      intro x
      by_cases hx : (x.1 == f) = true
      · have hx' : x.1 = f := by simpa using hx
        simp [hx']
      · simp [hx]
    rw [List.find?_map]
    have hfun : ((fun x : Nat × List (WayEnt LS) × List (WayEnt LS) => x.1 == g) ∘
        fun x => if (x.1 == f) = true then (f, v) else x) = fun x => x.1 == g := by
      funext x; exact hp x
    rw [hfun]
    cases hfd : kid.find? (fun x => x.1 == g) with
    | none =>
      simp only [Option.map_none]
      by_cases e : g = f
      · subst e
        unfold kidHas at hh
        rw [List.any_eq_true] at hh
        obtain ⟨x, hx, hxf⟩ := hh
        have := List.find?_eq_none.1 hfd x hx
        exact absurd hxf this
      · rw [if_neg e]
    | some x =>
      simp only [Option.map_some]
      have hxg : x.1 = g := by
        have := List.find?_some hfd
        simpa using this
      by_cases e : g = f
      · rw [if_pos e, if_pos (by simp [hxg, e])]
      · rw [if_neg e, if_neg (by simp [hxg, e])]
  · rw [if_neg hh]
    unfold kidGut
    simp only [List.find?_cons]
    by_cases e : g = f
    · subst e; simp
    · have : (f == g) = false := by simp [Ne.symm e]
      rw [this, if_neg e]

/-! ## The trap on a block -/

/-- A block of entries with no way left: united into the sure need. -/
theorem fold_nil : ∀ (blk : List (WayEnt LS)) (s : WSt), (∀ x ∈ blk, x.1 = []) →
    blk.foldl wstep s = (blk.foldl (fun a x => uniOrd x.2.1 a) s.1, blk.foldl (fun l x => HoonSet.uni l x.2.2) s.2.1,
      s.2.2.1, s.2.2.2) := by
  intro blk
  induction blk with
  | nil => intro s _; rfl
  | cons x r ih =>
    intro s h
    simp only [List.foldl_cons]
    rw [wstep_nil (h x (by simp)), ih _ (fun y hy => h y (by simp [hy]))]

theorem mem_fold_uni : ∀ (blk : List (WayEnt LS)) (l : LS) (y : Nat),
    y ∈ HoonSet.toList (blk.foldl (fun l x => HoonSet.uni l x.2.2) l) ↔
      y ∈ HoonSet.toList l ∨ ∃ x ∈ blk, y ∈ HoonSet.toList x.2.2 := by
  intro blk
  induction blk with
  | nil => intro l y; simp
  | cons x r ih =>
    intro l y
    simp only [List.foldl_cons]
    rw [ih, HoonSet.mem_uni]
    constructor
    · rintro ((h | h) | ⟨z, hz, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, by simp, h⟩
      · exact Or.inr ⟨z, by simp [hz], h⟩
    · rintro (h | ⟨z, hz, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨z, hz, h⟩

/-- The entry less its first step. -/
def wtl (x : WayEnt LS) : WayEnt LS := (x.1.tail, x.2.1, x.2.2)

/-- The entries `l`, oldest first, put on the side `y` of a fork. -/
def wpush (y : Bool) (l : List (WayEnt LS)) (k : List (WayEnt LS) × List (WayEnt LS)) :
    List (WayEnt LS) × List (WayEnt LS) :=
  if y then (l.reverse ++ k.1, k.2) else (k.1, l.reverse ++ k.2)

theorem wpush_push (y : Bool) (a : WayEnt LS) (l : List (WayEnt LS)) (k : List (WayEnt LS) × List (WayEnt LS)) :
    wpush y l (wpush y [a] k) = wpush y (a :: l) k := by
  cases y <;> simp [wpush]

/-- A block of entries whose ways begin with one step `(f, y)`: all go to that side of that fork. -/
theorem fold_fork (f : Nat) (y : Bool) : ∀ (blk : List (WayEnt LS)) (x : WayEnt LS) (s : WSt),
    (∀ z ∈ x :: blk, ∃ tw, z.1 = (f, y) :: tw) →
    ((x :: blk).foldl wstep s).1 = s.1 ∧ ((x :: blk).foldl wstep s).2.1 = s.2.1 ∧
    ((x :: blk).foldl wstep s).2.2.1 = (if kidHas s.2.2.2 f then s.2.2.1 else f :: s.2.2.1) ∧
    (∀ g, kidHas ((x :: blk).foldl wstep s).2.2.2 g = (decide (g = f) || kidHas s.2.2.2 g)) ∧
    (∀ g, kidGut ((x :: blk).foldl wstep s).2.2.2 g =
      if g = f then wpush y ((x :: blk).map wtl) (kidGut s.2.2.2 f) else kidGut s.2.2.2 g) := by
  intro blk
  induction blk with
  | nil =>
    intro x s h
    obtain ⟨tw, hx⟩ := h x (by simp)
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
    rw [wstep_cons hx]
    refine ⟨rfl, rfl, rfl, fun g => kidHas_put _ _ _ _, fun g => ?_⟩
    simp only [kidGut_put]
    by_cases e : g = f
    · rw [if_pos e, if_pos e]
      cases y <;> simp [wpush, wtl, hx]
    · rw [if_neg e, if_neg e]
  | cons x2 r ih =>
    intro x s h
    obtain ⟨tw, hx⟩ := h x (by simp)
    have h2 := ih x2 (wstep s x) (fun z hz => h z (by simp [List.mem_cons] at hz ⊢; exact Or.inr hz))
    have e1 : (x :: x2 :: r).foldl wstep s = (x2 :: r).foldl wstep (wstep s x) := rfl
    rw [e1]
    obtain ⟨a1, a2, a3, a4, a5⟩ := h2
    have hs : wstep s x = _ := wstep_cons (s := s) hx
    have hk : ∀ g, kidHas (wstep s x).2.2.2 g = (decide (g = f) || kidHas s.2.2.2 g) := by
      intro g; rw [hs]; exact kidHas_put _ _ _ _
    have hg : ∀ g, kidGut (wstep s x).2.2.2 g = if g = f then wpush y [wtl x] (kidGut s.2.2.2 f) else kidGut s.2.2.2 g := by
      intro g; rw [hs]; simp only [kidGut_put]
      by_cases e : g = f
      · rw [if_pos e, if_pos e]; cases y <;> simp [wpush, wtl, hx]
      · rw [if_neg e, if_neg e]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [a1, hs]
    · rw [a2, hs]
    · rw [a3, hk f]
      simp only [decide_true, Bool.true_or, if_true]
      rw [hs]
    · intro g; rw [a4, hk]; cases decide (g = f) <;> simp
    · intro g; rw [a5, hg f, if_pos rfl]
      by_cases e : g = f
      · rw [if_pos e, if_pos e, wpush_push]; rfl
      · rw [if_neg e, if_neg e, hg, if_neg e]

/-! ## The trap on two lists related by blocks -/

/-- The two sides of a fork, oldest entry first, related by blocks. -/
def SideR (R : Nat → Nat → Prop) (k k' : List (WayEnt LS) × List (WayEnt LS)) : Prop :=
  BlkW R k.1.reverse k'.1.reverse ∧ BlkW R k.2.reverse k'.2.reverse

/-- Two states of the trap, related: one sure need, one set of looks, the forks in one order under the renaming,
their sides related by blocks. -/
structure ScanR (R : Nat → Nat → Prop) (s s' : WSt) : Prop where
  ned : s.1 = s'.1
  lok : SetEq s.2.1 s'.2.1
  ord : F2 R s.2.2.1.reverse s'.2.2.1.reverse
  kid : ∀ f f', R f f' → kidHas s.2.2.2 f = kidHas s'.2.2.2 f' ∧ SideR R (kidGut s.2.2.2 f) (kidGut s'.2.2.2 f')

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} {x : α} {y : β}
    (h : F2 R a b) (hxy : R x y) : F2 R (a ++ [x]) (b ++ [y]) := by
  induction h with
  | nil => exact F2.cons hxy F2.nil
  | cons h1 _ ih => exact F2.cons h1 ih

theorem block_step {R : Nat → Nat → Prop} (hR : Ren1 R) {s s' : WSt} (e : WayEnt LS) (blk : List (WayEnt LS))
    (hne : blk ≠ []) (hw : ∀ x ∈ blk, WayR R e.1 x.1)
    (ha : ∀ acc, blk.foldl (fun a x => uniOrd x.2.1 a) acc = uniOrd e.2.1 acc)
    (hl : ∀ y, y ∈ HoonSet.toList e.2.2 ↔ ∃ x ∈ blk, y ∈ HoonSet.toList x.2.2)
    (h : ScanR R s s') : ScanR R (wstep s e) (blk.foldl wstep s') := by
  cases hway : e.1 with
  | nil =>
    have hb : ∀ x ∈ blk, x.1 = [] := by
      intro x hx
      have := hw x hx
      rw [hway] at this
      exact F2.nil_left this
    rw [wstep_nil hway, fold_nil blk s' hb]
    refine ⟨?_, ?_, h.ord, h.kid⟩
    · show uniOrd e.2.1 s.1 = _
      rw [ha, h.ned]
    · intro y
      show y ∈ HoonSet.toList (HoonSet.uni s.2.1 e.2.2) ↔ _
      rw [HoonSet.mem_uni, mem_fold_uni, hl y, h.lok y]
  | cons fy tw =>
    obtain ⟨f, y⟩ := fy
    cases blk with
    | nil => exact absurd rfl hne
    | cons x0 blk' =>
      -- the fork on the right
      have hx0 := hw x0 (by simp)
      rw [hway] at hx0
      obtain ⟨f', hf', hall⟩ : ∃ f', R f f' ∧ ∀ z ∈ x0 :: blk', ∃ tw', z.1 = (f', y) :: tw' ∧ WayR R tw tw' := by
        obtain ⟨b, l2, hb, hab, hrest⟩ := F2.cons_left hx0
        obtain ⟨bf, by'⟩ := b
        refine ⟨bf, hab.1, ?_⟩
        intro z hz
        have hz' := hw z hz
        rw [hway] at hz'
        obtain ⟨b2, l3, hb2, hab2, hrest2⟩ := F2.cons_left hz'
        obtain ⟨bf2, by2⟩ := b2
        have e1 : bf2 = bf := hR.fn hab2.1 hab.1
        have e2 : y = by2 := hab2.2
        subst e1; subst e2
        exact ⟨l3, hb2, hrest2⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := fold_fork f' y blk' x0 s' (fun z hz => (hall z hz).imp fun _ h => h.1)
      rw [wstep_cons hway]
      have hkf := h.kid f f' hf'
      refine ⟨?_, ?_, ?_, ?_⟩
      · show s.1 = _
        rw [a1]; exact h.ned
      · show SetEq s.2.1 _
        rw [a2]; exact h.lok
      · show F2 R (if kidHas s.2.2.2 f then s.2.2.1 else f :: s.2.2.1).reverse _
        rw [a3, ← hkf.1]
        by_cases hh : kidHas s.2.2.2 f = true
        · rw [if_pos hh, if_pos hh]; exact h.ord
        · rw [if_neg hh, if_neg hh, List.reverse_cons, List.reverse_cons]
          exact forall₂_snoc h.ord hf'
      · intro g g' hg
        have hkg := h.kid g g' hg
        have hiff : g = f ↔ g' = f' := ⟨fun e => by subst e; exact hR.fn hg hf', fun e => by subst e; exact hR.inj hg hf'⟩
        constructor
        · show kidHas (kidPut s.2.2.2 f _) g = _
          rw [kidHas_put, a4, hkg.1]
          by_cases eg : g = f
          · simp [eg, hiff.1 eg]
          · have eg' : ¬ g' = f' := fun e' => eg (hiff.2 e')
            simp [eg, eg']
        · show SideR R (kidGut (kidPut s.2.2.2 f _) g) _
          rw [kidGut_put, a5]
          by_cases eg : g = f
          · rw [if_pos eg, if_pos (hiff.1 eg)]
            -- the new entry on the left against the block on the right
            have hnew : BlkW R [(tw, e.2.1, e.2.2)] ((x0 :: blk').map wtl) := by
              have := BlkW.cons (R := R) (tw, e.2.1, e.2.2) ((x0 :: blk').map wtl) (r := []) (rs := [])
                (by simp)
                (by
                  intro z hz
                  obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
                  obtain ⟨tw', hzw, hwr⟩ := hall z0 hz0
                  show WayR R tw z0.1.tail
                  rw [hzw]; exact hwr)
                (by
                  intro acc
                  rw [List.foldl_map]
                  exact ha acc)
                (by
                  intro yy
                  rw [hl yy]
                  constructor
                  · rintro ⟨z, hz, hy⟩; exact ⟨wtl z, List.mem_map.2 ⟨z, hz, rfl⟩, hy⟩
                  · rintro ⟨z, hz, hy⟩
                    obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
                    exact ⟨z0, hz0, hy⟩)
                BlkW.nil
              rw [List.append_nil] at this
              exact this
            cases y with
            | true =>
              simp only [if_true, wpush]
              refine ⟨?_, hkf.2.2⟩
              show BlkW R ((tw, e.2.1, e.2.2) :: (kidGut s.2.2.2 f).1).reverse
                (((x0 :: blk').map wtl).reverse ++ (kidGut s'.2.2.2 f').1).reverse
              rw [List.reverse_cons, List.reverse_append, List.reverse_reverse]
              exact BlkW.append hkf.2.1 hnew
            | false =>
              simp only [Bool.false_eq_true, if_false, wpush]
              refine ⟨hkf.2.1, ?_⟩
              show BlkW R ((tw, e.2.1, e.2.2) :: (kidGut s.2.2.2 f).2).reverse
                (((x0 :: blk').map wtl).reverse ++ (kidGut s'.2.2.2 f').2).reverse
              rw [List.reverse_cons, List.reverse_append, List.reverse_reverse]
              exact BlkW.append hkf.2.2 hnew
          · rw [if_neg eg, if_neg (fun e' => eg (hiff.2 e'))]
            exact hkg.2

theorem scan_rel {R : Nat → Nat → Prop} (hR : Ren1 R) {A B : List (WayEnt LS)} (h : BlkW R A B) :
    ∀ {s s' : WSt}, ScanR R s s' → ScanR R (A.foldl wstep s) (B.foldl wstep s') := by
  induction h with
  | nil => intro s s' hs; exact hs
  | cons e blk hne hw ha hl _ ih =>
    intro s s' hs
    rw [List.foldl_cons, List.foldl_append]
    exact ih (block_step hR e blk hne hw ha hl hs)

/-! ## The tree -/

theorem mapM_keys {R : Nat → Nat → Prop} {F F' : Nat → Option (I1 LS × I1 LS)}
    (hF : ∀ f f', R f f' → (F f).map (fun yn => (i1Keys yn.1, i1Keys yn.2)) =
      (F' f').map (fun yn => (i1Keys yn.1, i1Keys yn.2))) :
    ∀ {l l' : List Nat}, F2 R l l' → (l.mapM F).map i1KeysF = (l'.mapM F').map i1KeysF := by
  intro l l' h
  induction h with
  | nil => rfl
  | @cons a b l1 l2 hab _ ih =>
    have h1 := hF a b hab
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    cases hFa : F a with
    | none =>
      cases hFb : F' b with
      | none => rfl
      | some v => rw [hFa, hFb] at h1; simp at h1
    | some u =>
      cases hFb : F' b with
      | none => rw [hFa, hFb] at h1; simp at h1
      | some v =>
        rw [hFa, hFb] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        simp only [Option.bind_some]
        cases hm : l1.mapM F with
        | none =>
          cases hm' : l2.mapM F' with
          | none => rfl
          | some w => rw [hm, hm'] at ih; simp at ih
        | some w =>
          cases hm' : l2.mapM F' with
          | none => rw [hm, hm'] at ih; simp at ih
          | some w' =>
            rw [hm, hm'] at ih
            simp only [Option.map_some, Option.some.injEq] at ih
            obtain ⟨u1, u2⟩ := u
            obtain ⟨v1, v2⟩ := v
            simp only [Prod.mk.injEq] at h1
            simp only [Option.bind_some, Option.map_some, i1KeysF, ih, h1.1, h1.2]

/-- **Two lists of way entries related by blocks give one tree**, the looks as sets. -/
theorem ways_blk {R : Nat → Nat → Prop} (hR : Ren1 R) : ∀ (k : Nat) (A B : List (WayEnt LS)) (ned : NeedOrd)
    (lok lok' : LS), BlkW R A B → SetEq lok lok' →
    (waysToI1 k ned lok A).map i1Keys = (waysToI1 k ned lok' B).map i1Keys := by
  intro k
  induction k with
  | zero => intro A B ned lok lok' _ _; rfl
  | succ k ih =>
    intro A B ned lok lok' hAB hlok
    have h0 : ScanR R (ned, lok, [], []) (ned, lok', [], []) :=
      ⟨rfl, hlok, F2.nil, fun f f' _ => ⟨rfl, BlkW.nil, BlkW.nil⟩⟩
    have hS := scan_rel hR hAB h0
    simp only [waysToI1, waysScan_fold]
    have hm := mapM_keys (R := R)
      (F := fun f => (waysToI1 k NeedOrd.none HoonSet.empty (kidGut (A.foldl wstep (ned, lok, [], [])).2.2.2 f).1.reverse).bind fun y =>
        (waysToI1 k NeedOrd.none HoonSet.empty (kidGut (A.foldl wstep (ned, lok, [], [])).2.2.2 f).2.reverse).map fun n => (y, n))
      (F' := fun f => (waysToI1 k NeedOrd.none HoonSet.empty (kidGut (B.foldl wstep (ned, lok', [], [])).2.2.2 f).1.reverse).bind fun y =>
        (waysToI1 k NeedOrd.none HoonSet.empty (kidGut (B.foldl wstep (ned, lok', [], [])).2.2.2 f).2.reverse).map fun n => (y, n))
      (by
        intro f f' hff
        have hk := (hS.kid f f' hff).2
        have hy := ih _ _ NeedOrd.none HoonSet.empty HoonSet.empty hk.1 (SetEq.rfl' _)
        have hn := ih _ _ NeedOrd.none HoonSet.empty HoonSet.empty hk.2 (SetEq.rfl' _)
        revert hy hn
        generalize waysToI1 k NeedOrd.none HoonSet.empty (kidGut (A.foldl wstep (ned, lok, [], [])).2.2.2 f).1.reverse = X
        generalize waysToI1 k NeedOrd.none HoonSet.empty (kidGut (A.foldl wstep (ned, lok, [], [])).2.2.2 f).2.reverse = Y
        generalize waysToI1 k NeedOrd.none HoonSet.empty (kidGut (B.foldl wstep (ned, lok', [], [])).2.2.2 f').1.reverse = X'
        generalize waysToI1 k NeedOrd.none HoonSet.empty (kidGut (B.foldl wstep (ned, lok', [], [])).2.2.2 f').2.reverse = Y'
        intro hy hn
        cases X <;> cases X' <;> cases Y <;> cases Y' <;> simp_all)
      hS.ord
    rw [Option.map_map, Option.map_map]
    have e1 : ∀ (n : NeedOrd) (l : LS), (i1Keys ∘ fun fk => I1.mk n l fk) =
        (fun fk => I1.mk n (HoonSet.toList l) fk) ∘ i1KeysF := by
      intro n l; funext fk; simp [i1Keys]
    rw [e1, e1, ← Option.map_map, ← Option.map_map, hm, hS.ned, toList_ext hS.lok]

/-! ## The fuel -/

theorem WayEntLen_fold : ∀ (blk : List (WayEnt LS)) (n a : Nat) (rest : List Nat), (∀ x ∈ blk, x.1.length = n) →
    ((blk.map fun e => e.1.length) ++ rest).foldl max (max a n) = rest.foldl max (max a n) := by
  intro blk
  induction blk with
  | nil => intro _ _ _ _; rfl
  | cons x r ih =>
    intro n a rest h
    simp only [List.map_cons, List.cons_append, List.foldl_cons]
    rw [h x (by simp), Nat.max_assoc, Nat.max_self]
    exact ih n a rest (fun y hy => h y (by simp [hy]))

theorem fuel_blk {R : Nat → Nat → Prop} {A B : List (WayEnt LS)} (h : BlkW R A B) :
    ∀ a, (A.map fun e => e.1.length).foldl max a = (B.map fun e => e.1.length).foldl max a := by
  induction h with
  | nil => intro _; rfl
  | cons e blk hne hw _ _ _ ih =>
    intro a
    cases blk with
    | nil => exact absurd rfl hne
    | cons x0 blk' =>
      have hlen : ∀ x ∈ x0 :: blk', x.1.length = e.1.length := fun x hx => (hw x hx).length.symm
      simp only [List.map_cons, List.foldl_cons, List.cons_append, List.map_append]
      rw [hlen x0 (by simp), WayEntLen_fold blk' e.1.length a _ (fun x hx => hlen x (by simp [hx]))]
      exact ih _

theorem waysFuel_blk {R : Nat → Nat → Prop} {A B : List (WayEnt LS)} (h : BlkW R A B) : waysFuel A = waysFuel B := by
  unfold waysFuel
  rw [fuel_blk h 0]

/-! ## The end of the walk -/

/-- The entry of a `laze` as `+laze-to-inter1` reads it. -/
def entS (e : LazeEnt LS) : WayEnt LS := (e.way, e.sure.ned, e.sure.lok)
/-- The entry of a lazy need as `+lazy-to-inter1` reads it. -/
def entL (x : LazyEnt LS) : WayEnt LS := (x.way, needToOrd x.sure.ned, x.sure.lok)

/-- **Related by blocks => `WaySum`.** -/
theorem waySum_of_blocks {R : Nat → Nat → Prop} (hR : Ren1 R) {l : Laze LS} {z : Lazy LS}
    (h1 : l.sure.ned = needToOrd z.sure.ned) (h2 : SetEq l.sure.lok z.sure.lok)
    (h3 : BlkW R (l.ents.map entS) (z.ents.map entL)) : WaySum l z := by
  refine ⟨h1, toList_ext h2, ?_⟩
  show (lazeToI1 l).map i1Keys = (l2i z).map i1Keys
  have e1 : lazeToI1 l = waysToI1 (waysFuel (l.ents.map entS)) l.sure.ned l.sure.lok (l.ents.map entS) := rfl
  have e2 : l2i z = waysToI1 (waysFuel (z.ents.map entL)) (needToOrd z.sure.ned) z.sure.lok (z.ents.map entL) := rfl
  have hf := waysFuel_blk h3
  have := ways_blk hR (waysFuel (l.ents.map entS)) _ _ l.sure.ned l.sure.lok z.sure.lok h3 h2
  rw [e1, e2, this, hf, h1]

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms ways_blk
open Formalization.SkaModel.RunSpec.Drv in
#print axioms waySum_of_blocks

/-! ## The invariant of the walk: the relation by blocks on the entries, under the renamings of one compile -/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw.RawStGenCheck (TM)

/-! ### Axes: `+cap` and `+mas` fix an axis (moved here from `FinShapeDesc.lean`, run thirteen) -/

theorem ax_cap_four {a : Nat} (h : 4 ≤ a) : cap a = cap (a / 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
  rw [cap]

theorem ax_mas_four {a : Nat} (h : 4 ≤ a) : mas a = a % 2 + mas (a / 2) * 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 4 := ⟨a - 4, by omega⟩
  rw [mas]

theorem ax_mas_small {a : Nat} (h : a = 2 ∨ a = 3) : mas a = 1 := by
  rcases h with rfl | rfl <;> simp [mas]

theorem ax_mas_pos : ∀ (a : Nat), 2 ≤ a → 1 ≤ mas a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro h
    by_cases h4 : 4 ≤ a
    · rw [ax_mas_four h4]; have := ih (a / 2) (by omega) (by omega); omega
    · rw [ax_mas_small (by omega)]; omega

theorem ax_mas_ge2 {a : Nat} (h : 4 ≤ a) : 2 ≤ mas a := by
  rw [ax_mas_four h]; have := ax_mas_pos (a / 2) (by omega); omega

theorem ax_cap_23 : ∀ (a : Nat), 2 ≤ a → cap a = 2 ∨ cap a = 3 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro h
    rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | h4
    · simp [cap]
    · simp [cap]
    · rw [ax_cap_four h4]; exact ih (a / 2) (by omega) (by omega)

theorem ax_cap_small {a : Nat} (h : a = 2 ∨ a = 3) : cap a = a := by
  rcases h with rfl | rfl <;> simp [cap]

/-- An axis of two or more is fixed by its `+cap` and its `+mas`. -/
theorem ax_inj : ∀ (a b : Nat), 2 ≤ a → 2 ≤ b → (cap a = 2 ↔ cap b = 2) → mas a = mas b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hc hm
    by_cases h4 : 4 ≤ a
    · by_cases h4' : 4 ≤ b
      · rw [ax_mas_four h4, ax_mas_four h4'] at hm
        rw [ax_cap_four h4, ax_cap_four h4'] at hc
        have e2 : mas (a / 2) = mas (b / 2) := by omega
        have := ih (a / 2) (by omega) (b / 2) (by omega) (by omega) hc e2
        omega
      · have := ax_mas_ge2 h4; rw [ax_mas_small (by omega : b = 2 ∨ b = 3)] at hm; omega
    · by_cases h4' : 4 ≤ b
      · have := ax_mas_ge2 h4'; rw [ax_mas_small (by omega : a = 2 ∨ a = 3)] at hm; omega
      · rw [ax_cap_small (by omega), ax_cap_small (by omega)] at hc
        omega

/-! ### The clauses of the looks that the relation by blocks carries at a soft entry (run thirteen, after the round
of the look order; rows E14, E14Z, E15bZ, E15dZ of the report, sections 68.1 and 70.1) -/

/-- The shape is `%none` at the axis, and cells alone lead there. -/
def NoneAt : NeedOrd → Nat → Prop
  | NeedOrd.none, _ => True
  | NeedOrd.pair p q, a => 2 ≤ a ∧ (if cap a = 2 then NoneAt p (mas a) else NoneAt q (mas a))
  | _, _ => False

theorem noneAt_pair {p q : NeedOrd} {a : Nat} :
    NoneAt (NeedOrd.pair p q) a ↔ 2 ≤ a ∧ (if cap a = 2 then NoneAt p (mas a) else NoneAt q (mas a)) := by
  simp only [NoneAt]

/-- The axis `w` lies strictly under the axis `u`. -/
def Und (u w : Nat) : Prop := ∃ r, 2 ≤ r ∧ w = Hoon.pegF u r

/-- **The clause of the side of `+run-shape`** on the sure part of a soft entry: every look is at an axis not 0
or 1 where the need is `%none`. -/
def LkSs (s : SureO LS) : Prop := ∀ a ∈ HoonSet.toList s.lok, 2 ≤ a ∧ NoneAt s.ned a

/-- **The clause of the side of `+run`** on the sure part of a soft piece: a need or looks, never both. -/
def LkQs (t : Sure LS) : Prop := t.ned = Need.none ∨ HoonSet.toList t.lok = []

/-- **(DC)**: the looks of the piece are closed downward in the looks of its entry: a look of the entry under a
look of the piece is a look of the piece. -/
def LkDs (s : SureO LS) (t : Sure LS) : Prop :=
  ∀ u ∈ HoonSet.toList t.lok, ∀ w ∈ HoonSet.toList s.lok, Und u w → w ∈ HoonSet.toList t.lok

/-- The renamings of ONE compile: `mf` the forks (the `+id` of the yes branch against the block of the yes branch),
`mo` the entries that are not soft (the `+id` against the block), `ms` the soft entries (the identifier put into
`sofs.gen` against the block of the bond of the call, the `o` of the `soft-part` of its labels). -/
structure Rens where
  mf : Nat → Nat → Prop
  mo : Nat → Nat → Prop
  ms : Nat → Nat → Prop

/-- **The relation by blocks on the entries** (rows E8, E8c).  An entry of the `laze` that is not soft stands against
ONE entry of the lazy need that has no soft label, with its sure part; a soft one against a block of consecutive
entries, all soft labels of ONE call, of its way, whose needs are pieces pairwise apart that unite to its need,
and whose looks are its looks.  Since run thirteen the soft block carries THE CLAUSES OF THE LOOKS: `LkSs` of the
entry, `LkQs` of every piece, and (DC) `LkDs` of every piece against the entry: what `+laze-lerf` against `+lerf`
needs (`blkLk_of_blocks`, `FinShapeDesc.lean`), looks under looks allowed. -/
inductive BlkE (sofs : LS) (sofp : TM SoftPart) (ρ : Rens) : List (LazeEnt LS) → List (LazyEnt LS) → Prop
  | nil : BlkE sofs sofp ρ [] []
  | one (e : LazeEnt LS) (x : LazyEnt LS) {r : List (LazeEnt LS)} {rs : List (LazyEnt LS)} :
      sofsHas sofs e.o = false → HoonMap.get sofp x.o = Option.none → ρ.mo e.o x.o → WayR ρ.mf e.way x.way →
      e.sure.ned = needToOrd x.sure.ned → SetEq e.sure.lok x.sure.lok →
      BlkE sofs sofp ρ r rs → BlkE sofs sofp ρ (e :: r) (x :: rs)
  | soft (e : LazeEnt LS) (blk : List (LazyEnt LS)) (c : Nat) {r : List (LazeEnt LS)} {rs : List (LazyEnt LS)} :
      sofsHas sofs e.o = true → blk ≠ [] → ρ.ms e.o c →
      (∀ x ∈ blk, (∃ p, HoonMap.get sofp x.o = some p ∧ p.o = c) ∧ WayR ρ.mf e.way x.way) →
      Pieces (blk.map fun x => needToOrd x.sure.ned) →
      e.sure.ned = blkU (blk.map fun x => needToOrd x.sure.ned) →
      (∀ y, y ∈ HoonSet.toList e.sure.lok ↔ ∃ x ∈ blk, y ∈ HoonSet.toList x.sure.lok) →
      LkSs e.sure → (∀ x ∈ blk, LkQs x.sure ∧ LkDs e.sure x.sure) →
      BlkE sofs sofp ρ r rs → BlkE sofs sofp ρ (e :: r) (blk ++ rs)

/-- **The relation by blocks** of a `laze` of `+run-shape` and a lazy need of `+run`, at one moment of the two
walks (`sofs.gen`, `sofp.gen`) under the renamings of the compile. -/
structure RelB (sofs : LS) (sofp : TM SoftPart) (ρ : Rens) (l : Laze LS) (z : Lazy LS) : Prop where
  ned : l.sure.ned = needToOrd z.sure.ned
  lok : SetEq l.sure.lok z.sure.lok
  ents : BlkE sofs sofp ρ l.ents z.ents

theorem BlkE.toW {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {a : List (LazeEnt LS)} {b : List (LazyEnt LS)}
    (h : BlkE sofs sofp ρ a b) : BlkW ρ.mf (a.map entS) (b.map entL) := by
  induction h with
  | nil => exact BlkW.nil
  | one e x _ _ _ hw hn hl _ ih =>
    have := BlkW.cons (R := ρ.mf) (entS e) [entL x] (by simp)
      (by intro y hy; rw [List.mem_singleton.1 hy]; exact hw)
      (by intro acc; show uniOrd (needToOrd x.sure.ned) acc = uniOrd e.sure.ned acc; rw [hn])
      (by
        intro y
        show y ∈ HoonSet.toList e.sure.lok ↔ _
        rw [hl y]
        constructor
        · intro hy; exact ⟨entL x, by simp, hy⟩
        · rintro ⟨w, hw', hy⟩; rw [List.mem_singleton.1 hw'] at hy; exact hy)
      ih
    exact this
  | soft e blk c _ hne _ hall hp hu hl _ _ _ ih =>
    rw [List.map_append]
    refine BlkW.cons (R := ρ.mf) (entS e) (blk.map entL) (by simpa using hne) ?_ ?_ ?_ ih
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (hall x hx).2
    · intro acc
      have := blk_acts hp acc
      rw [List.foldl_map] at this ⊢
      show _ = uniOrd e.sure.ned acc
      rw [hu]
      exact this
    · intro y
      show y ∈ HoonSet.toList e.sure.lok ↔ _
      rw [hl y]
      constructor
      · rintro ⟨x, hx, hy⟩; exact ⟨entL x, List.mem_map.2 ⟨x, hx, rfl⟩, hy⟩
      · rintro ⟨w, hw', hy⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw'
        exact ⟨x, hx, hy⟩

/-- **The end of the walk**: a `laze` and a lazy need related by blocks, the forks renamed one to one, have one
way-sum. -/
theorem relB_waySum {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} (hR : Ren1 ρ.mf) {l : Laze LS} {z : Lazy LS}
    (h : RelB sofs sofp ρ l z) : WaySum l z :=
  waySum_of_blocks hR h.ned h.lok h.ents.toW

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms relB_waySum

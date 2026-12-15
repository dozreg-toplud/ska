import lemmas.Run.RunCopyNeed

/-! # `+copy-lazy` as a list of merges (track RN1, 2026-12-13)

`+copy-lazy` (Hoon line 6353) merges two lazy needs.  The sure needs are merged by `+copy-need-make-ops` with
the moves in front of the block `o`.  A fork of the first need and the fork of the second need at the same block
(`o.y`) are merged the same way, branch by branch, with the moves in front of the blocks of the branches; the
same for two bonds at one block.  Entries at a block where the other need has none are kept.

1. `get_index`, `seen_eq`, `merge_perm`: what the index and the filter of `+copy-lazy` keep of the entries of the
   second need.
2. `MergeOK`: the two needs can be merged without loss.  `Tri`, `Mer`, `Split`: the merges of one `+copy-lazy`,
   their states, and the requests of the three needs up to order.  `copyLazyL_mer`: **`+copy-lazy` is the list of
   its merges**.
3. `tri_step`, `mer_law`: **the law of a list of merges**: the run of the code with the moves under the merged
   requests is the run of the code without them under the requests of the two needs.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `index` and `seen` -/

/-- `get` on the index: the last entry under the key. -/
theorem get_index {α : Type} (key : α → Nat) (k : Nat) : ∀ (l : List α) (acc : TM α),
    HoonMap.get (l.foldl (fun m e => HoonMap.put m (key e) e) acc) k =
      ((l.filter (fun e => key e == k)).getLast?).or (HoonMap.get acc k)
  | [], _ => rfl
  | a :: l, acc => by
    rw [List.foldl_cons, get_index key k l, HoonMap.get_put, List.filter_cons]
    by_cases h : key a = k
    · rw [if_pos h.symm, if_pos (beq_iff_eq.2 h), List.getLast?_cons]
      cases (l.filter fun e => key e == k).getLast? <;> rfl
    · rw [if_neg (fun e => h e.symm), if_neg (by simpa using h)]

/-- An entry that the index gives is an entry of the list, under the key. -/
theorem index_mem {α : Type} (key : α → Nat) (l : List α) {k : Nat} {m : α}
    (h : HoonMap.get (index (Map := TM) key l) k = some m) : m ∈ l ∧ key m = k := by
  unfold index at h
  rw [get_index, HoonMap.get_empty] at h
  cases hl : (l.filter fun e => key e == k).getLast? with
  | none => rw [hl] at h; cases h
  | some x =>
    rw [hl] at h
    have e : x = m := by simpa using h
    subst e
    have hm := List.mem_filter.1 (List.mem_of_getLast? hl)
    exact ⟨hm.1, by simpa using hm.2⟩

/-- The index gives the entry under a key that one entry has. -/
theorem index_one {α : Type} (key : α → Nat) (l : List α) {k : Nat} {m : α}
    (h : l.filter (fun e => key e == k) = [m]) : HoonMap.get (index (Map := TM) key l) k = some m := by
  unfold index
  rw [get_index, h]; rfl

theorem index_none {α : Type} (key : α → Nat) (l : List α) {k : Nat} (h : ∀ e ∈ l, key e ≠ k) :
    HoonMap.get (index (Map := TM) key l) k = none := by
  unfold index; rw [get_index_none key k l _ h]; exact HoonMap.get_empty _

theorem seen_eq {α : Type} (key : α → Nat) (l : List α) (k : Nat) :
    seen (S := LS) key l k = decide (k ∈ l.map key) := by
  unfold seen
  refine decide_eq_decide.2 ?_
  rw [mem_foldl_put]
  exact ⟨fun h => h.elim id (fun h' => (HoonSet.mem_empty _ h').elim), Or.inl⟩

theorem count_key {α : Type} (key : α → Nat) (l : List α) (k : Nat) :
    (l.map key).count k = (l.filter (fun e => key e == k)).length := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]; rfl

/-- **What `+copy-lazy` keeps of the entries of the second need** `f2`: those under a key of the first need
`f1`, as the index gives them, and those under no key of the first need (the filter); when a key that both needs
hold is held once by each. -/
theorem merge_perm {α : Type} (key : α → Nat) (f2 : List α) : ∀ (f1 : List α),
    (∀ e ∈ f1, ∀ m ∈ f2, key e = key m →
      (f1.map key).count (key e) = 1 ∧ (f2.map key).count (key e) = 1) →
    f2.Perm (f1.filterMap (fun e => HoonMap.get (index (Map := TM) key f2) (key e)) ++
      f2.filter (fun m => !(seen (S := LS) key f1 (key m))))
  | [], _ => by
    have : f2.filter (fun m => !(seen (S := LS) key [] (key m))) = f2 :=
      List.filter_eq_self.2 (fun m _ => by rw [seen_eq]; rfl)
    rw [List.filterMap_nil, List.nil_append, this]
  | a :: f1, H => by
    have ih := merge_perm key f2 f1
    by_cases hk : ∃ m ∈ f2, key m = key a
    · obtain ⟨m0, hm0, hkm⟩ := hk
      obtain ⟨c1, c2⟩ := H a (by simp) m0 hm0 hkm.symm
      have hnot : key a ∉ f1.map key := by
        rw [List.map_cons, List.count_cons_self] at c1
        exact List.count_eq_zero.1 (by omega)
      rw [count_key, List.length_eq_one_iff] at c2
      obtain ⟨m, hm⟩ := c2
      have hmk : key m = key a := by
        have : m ∈ f2.filter (fun e => key e == key a) := by rw [hm]; simp
        simpa using (List.mem_filter.1 this).2
      have ih' := ih (fun e he m' hm' hee => by
        obtain ⟨d1, d2⟩ := H e (by simp [he]) m' hm' hee
        have hne : key a ≠ key e := fun e' => hnot (e' ▸ List.mem_map_of_mem he)
        rw [List.map_cons, List.count_cons_of_ne hne] at d1
        exact ⟨d1, d2⟩)
      rw [List.filterMap_cons_some (f := fun e => HoonMap.get (index (Map := TM) key f2) (key e)) (index_one key f2 hm)]
      have hf : f2.filter (fun m' => !(seen (S := LS) key (a :: f1) (key m'))) =
          (f2.filter (fun m' => !(seen (S := LS) key f1 (key m')))).filter (fun m' => !(key m' == key a)) := by
        rw [List.filter_filter]
        refine List.filter_congr (fun x _ => ?_)
        rw [seen_eq, seen_eq, List.map_cons]
        by_cases hx : key x = key a <;> simp [hx]
      have hL : (f2.filter (fun m' => !(seen (S := LS) key f1 (key m')))).filter (fun e => key e == key a) =
          [m] := by
        rw [List.filter_filter]
        have e : f2.filter (fun x => (key x == key a) && !(seen (S := LS) key f1 (key x))) =
            (f2.filter (fun e => key e == key a)).filter (fun x => !(seen (S := LS) key f1 (key x))) := by
          rw [List.filter_filter]; exact List.filter_congr (fun x _ => Bool.and_comm _ _)
        rw [e, hm]
        have hs : seen (S := LS) key f1 (key m) = false := by rw [seen_eq, hmk]; exact decide_eq_false hnot
        simp [hs]
      have hp := (List.filter_append_perm (fun e => key e == key a)
        (f2.filter (fun m' => !(seen (S := LS) key f1 (key m'))))).symm
      rw [hL] at hp
      rw [hf]
      exact (ih'.trans (List.Perm.append_left _ hp)).trans List.perm_middle
    · have hk' : ∀ m ∈ f2, key m ≠ key a := fun m hm e => hk ⟨m, hm, e⟩
      have ih' := ih (fun e he m' hm' hee => by
        obtain ⟨d1, d2⟩ := H e (by simp [he]) m' hm' hee
        have hne : key a ≠ key e := fun e' => hk' m' hm' (hee.symm.trans e'.symm)
        rw [List.map_cons, List.count_cons_of_ne hne] at d1
        exact ⟨d1, d2⟩)
      rw [List.filterMap_cons_none (f := fun e => HoonMap.get (index (Map := TM) key f2) (key e)) (index_none key f2 hk')]
      have hf : f2.filter (fun m' => !(seen (S := LS) key (a :: f1) (key m'))) =
          f2.filter (fun m' => !(seen (S := LS) key f1 (key m'))) :=
        List.filter_congr (fun x hx => by
          rw [seen_eq, seen_eq, List.map_cons]
          have := hk' x hx
          simp [this])
      rw [hf]; exact ih'

/-! ## 2. `+copy-lazy` as a list of merges -/

/-- **The two needs can be merged without loss** (`+copy-lazy`, Hoon line 6353).  The sure needs meet `PairOK`.
A block that holds a fork of each need holds one fork of each: the index keeps the last entry of the second need
under a key, and an entry of the second need is merged once for every entry of the first need under its key.  The
same for the bonds.  And so on in the forks and the bonds that are merged. -/
inductive MergeOK : Lazy LS → Lazy LS → Prop
  | mk (first second : Lazy LS)
      (pair : PairOK first.sure.ned second.sure.ned)
      (fork : ∀ e ∈ first.fork, ∀ m ∈ second.fork, e.1.1 = m.1.1 →
        (first.fork.map (fun e => e.1.1)).count e.1.1 = 1 ∧ (second.fork.map (fun e => e.1.1)).count e.1.1 = 1)
      (bond : ∀ e ∈ first.bond, ∀ m ∈ second.bond, e.1 = m.1 →
        (first.bond.map (fun e => e.1)).count e.1 = 1 ∧ (second.bond.map (fun e => e.1)).count e.1 = 1)
      (yes : ∀ e ∈ first.fork, ∀ m ∈ second.fork, e.1.1 = m.1.1 → MergeOK e.1.2 m.1.2)
      (no : ∀ e ∈ first.fork, ∀ m ∈ second.fork, e.1.1 = m.1.1 → MergeOK e.2.2 m.2.2)
      (bonds : ∀ e ∈ first.bond, ∀ m ∈ second.bond, e.1 = m.1 → MergeOK e.2 m.2) :
      MergeOK first second

/-- Needs with no fork and no bond at a common block. -/
theorem MergeOK.of_apart {first second : Lazy LS} (pair : PairOK first.sure.ned second.sure.ned)
    (hf : ∀ e ∈ first.fork, ∀ m ∈ second.fork, e.1.1 ≠ m.1.1)
    (hb : ∀ e ∈ first.bond, ∀ m ∈ second.bond, e.1 ≠ m.1) : MergeOK first second :=
  MergeOK.mk first second pair (fun e he m hm h => (hf e he m hm h).elim) (fun e he m hm h => (hb e he m hm h).elim)
    (fun e he m hm h => (hf e he m hm h).elim) (fun e he m hm h => (hf e he m hm h).elim)
    (fun e he m hm h => (hb e he m hm h).elim)

/-- One merge of `+copy-lazy`: at the block `o`, the sure needs `l` and `r` give the need `n` and the ops `K`. -/
structure Tri where
  o : Nat
  l : Sure LS
  r : Sure LS
  n : Need
  K : List Pole

/-- The request of the first need at a merge. -/
def Tri.oldL (v : Noun) (t : Tri) : Req := ⟨t.o, t.l, v⟩
/-- The request of the second need. -/
def Tri.oldR (v : Noun) (t : Tri) : Req := ⟨t.o, t.r, v⟩
/-- The request of the merged need. -/
def Tri.new (v : Noun) (t : Tri) : Req := ⟨t.o, ⟨t.n, HoonSet.uni t.l.lok t.r.lok⟩, v⟩

/-- The states of the merges `T`, one after another: `+copy-need-make-ops`, then the ops in front of the
block. -/
inductive Mer : Gen TM → Gen TM → List Tri → Prop
  | nil (g : Gen TM) : Mer g g []
  | cons {g ga gb g' : Gen TM} {t : Tri} {T : List Tri} (pair : PairOK t.l.ned t.r.ned)
      (need : copyNeed t.l.ned t.r.ned [] g = some ((t.n, t.K), ga)) (ops : addOps t.o t.K ga = some ((), gb))
      (rest : Mer gb g' T) : Mer g g' (t :: T)

theorem Mer.append {g g1 g2 : Gen TM} {T1 T2 : List Tri} (h1 : Mer g g1 T1) (h2 : Mer g1 g2 T2) :
    Mer g g2 (T1 ++ T2) := by
  induction h1 with
  | nil _ => exact h2
  | cons p n o _ ih => exact Mer.cons p n o (ih h2)

/-- The requests `X` of a first need, `Y` of a second and `Z` of the merged one, up to order: each merge of `T`
takes a request of each need and gives one, the other requests stay. -/
def Split (T : List Tri) (X Y Z : List Req) : Prop :=
  ∃ U1 U2, X.Perm (T.map (Tri.oldL (A 0)) ++ U1) ∧ Y.Perm (T.map (Tri.oldR (A 0)) ++ U2) ∧
    Z.Perm (T.map (Tri.new (A 0)) ++ (U1 ++ U2))

theorem Split.nil (X Y : List Req) : Split [] X Y (X ++ Y) := ⟨X, Y, .refl _, .refl _, .refl _⟩

theorem perm_4 {α : Type} (a b c d : List α) : ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left a (List.perm_append_comm_assoc b c d)

theorem Split.append {T T' : List Tri} {X Y Z X' Y' Z' : List Req} (h : Split T X Y Z) (h' : Split T' X' Y' Z') :
    Split (T ++ T') (X ++ X') (Y ++ Y') (Z ++ Z') := by
  obtain ⟨U1, U2, p1, p2, p3⟩ := h
  obtain ⟨V1, V2, q1, q2, q3⟩ := h'
  refine ⟨U1 ++ V1, U2 ++ V2, ?_, ?_, ?_⟩
  · rw [List.map_append]; exact (p1.append q1).trans (perm_4 _ _ _ _)
  · rw [List.map_append]; exact (p2.append q2).trans (perm_4 _ _ _ _)
  · rw [List.map_append]
    exact ((p3.append q3).trans (perm_4 _ _ _ _)).trans (List.Perm.append_left _ (perm_4 U1 U2 V1 V2))

theorem Split.cons (t : Tri) {T : List Tri} {X Y Z : List Req} (h : Split T X Y Z) :
    Split (t :: T) (t.oldL (A 0) :: X) (t.oldR (A 0) :: Y) (t.new (A 0) :: Z) := by
  obtain ⟨U1, U2, p1, p2, p3⟩ := h
  exact ⟨U1, U2, p1.cons _, p2.cons _, p3.cons _⟩

/-- Requests of the second need that no merge takes. -/
theorem Split.keep {T : List Tri} {X Y Z : List Req} (h : Split T X Y Z) (R : List Req) :
    Split T X (Y ++ R) (Z ++ R) := by
  obtain ⟨U1, U2, p1, p2, p3⟩ := h
  refine ⟨U1, U2 ++ R, p1, ?_, ?_⟩
  · have := p2.append_right R
    rwa [List.append_assoc] at this
  · have := p3.append_right R
    rwa [List.append_assoc, List.append_assoc] at this

theorem Split.perm {T : List Tri} {X Y Z X' Y' Z' : List Req} (h : Split T X Y Z) (hx : X'.Perm X)
    (hy : Y'.Perm Y) (hz : Z'.Perm Z) : Split T X' Y' Z' := by
  obtain ⟨U1, U2, p1, p2, p3⟩ := h
  exact ⟨U1, U2, hx.trans p1, hy.trans p2, hz.trans p3⟩

theorem aboutBonds_append (v : Noun) : ∀ (a b : List (Nat × Lazy LS)),
    aboutBonds v (a ++ b) = aboutBonds v a ++ aboutBonds v b
  | [], _ => by simp [aboutBonds]
  | (o, l) :: rest, b => by
    simp only [List.cons_append, aboutBonds, aboutBonds_append v rest b, List.append_assoc]

theorem aboutForks_perm (v : Noun) {f f' : List (ForkE LS)} (h : f.Perm f') :
    (aboutForks v f).Perm (aboutForks v f') := by
  induction h with
  | nil => exact .refl _
  | cons e _ ih =>
    obtain ⟨⟨oy, y⟩, ⟨on, n⟩⟩ := e
    simp only [aboutForks]
    exact List.Perm.append_left _ ih
  | swap a b l =>
    obtain ⟨⟨oy, y⟩, ⟨on, n⟩⟩ := a
    obtain ⟨⟨oy', y'⟩, ⟨on', n'⟩⟩ := b
    simp only [aboutForks]
    exact List.perm_append_comm_assoc _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem aboutBonds_perm (v : Noun) {f f' : List (Nat × Lazy LS)} (h : f.Perm f') :
    (aboutBonds v f).Perm (aboutBonds v f') := by
  induction h with
  | nil => exact .refl _
  | cons e _ ih =>
    obtain ⟨o, l⟩ := e
    simp only [aboutBonds]
    exact List.Perm.append_left _ ih
  | swap a b l =>
    obtain ⟨o, y⟩ := a
    obtain ⟨o', y'⟩ := b
    simp only [aboutBonds]
    exact List.perm_append_comm_assoc _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem pureC_some {α : Type} {a b : α} {g g' : Gen TM} (h : (pure a : CM TM α) g = some (b, g')) :
    a = b ∧ g = g' := by
  have h' : some (a, g) = some (b, g') := h
  simpa using h'

/-- `+copy-lazy` without its short cuts for a need without forks and for a need without bonds. -/
theorem copyLazyL_eq (o : Nat) (s1 : Sure LS) (f1 : List (ForkE LS)) (b1 : List (Nat × Lazy LS))
    (second : Lazy LS) (g : Gen TM) :
    copyLazyL o (mk s1 f1 b1) second g =
      (copyNeed s1.ned second.sure.ned [] >>= fun x => addOps o x.2 >>= fun _ =>
        (mergeForks (index (Map := TM) (fun e : ForkE LS => e.1.1) second.fork) f1 >>= fun mf =>
          pure (mf ++ second.fork.filter fun e => !(seen (S := LS) (fun e : ForkE LS => e.1.1) f1 e.1.1))) >>=
        fun fork =>
        (mergeBonds (index (Map := TM) (fun e : Nat × Lazy LS => e.1) second.bond) b1 >>= fun mb =>
          pure (mb ++ second.bond.filter fun e => !(seen (S := LS) (fun e : Nat × Lazy LS => e.1) b1 e.1))) >>=
        fun bond => pure (mk ⟨x.1, HoonSet.uni s1.lok second.sure.lok⟩ fork bond) : CM TM (Lazy LS)) g := by
  unfold copyLazyL
  generalize second.fork = f2
  generalize second.bond = b2
  have hF : (if f2.isEmpty = true then pure f1 else if f1.isEmpty = true then pure f2 else do
      let merged ← mergeForks (index (Map := TM) (fun e : ForkE LS => e.1.1) f2) f1
      pure (merged ++ f2.filter fun e => !(seen (S := LS) (fun e : ForkE LS => e.1.1) f1 e.1.1)) :
        CM TM (List (ForkE LS))) =
      (mergeForks (index (Map := TM) (fun e : ForkE LS => e.1.1) f2) f1 >>= fun mf =>
        pure (mf ++ f2.filter fun e => !(seen (S := LS) (fun e : ForkE LS => e.1.1) f1 e.1.1))) := by
    funext g'
    cases f2 with
    | nil =>
      have hm := mergeForks_none (index (Map := TM) (fun e : ForkE LS => e.1.1) []) f1 g'
        (fun e _ => index_none _ _ (fun e' he' => by cases he'))
      simp [bind, StateT.bind, pure, StateT.pure, hm]
    | cons c f2' =>
      cases f1 with
      | nil =>
        have hs : (c :: f2').filter (fun e => !(seen (S := LS) (fun e : ForkE LS => e.1.1) [] e.1.1)) = c :: f2' :=
          List.filter_eq_self.2 (fun m _ => by rw [seen_eq]; rfl)
        simp [bind, StateT.bind, pure, StateT.pure, mergeForks, hs]
      | cons a f1' => simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
  have hB : (if b2.isEmpty = true then pure b1 else if b1.isEmpty = true then pure b2 else do
      let merged ← mergeBonds (index (Map := TM) (fun e : Nat × Lazy LS => e.1) b2) b1
      pure (merged ++ b2.filter fun e => !(seen (S := LS) (fun e : Nat × Lazy LS => e.1) b1 e.1)) :
        CM TM (List (Nat × Lazy LS))) =
      (mergeBonds (index (Map := TM) (fun e : Nat × Lazy LS => e.1) b2) b1 >>= fun mb =>
        pure (mb ++ b2.filter fun e => !(seen (S := LS) (fun e : Nat × Lazy LS => e.1) b1 e.1))) := by
    funext g'
    cases b2 with
    | nil =>
      have hm := mergeBonds_none (index (Map := TM) (fun e : Nat × Lazy LS => e.1) []) b1 g'
        (fun e _ => index_none _ _ (fun e' he' => by cases he'))
      simp [bind, StateT.bind, pure, StateT.pure, hm]
    | cons c b2' =>
      cases b1 with
      | nil =>
        have hs : (c :: b2').filter (fun e => !(seen (S := LS) (fun e : Nat × Lazy LS => e.1) [] e.1)) =
            c :: b2' :=
          List.filter_eq_self.2 (fun m _ => by rw [seen_eq]; rfl)
        simp [bind, StateT.bind, pure, StateT.pure, mergeBonds, hs]
      | cons a b1' => simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
  rw [hF, hB]

mutual
/-- **`+copy-lazy` is the list of its merges**: the merge of the sure needs at the block `o`, then the merges
`T` at the blocks of the entries that both needs have. -/
theorem copyLazyL_mer : ∀ (first second : Lazy LS) (o : Nat) (g g' : Gen TM) (out : Lazy LS),
    copyLazyL o first second g = some (out, g') → MergeOK first second →
    ∃ n K T, out.sure = ⟨n, HoonSet.uni first.sure.lok second.sure.lok⟩ ∧
      Mer g g' (⟨o, first.sure, second.sure, n, K⟩ :: T) ∧
      Split T (entries (A 0) first) (entries (A 0) second) (entries (A 0) out)
  | mk s1 f1 b1, second, o, g, g', out, h, M => by
    rw [copyLazyL_eq] at h
    obtain ⟨⟨n, K⟩, ga, hcn, h⟩ := bindC_some h
    obtain ⟨u, gb, hao, h⟩ := bindC_some h
    obtain ⟨fork, gc, hF, h⟩ := bindC_some h
    obtain ⟨bond, gd, hB, h⟩ := bindC_some h
    obtain ⟨mf, gc', hmf, hF2⟩ := bindC_some hF
    obtain ⟨mb, gd', hmb, hB2⟩ := bindC_some hB
    obtain ⟨rfl, rfl⟩ := pureC_some hF2
    obtain ⟨rfl, rfl⟩ := pureC_some hB2
    obtain ⟨rfl, rfl⟩ := pureC_some h
    cases M with
    | mk _ _ pair cf cb my mn mbd =>
    obtain ⟨TF, MF, SF⟩ := mergeForks_mer (index (Map := TM) (fun e : ForkE LS => e.1.1) second.fork) f1 gb gc'
      mf hmf (fun k m hk => (index_mem _ _ hk).2)
      (fun e he m hm => by
        obtain ⟨hm2, hk⟩ := index_mem _ _ hm
        exact ⟨my e he m hm2 hk.symm, mn e he m hm2 hk.symm⟩)
    obtain ⟨TB, MB, SB⟩ := mergeBonds_mer (index (Map := TM) (fun e : Nat × Lazy LS => e.1) second.bond) b1 gc'
      gd' mb hmb (fun k m hk => (index_mem _ _ hk).2)
      (fun e he m hm => by
        obtain ⟨hm2, hk⟩ := index_mem _ _ hm
        exact mbd e he m hm2 hk.symm)
    refine ⟨n, K, TF ++ TB, rfl, Mer.cons pair hcn hao (MF.append MB), ?_⟩
    have pF := aboutForks_perm (A 0) (merge_perm (fun e : ForkE LS => e.1.1) second.fork f1 cf)
    have pB := aboutBonds_perm (A 0) (merge_perm (fun e : Nat × Lazy LS => e.1) second.bond b1 cb)
    rw [aboutForks_append] at pF
    rw [aboutBonds_append] at pB
    have S := (SF.keep (aboutForks (A 0)
        (second.fork.filter fun e => !(seen (S := LS) (fun e : ForkE LS => e.1.1) f1 e.1.1)))).append
      (SB.keep (aboutBonds (A 0)
        (second.bond.filter fun e => !(seen (S := LS) (fun e : Nat × Lazy LS => e.1) b1 e.1))))
    refine S.perm (.refl _) (pF.append pB) ?_
    show (aboutForks (A 0) (mf ++ _) ++ aboutBonds (A 0) (mb ++ _)).Perm _
    rw [aboutForks_append, aboutBonds_append]

/-- The `spin` over the forks of the first need. -/
theorem mergeForks_mer (idx : TM (ForkE LS)) : ∀ (f1 : List (ForkE LS)) (g g' : Gen TM) (out : List (ForkE LS)),
    mergeForks idx f1 g = some (out, g') → (∀ k m, HoonMap.get idx k = some m → m.1.1 = k) →
    (∀ e ∈ f1, ∀ m, HoonMap.get idx e.1.1 = some m → MergeOK e.1.2 m.1.2 ∧ MergeOK e.2.2 m.2.2) →
    ∃ T, Mer g g' T ∧ Split T (aboutForks (A 0) f1)
      (aboutForks (A 0) (f1.filterMap fun e => HoonMap.get idx e.1.1)) (aboutForks (A 0) out)
  | [], g, g', out, h, _, _ => by
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨[], Mer.nil _, Split.nil [] []⟩
  | ((oy, y), (on, n)) :: rest, g, g', out, h, hidx, H => by
    unfold mergeForks at h
    obtain ⟨e, g1, he, h⟩ := bindC_some h
    obtain ⟨r, g2, hr, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    obtain ⟨TR, MR, SR⟩ := mergeForks_mer idx rest g1 g2 r hr hidx
      (fun e he => H e (List.mem_cons_of_mem _ he))
    cases hi : HoonMap.get idx oy with
    | none =>
      rw [hi] at he
      obtain ⟨rfl, rfl⟩ := pureC_some he
      refine ⟨TR, MR, ?_⟩
      rw [List.filterMap_cons_none (f := fun e : ForkE LS => HoonMap.get idx e.1.1) hi]
      have S := (Split.nil (about (A 0) oy y ++ about (A 0) on n) []).append SR
      simpa [aboutForks] using S
    | some m =>
      obtain ⟨⟨moy, my⟩, ⟨mon, mn⟩⟩ := m
      rw [hi] at he
      have hk : moy = oy := hidx oy _ hi
      subst hk
      by_cases hon : on = mon
      · subst hon
        simp only [if_true] at he
        obtain ⟨y', ga, hy, he⟩ := bindC_some he
        obtain ⟨n', gb, hn, he⟩ := bindC_some he
        obtain ⟨rfl, rfl⟩ := pureC_some he
        obtain ⟨M1, M2⟩ := H ((moy, y), (on, n)) (by simp) _ hi
        obtain ⟨ny, Ky, Ty, ey, My, Sy⟩ := copyLazyL_mer y my moy g ga y' hy M1
        obtain ⟨nn, Kn, Tn, en, Mn, Sn⟩ := copyLazyL_mer n mn on ga gb n' hn M2
        refine ⟨(_ :: Ty) ++ ((_ :: Tn) ++ TR), My.append (Mn.append MR), ?_⟩
        rw [List.filterMap_cons_some (f := fun e : ForkE LS => HoonMap.get idx e.1.1) hi]
        have S := (Sy.cons ⟨moy, y.sure, my.sure, ny, Ky⟩).append
          ((Sn.cons ⟨on, n.sure, mn.sure, nn, Kn⟩).append SR)
        simp only [aboutForks, about_eq, ey, en]
        simpa [Tri.oldL, Tri.oldR, Tri.new] using S
      · simp only [if_neg hon] at he
        cases he

/-- The `spin` over the bonds of the first need. -/
theorem mergeBonds_mer (idx : TM (Nat × Lazy LS)) : ∀ (b1 : List (Nat × Lazy LS)) (g g' : Gen TM)
    (out : List (Nat × Lazy LS)),
    mergeBonds idx b1 g = some (out, g') → (∀ k m, HoonMap.get idx k = some m → m.1 = k) →
    (∀ e ∈ b1, ∀ m, HoonMap.get idx e.1 = some m → MergeOK e.2 m.2) →
    ∃ T, Mer g g' T ∧ Split T (aboutBonds (A 0) b1)
      (aboutBonds (A 0) (b1.filterMap fun e => HoonMap.get idx e.1)) (aboutBonds (A 0) out)
  | [], g, g', out, h, _, _ => by
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨[], Mer.nil _, Split.nil [] []⟩
  | (ob, l) :: rest, g, g', out, h, hidx, H => by
    unfold mergeBonds at h
    obtain ⟨e, g1, he, h⟩ := bindC_some h
    obtain ⟨r, g2, hr, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    obtain ⟨TR, MR, SR⟩ := mergeBonds_mer idx rest g1 g2 r hr hidx
      (fun e he => H e (List.mem_cons_of_mem _ he))
    cases hi : HoonMap.get idx ob with
    | none =>
      rw [hi] at he
      obtain ⟨rfl, rfl⟩ := pureC_some he
      refine ⟨TR, MR, ?_⟩
      rw [List.filterMap_cons_none (f := fun e : Nat × Lazy LS => HoonMap.get idx e.1) hi]
      have S := (Split.nil (about (A 0) ob l) []).append SR
      simpa [aboutBonds] using S
    | some m =>
      obtain ⟨mo, ml⟩ := m
      rw [hi] at he
      have hk : mo = ob := hidx ob _ hi
      subst hk
      obtain ⟨l', ga, hl, he⟩ := bindC_some he
      obtain ⟨rfl, rfl⟩ := pureC_some he
      obtain ⟨nl, Kl, Tl, el, Ml, Sl⟩ := copyLazyL_mer l ml mo g ga l' hl (H (mo, l) (by simp) _ hi)
      refine ⟨(_ :: Tl) ++ TR, Ml.append MR, ?_⟩
      rw [List.filterMap_cons_some (f := fun e : Nat × Lazy LS => HoonMap.get idx e.1) hi]
      have S := (Sl.cons ⟨mo, l.sure, ml.sure, nl, Kl⟩).append SR
      simp only [aboutBonds, about_eq, el]
      simpa [Tri.oldL, Tri.oldR, Tri.new] using S
end

/-! ## 3. The law of a list of merges -/

/-- The registers of the two needs of a merge. -/
def Tri.regs (t : Tri) : List Nat := flattenNeed t.l.ned ++ flattenNeed t.r.ned

/-- The requests of the two needs at the merges. -/
def triOld (v : Noun) (T : List Tri) : List Req := T.flatMap fun t => [t.oldL v, t.oldR v]

/-- The ops that the merges `T` put in front of the block `x`: a later merge puts its ops in front. -/
def triK : List Tri → Nat → List Pole
  | [], _ => []
  | t :: T, x => triK T x ++ at1 t.o t.K x

theorem triK_nil_of {T : List Tri} {x : Nat} (h : ∀ t ∈ T, t.o ≠ x) : triK T x = [] := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    show triK T x ++ at1 t.o t.K x = []
    rw [ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      show at1 t.o t.K x = [] from if_neg (fun e => h t (by simp) e.symm)]
    rfl

set_option maxHeartbeats 800000 in
/-- **One merge**: `+copy-need-make-ops` of the two needs and the ops in front of the block `o`.  The run of the
state after, with the request of the merged need, is the run of the state before with the requests of the two
needs; the other requests (`A`, `C` and those of the other frames) name other registers. -/
theorem tri_step {s : GenSf TM} {ga gb : Gen TM} {t : Tri} (hok : StOK s)
    (pair : PairOK t.l.ned t.r.ned)
    (need : copyNeed t.l.ned t.r.ned [] s.g = some ((t.n, t.K), ga)) (ops : addOps t.o t.K ga = some ((), gb))
    (hnd : t.regs.Nodup) (hlt : ∀ x ∈ t.regs, x < s.g.re)
    (hnc : ∀ x ∈ t.regs, HoonMap.get s.g.cond x = none) :
    CopyOut s.g ga t.l.ned t.r.ned t.n t.K ∧ ga.re ≤ gb.re ∧ Prep (at1 t.o t.K) s.g gb ∧ StOK ⟨gb, s.soft, s.sofp⟩ ∧
    (∀ x, HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, at1 t.o t.K x ++ b.body, b.fin⟩) ∧
    ∀ {σ : Type} (w : World σ) (o : Nat) (v : Noun) (L1 L2 : List Req), softFree s = true →
      (∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ t.regs) →
      Run w ⟨gb, s.soft, s.sofp⟩ (jmp0 o) (L1 ++ t.new v :: L2) = Run w s (jmp0 o) (L1 ++ t.oldL v :: t.oldR v :: L2) := by
  obtain ⟨o, l, r, n, K0⟩ := t
  have hnd' : (flattenNeed l.ned ++ flattenNeed r.ned).Nodup := hnd
  have hlt' : ∀ x ∈ flattenNeed l.ned ++ flattenNeed r.ned, x < s.g.re := hlt
  have need' : copyNeed l.ned r.ned [] s.g = some ((n, K0), ga) := need
  have ops' : addOps o K0 ga = some ((), gb) := ops
  obtain ⟨K, hK, CO⟩ := copyNeed_sem _ _ [] _ ga n K0 need' pair hnd' hlt'
  rw [List.append_nil] at hK
  subst hK
  have hdg : ga.drop = false := by rw [CO.rest]; exact hok.nodrop
  have P1 : Prep (fun _ => []) s.g ga := by rw [CO.rest]; exact Prep.re _ _ CO.re_le
  have P2 := prep_addOps ga gb o K0 hdg ops'
  have P : Prep (at1 o K0) s.g gb := (P1.trans P2).of_eq (fun x => List.append_nil _)
  have hcK : ∀ x, ∀ p ∈ at1 o K0 x, ∀ y ∈ Opt.poleRegs p, y ∈ flattenNeed l.ned ∨
      y ∈ flattenNeed r.ned ∨ (s.g.re ≤ y ∧ y < ga.re) := fun x p hp y hy => by
    unfold at1 at hp
    by_cases hx : x = o
    · rw [if_pos hx] at hp; exact CO.kregs p hp y hy
    · rw [if_neg hx] at hp; cases hp
  have hunp := unpM_prep P (fun x p hp y hy => by
    rcases hcK x p hp y hy with h | h | h
    · exact hnc y (List.mem_append_left _ h)
    · exact hnc y (List.mem_append_right _ h)
    · exact cond_none_of_ge hok h.1)
  have hre2 := P2.re_le
  have hre1 := CO.re_le
  have hok' : StOK ⟨gb, s.soft, s.sofp⟩ := StOK_prep hok P (fun x p hp y hy => by
    rcases hcK x p hp y hy with h | h | h
    · have := hlt' y (List.mem_append_left _ h); omega
    · have := hlt' y (List.mem_append_right _ h); omega
    · omega)
  refine ⟨CO, hre2, P, hok', hunp, ?_⟩
  intro σ w o0 v L1 L2 hsf hb hctx
  have hA : ∀ q ∈ L1, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ flattenNeed l.ned ∧
      x ∉ flattenNeed r.ned := fun q hq x hx => by
    obtain ⟨h1, h2⟩ := hctx q (by simp [hq]) x hx
    exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
  have e1 : ReqEq (L1 ++ (⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩ : Req) :: L2)
      ((⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩ : Req) :: (L1 ++ L2)) :=
    ReqEq.swap3 (A := L1) (B := [⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩]) L2 (fun q hq e he x hx hx' => by
      simp only [List.mem_singleton] at he
      subst he
      obtain ⟨h1, h2, h3⟩ := hA q hq x hx
      rcases CO.regs x hx' with h | h | h
      · exact h2 h
      · exact h3 h
      · omega)
  have e2 : ReqEq (L1 ++ (⟨o, l, v⟩ : Req) :: ⟨o, r, v⟩ :: L2) ((⟨o, l, v⟩ : Req) :: ⟨o, r, v⟩ :: (L1 ++ L2)) :=
    ReqEq.swap3 (A := L1) (B := [⟨o, l, v⟩, ⟨o, r, v⟩]) L2 (fun q hq e he x hx hx' => by
      obtain ⟨h1, h2, h3⟩ := hA q hq x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact h2 hx'
      · exact h3 hx')
  show Run w ⟨gb, s.soft, s.sofp⟩ (jmp0 o0) (L1 ++ (⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩ : Req) :: L2) =
    Run w s (jmp0 o0) (L1 ++ (⟨o, l, v⟩ : Req) :: ⟨o, r, v⟩ :: L2)
  rw [Run_reqEq (s := ⟨gb, s.soft, s.sofp⟩) hsf w _ e1, Run_reqEq hsf w _ e2]
  have claim : ∀ x (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' →
      EntryRel w.O (A 0) s.g.re (fun _ => True) (at1 o K0 x) st tr
        (fills a ((((⟨o, l, v⟩ : Req) :: ⟨o, r, v⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x))) a'
        ((((⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x)) := by
    intro x st tr a a' hAg
    by_cases hx : x = o
    · subst hx
      rw [show at1 x K0 x = K0 from if_pos rfl]
      have f1 : (((⟨x, l, v⟩ : Req) :: ⟨x, r, v⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x) =
          ⟨x, l, v⟩ :: ⟨x, r, v⟩ :: ((L1 ++ L2) ++ w.frames).filter (·.o == x) :=
        (filter_cons_eq (⟨x, l, v⟩ : Req) _).trans (congrArg _ (filter_cons_eq (⟨x, r, v⟩ : Req) _))
      have f2 : (((⟨x, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x) =
          ⟨x, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩ :: ((L1 ++ L2) ++ w.frames).filter (·.o == x) :=
        filter_cons_eq (⟨x, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩ : Req) _
      rw [f1, f2]
      exact copy_entry CO hnd' hlt' l.lok r.lok v x _ (fun q hq y hy => by
        obtain ⟨h1, h2⟩ := hctx q (List.mem_filter.1 hq).1 y hy
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩)
        w.O (A 0) st tr a a' hAg
    · rw [show at1 o K0 x = [] from if_neg hx]
      have f1 : (((⟨o, l, v⟩ : Req) :: ⟨o, r, v⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x) =
          ((L1 ++ L2) ++ w.frames).filter (·.o == x) :=
        (filter_cons_ne (q := (⟨o, l, v⟩ : Req)) (Ne.symm hx)).trans
          (filter_cons_ne (q := (⟨o, r, v⟩ : Req)) (Ne.symm hx))
      have f2 : (((⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x) =
          ((L1 ++ L2) ++ w.frames).filter (·.o == x) :=
        filter_cons_ne (q := (⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v⟩ : Req)) (Ne.symm hx)
      rw [f1, f2]
      exact entryRel_same w.O (A 0) st tr rfl hAg
  exact Run_prep (s := s) (s' := ⟨gb, s.soft, s.sofp⟩) hsf hsf hok (Stable.true _) (at1 o K0) hunp o0 hb w _ _
    (fun x _ st tr a a' hAg _ => claim x st tr a a' hAg)
    (claim o0 w.st w.trace w.store w.store (Agree.refl _ _))

set_option maxHeartbeats 800000 in
/-- **The law of a list of merges.**  The state after is well formed, with the ops of the merges in front of
their blocks.  The merged needs name registers of the needs they merge or new ones, none twice.  The run of the
state after under the requests of the merged needs is the run of the state before under the requests of the
needs that were merged; the other requests (`A`, `C` and those of the other frames) name other registers. -/
theorem mer_law : ∀ (T : List Tri) {s : GenSf TM} {g' : Gen TM}, Mer s.g g' T → StOK s →
    (T.flatMap Tri.regs).Nodup → (∀ x ∈ T.flatMap Tri.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Tri.regs, HoonMap.get s.g.cond x = none) →
    StOK ⟨g', s.soft, s.sofp⟩ ∧ Prep (triK T) s.g g' ∧
    (∀ x, HoonMap.get (unpM g') x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, triK T x ++ b.body, b.fin⟩) ∧
    (T.flatMap fun t => flattenNeed t.n).Nodup ∧
    (∀ t ∈ T, ∀ x ∈ flattenNeed t.n, x < g'.re ∧ (s.g.re ≤ x ∨ x ∈ t.regs)) ∧
    (∀ t ∈ T, ∀ p ∈ t.K, ∀ x ∈ Opt.poleRegs p, x < g'.re ∧ (s.g.re ≤ x ∨ x ∈ t.regs)) ∧
    (∀ t ∈ T, ∀ x ∈ t.regs, x ∈ flattenNeed t.n ∨ x ∈ t.K.filterMap Opt.aliasDst) ∧
    ∀ {σ : Type} (w : World σ) (o : Nat) (v : Noun) (L1 L2 : List Req), softFree s = true →
      (∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ T.flatMap Tri.regs) →
      Run w ⟨g', s.soft, s.sofp⟩ (jmp0 o) (L1 ++ (T.map (Tri.new v) ++ L2)) =
        Run w s (jmp0 o) (L1 ++ (triOld v T ++ L2))
  | [], s, g', M, hok, _, _, _ => by
    cases M
    refine ⟨hok, (Prep.refl s.g).of_eq (fun _ => rfl), fun x => ?_, List.nodup_nil, (fun t ht => by cases ht),
      (fun t ht => by cases ht), (fun t ht => by cases ht), fun w o v L1 L2 _ _ _ => rfl⟩
    cases HoonMap.get (unpM s.g) x <;> rfl
  | t :: T, s, g', M, hok, hnd, hlt, hnc => by
    cases M with
    | @cons _ ga gb _ _ _ pair need ops rest =>
    have hnd' : (t.regs ++ T.flatMap Tri.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx => hlt x (by simp [hx])
    have hlt2 : ∀ x ∈ T.flatMap Tri.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    obtain ⟨CO, hre2, P, hok1, hunp1, hrun1⟩ := tri_step hok pair need ops nd1 hlt1
      (fun x hx => hnc x (by simp [hx]))
    have hre1 := CO.re_le
    have hcd : gb.cond = s.g.cond := by
      have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
    obtain ⟨hok', P', hunp', nN, rN, rK, cov, hrun⟩ := mer_law T (s := ⟨gb, s.soft, s.sofp⟩) rest hok1 nd2
      (fun x hx => by have := hlt2 x hx; show x < gb.re; omega)
      (fun x hx => by
        show HoonMap.get gb.cond x = none
        rw [hcd]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
    have hre3 : gb.re ≤ g'.re := P'.re_le
    have hreg1 : ∀ x ∈ flattenNeed t.n, (x ∈ t.regs ∧ x < s.g.re) ∨ (s.g.re ≤ x ∧ x < ga.re) := fun x hx => by
      rcases CO.regs x hx with h | h | h
      · exact Or.inl ⟨List.mem_append_left _ h, hlt1 x (List.mem_append_left _ h)⟩
      · exact Or.inl ⟨List.mem_append_right _ h, hlt1 x (List.mem_append_right _ h)⟩
      · exact Or.inr h
    refine ⟨hok', (P.trans P').of_eq (fun _ => rfl), fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hunp' x, hunp1 x]
      cases HoonMap.get (unpM s.g) x with
      | none => rfl
      | some b =>
        show some (⟨b.par, triK T x ++ (at1 t.o t.K x ++ b.body), b.fin⟩ : Blob) =
          some ⟨b.par, (triK T x ++ at1 t.o t.K x) ++ b.body, b.fin⟩
        rw [List.append_assoc]
    · show (flattenNeed t.n ++ T.flatMap fun t => flattenNeed t.n).Nodup
      refine List.nodup_append.2 ⟨CO.nodup, nN, fun x hx y hy e => ?_⟩
      subst e
      obtain ⟨t', ht', hy'⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, h2⟩ := rN t' ht' x hy'
      rcases hreg1 x hx with ⟨h, h'⟩ | h
      · rcases h2 with h2 | h2
        · have : gb.re ≤ x := h2
          omega
        · exact nd3 x h x (List.mem_flatMap.2 ⟨t', ht', h2⟩) rfl
      · rcases h2 with h2 | h2
        · have : gb.re ≤ x := h2
          omega
        · have := hlt2 x (List.mem_flatMap.2 ⟨t', ht', h2⟩); omega
    · intro t' ht' x hx
      rcases List.mem_cons.1 ht' with rfl | ht'
      · rcases hreg1 x hx with ⟨h, h'⟩ | h
        · exact ⟨by omega, Or.inr h⟩
        · exact ⟨by omega, Or.inl h.1⟩
      · obtain ⟨h1, h2⟩ := rN t' ht' x hx
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · have : gb.re ≤ x := h2
          exact Or.inl (by omega)
        · exact Or.inr h2
    · intro t' ht' p hp x hx
      rcases List.mem_cons.1 ht' with rfl | ht'
      · rcases CO.kregs p hp x hx with h | h | h
        · have := hlt1 x (List.mem_append_left _ h)
          exact ⟨by omega, Or.inr (List.mem_append_left _ h)⟩
        · have := hlt1 x (List.mem_append_right _ h)
          exact ⟨by omega, Or.inr (List.mem_append_right _ h)⟩
        · exact ⟨by omega, Or.inl h.1⟩
      · obtain ⟨h1, h2⟩ := rK t' ht' p hp x hx
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · have : gb.re ≤ x := h2
          exact Or.inl (by omega)
        · exact Or.inr h2
    · intro t' ht' x hx
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact CO.cov x (List.mem_append.1 hx)
      · exact cov t' ht' x hx
    · intro σ w o v L1 L2 hsf hb hctx
      obtain ⟨b, hb1, hb2⟩ := hb
      have hctx1 : ∀ q ∈ L1 ++ L2 ++ w.frames, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ t.regs ∧
          x ∉ T.flatMap Tri.regs := fun q hq x hx => by
        obtain ⟨h1, h2⟩ := hctx q hq x hx
        rw [List.flatMap_cons] at h2
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
      have r2 := hrun w o v (L1 ++ [t.new v]) L2 hsf
        ⟨⟨b.par, at1 t.o t.K o ++ b.body, b.fin⟩, by rw [hunp1 o, hb1]; rfl, hb2⟩
        (fun q hq x hx => by
          show x < gb.re ∧ _
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with ((hq | hq) | hq) | hq
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) x hx
            exact ⟨by omega, h3⟩
          · subst hq
            rcases hreg1 x hx with ⟨h, h'⟩ | h
            · exact ⟨by omega, fun h2 => nd3 x h x h2 rfl⟩
            · exact ⟨by omega, fun h2 => by have := hlt2 x h2; omega⟩
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) x hx
            exact ⟨by omega, h3⟩
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) x hx
            exact ⟨by omega, h3⟩)
      have r1 := hrun1 w o v L1 (triOld v T ++ L2) hsf ⟨b, hb1, hb2⟩
        (fun q hq x hx => by
          simp only [List.mem_append] at hq
          rcases hq with (hq | hq | hq) | hq
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) x hx
            exact ⟨h1, h2⟩
          · obtain ⟨t', ht', hq'⟩ := List.mem_flatMap.1 hq
            have hxT : x ∈ T.flatMap Tri.regs := by
              refine List.mem_flatMap.2 ⟨t', ht', ?_⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq'
              rcases hq' with rfl | rfl
              · exact List.mem_append_left _ hx
              · exact List.mem_append_right _ hx
            exact ⟨hlt2 x hxT, fun h => nd3 x h x hxT rfl⟩
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) x hx
            exact ⟨h1, h2⟩
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) x hx
            exact ⟨h1, h2⟩)
      have e1 : L1 ++ (List.map (Tri.new v) (t :: T) ++ L2) = (L1 ++ [t.new v]) ++ (T.map (Tri.new v) ++ L2) := by
        simp
      have e2 : (L1 ++ [t.new v]) ++ (triOld v T ++ L2) = L1 ++ t.new v :: (triOld v T ++ L2) := by simp
      have e3 : L1 ++ (triOld v (t :: T) ++ L2) = L1 ++ t.oldL v :: t.oldR v :: (triOld v T ++ L2) := by
        simp [triOld]
      rw [e1, r2, e2, r1, e3]

/-! ## 4. The requests of the merges -/

theorem mem_triK {T : List Tri} {x : Nat} {p : Pole} : p ∈ triK T x ↔ ∃ t ∈ T, t.o = x ∧ p ∈ t.K := by
  induction T with
  | nil => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | cons t T ih =>
    show p ∈ triK T x ++ at1 t.o t.K x ↔ _
    rw [List.mem_append, ih]
    constructor
    · rintro (⟨t', ht', h⟩ | h)
      · exact ⟨t', List.mem_cons_of_mem _ ht', h⟩
      · unfold at1 at h
        by_cases hx : x = t.o
        · rw [if_pos hx] at h; exact ⟨t, by simp, hx.symm, h⟩
        · rw [if_neg hx] at h; cases h
    · rintro ⟨t', ht', hx, hp⟩
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact Or.inr (by unfold at1; rw [if_pos hx.symm]; exact hp)
      · exact Or.inl ⟨t', ht', hx, hp⟩

theorem triOld_perm (v : Noun) : ∀ (T : List Tri), (T.map (Tri.oldL v) ++ T.map (Tri.oldR v)).Perm (triOld v T)
  | [] => .refl _
  | t :: T => by
    show (t.oldL v :: (T.map (Tri.oldL v) ++ t.oldR v :: T.map (Tri.oldR v))).Perm
      (t.oldL v :: t.oldR v :: triOld v T)
    exact (List.perm_middle.trans ((triOld_perm v T).cons _)).cons _

/-- The requests of the two needs together, and those of the merged need: the merges and the requests `U` that
stay. -/
theorem Split.both {T : List Tri} {X Y Z : List Req} (h : Split T X Y Z) :
    ∃ U, (X ++ Y).Perm (triOld (A 0) T ++ U) ∧ Z.Perm (T.map (Tri.new (A 0)) ++ U) ∧ (∀ q ∈ U, q ∈ X ∨ q ∈ Y) ∧
      (∀ t ∈ T, t.oldL (A 0) ∈ X ∧ t.oldR (A 0) ∈ Y) := by
  obtain ⟨U1, U2, p1, p2, p3⟩ := h
  refine ⟨U1 ++ U2, ((p1.append p2).trans (perm_4 _ _ _ _)).trans ((triOld_perm (A 0) T).append_right _), p3,
    fun q hq => ?_, fun t ht => ⟨p1.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem ht)),
      p2.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem ht))⟩⟩
  rcases List.mem_append.1 hq with hq | hq
  · exact Or.inl (p1.mem_iff.2 (List.mem_append_right _ hq))
  · exact Or.inr (p2.mem_iff.2 (List.mem_append_right _ hq))

theorem triOld_reV (v : Noun) (T : List Tri) : (triOld (A 0) T).map (reV v) = triOld v T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    show (t.oldL (A 0) :: t.oldR (A 0) :: triOld (A 0) T).map (reV v) = t.oldL v :: t.oldR v :: triOld v T
    rw [List.map_cons, List.map_cons, ih]; rfl

theorem triNew_reV (v : Noun) (T : List Tri) : (T.map (Tri.new (A 0))).map (reV v) = T.map (Tri.new v) := by
  rw [List.map_map]; rfl

theorem regsOf_triOld (v : Noun) (T : List Tri) : regsOf (triOld v T) = T.flatMap Tri.regs := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    show flattenNeed t.l.ned ++ (flattenNeed t.r.ned ++ regsOf (triOld v T)) = t.regs ++ T.flatMap Tri.regs
    rw [ih, ← List.append_assoc]; rfl

theorem regsOf_triNew (v : Noun) (T : List Tri) : regsOf (T.map (Tri.new v)) = T.flatMap fun t => flattenNeed t.n := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    show flattenNeed t.n ++ regsOf (T.map (Tri.new v)) = flattenNeed t.n ++ T.flatMap fun t => flattenNeed t.n
    rw [ih]

theorem regsOf_reV (v : Noun) (L : List Req) : regsOf (L.map (reV v)) = regsOf L := by
  unfold regsOf; rw [List.flatMap_map]; rfl

theorem regsOf_perm {L L' : List Req} (h : L.Perm L') : (regsOf L).Perm (regsOf L') := h.flatMap_right _

theorem mem_regsOf {L : List Req} {x : Nat} : x ∈ regsOf L ↔ ∃ q ∈ L, x ∈ flattenNeed q.sur.ned :=
  List.mem_flatMap

end Formalization.SkaModel.RunSpec

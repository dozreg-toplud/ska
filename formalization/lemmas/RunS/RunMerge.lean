import lemmas.RunS.RunCopyNeed

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+copy-lazy` as a list of merges (track RN1, 2026-12-13; the flat need 2026-12-15)

`+copy-lazy` (Hoon line 6295) merges two lazy needs.  The sure needs are merged by `+copy-need-make-ops` with
the moves in front of the block `o`.  An entry of the first need and the entry of the second need at the same
block are merged the same way, with the moves in front of that block.  Entries at a block where the other need
has none are kept.

1. `get_index`, `seen_eq`, `merge_perm`: what the index and the filter of `+copy-lazy` keep of the entries of the
   second need.
2. `MergeOK`: the two needs can be merged without loss.  `Tri`, `Mer`, `Split`: the merges of one `+copy-lazy`,
   their states, and the requests of the three needs up to order.  `copyLazyL_mer`: **`+copy-lazy` is the list of
   its merges**.
3. `tri_step`, `mer_law`: **the law of a list of merges**: the run of the code with the moves under the merged
   requests in any form is the run of the code without them under the requests of the two needs, each merge in
   the form `copyForm` of `RunCopyNeed.lean`.
4. `mergeForm`: one form for all the requests of the two needs: `copyForm` on the registers of each merge, the
   form of the merged requests elsewhere.  `triOld_glue`, `reqEq_reform`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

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

theorem laxOK_iff {l : Lazy LS} :
    laxOK l = true ↔ laxIn false l.sure.ned = true ∧ ∀ e ∈ l.ents, laxIn false e.sure.ned = true := by
  simp [laxOK]

/-- **The two needs can be merged without loss** (`+copy-lazy`, Hoon line 6295).  The sure needs meet `PairOK`.
A block that holds an entry of each need holds one entry of each: the index keeps the last entry of the second
need under a key, and an entry of the second need is merged once for every entry of the first need under its
key.  The two entries at one block meet `PairOK`.  The `%lax` parts hold no pair (`laxOK`). -/
structure MergeOK (first second : Lazy LS) : Prop where
  pair : PairOK first.sure.ned second.sure.ned
  laxl : laxOK first = true
  laxr : laxOK second = true
  once : ∀ e ∈ first.ents, ∀ m ∈ second.ents, e.o = m.o →
    (first.ents.map (fun e => e.o)).count e.o = 1 ∧ (second.ents.map (fun e => e.o)).count e.o = 1
  ents : ∀ e ∈ first.ents, ∀ m ∈ second.ents, e.o = m.o → PairOK e.sure.ned m.sure.ned

/-- One merge of `+copy-lazy`: at the block `o`, the sure needs `l` and `r` give the need `n` and the ops `K`. -/
structure Tri where
  o : Nat
  l : Sure LS
  r : Sure LS
  n : Need
  K : List Pole

/-- The request of the first need at a merge. -/
def Tri.oldL (v : Noun) (f : Form) (t : Tri) : Req := ⟨t.o, t.l, v, f⟩
/-- The request of the second need. -/
def Tri.oldR (v : Noun) (f : Form) (t : Tri) : Req := ⟨t.o, t.r, v, f⟩
/-- The request of the merged need. -/
def Tri.new (v : Noun) (f : Form) (t : Tri) : Req := ⟨t.o, ⟨t.n, HoonSet.uni t.l.lok t.r.lok⟩, v, f⟩

/-- The states of the merges `T`, one after another: `+copy-need-make-ops`, then the ops in front of the
block. -/
inductive Mer : Gen TM → Gen TM → List Tri → Prop
  | nil (g : Gen TM) : Mer g g []
  | cons {g ga gb g' : Gen TM} {t : Tri} {T : List Tri} (pair : PairOK t.l.ned t.r.ned)
      (laxl : laxIn false t.l.ned = true) (laxr : laxIn false t.r.ned = true)
      (need : copyNeed t.l.ned t.r.ned [] g = some ((t.n, t.K), ga)) (ops : addOps t.o t.K ga = some ((), gb))
      (rest : Mer gb g' T) : Mer g g' (t :: T)

theorem Mer.append {g g1 g2 : Gen TM} {T1 T2 : List Tri} (h1 : Mer g g1 T1) (h2 : Mer g1 g2 T2) :
    Mer g g2 (T1 ++ T2) := by
  induction h1 with
  | nil _ => exact h2
  | cons p l1 l2 n o _ ih => exact Mer.cons p l1 l2 n o (ih h2)

/-- The requests `X` of a first need, `Y` of a second and `Z` of the merged one, up to order: each merge of `T`
takes a request of each need and gives one, the other requests stay. -/
def Split (T : List Tri) (X Y Z : List Req) : Prop :=
  ∃ U1 U2, X.Perm (T.map (Tri.oldL (A 0) whole) ++ U1) ∧ Y.Perm (T.map (Tri.oldR (A 0) whole) ++ U2) ∧
    Z.Perm (T.map (Tri.new (A 0) whole) ++ (U1 ++ U2))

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
    Split (t :: T) (t.oldL (A 0) whole :: X) (t.oldR (A 0) whole :: Y) (t.new (A 0) whole :: Z) := by
  obtain ⟨U1, U2, p1, p2, p3⟩ := h
  exact ⟨U1, U2, p1.cons _, p2.cons _, p3.cons _⟩

/-- A request of the first need that no merge takes. -/
theorem Split.skip (q : Req) {T : List Tri} {X Y Z : List Req} (h : Split T X Y Z) :
    Split T (q :: X) Y (q :: Z) := by
  obtain ⟨U1, U2, p1, p2, p3⟩ := h
  exact ⟨q :: U1, U2, (p1.cons q).trans List.perm_middle.symm,
    p2, (p3.cons q).trans (List.perm_middle (l₁ := T.map (Tri.new (A 0) whole)) (l₂ := U1 ++ U2)).symm⟩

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

theorem pureC_some {α : Type} {a b : α} {g g' : Gen TM} (h : (pure a : CM TM α) g = some (b, g')) :
    a = b ∧ g = g' := by
  have h' : some (a, g) = some (b, g') := h
  simpa using h'

/-- The request of an entry about the noun 0, every `%lax` part whole. -/
def entReq (e : LazyEnt LS) : Req := ⟨e.o, e.sure, A 0, whole⟩

theorem entries_entReq (l : Lazy LS) : entries (A 0) l whole = l.ents.map entReq := rfl

/-- The `spin` over the entries of the first need. -/
theorem mergeEnts_mer (idx : TM (LazyEnt LS)) : ∀ (f1 : List (LazyEnt LS)) (g g' : Gen TM) (out : List (LazyEnt LS)),
    mergeEnts idx f1 g = some (out, g') → (∀ k m, HoonMap.get idx k = some m → m.o = k) →
    (∀ e ∈ f1, ∀ m, HoonMap.get idx e.o = some m → PairOK e.sure.ned m.sure.ned ∧
      laxIn false e.sure.ned = true ∧ laxIn false m.sure.ned = true) →
    ∃ T, Mer g g' T ∧ Split T (f1.map entReq) ((f1.filterMap fun e => HoonMap.get idx e.o).map entReq)
      (out.map entReq) ∧ out.map (fun e => e.o) = f1.map (fun e => e.o)
  | [], g, g', out, h, _, _ => by
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨[], Mer.nil _, Split.nil [] [], rfl⟩
  | e :: rest, g, g', out, h, hidx, H => by
    unfold mergeEnts at h
    obtain ⟨e', g1, he, h⟩ := bindC_some h
    obtain ⟨r, g2, hr, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    obtain ⟨TR, MR, SR, hos⟩ := mergeEnts_mer idx rest g1 g2 r hr hidx
      (fun e he => H e (List.mem_cons_of_mem _ he))
    unfold mergeEnt at he
    cases hi : HoonMap.get idx e.o with
    | none =>
      rw [hi] at he
      obtain ⟨rfl, rfl⟩ := pureC_some he
      refine ⟨TR, MR, ?_, by rw [List.map_cons, List.map_cons, hos]⟩
      rw [List.filterMap_cons_none (f := fun e : LazyEnt LS => HoonMap.get idx e.o) hi, List.map_cons, List.map_cons]
      exact SR.skip _
    | some m =>
      rw [hi] at he
      have hk : m.o = e.o := hidx _ _ hi
      by_cases hw : e.way ≠ m.way
      · simp only [if_pos hw] at he
        cases he
      · simp only [if_neg hw] at he
        obtain ⟨⟨ned, ops⟩, ga, hcn, he⟩ := bindC_some he
        obtain ⟨u, gb, hao, he⟩ := bindC_some he
        have he' : (entNe (S := LS) ⟨e.o, e.way, ⟨ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩).map
            (fun x => (x, gb)) = some (e', g1) := he
        unfold entNe at he'
        split at he'
        · cases he'
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he'
          obtain ⟨rfl, rfl⟩ := he'
          obtain ⟨hp, hl1, hl2⟩ := H e (by simp) m hi
          refine ⟨⟨e.o, e.sure, m.sure, ned, ops⟩ :: TR, Mer.cons hp hl1 hl2 hcn hao MR, ?_,
            by rw [List.map_cons, List.map_cons, hos]⟩
          rw [List.filterMap_cons_some (f := fun e : LazyEnt LS => HoonMap.get idx e.o) hi]
          have em : entReq m = Tri.oldR (A 0) whole ⟨e.o, e.sure, m.sure, ned, ops⟩ := by
            show (⟨m.o, m.sure, A 0, whole⟩ : Req) = ⟨e.o, m.sure, A 0, whole⟩
            rw [hk]
          rw [List.map_cons, List.map_cons, List.map_cons, em]
          exact SR.cons ⟨e.o, e.sure, m.sure, ned, ops⟩

/-- **`+copy-lazy` is the list of its merges**: the merge of the sure needs at the block `o`, then the merges
`T` at the blocks of the entries that both needs have. -/
theorem copyLazyL_mer (first second : Lazy LS) (o : Nat) (g g' : Gen TM) (out : Lazy LS)
    (h : copyLazyL o first second g = some (out, g')) (M : MergeOK first second) :
    ∃ n K T, out.sure = ⟨n, HoonSet.uni first.sure.lok second.sure.lok⟩ ∧
      Mer g g' (⟨o, first.sure, second.sure, n, K⟩ :: T) ∧
      Split T (entries (A 0) first whole) (entries (A 0) second whole) (entries (A 0) out whole) := by
  unfold copyLazyL at h
  obtain ⟨⟨n, K⟩, ga, hcn, h⟩ := bindC_some h
  obtain ⟨u, gb, hao, h⟩ := bindC_some h
  obtain ⟨hl1, hle1⟩ := laxOK_iff.1 M.laxl
  obtain ⟨hl2, hle2⟩ := laxOK_iff.1 M.laxr
  have M0 : ∀ {T : List Tri}, Mer gb g' T → Mer g g' (⟨o, first.sure, second.sure, n, K⟩ :: T) := fun R =>
    Mer.cons (t := ⟨o, first.sure, second.sure, n, K⟩) M.pair hl1 hl2 hcn hao R
  rw [entries_entReq, entries_entReq, entries_entReq]
  dsimp only at h
  by_cases h2 : second.ents.isEmpty = true
  · rw [if_pos h2] at h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    refine ⟨n, K, [], rfl, M0 (Mer.nil _), ?_⟩
    rw [List.isEmpty_iff.1 h2]
    have := Split.nil (first.ents.map entReq) []
    rwa [List.append_nil] at this
  · rw [if_neg h2] at h
    by_cases h1 : first.ents.isEmpty = true
    · rw [if_pos h1] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      refine ⟨n, K, [], rfl, M0 (Mer.nil _), ?_⟩
      rw [List.isEmpty_iff.1 h1]
      exact Split.nil [] (second.ents.map entReq)
    · rw [if_neg h1] at h
      by_cases ht : (!(tagsOnce (second.ents.map fun e => e.o))) = true
      · rw [if_pos ht] at h
        cases h
      · rw [if_neg ht] at h
        obtain ⟨merged, gc, hm, h⟩ := bindC_some h
        obtain ⟨rfl, rfl⟩ := pureC_some h
        obtain ⟨T, MT, ST, _⟩ := mergeEnts_mer _ first.ents gb gc merged hm (fun k m hk => (index_mem _ _ hk).2)
          (fun e he m hm => by
            obtain ⟨hm2, hk⟩ := index_mem _ _ hm
            exact ⟨M.ents e he m hm2 hk.symm, hle1 e he, hle2 m hm2⟩)
        refine ⟨n, K, T, rfl, M0 MT, ?_⟩
        have pE := (merge_perm (fun e : LazyEnt LS => e.o) second.ents first.ents M.once).map entReq
        rw [List.map_append] at pE
        have S := ST.keep ((second.ents.filter fun e =>
          !(seen (S := LS) (fun e : LazyEnt LS => e.o) first.ents e.o)).map entReq)
        refine S.perm (.refl _) pE ?_
        show ((merged ++ _).map entReq).Perm _
        rw [List.map_append]

/-- The `spin` keeps, in their order, the entries at blocks that the index does not hold. -/
theorem mergeEnts_filter (idx : TM (LazyEnt LS)) (P : Nat → Bool) : ∀ (f1 : List (LazyEnt LS)) (g g' : Gen TM)
    (out : List (LazyEnt LS)), mergeEnts idx f1 g = some (out, g') →
    (∀ e ∈ f1, (HoonMap.get idx e.o).isSome = true → P e.o = false) →
    out.filter (fun e => P e.o) = f1.filter (fun e => P e.o)
  | [], g, g', out, h, _ => by
    obtain ⟨rfl, rfl⟩ := pureC_some h
    rfl
  | e :: rest, g, g', out, h, H => by
    unfold mergeEnts at h
    obtain ⟨e', g1, he, h⟩ := bindC_some h
    obtain ⟨r, g2, hr, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    have ih := mergeEnts_filter idx P rest g1 g2 r hr (fun e he => H e (List.mem_cons_of_mem _ he))
    unfold mergeEnt at he
    cases hi : HoonMap.get idx e.o with
    | none =>
      rw [hi] at he
      obtain ⟨rfl, rfl⟩ := pureC_some he
      rw [List.filter_cons, List.filter_cons, ih]
    | some m =>
      rw [hi] at he
      have hP : P e.o = false := H e (by simp) (by rw [hi]; rfl)
      by_cases hw : e.way ≠ m.way
      · simp only [if_pos hw] at he
        cases he
      · simp only [if_neg hw] at he
        obtain ⟨⟨ned, ops⟩, ga, hcn, he⟩ := bindC_some he
        obtain ⟨u, gb, hao, he⟩ := bindC_some he
        have he' : (entNe (S := LS) ⟨e.o, e.way, ⟨ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩).map
            (fun x => (x, gb)) = some (e', g1) := he
        unfold entNe at he'
        split at he'
        · cases he'
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he'
          obtain ⟨rfl, rfl⟩ := he'
          rw [List.filter_cons, List.filter_cons, ih]
          simp [hP]

/-- **`+copy-lazy` keeps, in their order, the entries at the blocks of `P`**, when no block of `P` holds an entry
of both needs: those of the first need, then those of the second. -/
theorem copyLazyL_filter (first second : Lazy LS) (o : Nat) (g g' : Gen TM) (out : Lazy LS)
    (h : copyLazyL o first second g = some (out, g')) (P : Nat → Bool)
    (hP : ∀ e ∈ first.ents, ∀ m ∈ second.ents, e.o = m.o → P e.o = false) :
    out.ents.filter (fun e => P e.o) =
      first.ents.filter (fun e => P e.o) ++ second.ents.filter (fun e => P e.o) := by
  unfold copyLazyL at h
  obtain ⟨⟨n, K⟩, ga, hcn, h⟩ := bindC_some h
  obtain ⟨u, gb, hao, h⟩ := bindC_some h
  dsimp only at h
  by_cases h2 : second.ents.isEmpty = true
  · rw [if_pos h2] at h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    rw [List.isEmpty_iff.1 h2]; simp
  · rw [if_neg h2] at h
    by_cases h1 : first.ents.isEmpty = true
    · rw [if_pos h1] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      rw [List.isEmpty_iff.1 h1]; simp
    · rw [if_neg h1] at h
      by_cases ht : (!(tagsOnce (second.ents.map fun e => e.o))) = true
      · rw [if_pos ht] at h
        cases h
      · rw [if_neg ht] at h
        obtain ⟨merged, gc, hm, h⟩ := bindC_some h
        obtain ⟨rfl, rfl⟩ := pureC_some h
        show (merged ++ _).filter _ = _
        rw [List.filter_append, mergeEnts_filter _ P first.ents gb gc merged hm (fun e he hs => by
          cases hi : HoonMap.get (index (Map := TM) (fun e : LazyEnt LS => e.o) second.ents) e.o with
          | none => rw [hi] at hs; cases hs
          | some m =>
            obtain ⟨hm2, hk⟩ := index_mem _ _ hi
            exact hP e he m hm2 hk.symm), List.filter_filter]
        congr 1
        refine List.filter_congr fun m hm => ?_
        cases hPm : P m.o with
        | false => simp
        | true =>
          rw [seen_false (fun e : LazyEnt LS => e.o) first.ents m.o (fun e he hee => by
            have := hP e he m hm hee
            rw [hee, hPm] at this; cases this)]
          rfl

/-! ## 3. The law of a list of merges -/

/-- The registers of the two needs of a merge. -/
def Tri.regs (t : Tri) : List Nat := flattenNeed t.l.ned ++ flattenNeed t.r.ned

/-- The requests of the two needs at the merges, each merge in the form that its ops leave (`copyForm`) when the
merged need is met in the form `f`. -/
def triOld (v : Noun) (f : Form) (T : List Tri) : List Req :=
  T.flatMap fun t => [t.oldL v (copyForm f t.n t.K v), t.oldR v (copyForm f t.n t.K v)]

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
    (pair : PairOK t.l.ned t.r.ned) (laxl : laxIn false t.l.ned = true) (laxr : laxIn false t.r.ned = true)
    (need : copyNeed t.l.ned t.r.ned [] s.g = some ((t.n, t.K), ga)) (ops : addOps t.o t.K ga = some ((), gb))
    (hnd : t.regs.Nodup) (hlt : ∀ x ∈ t.regs, x < s.g.re)
    (hnc : ∀ x ∈ t.regs, HoonMap.get s.g.cond x = none)
    (hto : HoonMap.get s.sofp t.o = none) (hts : HoonMap.get s.soft t.o = none)
    (hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) :
    CopyOut s.g ga t.l.ned t.r.ned t.n t.K ∧ ga.re ≤ gb.re ∧ Prep (at1 t.o t.K) s.g gb ∧ StOK ⟨gb, s.soft, s.sofp⟩ ∧
    (∀ x, HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, at1 t.o t.K x ++ b.body, b.fin⟩) ∧
    ∀ {σ : Type} (w : World σ) (o : Nat) (v : Noun) (f : Form) (L1 L2 : List Req),
      HoonMap.get s.soft o = none →
      (∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ t.regs) →
      RunS (gul := gul) w ⟨gb, s.soft, s.sofp⟩ (jmp0 o) (L1 ++ t.new v f :: L2) =
        RunS (gul := gul) w s (jmp0 o) (L1 ++ t.oldL v (copyForm f t.n t.K v) :: t.oldR v (copyForm f t.n t.K v) :: L2) := by
  obtain ⟨o, l, r, n, K0⟩ := t
  have hnd' : (flattenNeed l.ned ++ flattenNeed r.ned).Nodup := hnd
  have hlt' : ∀ x ∈ flattenNeed l.ned ++ flattenNeed r.ned, x < s.g.re := hlt
  have need' : copyNeed l.ned r.ned [] s.g = some ((n, K0), ga) := need
  have ops' : addOps o K0 ga = some ((), gb) := ops
  obtain ⟨K, hK, CO⟩ := copyNeed_sem _ _ [] _ ga n K0 need' pair laxl laxr hnd' hlt'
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
    · omega) (NoPl.at1 hts hpo)
  refine ⟨CO, hre2, P, hok', hunp, ?_⟩
  intro σ w o0 v f L1 L2 hso hb hctx
  have hto' : HoonMap.get s.sofp o = none := hto
  have hts' : HoonMap.get s.soft o = none := hts
  show RunS (gul := gul) w ⟨gb, s.soft, s.sofp⟩ (jmp0 o0) (L1 ++ (⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ : Req) :: L2) =
    RunS (gul := gul) w s (jmp0 o0) (L1 ++ (⟨o, l, v, copyForm f n K0 v⟩ : Req) :: ⟨o, r, v, copyForm f n K0 v⟩ :: L2)
  generalize hF : copyForm f n K0 v = F
  have hA : ∀ q ∈ L1, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ flattenNeed l.ned ∧
      x ∉ flattenNeed r.ned := fun q hq x hx => by
    obtain ⟨h1, h2⟩ := hctx q (by simp [hq]) x hx
    exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
  have e1 : ReqEq (L1 ++ (⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ : Req) :: L2)
      ((⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ : Req) :: (L1 ++ L2)) :=
    ReqEq.swap3 (A := L1) (B := [⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩]) L2 (fun q hq e he x hx hx' => by
      simp only [List.mem_singleton] at he
      subst he
      obtain ⟨h1, h2, h3⟩ := hA q hq x hx
      rcases CO.regs x hx' with h | h | h
      · exact h2 h
      · exact h3 h
      · omega)
  have e2 : ReqEq (L1 ++ (⟨o, l, v, F⟩ : Req) :: ⟨o, r, v, F⟩ :: L2) ((⟨o, l, v, F⟩ : Req) :: ⟨o, r, v, F⟩ :: (L1 ++ L2)) :=
    ReqEq.swap3 (A := L1) (B := [⟨o, l, v, F⟩, ⟨o, r, v, F⟩]) L2 (fun q hq e he x hx hx' => by
      obtain ⟨h1, h2, h3⟩ := hA q hq x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact h2 hx'
      · exact h3 hx')
  show RunS (gul := gul) w ⟨gb, s.soft, s.sofp⟩ (jmp0 o0) (L1 ++ (⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ : Req) :: L2) =
    RunS (gul := gul) w s (jmp0 o0) (L1 ++ (⟨o, l, v, F⟩ : Req) :: ⟨o, r, v, F⟩ :: L2)
  rw [RunS_reqEq (s := ⟨gb, s.soft, s.sofp⟩) w _ e1
      (by show labs s _ = labs s _; simp [labs, List.filter_cons, hto']),
    RunS_reqEq w _ e2 (by simp [labs, List.filter_cons, hto'])]
  have claim : ∀ x (st : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' →
      EntryRel w.O gul s.g.re (fun _ => True) (at1 o K0 x) st tr
        (fills a ((((⟨o, l, v, F⟩ : Req) :: ⟨o, r, v, F⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x))) a'
        ((((⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x)) := by
    intro x st tr a a' hAg
    by_cases hx : x = o
    · subst hx
      rw [show at1 x K0 x = K0 from if_pos rfl]
      have f1 : (((⟨x, l, v, F⟩ : Req) :: ⟨x, r, v, F⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x) =
          ⟨x, l, v, F⟩ :: ⟨x, r, v, F⟩ :: ((L1 ++ L2) ++ w.frames).filter (·.o == x) :=
        (filter_cons_eq (⟨x, l, v, F⟩ : Req) _).trans (congrArg _ (filter_cons_eq (⟨x, r, v, F⟩ : Req) _))
      have f2 : (((⟨x, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x) =
          ⟨x, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ :: ((L1 ++ L2) ++ w.frames).filter (·.o == x) :=
        filter_cons_eq (⟨x, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ : Req) _
      rw [f1, f2]
      subst hF
      exact copy_entry CO hnd' hlt' l.lok r.lok v x f _ (fun q hq y hy => by
        obtain ⟨h1, h2⟩ := hctx q (List.mem_filter.1 hq).1 y hy
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩)
        w.O gul st tr a a' hAg
    · rw [show at1 o K0 x = [] from if_neg hx]
      have f1 : (((⟨o, l, v, F⟩ : Req) :: ⟨o, r, v, F⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x) =
          ((L1 ++ L2) ++ w.frames).filter (·.o == x) :=
        (filter_cons_ne (q := (⟨o, l, v, F⟩ : Req)) (Ne.symm hx)).trans
          (filter_cons_ne (q := (⟨o, r, v, F⟩ : Req)) (Ne.symm hx))
      have f2 : (((⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x) =
          ((L1 ++ L2) ++ w.frames).filter (·.o == x) :=
        filter_cons_ne (q := (⟨o, ⟨n, HoonSet.uni l.lok r.lok⟩, v, f⟩ : Req)) (Ne.symm hx)
      rw [f1, f2]
      exact entryRel_same w.O gul st tr rfl hAg
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  exact RunS_prep (gul := gul) (s := s) (s' := ⟨gb, s.soft, s.sofp⟩) hok (Stable.true _) (at1 o K0) hunp rfl rfl
    (fun k _ => by show HoonMap.get gb.cond k = _; rw [hcd])
    (fun x e he => if_neg (fun h => by rw [h, hts'] at he; cases he)) o0 hb hso w _ _
    (labsU_of_labs (by show labs s _ = labs s _; simp [labs, List.filter_cons, hto']))
    (fun q hq y hy => by
      have hq' := (List.mem_filter.1 hq).1
      simp only [List.cons_append, List.mem_cons] at hq'
      rcases hq' with rfl | rfl | hq'
      · exact hlt' y (List.mem_append_left _ hy)
      · exact hlt' y (List.mem_append_right _ hy)
      · exact (hctx q hq' y hy).1)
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
    (∀ t ∈ T, HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    StOK ⟨g', s.soft, s.sofp⟩ ∧ Prep (triK T) s.g g' ∧
    (∀ x, HoonMap.get (unpM g') x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, triK T x ++ b.body, b.fin⟩) ∧
    (T.flatMap fun t => flattenNeed t.n).Nodup ∧
    (∀ t ∈ T, ∀ x ∈ flattenNeed t.n, x < g'.re ∧ (s.g.re ≤ x ∨ x ∈ t.regs)) ∧
    (∀ t ∈ T, ∀ p ∈ t.K, ∀ x ∈ Opt.poleRegs p, x < g'.re ∧ (s.g.re ≤ x ∨ x ∈ t.regs)) ∧
    (∀ t ∈ T, ∀ x ∈ t.regs, x ∈ flattenNeed t.n ∨ x ∈ t.K.filterMap Opt.aliasDst) ∧
    ∀ {σ : Type} (w : World σ) (o : Nat) (v : Noun) (f : Form) (L1 L2 : List Req),
      HoonMap.get s.soft o = none →
      (∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ T.flatMap Tri.regs) →
      RunS (gul := gul) w ⟨g', s.soft, s.sofp⟩ (jmp0 o) (L1 ++ (T.map (Tri.new v f) ++ L2)) =
        RunS (gul := gul) w s (jmp0 o) (L1 ++ (triOld v f T ++ L2))
  | [], s, g', M, hok, _, _, _, _, _ => by
    cases M
    refine ⟨hok, (Prep.refl s.g).of_eq (fun _ => rfl), fun x => ?_, List.nodup_nil, (fun t ht => by cases ht),
      (fun t ht => by cases ht), (fun t ht => by cases ht), fun w o v f L1 L2 _ _ _ => rfl⟩
    cases HoonMap.get (unpM s.g) x <;> rfl
  | t :: T, s, g', M, hok, hnd, hlt, hnc, hT, hPl => by
    cases M with
    | @cons _ ga gb _ _ _ pair laxl laxr need ops rest =>
    have hnd' : (t.regs ++ T.flatMap Tri.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx => hlt x (by simp [hx])
    have hlt2 : ∀ x ∈ T.flatMap Tri.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    obtain ⟨CO, hre2, P, hok1, hunp1, hrun1⟩ := tri_step (gul := gul) hok pair laxl laxr need ops nd1 hlt1
      (fun x hx => hnc x (by simp [hx])) (hT t (by simp)).1 (hT t (by simp)).2 (hPl t (by simp))
    have hre1 := CO.re_le
    have hcd : gb.cond = s.g.cond := by
      have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
    obtain ⟨hok', P', hunp', nN, rN, rK, cov, hrun⟩ := mer_law T (s := ⟨gb, s.soft, s.sofp⟩) rest hok1 nd2
      (fun x hx => by have := hlt2 x hx; show x < gb.re; omega)
      (fun x hx => by
        show HoonMap.get gb.cond x = none
        rw [hcd]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun t' ht' => hT t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hPl t' (List.mem_cons_of_mem _ ht'))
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
    · intro σ w o v f L1 L2 hsf hb hctx
      obtain ⟨b, hb1, hb2⟩ := hb
      have hctx1 : ∀ q ∈ L1 ++ L2 ++ w.frames, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ t.regs ∧
          x ∉ T.flatMap Tri.regs := fun q hq x hx => by
        obtain ⟨h1, h2⟩ := hctx q hq x hx
        rw [List.flatMap_cons] at h2
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
      have r2 := hrun w o v f (L1 ++ [t.new v f]) L2 hsf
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
      have r1 := hrun1 w o v f L1 (triOld v f T ++ L2) hsf ⟨b, hb1, hb2⟩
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
      have e1 : L1 ++ (List.map (Tri.new v f) (t :: T) ++ L2) =
          (L1 ++ [t.new v f]) ++ (T.map (Tri.new v f) ++ L2) := by
        simp
      have e2 : (L1 ++ [t.new v f]) ++ (triOld v f T ++ L2) = L1 ++ t.new v f :: (triOld v f T ++ L2) := by simp
      have e3 : L1 ++ (triOld v f (t :: T) ++ L2) =
          L1 ++ t.oldL v (copyForm f t.n t.K v) :: t.oldR v (copyForm f t.n t.K v) :: (triOld v f T ++ L2) := by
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

/-- The requests of the two needs at the merges, all in one form. -/
def triOldW (v : Noun) (F : Form) (T : List Tri) : List Req := T.flatMap fun t => [t.oldL v F, t.oldR v F]

theorem triOldW_perm (v : Noun) (F : Form) :
    ∀ (T : List Tri), (T.map (Tri.oldL v F) ++ T.map (Tri.oldR v F)).Perm (triOldW v F T)
  | [] => .refl _
  | t :: T => by
    show (t.oldL v F :: (T.map (Tri.oldL v F) ++ t.oldR v F :: T.map (Tri.oldR v F))).Perm
      (t.oldL v F :: t.oldR v F :: triOldW v F T)
    exact (List.perm_middle.trans ((triOldW_perm v F T).cons _)).cons _

/-- The requests of the two needs together, and those of the merged need: the merges and the requests `U` that
stay. -/
theorem Split.both {T : List Tri} {X Y Z : List Req} (h : Split T X Y Z) :
    ∃ U, (X ++ Y).Perm (triOldW (A 0) whole T ++ U) ∧ Z.Perm (T.map (Tri.new (A 0) whole) ++ U) ∧
      (∀ q ∈ U, q ∈ X ∨ q ∈ Y) ∧ (∀ t ∈ T, t.oldL (A 0) whole ∈ X ∧ t.oldR (A 0) whole ∈ Y) := by
  obtain ⟨U1, U2, p1, p2, p3⟩ := h
  refine ⟨U1 ++ U2, ((p1.append p2).trans (perm_4 _ _ _ _)).trans ((triOldW_perm (A 0) whole T).append_right _), p3,
    fun q hq => ?_, fun t ht => ⟨p1.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem ht)),
      p2.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem ht))⟩⟩
  rcases List.mem_append.1 hq with hq | hq
  · exact Or.inl (p1.mem_iff.2 (List.mem_append_right _ hq))
  · exact Or.inr (p2.mem_iff.2 (List.mem_append_right _ hq))

theorem triOldW_reV (v : Noun) (F : Form) (T : List Tri) : (triOldW (A 0) whole T).map (reV v F) = triOldW v F T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    show (t.oldL (A 0) whole :: t.oldR (A 0) whole :: triOldW (A 0) whole T).map (reV v F) =
      t.oldL v F :: t.oldR v F :: triOldW v F T
    rw [List.map_cons, List.map_cons, ih]; rfl

theorem triNew_reV (v : Noun) (f : Form) (T : List Tri) :
    (T.map (Tri.new (A 0) whole)).map (reV v f) = T.map (Tri.new v f) := by
  rw [List.map_map]; rfl

theorem regsOf_triOldW (v : Noun) (F : Form) (T : List Tri) : regsOf (triOldW v F T) = T.flatMap Tri.regs := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    show flattenNeed t.l.ned ++ (flattenNeed t.r.ned ++ regsOf (triOldW v F T)) = t.regs ++ T.flatMap Tri.regs
    rw [ih, ← List.append_assoc]; rfl

theorem regsOf_triNew (v : Noun) (f : Form) (T : List Tri) :
    regsOf (T.map (Tri.new v f)) = T.flatMap fun t => flattenNeed t.n := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    show flattenNeed t.n ++ regsOf (T.map (Tri.new v f)) = flattenNeed t.n ++ T.flatMap fun t => flattenNeed t.n
    rw [ih]

theorem regsOf_reV (v : Noun) (f : Form) (L : List Req) : regsOf (L.map (reV v f)) = regsOf L := by
  unfold regsOf; rw [List.flatMap_map]; rfl

theorem regsOf_perm {L L' : List Req} (h : L.Perm L') : (regsOf L).Perm (regsOf L') := h.flatMap_right _

theorem mem_regsOf {L : List Req} {x : Nat} : x ∈ regsOf L ↔ ∃ q ∈ L, x ∈ flattenNeed q.sur.ned :=
  List.mem_flatMap

/-! ### One form for the requests of the two needs -/

/-- Two forms that say the same of the registers of a need fill it the same. -/
theorem fillReq_congr (m : Regs) (o o' : Nat) (sur : Sure LS) (v : Noun) (F f : Form)
    (h : ∀ x ∈ flattenNeed sur.ned, F.isWhole x = f.isWhole x ∧ F.rest x = f.rest x) :
    fillReq m ⟨o, sur, v, F⟩ = fillReq m ⟨o', sur, v, f⟩ := by
  show (if _ then fillNeed F sur.ned v m else none) = (if _ then fillNeed f sur.ned v m else none)
  rw [fillNeed_congr F f sur.ned v m h]

/-- Two requests at one block that fill every store the same, in front of lists that do the same. -/
theorem ReqEq.cons_fill {q q' : Req} {L L' : List Req} (ho : q.o = q'.o) (hf : ∀ m, fillReq m q = fillReq m q')
    (h : ReqEq L L') : ReqEq (q :: L) (q' :: L') := by
  intro x m
  simp only [List.filter_cons, ho]
  by_cases hx : (q'.o == x) = true
  · rw [if_pos hx, if_pos hx, fills_cons, fills_cons, hf]
    cases fillReq m q' with
    | none => rfl
    | some m1 => exact h x m1
  · rw [if_neg hx, if_neg hx]
    exact h x m

/-- The same requests in two forms that say the same of their registers. -/
theorem reqEq_reform (v : Noun) (F f : Form) : ∀ (U : List Req),
    (∀ q ∈ U, ∀ x ∈ flattenNeed q.sur.ned, F.isWhole x = f.isWhole x ∧ F.rest x = f.rest x) →
    ReqEq (U.map (reV v F)) (U.map (reV v f))
  | [], _ => ReqEq.refl _
  | q :: U, h => by
    rw [List.map_cons, List.map_cons]
    exact ReqEq.cons_fill rfl (fun m => fillReq_congr m q.o q.o q.sur v F f (h q (by simp)))
      (reqEq_reform v F f U (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')))

/-- The form of the merge that names the register `x`, or `f` where no merge does. -/
def pickForm (f : Form) (v : Noun) : List Tri → Nat → Form
  | [], _ => f
  | t :: T, x => if x ∈ t.regs then copyForm f t.n t.K v else pickForm f v T x

/-- **One form for the requests of the two needs**, when the merged needs are met in the form `f`: on the
registers of a merge the form that its ops leave (`copyForm`), elsewhere `f`. -/
def mergeForm (f : Form) (v : Noun) (T : List Tri) : Form :=
  ⟨fun x => (pickForm f v T x).isWhole x, fun x => (pickForm f v T x).rest x⟩

theorem pickForm_out (f : Form) (v : Noun) : ∀ (T : List Tri) (x : Nat), x ∉ T.flatMap Tri.regs →
    pickForm f v T x = f
  | [], _, _ => rfl
  | t :: T, x, h => by
    rw [List.flatMap_cons, List.mem_append, not_or] at h
    show (if x ∈ t.regs then _ else pickForm f v T x) = f
    rw [if_neg h.1]
    exact pickForm_out f v T x h.2

theorem pickForm_in (f : Form) (v : Noun) : ∀ (T : List Tri), (T.flatMap Tri.regs).Nodup → ∀ t ∈ T, ∀ x ∈ t.regs,
    pickForm f v T x = copyForm f t.n t.K v
  | [], _, t, ht, _, _ => by cases ht
  | t0 :: T, hnd, t, ht, x, hx => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    show (if x ∈ t0.regs then _ else pickForm f v T x) = _
    rcases List.mem_cons.1 ht with rfl | ht'
    · rw [if_pos hx]
    · rw [if_neg (fun h0 => hnd.2.2 x h0 x (List.mem_flatMap.2 ⟨t, ht', hx⟩) rfl)]
      exact pickForm_in f v T hnd.2.1 t ht' x hx

theorem mergeForm_out (f : Form) (v : Noun) (T : List Tri) (x : Nat) (h : x ∉ T.flatMap Tri.regs) :
    (mergeForm f v T).isWhole x = f.isWhole x ∧ (mergeForm f v T).rest x = f.rest x := by
  show (pickForm f v T x).isWhole x = _ ∧ (pickForm f v T x).rest x = _
  rw [pickForm_out f v T x h]
  exact ⟨rfl, rfl⟩

theorem mergeForm_in (f : Form) (v : Noun) (T : List Tri) (hnd : (T.flatMap Tri.regs).Nodup) {t : Tri}
    (ht : t ∈ T) {x : Nat} (hx : x ∈ t.regs) :
    (mergeForm f v T).isWhole x = (copyForm f t.n t.K v).isWhole x ∧
      (mergeForm f v T).rest x = (copyForm f t.n t.K v).rest x := by
  show (pickForm f v T x).isWhole x = _ ∧ (pickForm f v T x).rest x = _
  rw [pickForm_in f v T hnd t ht x hx]
  exact ⟨rfl, rfl⟩

/-- **The requests of the two needs at the merges, in a form that is `copyForm` on the registers of each
merge**: they do what the requests of `mer_law` do. -/
theorem triOld_glue (v : Noun) (f F : Form) : ∀ (T : List Tri),
    (∀ t ∈ T, ∀ x ∈ t.regs, F.isWhole x = (copyForm f t.n t.K v).isWhole x ∧ F.rest x = (copyForm f t.n t.K v).rest x) →
    ReqEq (triOldW v F T) (triOld v f T)
  | [], _ => ReqEq.refl _
  | t :: T, h => by
    show ReqEq (t.oldL v F :: t.oldR v F :: triOldW v F T)
      (t.oldL v (copyForm f t.n t.K v) :: t.oldR v (copyForm f t.n t.K v) :: triOld v f T)
    exact ReqEq.cons_fill rfl (fun m => fillReq_congr m t.o t.o t.l v _ _ (fun x hx =>
        h t (by simp) x (List.mem_append_left _ hx)))
      (ReqEq.cons_fill rfl (fun m => fillReq_congr m t.o t.o t.r v _ _ (fun x hx =>
        h t (by simp) x (List.mem_append_right _ hx)))
        (triOld_glue v f F T (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))))

/-! ## (DEFS) of the merges (2026-12-17, Fable 5.2, finding F-M) -/

/-- **What the ops of the merges define**: a register of a merged need is a register of the two needs of its
merge or a new one; an op of a merge defines a register of the two needs of its merge, and no register of a
merged need. -/
theorem mer_dsts {g g' : Gen TM} {T : List Tri} (h : Mer g g' T) : g.drop = false →
    (T.flatMap Tri.regs).Nodup → (∀ x ∈ T.flatMap Tri.regs, x < g.re) →
    (∀ t ∈ T, ∀ x ∈ flattenNeed t.n, x ∈ t.regs ∨ g.re ≤ x) ∧
    (∀ t ∈ T, ∀ d ∈ t.K.filterMap Opt.aliasDst, d ∈ t.regs ∧ ∀ t' ∈ T, d ∉ flattenNeed t'.n) := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  induction h with
  | nil g => exact fun _ _ _ => ⟨fun t ht => (by cases ht), fun t ht => (by cases ht)⟩
  | @cons g ga gb g' t T pair laxl laxr need ops rest ih =>
    intro hd hnd hlt
    have hnd' : (t.regs ++ T.flatMap Tri.regs).Nodup := by simpa [List.flatMap_cons] using hnd
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < g.re := fun x hx => hlt x (List.mem_flatMap.2 ⟨t, List.mem_cons_self, hx⟩)
    have hlt2 : ∀ t' ∈ T, ∀ x ∈ t'.regs, x < g.re := fun t' ht' x hx =>
      hlt x (List.mem_flatMap.2 ⟨t', List.mem_cons_of_mem _ ht', hx⟩)
    obtain ⟨K, hK, C⟩ := copyNeed_sem t.l.ned t.r.ned [] g ga t.n t.K need pair laxl laxr n1 hlt1
    rw [List.append_nil] at hK
    rw [← hK] at C
    have hda : ga.drop = false := by rw [C.rest]; exact hd
    have hP := prep_addOps ga gb t.o t.K hda ops
    have hdb : gb.drop = false := by rw [hP.rest]; exact hda
    have hre : g.re ≤ gb.re := Nat.le_trans C.re_le hP.re_le
    obtain ⟨i1, i2⟩ := ih hdb n2 (fun x hx => by
      obtain ⟨t', ht', hx'⟩ := List.mem_flatMap.1 hx
      exact Nat.lt_of_lt_of_le (hlt2 t' ht' x hx') hre)
    refine ⟨fun t' ht' x hx => ?_, fun t' ht' d hdd => ?_⟩
    · rcases List.mem_cons.1 ht' with rfl | ht'
      · rcases C.regs x hx with h | h | h
        · exact Or.inl (List.mem_append_left _ h)
        · exact Or.inl (List.mem_append_right _ h)
        · exact Or.inr h.1
      · exact (i1 t' ht' x hx).imp id (fun h => Nat.le_trans hre h)
    · rcases List.mem_cons.1 ht' with rfl | h2
      · have hdr : d ∈ t'.regs := lop_dst C.lop d hdd
        refine ⟨hdr, fun t'' ht'' hx => ?_⟩
        rcases List.mem_cons.1 ht'' with rfl | ht''
        · exact C.ndst d hx hdd
        · rcases i1 t'' ht'' d hx with h | h
          · exact n3 d hdr d (List.mem_flatMap.2 ⟨t'', ht'', h⟩) rfl
          · have := hlt1 d hdr; omega
      · obtain ⟨j1, j2⟩ := i2 t' h2 d hdd
        refine ⟨j1, fun t'' ht'' hx => ?_⟩
        rcases List.mem_cons.1 ht'' with rfl | ht''
        · rcases C.regs d hx with h | h | h
          · exact n3 d (List.mem_append_left _ h) d (List.mem_flatMap.2 ⟨t', h2, j1⟩) rfl
          · exact n3 d (List.mem_append_right _ h) d (List.mem_flatMap.2 ⟨t', h2, j1⟩) rfl
          · have := hlt2 t' h2 d j1; omega
        · exact j2 t'' ht'' hx

/-! ## (RAW-ONCE) of the merges (run 47) -/

/-- **The ops of one merge define no register twice.** -/
theorem mer_dnd {g g' : Gen TM} {T : List Tri} (h : Mer g g' T) : g.drop = false →
    (T.flatMap Tri.regs).Nodup → (∀ x ∈ T.flatMap Tri.regs, x < g.re) →
    ∀ t ∈ T, (t.K.filterMap Opt.aliasDst).Nodup := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  induction h with
  | nil g => exact fun _ _ _ t ht => (by cases ht)
  | @cons g ga gb g' t T pair laxl laxr need ops rest ih =>
    intro hd hnd hlt
    have hnd' : (t.regs ++ T.flatMap Tri.regs).Nodup := by simpa [List.flatMap_cons] using hnd
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < g.re := fun x hx => hlt x (List.mem_flatMap.2 ⟨t, List.mem_cons_self, hx⟩)
    have hlt2 : ∀ t' ∈ T, ∀ x ∈ t'.regs, x < g.re := fun t' ht' x hx =>
      hlt x (List.mem_flatMap.2 ⟨t', List.mem_cons_of_mem _ ht', hx⟩)
    obtain ⟨K, hK, C⟩ := copyNeed_sem t.l.ned t.r.ned [] g ga t.n t.K need pair laxl laxr n1 hlt1
    rw [List.append_nil] at hK
    rw [← hK] at C
    have hda : ga.drop = false := by rw [C.rest]; exact hd
    have hP := prep_addOps ga gb t.o t.K hda ops
    have hdb : gb.drop = false := by rw [hP.rest]; exact hda
    have hre : g.re ≤ gb.re := Nat.le_trans C.re_le hP.re_le
    intro t' ht'
    rcases List.mem_cons.1 ht' with rfl | h2
    · exact C.dnd
    · exact ih hdb n2 (fun x hx => by
        obtain ⟨t'', ht'', hx'⟩ := List.mem_flatMap.1 hx
        exact Nat.lt_of_lt_of_le (hlt2 t'' ht'' x hx') hre) t' h2

/-- A destination of an op in front of the block `x` is a destination of a merge at `x`. -/
theorem triK_dst {T : List Tri} {x r : Nat} (h : r ∈ (triK T x).filterMap Opt.aliasDst) :
    ∃ t ∈ T, t.o = x ∧ r ∈ t.K.filterMap Opt.aliasDst := by
  obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 h
  obtain ⟨t, ht, ho, hpt⟩ := mem_triK.1 hp
  exact ⟨t, ht, ho, List.mem_filterMap.2 ⟨p, hpt, hpd⟩⟩

theorem flatMap_nodup_same {α β : Type} (f : α → List β) : ∀ (T : List α), (T.flatMap f).Nodup →
    ∀ t ∈ T, ∀ t' ∈ T, ∀ r, r ∈ f t → r ∈ f t' → t = t'
  | [], _, t, ht, _, _, _, _, _ => by cases ht
  | a :: T, hnd, t, ht, t', ht', r, hr, hr' => by
    have hnd' : (f a ++ T.flatMap f).Nodup := by simpa [List.flatMap_cons] using hnd
    obtain ⟨_, n2, n3⟩ := List.nodup_append.1 hnd'
    rcases List.mem_cons.1 ht with e1 | h1 <;> rcases List.mem_cons.1 ht' with e2 | h2
    · rw [e1, e2]
    · rw [e1] at hr
      exact absurd rfl (n3 r hr r (List.mem_flatMap.2 ⟨t', h2, hr'⟩))
    · rw [e2] at hr'
      exact absurd rfl (n3 r hr' r (List.mem_flatMap.2 ⟨t, h1, hr⟩))
    · exact flatMap_nodup_same f T n2 t h1 t' h2 r hr hr'

theorem triK_nodup : ∀ (T : List Tri), (T.flatMap Tri.regs).Nodup →
    (∀ t ∈ T, (t.K.filterMap Opt.aliasDst).Nodup) →
    (∀ t ∈ T, ∀ d ∈ t.K.filterMap Opt.aliasDst, d ∈ t.regs) → ∀ x, ((triK T x).filterMap Opt.aliasDst).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | t :: T, hnd, hn, hd, x => by
    have hnd' : (t.regs ++ T.flatMap Tri.regs).Nodup := by simpa [List.flatMap_cons] using hnd
    obtain ⟨_, n2, n3⟩ := List.nodup_append.1 hnd'
    show ((triK T x ++ at1 t.o t.K x).filterMap Opt.aliasDst).Nodup
    rw [List.filterMap_append]
    refine List.nodup_append.2 ⟨triK_nodup T n2 (fun t' h' => hn t' (List.mem_cons_of_mem _ h'))
      (fun t' h' => hd t' (List.mem_cons_of_mem _ h')) x, ?_, fun a ha b hb e => ?_⟩
    · unfold at1
      by_cases c : x = t.o
      · rw [if_pos c]; exact hn t List.mem_cons_self
      · rw [if_neg c]; exact List.nodup_nil
    · subst e
      obtain ⟨t', ht', _, hr'⟩ := triK_dst ha
      have hb' : a ∈ t.K.filterMap Opt.aliasDst := by
        unfold at1 at hb
        by_cases c : x = t.o
        · rw [if_pos c] at hb; exact hb
        · rw [if_neg c] at hb; simp at hb
      exact n3 a (hd t List.mem_cons_self a hb') a
        (List.mem_flatMap.2 ⟨t', ht', hd t' (List.mem_cons_of_mem _ ht') a hr'⟩) rfl

/-- **(RAW-ONCE) of the ops of the merges** (run 47): the ops in front of one block define no register twice,
and the ops in front of two blocks define no register in common: an op of a merge defines a register of the two
needs of its merge, and the needs of the merges name no register twice. -/
theorem triK_once {T : List Tri} (hnd : (T.flatMap Tri.regs).Nodup)
    (hn : ∀ t ∈ T, (t.K.filterMap Opt.aliasDst).Nodup)
    (hd : ∀ t ∈ T, ∀ d ∈ t.K.filterMap Opt.aliasDst, d ∈ t.regs) :
    (∀ x, ((triK T x).filterMap Opt.aliasDst).Nodup) ∧
    ∀ x y r, r ∈ (triK T x).filterMap Opt.aliasDst → r ∈ (triK T y).filterMap Opt.aliasDst → x = y :=
  ⟨triK_nodup T hnd hn hd, fun x y r hx hy => by
    obtain ⟨t, ht, ho, hr⟩ := triK_dst hx
    obtain ⟨t', ht', ho', hr'⟩ := triK_dst hy
    have e := flatMap_nodup_same Tri.regs T hnd t ht t' ht' r (hd t ht r hr) (hd t' ht' r hr')
    rw [← ho, ← ho', e]⟩

end Formalization.SkaModel.RunSpec

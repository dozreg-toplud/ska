import lemmas.Run.RunLaw

/-! # `+copy` and `+past-fork` at the `%6` of a goal without a need (track RN1, 2026-12-10)

The laws of the two arms, as far as the case `[%6 p q r]` of `$` of `+run` under `%done` and `%pick` uses them.

* `copyL_fork1`: `(copy first second)` (Hoon line 6325) when `second` is `[*sure [e]~ ~]` and no fork of `first`
  is at the block of `e`: one block, an empty hop to `then.first`, and the need of `first` with the fork `e`
  behind its forks.  No register is made, no op is put (`+copy-need-make-ops` against `[%none ~]`, line 6370),
  no entry is merged (`+copy-lazy`, line 6333).
* `pastFork_branch`: `(past-fork [*sure [[yes l0] [nuh l1]]~ ~] p)` (line 5758) is `[*sure [e]~ ~]` for a fork `e`
  at `yes` whose requests are those of `l0` at `yes` and of `l1` at `nuh`, with requests of `*sure` in front of
  each when `p` is hinted (`BranchFork`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## `+copy` -/

theorem put_put (m : TM Blob) (k : Nat) (a b : Blob) :
    HoonMap.put (HoonMap.put m k a) k b = HoonMap.put m k b := by
  apply TreapMap.ext
  intro x
  have e : ∀ (m : TM Blob) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  rw [e, e]
  simp only [HoonMap.get_put]
  split <;> rfl

theorem copyNeed_none (n : Need) (ops : List Pole) (g : Comp.Gen TM) :
    copyNeed n Need.none ops g = some ((n, ops), g) := by
  cases n <;> simp [copyNeed, pure, StateT.pure]

theorem mem_foldl_put (k : Nat) : ∀ (l : List Nat) (acc : LS),
    k ∈ HoonSet.toList (l.foldl HoonSet.put acc) ↔ k ∈ l ∨ k ∈ HoonSet.toList acc
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, mem_foldl_put k l, HoonSet.mem_put]
    simp only [List.mem_cons]
    constructor
    · intro h
      rcases h with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · intro h
      rcases h with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

/-- `+copy-lazy`'s `spin` over the forks of `first` when none of them is in the index: nothing is merged. -/
theorem mergeForks_none (idx : TM (ForkE LS)) : ∀ (f : List (ForkE LS)) (g : Comp.Gen TM),
    (∀ e ∈ f, HoonMap.get idx e.1.1 = none) → mergeForks idx f g = some (f, g)
  | [], _, _ => rfl
  | ((oy, y), (on, n)) :: rest, g, h => by
    have h1 : HoonMap.get idx oy = none := h ((oy, y), (on, n)) (by simp)
    have h2 := mergeForks_none idx rest g (fun e he => h e (by simp [he]))
    simp [mergeForks, h1, h2, bind, StateT.bind, pure, StateT.pure]

/-- `+copy-lazy` (line 6333) of a need and `[*sure [e]~ ~]`, no fork of the need at the block of `e`. -/
theorem copyLazyL_fork1 (o : Nat) (s1 : Sure LS) (f1 : List (ForkE LS)) (b1 : List (Nat × Lazy LS))
    (e2 : ForkE LS) (g : Comp.Gen TM) (B : Blob) (hd : g.drop = false) (hB : HoonMap.get g.blocks o = some B)
    (hk : ∀ e ∈ f1, e.1.1 ≠ e2.1.1) :
    copyLazyL o (mk s1 f1 b1) (mk Sure.bunt [e2] []) g =
      some (mk ⟨s1.ned, HoonSet.uni s1.lok HoonSet.empty⟩ (f1 ++ [e2]) b1,
        { g with blocks := HoonMap.put g.blocks o { B with body := [] ++ B.body } }) := by
  have hm : ∀ g' : Comp.Gen TM,
      mergeForks (index (Map := TM) (fun e : ForkE LS => e.1.1) [e2]) f1 g' = some (f1, g') :=
    fun g' => mergeForks_none _ f1 g' (fun e he => by
      simp [index, HoonMap.get_put, HoonMap.get_empty, hk e he])
  have hseen : seen (S := LS) (fun e : ForkE LS => e.1.1) f1 e2.1.1 = false := by
    simp only [seen, decide_eq_false_iff_not, mem_foldl_put, List.mem_map]
    rintro (⟨e, he, hee⟩ | h)
    · exact hk e he hee
    · exact HoonSet.mem_empty _ h
  cases f1 with
  | nil =>
    simp [copyLazyL, Lazy.sure, Lazy.fork, Lazy.bond, Sure.bunt, bind, StateT.bind, pure, StateT.pure,
      copyNeed_none, addOps, hd, hB]
  | cons a f1' =>
    simp [copyLazyL, Lazy.sure, Lazy.fork, Lazy.bond, Sure.bunt, bind, StateT.bind, pure, StateT.pure,
      copyNeed_none, addOps, hd, hB, hm, hseen]

/-- **`+copy` (line 6325)** of `first` and `[*sure [e]~ ~]`, no fork of `first` at the block of `e`: an empty hop
to `then.first` under a new label, and the need of `first` with the fork `e` behind its forks. -/
theorem copyL_fork1 (first : NextL LS) (e2 : ForkE LS) (g : Comp.Gen TM) (hd : g.drop = false)
    (hk : ∀ e ∈ first.laz.fork, e.1.1 ≠ e2.1.1) :
    copyL first (mk Sure.bunt [e2] []) g =
      some (⟨mk ⟨first.laz.sure.ned, HoonSet.uni first.laz.sure.lok HoonSet.empty⟩
          (first.laz.fork ++ [e2]) first.laz.bond, jmp0 g.bo⟩,
        { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo ⟨[], [], Termin.hop first.th⟩ }) := by
  obtain ⟨⟨s1, f1, b1⟩, th⟩ := first
  obtain ⟨re_, bo_, id_, drop_, blocks_, tags_, cond_⟩ := g
  simp only at hd
  subst hd
  simp only [Lazy.fork] at hk
  have h := copyLazyL_fork1 bo_ s1 f1 b1 e2
    ⟨re_, bo_ + 1, id_, false, HoonMap.put blocks_ bo_ ⟨[], [], Termin.hop th⟩, tags_, cond_⟩
    ⟨[], [], Termin.hop th⟩ rfl (by simp [HoonMap.get_put]) hk
  simp only [put_put, List.append_nil] at h
  simp [copyL, emit, oo, emir, bind, StateT.bind, pure, StateT.pure, h, Lazy.sure, Lazy.fork, Lazy.bond]

/-! ## `+past-fork` -/

/-- The fork `e` stands for the two branches: the need `l0` at `yes`, the need `l1` at `nuh`. -/
structure BranchFork (e : ForkE LS) (yes nuh : Nat) (l0 l1 : Lazy LS) : Prop where
  key : e.1.1 = yes
  /-- its requests: those of `l0` at `yes`, of `l1` at `nuh`, and requests of `*sure` at `yes` and `nuh` -/
  mem : ∀ v q, q ∈ aboutForks v [e] →
    (q.sur = Sure.bunt ∧ (q.o = yes ∨ q.o = nuh)) ∨ q ∈ about v yes l0 ∨ q ∈ about v nuh l1
  /-- at `yes`: requests of `*sure`, then the sure part of `l0` -/
  at_yes : yes ≠ nuh → ∀ v, (∀ q ∈ entries v l0, q.o ≠ yes) → (∀ q ∈ entries v l1, q.o ≠ yes) →
    ∃ Z, (aboutForks v [e]).filter (·.o == yes) = Z ++ [⟨yes, l0.sure, v⟩] ∧ ∀ q ∈ Z, ∀ m, fillReq m q = some m
  /-- at `nuh`: requests of `*sure`, then the sure part of `l1` -/
  at_nuh : yes ≠ nuh → ∀ v, (∀ q ∈ entries v l0, q.o ≠ nuh) → (∀ q ∈ entries v l1, q.o ≠ nuh) →
    ∃ Z, (aboutForks v [e]).filter (·.o == nuh) = Z ++ [⟨nuh, l1.sure, v⟩] ∧ ∀ q ∈ Z, ∀ m, fillReq m q = some m
  /-- elsewhere: the entries of `l0`, then those of `l1` -/
  at_other : ∀ v x, x ≠ yes → x ≠ nuh →
    (aboutForks v [e]).filter (·.o == x) = (entries v l0).filter (·.o == x) ++ (entries v l1).filter (·.o == x)
  /-- its registers: those of `l0`, then those of `l1` -/
  regs_eq : ∀ v, regsOf (aboutForks v [e]) = lazyRegs l0 ++ lazyRegs l1

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := beq_eq_false_iff_ne.2 h

theorem lazyRegs_bond1 (o : Nat) (l : Lazy LS) : lazyRegs (mk Sure.bunt [] [(o, l)]) = lazyRegs l := by
  rw [← regsOf_about (A 0) 0 (mk Sure.bunt [] [(o, l)]), ← regsOf_about (A 0) o l]
  simp [about, aboutForks, aboutBonds, regsOf, Sure.bunt, flattenNeed]

/-- The fork of the two branches as `+sect`'s caller makes it (line 4275). -/
theorem branchFork_plain (yes nuh : Nat) (l0 l1 : Lazy LS) : BranchFork ((yes, l0), (nuh, l1)) yes nuh l0 l1 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro v q hq
    simp only [aboutForks, List.append_nil, List.mem_append] at hq
    exact Or.inr hq
  · intro hne v h0 h1
    refine ⟨[], ?_, fun q hq => by cases hq⟩
    simp only [aboutForks, List.append_nil, List.filter_append, about_eq, List.filter_cons, beq_self_eq_true,
      if_true, filter_o_nil h0, filter_o_nil h1, beq_false_of_ne (Ne.symm hne)]
    simp
  · intro hne v h0 h1
    refine ⟨[], ?_, fun q hq => by cases hq⟩
    simp only [aboutForks, List.append_nil, List.filter_append, about_eq, List.filter_cons, beq_self_eq_true,
      if_true, filter_o_nil h0, filter_o_nil h1, beq_false_of_ne hne]
    simp
  · intro v x hy hn
    simp only [aboutForks, List.append_nil, List.filter_append, about_eq, List.filter_cons,
      beq_false_of_ne (Ne.symm hy), beq_false_of_ne (Ne.symm hn)]
    simp
  · intro v
    simp only [aboutForks, List.append_nil, regsOf_append, regsOf_about]

/-- The fork of the two branches after `+past-fork` of a hinted test (line 5758): each need in a bond at the
block of its branch. -/
theorem branchFork_past (yes nuh : Nat) (l0 l1 : Lazy LS) :
    BranchFork ((yes, mk Sure.bunt [] [(yes, l0)]), (nuh, mk Sure.bunt [] [(nuh, l1)])) yes nuh l0 l1 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro v q hq
    simp only [aboutForks, about, aboutBonds, List.append_nil, List.nil_append, List.mem_append,
      List.mem_cons] at hq
    rcases hq with (h | h) | (h | h)
    · exact Or.inl ⟨by rw [h], Or.inl (by rw [h])⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨by rw [h], Or.inr (by rw [h])⟩
    · exact Or.inr (Or.inr h)
  · intro hne v h0 h1
    refine ⟨[⟨yes, Sure.bunt, v⟩], ?_, fun q hq m => by
      simp only [List.mem_singleton] at hq; rw [hq]; exact fillReq_bunt m yes v⟩
    simp only [aboutForks, about, aboutBonds, List.append_nil, List.nil_append, List.filter_append, about_eq,
      List.filter_cons, beq_self_eq_true, if_true, filter_o_nil h0, filter_o_nil h1,
      beq_false_of_ne (Ne.symm hne)]
    simp
  · intro hne v h0 h1
    refine ⟨[⟨nuh, Sure.bunt, v⟩], ?_, fun q hq m => by
      simp only [List.mem_singleton] at hq; rw [hq]; exact fillReq_bunt m nuh v⟩
    simp only [aboutForks, about, aboutBonds, List.append_nil, List.nil_append, List.filter_append, about_eq,
      List.filter_cons, beq_self_eq_true, if_true, filter_o_nil h0, filter_o_nil h1, beq_false_of_ne hne]
    simp
  · intro v x hy hn
    simp only [aboutForks, about, aboutBonds, List.append_nil, List.nil_append, List.filter_append, about_eq,
      List.filter_cons, beq_false_of_ne (Ne.symm hy), beq_false_of_ne (Ne.symm hn)]
    simp
  · intro v
    simp only [aboutForks, List.append_nil, regsOf_append, regsOf_about, lazyRegs_bond1]

/-- **`+past-fork` (line 5758)** of the need of the two branches: `[*sure [e]~ ~]` for a fork `e` that stands
for them. -/
theorem pastFork_branch (cod : Bell → Option Bool) (yes nuh : Nat) (l0 l1 : Lazy LS) (p : Nomm) (lazy : Lazy LS)
    (h : pastFork cod (mk Sure.bunt [((yes, l0), (nuh, l1))] []) p = some lazy) :
    ∃ e, lazy = mk Sure.bunt [e] [] ∧ BranchFork e yes nuh l0 l1 := by
  unfold pastFork at h
  cases hh : hinted cod p with
  | none => rw [hh] at h; cases h
  | some c =>
    rw [hh] at h
    cases c with
    | false =>
      simp only [Option.some.injEq] at h
      exact ⟨_, h.symm, branchFork_plain yes nuh l0 l1⟩
    | true =>
      simp only [Lazy.sure, Lazy.fork, Lazy.bond, List.map_cons, List.map_nil, Option.some.injEq] at h
      exact ⟨_, h.symm, branchFork_past yes nuh l0 l1⟩

end Formalization.SkaModel.RunSpec

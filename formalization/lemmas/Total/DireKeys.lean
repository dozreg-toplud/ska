import lemmas.Total.Demand

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The bells that the driver gives a straight (track TOT, run twenty, task 1)

A `%dire` poke (`core/Statement.lean` has none: it is the poke that the interpreter's steps `+eval-top` and
`+eval-mook` issue, Hoon 10112, 10127, 10256, 10287, 10358) names its bell.  Nothing says that the bell is one of
the code table.  So the invariant of the state must say that A KEY OF `nary.cache` AND OF `mono.cache` HAS CODE
(`InvXD`, `DirePoke.lean`): with it a hit of a cache at the bell asked gives the bell code, and `+scc-of` of a bell
with code keeps `SccsOK`.

This file is the driver's half of that clause, with NO hypothesis on the table: whatever `Drv.compileScc`,
`Drv.compileAll`, `Drv.compileUnary`, `demandRun` return, a bell with a straight in the `nary` they leave had one
before, or the table gives it a nomm of `+inlined` (`KeysIn`).  The only writer of `nary` is the final pass
(`Drv.final`, Hoon 3647), and `member` at `%done` starts with `(inlined b ..)` (`Drv.doneMember`).

No file of `lemmas/Fin` is edited; of it only the model `FinEnvDef.lean` is read. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

/-- A fold in `Option` keeps a relation that is reflexive and transitive and that every step keeps. -/
theorem foldlM_rel {α β : Type} {f : α → β → Option α} {P : α → α → Prop} (hrefl : ∀ a, P a a)
    (htrans : ∀ a b c, P a b → P b c → P a c) (hstep : ∀ a b a', f a b = some a' → P a a') :
    ∀ (l : List β) (a a' : α), l.foldlM f a = some a' → P a a'
  | [], a, a', h => by
    have e : some a = some a' := h
    cases e
    exact hrefl a
  | b :: l, a, a', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨a1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact htrans _ _ _ (hstep _ _ _ h1) (foldlM_rel hrefl htrans hstep l a1 a' h2)

/-- **A bell with a straight in `new` has one in `old`, or the table gives it a nomm of `+inlined`.** -/
def KeysIn (T : Drv.Tab) (old new : Drv.Tbl (Straight TM)) : Prop :=
  ∀ k, (Drv.get new k).isSome = true → (Drv.get old k).isSome = true ∨ (T.inl k).isSome = true

theorem KeysIn.refl (T : Drv.Tab) (l : Drv.Tbl (Straight TM)) : KeysIn T l l := fun _ h => Or.inl h

theorem KeysIn.trans {T : Drv.Tab} {a b c : Drv.Tbl (Straight TM)} (h1 : KeysIn T a b) (h2 : KeysIn T b c) :
    KeysIn T a c := fun k hk => (h2 k hk).elim (h1 k) Or.inr

/-! ## The sweeps do not write `nary` -/

theorem sweepMember_nary {T : Drv.Tab} {scc : List Bell} {must keep : Bool} {top : Drv.Tbl NeedOrd} {b : Bell}
    {ml : Drv.Tbl NeedOrd} {c : Drv.Cache} {r : SweepOut × Drv.Tbl NeedOrd × Drv.Cache}
    (h : Drv.sweepMember T scc must keep top b ml c = some r) : r.2.2.nary = c.nary := by
  obtain ⟨_, _, _, e⟩ := sweepMember_inv h
  rw [e]

theorem mayOne_nary {T : Drv.Tab} {scc : List Bell} {x y : Drv.SwSt} {b : Bell}
    (h : Drv.mayOne T scc x b = some y) : y.2.1.nary = x.2.1.nary := by
  unfold Drv.mayOne at h
  obtain ⟨⟨o, ml', c'⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sweepMember_nary hr

theorem sweepOne_nary {T : Drv.Tab} {scc : List Bell} {top : Drv.Tbl NeedOrd} {x y : Drv.Tick × Drv.SwSt}
    {b : Bell} (h : Drv.sweepOne T scc top x b = some y) : y.2.2.1.nary = x.2.2.1.nary := by
  rw [sweepOne_eq] at h
  split at h
  · cases h
    rfl
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact sweepMember_nary hr

theorem sweepLoop_nary {T : Drv.Tab} {scc order : List Bell} {top : Drv.Tbl NeedOrd} : ∀ (fuel : Nat)
    (st : Drv.Tick) (x r : Drv.SwSt), Drv.sweepLoop T scc order top fuel st x = some r → r.2.1.nary = x.2.1.nary
  | 0, _, _, _, h => by simp [Drv.sweepLoop] at h
  | k + 1, st, x, r, h => by
    rw [Drv.sweepLoop] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    have e : y.2.2.1.nary = x.2.1.nary :=
      foldlM_rel (P := fun a b : Drv.Tick × Drv.SwSt => b.2.2.1.nary = a.2.2.1.nary) (fun _ => rfl)
        (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ h => sweepOne_nary h) order (st, x) y hy
    split at h
    · cases h
      rfl
    · exact (sweepLoop_nary k _ _ _ h).trans e

/-! ## The final pass -/

theorem doneMember_inl {T : Drv.Tab} {scc : List Bell} {keep : Bool} {b : Bell} {ml : Drv.Tbl NeedOrd}
    {c : Drv.Cache} {r : MemOut TM × Drv.Tbl NeedOrd × Drv.Cache} (h : Drv.doneMember T scc keep b ml c = some r) :
    r.2.2.nary = c.nary ∧ (T.inl b).isSome = true := by
  unfold Drv.doneMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨nm, hnm, o, _, rfl⟩ := h
  exact ⟨rfl, by rw [hnm]; rfl⟩

theorem finalOne_keys {T : Drv.Tab} {scc : List Bell} {keep : Bool} {x y : Drv.FinSt} {b : Bell}
    (h : Drv.finalOne T scc keep x b = some y) :
    y.2.2.1.nary = x.2.2.1.nary ∧
      ∀ k, (Drv.get y.2.1 k).isSome = true → (Drv.get x.2.1 k).isSome = true ∨ (T.inl k).isSome = true := by
  unfold Drv.finalOne at h
  obtain ⟨⟨o, ml', c'⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e, hi⟩ := doneMember_inl hr
  refine ⟨e, fun k hk => ?_⟩
  have hk' : (Drv.get (Drv.put x.2.1 b o.str) k).isSome = true := hk
  by_cases ek : b = k
  · subst ek
    exact Or.inr hi
  · rw [get_put_ne _ ek] at hk'
    exact Or.inl hk'

/-- **The final pass gives a straight to bells that `+inlined` gives a nomm.** -/
theorem final_keys {T : Drv.Tab} {scc : List Bell} {keep : Bool} {ml : Drv.Tbl NeedOrd} {c : Drv.Cache}
    {log : List Drv.Ev} {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (h : Drv.final T scc keep ml c log = some r) : KeysIn T c.nary r.2.1.nary := by
  unfold Drv.final at h
  obtain ⟨⟨ml', fin, c', log'⟩, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e, hk⟩ := foldlM_rel
    (P := fun a b : Drv.FinSt => b.2.2.1.nary = a.2.2.1.nary ∧
      ∀ k, (Drv.get b.2.1 k).isSome = true → (Drv.get a.2.1 k).isSome = true ∨ (T.inl k).isSome = true)
    (fun _ => ⟨rfl, fun _ h => Or.inl h⟩)
    (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, fun k hk => (h2.2 k hk).elim (h1.2 k) Or.inr⟩)
    (fun _ _ _ h => finalOne_keys h) scc (ml, [], c, log) (ml', fin, c', log') hx
  have e' : c'.nary = c.nary := e
  intro k hkk
  have h1 : (Drv.get (fin ++ c'.nary) k).isSome = true := hkk
  rw [get_append] at h1
  cases hf : Drv.get fin k with
  | some s =>
    rcases hk k (by show (Drv.get fin k).isSome = true; rw [hf]; rfl) with h2 | h2
    · cases h2
    · exact Or.inr h2
  | none =>
    rw [hf] at h1
    have h2 : (Drv.get c'.nary k).isSome = true := h1
    rw [e'] at h2
    exact Or.inl h2

/-! ## The driver -/

/-- **`+compile-scc-in` gives a straight to bells that `+inlined` gives a nomm.** -/
theorem compileScc_keys {T : Drv.Tab} {n : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (h : Drv.compileScc T n scc order c log = some r) :
    KeysIn T c.nary r.2.1.nary := by
  unfold Drv.compileScc at h
  split at h
  · cases h
    exact KeysIn.refl _ _
  · split at h
    · exact final_keys h
    · obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      have e1 : m.2.1.nary = c.nary :=
        foldlM_rel (P := fun a b : Drv.SwSt => b.2.1.nary = a.2.1.nary) (fun _ => rfl)
          (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ h => mayOne_nary h) order ([], c, log) m hm
      have e2 : x.2.1.nary = m.2.1.nary := sweepLoop_nary _ _ ([], m.2.1, m.2.2) x hx
      have h3 := final_keys h
      rw [e2, e1] at h3
      exact h3

theorem compileAll_keys {T : Drv.Tab} {n : Nat} : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev) (r : Drv.Cache × List Drv.Ev), Drv.compileAll T n l c log = some r →
    KeysIn T c.nary r.1.nary
  | [], c, log, r, h => by
    have e : some (c, log) = some r := h
    cases e
    exact KeysIn.refl _ _
  | (scc, order) :: l, c, log, r, h => by
    rw [Drv.compileAll] at h
    obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact (compileScc_keys h1).trans (compileAll_keys l _ _ _ h2)

/-- **`+compile-unary`**: the bells it gives a straight, and it returns only at a bell with code. -/
theorem compileUnary_keys {T : Drv.Tab} {n : Nat} {scc order : List Bell} {func : Bell} {c : Drv.Cache}
    {log : List Drv.Ev} {u : Straight TM × Drv.Cache × List Drv.Ev}
    (h : Drv.compileUnary T n scc order func c log = some u) :
    KeysIn T c.nary u.2.1.nary ∧ (T.code func).isSome = true := by
  unfold Drv.compileUnary at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nm, hnm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨compileScc_keys hr, by rw [hnm]; rfl⟩

/-! ## The cache that is kept -/

theorem pruneC_keys {c0 c : Drv.Cache} {keep : List Bell} {k : Bell}
    (h : (Drv.get (pruneC c0 c keep).nary k).isSome = true) : (Drv.get c.nary k).isSome = true := by
  unfold pruneC at h
  rw [get_filter_key (fun b => (Drv.get c0.nary b).isSome || decide (b ∈ keep))] at h
  split at h
  · exact h
  · cases h

/-- A bell kept keeps its straight. -/
theorem pruneC_get_keep {c0 c : Drv.Cache} {keep : List Bell} {k : Bell} (hk : k ∈ keep) :
    Drv.get (pruneC c0 c keep).nary k = Drv.get c.nary k := by
  unfold pruneC
  rw [get_filter_key (fun b => (Drv.get c0.nary b).isSome || decide (b ∈ keep))]
  simp [hk]

/-- The roots are wanted. -/
theorem mem_wanted_roots {roots : List Bell} {x : Bell} (hx : x ∈ roots) :
    ∀ edges : List (List Bell × List Bell), x ∈ wanted edges roots
  | [] => hx
  | e :: l => by
    show x ∈ (if e.1.any (fun m => decide (m ∈ wanted l roots)) then e.1 ++ (e.2 ++ wanted l roots)
      else wanted l roots)
    split
    · exact List.mem_append_right _ (List.mem_append_right _ (mem_wanted_roots hx l))
    · exact mem_wanted_roots hx l

theorem compileAllD_keys {T : Drv.Tab} {n : Nat} {l : List (List Bell × List Bell)} {c : Drv.Cache}
    {log : List Drv.Ev} {q : (Drv.Cache × List Drv.Ev) × List (List Bell × List Bell)}
    (h : compileAllD T n l c log = some q) : KeysIn T c.nary q.1.1.nary := by
  have h1 : Drv.compileAll T n l c log = some q.1 := by
    rw [← compileAllD_fst, h]
    rfl
  exact compileAll_keys _ _ _ _ h1

/-- **`demandRun`**: the bells it gives a straight, and it returns only at a bell with code. -/
theorem demandRun_keys {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {cands scc order : List Bell}
    {func : Bell} {c : Drv.Cache} {u : Straight TM × Drv.Cache × List Drv.Ev}
    (h : demandRun T n pl cands scc order func c = some u) :
    KeysIn T c.nary u.2.1.nary ∧ (T.code func).isSome = true := by
  unfold demandRun at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u0, hu0, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h2, h3⟩ := compileUnary_keys hu0
  exact ⟨fun k hk => ((compileAllD_keys hq).trans h2) k (pruneC_keys hk), h3⟩

end Formalization.SkaModel.Total

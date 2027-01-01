import proofs.Sound.Compile.FinEnvSrc
import proofs.Total.DrvFinal

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The totality track's statics at the compiles of a RETURNED run of the driver

The law (SHAPE-SIM) of one compile (`simAt_member`, `FinShapeSimDrv.lean`) takes the statics of `proofs/Total` at the
state of the compile: `Total.TabOK T`, `Total.Members T order`, `Total.OrderOK T scc order c0.nary`, a `map-local` of
strictly normal shapes, the `nary.cache` of the start of the SCC.  `proofs/Total` proves that the driver RETURNS
under them (`Total.compileScc_ret`, `Total.compileAll_ret'`, with (SOFT-RET)).  The folds over a list of SCCs ((ENV)
`compileAll_rd`, (NEED-TAB) `compileAll_tab_from`) run over a run that HAS returned, so they need the same statics at
every state of a given return, with no (SOFT-RET).  That is this file:

* `DrvAt T scc ml c b`: the statics of one compile by arguments of the member `b` at the driver's state;
* `finalOne_stat`, `finalFold_stat`, `final_stat`: the final pass keeps a `map-local` of strictly normal shapes
  and the `nary.cache`; its straights have strictly normal needs (`Total.memberDone_snorm`) and cover the SCC;
* `sweeps_stat`: the state that the sweeps hand to the final pass has a `map-local` of strictly normal shapes and
  the `nary.cache` of the start (`Total.mayFold_at`, `Total.sweepLoop_at`: at the given return, with no premise
  that a compile returns);
* `compileScc_stat`: `nary.cache` behind `+compile-scc-in` keeps strictly normal needs, keeps its bells and has
  the members of the SCC;

Nothing of `proofs/Total` is edited.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- An invariant of a fold whose step may use that the element is of the list. -/
theorem foldlM_inv_mem {σ α : Type} (f : σ → α → Option σ) (P : σ → Prop) :
    ∀ (l : List α) (s s' : σ), (∀ s a s', a ∈ l → P s → f s a = some s' → P s') → P s →
      l.foldlM f s = some s' → P s'
  | [], s, s', _, hs, h => by rw [List.foldlM_nil] at h; cases h; exact hs
  | a :: l, s, s', hf, hs, h => by
    rw [List.foldlM_cons] at h
    cases e : f s a with
    | none => rw [e] at h; cases h
    | some s1 =>
      rw [e] at h
      exact foldlM_inv_mem f P l s1 s' (fun s a s' ha => hf s a s' (List.mem_cons_of_mem _ ha))
        (hf s a s1 List.mem_cons_self hs e) h

/-- A `map-local` of strictly normal shapes. -/
abbrev MlN (ml : Tbl NeedOrd) : Prop := ∀ k n, get ml k = some n → Total.SNormO n

/-- **The statics of one compile by arguments of the driver**, at the state `scc ml c` and the member `b`: the
members of the SCC are bells of the table that `+inlined` answers ((T-MEMBER)), the callees asked outside the SCC
are in the `nary.cache` of the start of the SCC with strictly normal needs ((ORDER)), `map-local` holds strictly
normal shapes, `nary.cache` is that of the start of the SCC, and `rets.cache` covers the members (`RetsCover`). -/
def DrvAt (T : Tab) (scc : List Bell) (ml : Tbl NeedOrd) (c : Cache) (b : Bell) : Prop :=
  ∃ (order : List Bell) (c0 : Cache), Total.Members T order ∧ Total.OrderOK T scc order c0.nary ∧ b ∈ order ∧
    MlN ml ∧ c.nary = c0.nary ∧ RetsCover T c order

/-! ## The final pass -/

theorem finalOne_stat {T : Tab} {scc : List Bell} {keep : Bool} {x x' : FinSt} {b : Bell} (hml : MlN x.1)
    (h : finalOne T scc keep x b = some x') :
    MlN x'.1 ∧ x'.2.2.1.nary = x.2.2.1.nary ∧ ∃ s, x'.2.1 = put x.2.1 b s ∧ Total.SNormO s.need := by
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hd, rfl⟩ := h
  obtain ⟨nm, mi, o', hinl, -, hm, he⟩ := doneMember_some.mp hd
  simp only [Prod.mk.injEq] at he
  obtain ⟨ho, rfl, rfl⟩ := he
  subst o
  have hn := Total.memberDone_snorm hm (fun p hp => hml b p hp)
  refine ⟨fun k n hk => ?_, rfl, o'.str, rfl, hn⟩
  change get (put x.1 b o'.str.need) k = some n at hk
  rw [get_put] at hk
  by_cases e : b = k
  · rw [ite_eq_left e] at hk; cases hk; exact hn
  · rw [ite_eq_right e] at hk; exact hml k n hk

/-- The fold of the final pass, at a given return. -/
theorem finalFold_stat {T : Tab} {scc : List Bell} {keep : Bool} : ∀ (l : List Bell) (x y : FinSt),
    MlN x.1 → Total.NaryOK x.2.1 → l.foldlM (finalOne T scc keep) x = some y →
    MlN y.1 ∧ y.2.2.1.nary = x.2.2.1.nary ∧ Total.NaryOK y.2.1 ∧
      ∀ k, (get x.2.1 k).isSome = true ∨ k ∈ l → (get y.2.1 k).isSome = true
  | [], x, y, hml, hf, h => by
    rw [List.foldlM_nil] at h
    cases h
    exact ⟨hml, rfl, hf, fun k hk => hk.elim id (fun h => nomatch h)⟩
  | b :: l, x, y, hml, hf, h => by
    rw [List.foldlM_cons] at h
    cases e : finalOne T scc keep x b with
    | none => rw [e] at h; cases h
    | some x1 =>
      rw [e] at h
      obtain ⟨m1, n1, s, hs, hsn⟩ := finalOne_stat hml e
      have hf1 : Total.NaryOK x1.2.1 := by
        intro k s' hk
        rw [hs, get_put] at hk
        by_cases ek : b = k
        · rw [ite_eq_left ek] at hk; cases hk; exact hsn
        · rw [ite_eq_right ek] at hk; exact hf k s' hk
      obtain ⟨m2, n2, f2, g2⟩ := finalFold_stat l x1 y m1 hf1 h
      refine ⟨m2, n2.trans n1, f2, fun k hk => g2 k ?_⟩
      by_cases ek : b = k
      · left; rw [hs, get_put, ite_eq_left ek]; rfl
      · rcases hk with hk | hk
        · left; rw [hs, get_put, ite_eq_right ek]; exact hk
        · rcases List.mem_cons.mp hk with hk | hk
          · exact absurd hk.symm ek
          · exact Or.inr hk

/-- **What `final` leaves, at a given return**: the straights of the members in front of `nary.cache`, each with a
strictly normal need. -/
theorem final_stat {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hml : MlN ml)
    (h : final T scc keep ml c log = some (fin, c', log')) :
    c'.nary = fin ++ c.nary ∧ Total.NaryOK fin ∧ ∀ a ∈ scc, (get fin a).isSome = true := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨-, hn, hq, hall⟩ := finalFold_stat scc (ml, [], c, log) _ hml (fun _ _ h => by cases h) hf
  refine ⟨?_, hq, fun a ha => hall a (Or.inr ha)⟩
  show fin1 ++ c1.nary = fin1 ++ c.nary
  rw [show c1.nary = c.nary from hn]

/-! ## The sweeps -/

/-- **The state the sweeps hand to the final pass, at a given return**: a `map-local` of strictly normal shapes
and the `nary.cache` of the start. -/
theorem sweeps_stat {T : Tab} {scc order : List Bell} (ht : Total.TabOK T) (hm : Total.Members T order)
    {c : Cache} (ho : Total.OrderOK T scc order c.nary) {log : List Ev} {m : SwSt} {fuel : Nat} {x : SwSt}
    (hmay : (order ++ order).foldlM (mayOne T scc) ([], c, log) = some m)
    (hx : sweepLoop T scc order m.1 fuel ⟨false, 0, 0, [], []⟩ ([], m.2.1, m.2.2) = some x) :
    MlN x.1 ∧ x.2.1.nary = c.nary := by
  have hmc : m.2.1.nary = c.nary := Total.mayFold_at (order ++ order) ([], c, log) m hmay
  obtain ⟨hxn, hxc⟩ := Total.sweepLoop_at fuel _ ([], m.2.1, m.2.2) x (fun _ _ h => by cases h) hx
  exact ⟨hxn, hxc.trans hmc⟩

/-- The sweeps do not write `rets.cache`. -/
theorem sweeps_rets {T : Tab} {scc order : List Bell} {c : Cache} {log : List Ev} {m : SwSt} {fuel : Nat} {x : SwSt}
    (hmay : (order ++ order).foldlM (mayOne T scc) ([], c, log) = some m)
    (hx : sweepLoop T scc order m.1 fuel ⟨false, 0, 0, [], []⟩ ([], m.2.1, m.2.2) = some x) :
    x.2.1.rets = c.rets := by
  have e1 : x.2.1.rets = m.2.1.rets := sweepLoop_rets fuel _ ([], m.2.1, m.2.2) x hx
  have e2 : m.2.1.rets = c.rets :=
    foldlM_keep (mayOne T scc) (fun s : SwSt => s.2.1.rets) (fun _ _ _ h => mayOne_rets h) (order ++ order)
      ([], c, log) m hmay
  exact e1.trans e2

/-! ## One SCC, the list -/

/-- **`nary.cache` behind `+compile-scc-in`, at a given return**: strictly normal needs, the bells it had, and
the members of the SCC. -/
theorem compileScc_stat {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (ht : Total.TabOK T) (hm : Total.Members T order)
    (ho : Total.OrderOK T scc order c.nary) (hn : Total.NaryOK c.nary)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) :
    Total.NaryOK c'.nary ∧ ∀ k, (get c.nary k).isSome = true ∨ k ∈ scc → (get c'.nary k).isSome = true := by
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [ite_eq_left hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨hn, fun k hk => hk.elim id (fun hk => List.all_eq_true.mp hall k hk)⟩
  · rw [ite_eq_right hall] at h
    have key : ∀ (keep : Bool) (ml : Tbl NeedOrd) (c1 : Cache) (log1 : List Ev), MlN ml → c1.nary = c.nary →
        final T scc keep ml c1 log1 = some (fin, c', log') →
        Total.NaryOK c'.nary ∧ ∀ k, (get c.nary k).isSome = true ∨ k ∈ scc → (get c'.nary k).isSome = true := by
      intro keep ml c1 log1 hml hc1 hf
      obtain ⟨e, hq, hcov⟩ := final_stat hml hf
      rw [hc1] at e
      refine ⟨fun k s hk => ?_, fun k hk => ?_⟩
      · rw [e, get_append] at hk
        cases h1 : get fin k with
        | some s' => rw [h1] at hk; cases hk; exact hq k _ h1
        | none => rw [h1] at hk; exact hn k s hk
      · rw [e, get_append]
        cases h1 : get fin k with
        | some s' => rfl
        | none =>
          rcases hk with hk | hk
          · exact hk
          · have := hcov k hk
            rw [h1] at this
            cases this
    by_cases hal : alone T scc = true
    · rw [ite_eq_left hal] at h
      exact key false [] c log (fun _ _ h => by cases h) rfl h
    · rw [ite_eq_right hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hmay, x, hx, hf⟩ := h
      obtain ⟨hxn, hxc⟩ := sweeps_stat ht hm ho hmay hx
      exact key true x.1 x.2.1 x.2.2 hxn hxc hf

/-- **What the folds take of a list of SCCs** beside `Total.TabOK T`: (T-MEMBER) of every SCC, (L-ORDER) of the list
from the bells of the cache, strictly normal needs in the cache, and the cover of `rets.cache` (`RetsCover`: an entry
for every member of every SCC of the list and for every callee of a member's inlined nomm; `member` and `+lay-of`
of the sweeps read it, and `+compile-scc-in` does not write it, `compileScc_rets`).  They are the premises of
`Total.compileAll_ret'` without (L-SAME) and (SOFT-RET). -/
structure ListStat (T : Tab) (l : List (List Bell × List Bell)) (c : Cache) : Prop where
  mem : ∀ so, so ∈ l → Total.Members T so.2
  ord : Total.ListOrder T l (fun k => (get c.nary k).isSome = true)
  nary : Total.NaryOK c.nary
  rets : ∀ so, so ∈ l → RetsCover T c so.2

/-- The cover of `rets.cache` of the first SCC of the list. -/
theorem ListStat.cover {T : Tab} {scc order : List Bell} {l : List (List Bell × List Bell)} {c : Cache}
    (h : ListStat T ((scc, order) :: l) c) : RetsCover T c order :=
  h.rets (scc, order) List.mem_cons_self

/-- (ORDER) of the first SCC of the list. -/
theorem ListStat.order {T : Tab} {scc order : List Bell} {l : List (List Bell × List Bell)} {c : Cache}
    (h : ListStat T ((scc, order) :: l) c) : Total.OrderOK T scc order c.nary :=
  fun b hb nm hi k hk hh hs => by
    have := h.ord.1 b hb nm hi k hk hh hs
    obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp this
    exact ⟨s, hs', h.nary k s hs'⟩

/-- The statics of the rest of the list behind the compile of its first SCC. -/
theorem ListStat.tail {T : Tab} {fuel : Nat} {scc order : List Bell} {l : List (List Bell × List Bell)}
    {c : Cache} {log : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (ht : Total.TabOK T)
    (h : ListStat T ((scc, order) :: l) c) (hc : compileScc T fuel scc order c log = some (fin, c', log')) :
    ListStat T l c' := by
  obtain ⟨p1, p2⟩ := compileScc_stat ht (h.mem _ List.mem_cons_self) h.order h.nary hc
  exact ⟨fun so hso => h.mem so (List.mem_cons_of_mem _ hso), Total.ListOrder.mono l p2 h.ord.2, p1,
    fun so hso => (h.rets so (List.mem_cons_of_mem _ hso)).of_rets (compileScc_rets hc)⟩

theorem listOrder_left {T : Tab} : ∀ (l1 l2 : List (List Bell × List Bell)) (P : Bell → Prop),
    Total.ListOrder T (l1 ++ l2) P → Total.ListOrder T l1 P
  | [], _, _, _ => trivial
  | (_, _) :: l1, l2, _, h => ⟨h.1, listOrder_left l1 l2 _ h.2⟩

/-- The statics of a front part of the list. -/
theorem ListStat.left {T : Tab} {l l' : List (List Bell × List Bell)} {c : Cache} (h : ListStat T (l ++ l') c) :
    ListStat T l c :=
  ⟨fun so hso => h.mem so (List.mem_append_left _ hso), listOrder_left l l' _ h.ord, h.nary,
    fun so hso => h.rets so (List.mem_append_left _ hso)⟩

/-- The statics of the rest of the list behind a run of the driver on a front part of it. -/
theorem ListStat.run {T : Tab} (ht : Total.TabOK T) {fuel : Nat} : ∀ {l l' : List (List Bell × List Bell)}
    {c : Cache} {log : List Ev} {c' : Cache} {log' : List Ev}, ListStat T (l ++ l') c →
    compileAll T fuel l c log = some (c', log') → ListStat T l' c'
  | [], _, _, _, _, _, hs, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hs
  | (scc, order) :: l, l', c, log, c', log', hs, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    exact ListStat.run ht (ListStat.tail ht hs h1) h2

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
end Axioms

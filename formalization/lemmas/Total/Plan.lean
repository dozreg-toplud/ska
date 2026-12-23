import lemmas.Total.DrvFinal

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The order premises of the driver go: a list of SCCs from a rank of the asks (track TOT, run fourteen, task 2)

The Hoon has no list of SCCs: a callee outside the SCC is compiled ON DEMAND (`+callee-need` 4575,
`+callee-compiled` 4590 to 4598, from inside `+run` and `+run-shape`).  The model `Drv.compileAll` takes a list,
callees first, and `compileAll_ret` / `compileUnary_ret` (`DrvFinal.lean`) took two premises on that list:
(L-ORDER) `ListOrder` and (U-ORDER).  (U-ORDER) was false at 16 of the 73 bells of the tie table when the list is
the one the Hoon's driver left behind a compile by arguments (a `func` whose code by subject names a callee that
`+inlined` took out of the code by arguments).

This file BUILDS the list, so both premises go.  What is assumed instead is a statement on the table alone:

* **(T-RANK)**, `AskRank T S rk`, OURS: `S b` is the SCC of `b` with its two orders (`+scc-of`, and `order`), `b` is
  one of its members, and the bells that a compile asks the need of go DOWN in the rank `rk` when they leave the
  SCC: the asks of the inlined nomm of a member (`needB`: the direct callees, and the `%mean` arms where
  `+mean-konst` gives nothing; hot jets left out), and the direct callees of the code nomm of the bell itself (what
  `+compile-unary` asks at mono `&`).

The list (`plan`): the SCCs of the asks of `S b`, each with its own plan in front, then `S b`: the postorder of the
asks.  An SCC may occur more than once; at a later occurrence `Drv.compileScc` takes its first branch (every
member is cached, Hoon 3469 to 3472), which is what `+callee-compiled` does at a second ask (4593).  The fuel of
`plan` is the rank.

Results:

* `plan_order`: `ListOrder T (plan T S n b) P` for every `P`, when `rk b ≤ n`;
* `compileAll_ret'`: `compileAll_ret` with the cache it ends in (strictly normal needs, every bell of the list);
* **`compilePlan_ret`**: `Drv.compileAll` returns on `plan T S n b`, with no premise on the list;
* **`compileUnaryAll_ret`**: for EVERY `func` of the code table, `Drv.compileAll` on `planU T S n func` and then
  `Drv.compileUnary` of `func` return, with no (L-ORDER) and no (U-ORDER).

No file of `lemmas/Fin` is edited; of it only the model `FinEnvDef.lean` is read. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## The asks -/

/-- **The bells that the compiles of the members of an SCC ask the need of, outside the SCC**: `needB` of the
inlined nomm of every member, hot jets and the members left out. -/
def asksOf (T : Drv.Tab) (so : List Bell × List Bell) : List Bell :=
  so.2.flatMap fun m => match T.inl m with
    | some nm => (needB (Drv.konS T) nm).filter fun k => (T.hot k).isNone && !decide (k ∈ so.1)
    | Option.none => []

/-- **The bells that the compile by subject of `func` asks the need of, outside its SCC**: the direct callees of
its code nomm, hot jets and the members left out. -/
def asksU (T : Drv.Tab) (S : Bell → List Bell × List Bell) (func : Bell) : List Bell :=
  match T.code func with
  | some nm => (infoB nm).filter fun k => (T.hot k).isNone && !decide (k ∈ (S func).1)
  | Option.none => []

theorem mem_asksOf {T : Drv.Tab} {so : List Bell × List Bell} {m : Bell} {nm : Nomm} {k : Bell}
    (hm : m ∈ so.2) (hi : T.inl m = some nm) (hk : k ∈ needB (Drv.konS T) nm) (hh : T.hot k = Option.none)
    (hs : k ∉ so.1) : k ∈ asksOf T so := by
  unfold asksOf
  refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
  rw [hi]
  refine List.mem_filter.mpr ⟨hk, ?_⟩
  simp [hh, hs]

theorem asksOf_mem {T : Drv.Tab} {so : List Bell × List Bell} {k : Bell} (h : k ∈ asksOf T so) :
    ∃ m nm, m ∈ so.2 ∧ T.inl m = some nm ∧ k ∈ needB (Drv.konS T) nm ∧ T.hot k = Option.none ∧ k ∉ so.1 := by
  unfold asksOf at h
  obtain ⟨m, hm, hk⟩ := List.mem_flatMap.mp h
  cases hi : T.inl m with
  | none => rw [hi] at hk; cases hk
  | some nm =>
    rw [hi] at hk
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hk
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    exact ⟨m, nm, hm, hi, h1, h2.1, h2.2⟩

theorem mem_asksU {T : Drv.Tab} {S : Bell → List Bell × List Bell} {func : Bell} {nm : Nomm} {k : Bell}
    (hc : T.code func = some nm) (hk : k ∈ infoB nm) (hh : T.hot k = Option.none) (hs : k ∉ (S func).1) :
    k ∈ asksU T S func := by
  unfold asksU
  rw [hc]
  refine List.mem_filter.mpr ⟨hk, ?_⟩
  simp [hh, hs]

theorem asksU_mem {T : Drv.Tab} {S : Bell → List Bell × List Bell} {func : Bell} {k : Bell}
    (h : k ∈ asksU T S func) :
    ∃ nm, T.code func = some nm ∧ k ∈ infoB nm ∧ T.hot k = Option.none ∧ k ∉ (S func).1 := by
  unfold asksU at h
  cases hc : T.code func with
  | none => rw [hc] at h; cases h
  | some nm =>
    rw [hc] at h
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    exact ⟨nm, rfl, h1, h2.1, h2.2⟩

/-! ## The rank -/

/-- **(T-RANK)**, OURS, a statement on the table alone (with `S`, what `+scc-of` and `order` give a bell): a bell is
a member of its SCC, and an ask that leaves the SCC goes down in the rank.  `down`: the asks of the inlined nomm of
a member (`+callee-need` inside `+run` and `+run-shape` of a compile by arguments).  `downU`: the direct callees of
the code nomm of the bell (`+callee-need` inside `+run` of `+compile-unary`, mono `&`).  Row `tRank`
(`total/t14/rows/Pl1.lean`): 0 false on the 83 bells of the tie table, with the rank computed there; control (every
bell alone in its SCC): false at the SCCs of more than one member. -/
structure AskRank (T : Drv.Tab) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) : Prop where
  self : ∀ b, b ∈ (S b).1
  down : ∀ b k, k ∈ asksOf T (S b) → rk k < rk b
  downU : ∀ b k, k ∈ asksU T S b → rk k < rk b

/-! ## The list -/

/-- **The list of SCCs for a compile of the SCC of `b`**: the plans of its asks, then the SCC.  `n` bounds the
rank. -/
def plan (T : Drv.Tab) (S : Bell → List Bell × List Bell) : Nat → Bell → List (List Bell × List Bell)
  | 0, b => [S b]
  | n + 1, b => (asksOf T (S b)).flatMap (plan T S n) ++ [S b]

/-- **The list of SCCs in front of `+compile-unary` of `func`**: the plans of the asks of its code by subject and
of the asks of its SCC.  (`Drv.compileUnary` compiles the SCC of `func` itself.) -/
def planU (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (func : Bell) : List (List Bell × List Bell) :=
  (asksU T S func ++ asksOf T (S func)).flatMap (plan T S n)

theorem plan_last (T : Drv.Tab) (S : Bell → List Bell × List Bell) : ∀ (n : Nat) (b : Bell), S b ∈ plan T S n b
  | 0, _ => List.mem_singleton.mpr rfl
  | _ + 1, _ => List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- Every SCC of a plan is the SCC of `b` or of an ask, of an ask of an ask, and so on: here, of a bell that
satisfies whatever `b` satisfies and the asks keep. -/
theorem plan_mem {T : Drv.Tab} {S : Bell → List Bell × List Bell} {Q : Bell → Prop}
    (hq : ∀ b k, Q b → k ∈ asksOf T (S b) → Q k) :
    ∀ (n : Nat) (b : Bell), Q b → ∀ so, so ∈ plan T S n b → ∃ k, Q k ∧ so = S k
  | 0, b, hb, so, h => ⟨b, hb, List.mem_singleton.mp h⟩
  | n + 1, b, hb, so, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, hso⟩ := List.mem_flatMap.mp h
      exact plan_mem hq n k (hq b k hb hk) so hso
    · exact ⟨b, hb, List.mem_singleton.mp h⟩

/-! ## (L-ORDER) of the list -/

theorem listOrder_cons {T : Drv.Tab} (so : List Bell × List Bell) (l : List (List Bell × List Bell))
    (P : Bell → Prop) :
    ListOrder T (so :: l) P ↔
      (∀ b, b ∈ so.2 → ∀ nm, T.inl b = some nm → ∀ k, k ∈ needB (Drv.konS T) nm → T.hot k = Option.none → k ∉ so.1 →
        P k) ∧ ListOrder T l (fun k => P k ∨ k ∈ so.1) := by
  obtain ⟨scc, order⟩ := so
  exact Iff.rfl

/-- (L-ORDER) of two lists in a row: the second may lean on the bells of the first. -/
theorem listOrder_append {T : Drv.Tab} : ∀ (l1 l2 : List (List Bell × List Bell)) (P : Bell → Prop),
    ListOrder T l1 P → ListOrder T l2 (fun k => P k ∨ ∃ so, so ∈ l1 ∧ k ∈ so.1) → ListOrder T (l1 ++ l2) P
  | [], l2, P, _, h2 => ListOrder.mono l2 (fun k hk => hk.elim id (fun ⟨_, h, _⟩ => nomatch h)) h2
  | so :: l1, l2, P, h1, h2 => by
    rw [List.cons_append, listOrder_cons]
    rw [listOrder_cons] at h1
    refine ⟨h1.1, listOrder_append l1 l2 _ h1.2 (ListOrder.mono l2 (fun k hk => ?_) h2)⟩
    rcases hk with hk | ⟨so', hso', hk⟩
    · exact Or.inl (Or.inl hk)
    · rcases List.mem_cons.mp hso' with e | hso'
      · subst e; exact Or.inl (Or.inr hk)
      · exact Or.inr ⟨so', hso', hk⟩

theorem listOrder_flatMap {T : Drv.Tab} {α : Type} (f : α → List (List Bell × List Bell)) :
    ∀ (K : List α), (∀ k, k ∈ K → ∀ P, ListOrder T (f k) P) → ∀ P, ListOrder T (K.flatMap f) P
  | [], _, _ => trivial
  | k :: K, h, P => by
    rw [List.flatMap_cons]
    exact listOrder_append _ _ P (h k List.mem_cons_self P)
      (listOrder_flatMap f K (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')) _)

/-- **(L-ORDER) is a theorem of the plan**: whatever the cache of the start holds. -/
theorem plan_order {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} (hr : AskRank T S rk) :
    ∀ (n : Nat) (b : Bell), rk b ≤ n → ∀ P, ListOrder T (plan T S n b) P
  | 0, b, hn, P => by
    show ListOrder T [S b] P
    rw [listOrder_cons]
    refine ⟨fun m hm nm hi k hk hh hs => ?_, trivial⟩
    have := hr.down b k (mem_asksOf hm hi hk hh hs)
    omega
  | n + 1, b, hn, P => by
    show ListOrder T ((asksOf T (S b)).flatMap (plan T S n) ++ [S b]) P
    refine listOrder_append _ _ P (listOrder_flatMap _ _ (fun k hk Q => ?_) P) ?_
    · have := hr.down b k hk
      exact plan_order hr n k (by omega) Q
    · rw [listOrder_cons]
      refine ⟨fun m hm nm hi k hk hh hs => Or.inr ⟨S k, ?_, hr.self k⟩, trivial⟩
      exact List.mem_flatMap.mpr ⟨k, mem_asksOf hm hi hk hh hs, plan_last T S n k⟩

/-! ## `Drv.compileAll` with the cache it ends in -/

/-- **`compileAll_ret` with its answer**: from some fuel on `Drv.compileAll` returns one answer, whose `nary.cache`
has strictly normal needs, the bells of the cache of the start and every bell of the list. -/
theorem compileAll_ret' {T : Drv.Tab} (ht : TabOK T) (hts : TabS T) : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev),
    (∀ so, so ∈ l → Members T so.2 ∧ (∀ b, b ∈ so.1 → b ∈ so.2) ∧ SoftRet T so.1) →
    ListOrder T l (fun k => (Drv.get c.nary k).isSome = true) → NaryOK c.nary → Drv.CacheOK c →
    ∃ fuel r, (∀ n, Drv.compileAll T (fuel + n) l c log = some r) ∧ NaryOK r.1.nary ∧
      ∀ k, (Drv.get c.nary k).isSome = true ∨ (∃ so, so ∈ l ∧ k ∈ so.1) → (Drv.get r.1.nary k).isSome = true
  | [], c, log, _, _, hn, _ =>
    ⟨0, (c, log), fun _ => rfl, hn, fun k hk => hk.elim id (fun ⟨_, h, _⟩ => nomatch h)⟩
  | (scc, order) :: l, c, log, hl, hord, hn, hco => by
    obtain ⟨hm, hsame, htl⟩ := hl (scc, order) (List.mem_cons_self ..)
    have ho : OrderOK T scc order c.nary := fun b hb nm hi k hk hh hs => by
      have := hord.1 b hb nm hi k hk hh hs
      obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp this
      exact ⟨s, hs', hn k s hs'⟩
    obtain ⟨f1, r, hr, p1, p2, -⟩ := compileScc_ret ht hm ho htl hsame hn hts hco log
    obtain ⟨f2, r2, h2, q1, q2⟩ := compileAll_ret' ht hts l r.2.1 r.2.2
      (fun so hso => hl so (List.mem_cons_of_mem _ hso)) (ListOrder.mono l p2 hord.2) p1
      (compileScc_cok hco (hr 0)).2
    refine ⟨f1 + f2, r2, fun n => ?_, q1, fun k hk => q2 k ?_⟩
    · have e1 : f1 + f2 + n = f1 + (f2 + n) := by omega
      have e2 : f1 + f2 + n = f2 + (f1 + n) := by omega
      show ((Drv.compileScc T (f1 + f2 + n) scc order c log).bind fun r =>
        Drv.compileAll T (f1 + f2 + n) l r.2.1 r.2.2) = some r2
      rw [show Drv.compileScc T (f1 + f2 + n) scc order c log = some r from by rw [e1]; exact hr _]
      simp only [Option.bind_some]
      rw [e2]
      exact h2 _
    · rcases hk with hk | ⟨so, hso, hk⟩
      · exact Or.inl (p2 k (Or.inl hk))
      · rcases List.mem_cons.mp hso with e | hso
        · subst e; exact Or.inl (p2 k (Or.inr hk))
        · exact Or.inr ⟨so, hso, hk⟩

/-! ## The driver on the plan -/

/-- **What the driver theorems take of ONE SCC**: `Members` ((T-MEMBER)), (L-SAME), and `SoftRet` ((SOFT-RET), the
other track's debt). -/
def SccOK (T : Drv.Tab) (so : List Bell × List Bell) : Prop :=
  Members T so.2 ∧ (∀ b, b ∈ so.1 → b ∈ so.2) ∧ SoftRet T so.1

theorem needB_sub_callB (flag : Bell → Option Bool) : ∀ (nm : Nomm) (b : Bell), b ∈ needB flag nm → b ∈ callB nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro b hb
    simp only [needB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n0 a => intro b hb; simp [needB] at hb
  | n1 x => intro b hb; simp [needB] at hb
  | n2 p q info ihp ihq =>
    intro b hb
    cases info with
    | none =>
      simp only [needB, callB, List.mem_append] at hb ⊢
      exact hb.imp (ihp b) (ihq b)
    | some bk =>
      obtain ⟨b', k⟩ := bk
      simp only [needB, callB, List.mem_cons, List.mem_append] at hb ⊢
      exact hb.imp id (Or.imp (ihp b) (ihq b))
  | n3 p ih => intro b hb; exact ih b hb
  | n4 p ih => intro b hb; exact ih b hb
  | n5 p q ihp ihq =>
    intro b hb
    simp only [needB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n6 p q r ihp ihq ihr =>
    intro b hb
    simp only [needB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (Or.imp (ihq b) (ihr b))
  | n7 p q ihp ihq =>
    intro b hb
    simp only [needB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n10 a v q ihv ihq =>
    intro b hb
    simp only [needB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihv b) (ihq b)
  | n11s tag q body ih => intro b hb; exact ih b hb
  | n11d tag h q body ihh ihq =>
    intro b hb
    simp only [needB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihh b) (ihq b)
  | n12 p q ihp ihq =>
    intro b hb
    simp only [needB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | mean p b' q body k ihp ihq =>
    intro b hb
    simp only [needB, callB, List.mem_cons, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · left
      split at hb
      · cases hb
      · exact List.mem_singleton.mp hb
    · exact Or.inr (hb.imp (ihp b) (ihq b))

/-- An ask of an SCC whose members satisfy (T-MEMBER) is a bell of the code table. -/
theorem asksOf_code {T : Drv.Tab} {so : List Bell × List Bell} (hm : Members T so.2) {k : Bell}
    (hk : k ∈ asksOf T so) : ∃ m', T.code k = some m' := by
  obtain ⟨m, nm, hmo, hi, hkn, -, -⟩ := asksOf_mem hk
  obtain ⟨-, nm', hi', -, hcall⟩ := hm m hmo
  rw [hi] at hi'
  cases hi'
  exact hcall k (needB_sub_callB (Drv.konS T) nm k hkn)

/-- Every SCC of the plan of a bell of the code table is the SCC of a bell of the code table. -/
theorem plan_code {T : Drv.Tab} {S : Bell → List Bell × List Bell}
    (hg : ∀ k, (∃ m, T.code k = some m) → SccOK T (S k)) (n : Nat) {b : Bell} (hb : ∃ m, T.code b = some m)
    {so : List Bell × List Bell} (h : so ∈ plan T S n b) : SccOK T so := by
  obtain ⟨k, hk, rfl⟩ := plan_mem (Q := fun k => ∃ m, T.code k = some m)
    (fun b k hb hk => asksOf_code (hg b hb).1 hk) n b hb so h
  exact hg k hk

/-- **`Drv.compileAll` returns on the plan of a bell of the code table**, with NO premise on the list: (L-ORDER)
is `plan_order`.  Hypotheses: `TabOK T`; (T-RANK); for the SCC of every bell of the code table `SccOK` ((T-MEMBER),
(L-SAME), (SOFT-RET)); the needs of the cache of the start strictly normal.  The cache it ends in has every member
of the SCC of `b`. -/
theorem compilePlan_ret {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} (ht : TabOK T)
    (hr : AskRank T S rk) (hg : ∀ k, (∃ m, T.code k = some m) → SccOK T (S k)) {b : Bell}
    (hb : ∃ m, T.code b = some m) {n : Nat} (hn : rk b ≤ n) (c : Drv.Cache) (log : List Drv.Ev)
    (hc : NaryOK c.nary) (hts : TabS T) (hco : Drv.CacheOK c) :
    ∃ fuel r, (∀ j, Drv.compileAll T (fuel + j) (plan T S n b) c log = some r) ∧ NaryOK r.1.nary ∧
      ∀ k, k ∈ (S b).1 → (Drv.get r.1.nary k).isSome = true := by
  obtain ⟨fuel, r, h1, h2, h3⟩ := compileAll_ret' ht hts (plan T S n b) c log
    (fun so hso => plan_code hg n hb hso) (plan_order hr n b hn _) hc hco
  exact ⟨fuel, r, h1, h2, fun k hk => h3 k (Or.inr ⟨S b, plan_last T S n b, hk⟩)⟩

/-- **`+compile-unary` returns at EVERY `func` of the code table**: `Drv.compileAll` on the list `planU T S n func`
(the SCCs that the compile of `func` asks, callees first) and then `Drv.compileUnary` of `func` return from some
fuel on.  NO (L-ORDER) and NO (U-ORDER).  Hypotheses, each named and marked: `TabOK T` (`DrvStatic.lean`);
(T-RANK) `AskRank T S rk`, OURS; `SccOK` of the SCC of every bell of the code table ((T-MEMBER) OURS, (L-SAME)
OURS, (SOFT-RET) the other track's debt); (U-CLOSED), OURS: the callees of the code nomm of `func` (direct calls
and `%mean`s) are bells of the code table; the needs of the cache of the start strictly normal (true of the empty
cache). -/
theorem compileUnaryAll_ret {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} (ht : TabOK T)
    (hr : AskRank T S rk) (hg : ∀ k, (∃ m, T.code k = some m) → SccOK T (S k)) {func : Bell} {nm : Nomm}
    (hcode : T.code func = some nm) (hcl : ∀ k, k ∈ callB nm → ∃ m', T.code k = some m') {n : Nat}
    (hn : rk func ≤ n) (c : Drv.Cache) (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS T)
    (hco : Drv.CacheOK c) :
    ∃ fuel r, ∀ j, Drv.compileAll T (fuel + j) (planU T S n func) c log = some r ∧
      (Drv.compileUnary T (fuel + j) (S func).1 (S func).2 func r.1 r.2).isSome = true := by
  have hfg := hg func ⟨nm, hcode⟩
  have hrank : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → rk k ≤ n := fun k hk => by
    rcases List.mem_append.mp hk with hk | hk
    · have := hr.downU func k hk; omega
    · have := hr.down func k hk; omega
  have hcodeK : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → ∃ m, T.code k = some m := fun k hk => by
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨nm', hc', hki, -, -⟩ := asksU_mem hk
      rw [hcode] at hc'
      cases hc'
      exact hcl k (infoB_sub_callB nm k hki)
    · exact asksOf_code hfg.1 hk
  obtain ⟨f1, r, h1, h2, h3⟩ := compileAll_ret' ht hts (planU T S n func) c log
    (fun so hso => by
      obtain ⟨k, hk, hso⟩ := List.mem_flatMap.mp hso
      exact plan_code hg n (hcodeK k hk) hso)
    (listOrder_flatMap _ _ (fun k hk P => plan_order hr n k (hrank k hk) P) _) hc hco
  have hin : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → (Drv.get r.1.nary k).isSome = true := fun k hk =>
    h3 k (Or.inr ⟨S k, List.mem_flatMap.mpr ⟨k, hk, plan_last T S n k⟩, hr.self k⟩)
  have ho : OrderOK T (S func).1 (S func).2 r.1.nary := fun b hb nm' hi k hk hh hs => by
    obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp
      (hin k (List.mem_append_right _ (mem_asksOf hb hi hk hh hs)))
    exact ⟨s, hs', h2 k s hs'⟩
  obtain ⟨f2, h4⟩ := compileUnary_ret ht hfg.1 ho hfg.2.2 hfg.2.1 h2 hts
    (compileAll_cok _ _ _ _ hco (h1 0)) r.2 hcode hcl
    (fun k hk hh hs => hin k (List.mem_append_left _ (mem_asksU hcode hk hh hs)))
  refine ⟨f1 + f2, r, fun j => ⟨?_, ?_⟩⟩
  · have e : f1 + f2 + j = f1 + (f2 + j) := by omega
    rw [e]
    exact h1 _
  · have e : f1 + f2 + j = f2 + (f1 + j) := by omega
    rw [e]
    exact h4 _

end Formalization.SkaModel.Total

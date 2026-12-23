import lemmas.Total.Plan
import lemmas.Total.Order

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+inlined` returns (track TOT, run fourteen, task 3)

`member` compiles `(inlined b ..)` (Hoon 3507 of `desk/lib/nock-compilation.hoon`), the nomm of the code table with
the direct calls of small functions replaced by their code (`+inlined`, Hoon 3324 to 3413).  In the model of the
driver (`lemmas/Fin/FinEnvDef.lean`) it is the PARAMETER `Tab.inl`.  This file models the arm and proves that it
returns.

* `nommSize`: `+nomm-size` (3300 to 3322): the nodes of a nomm, counted until the count is above `inline-max`.
* `inlWalk T S rec`: the walk over the nomm (3343 to 3413).  At a direct call `[%2 p q info]` with no memo key, a
  formula `q` that is safe to drop and a callee `c` that is not a hot jet (`inlTry`): `+scc-of c`, and when `c` is
  alone in its SCC and does not call itself (`inlCand`) the arm calls ITSELF on `c` (`inlined-loop(b c)`, 3364,
  `rec c` here), and the call becomes `[%7 p m]` when the code `m` it gets is at most `inline-max` nodes.
* `inlinedM T S n b`: the arm on the bell `b`: the nomm of the code table (a crash when the bell has none: `got`),
  walked.  `n` bounds the depth of the recursion through the callees.  The caches of the Hoon (`inl.cache`,
  `sccs.cache`) are not in the model: what they hold is what the arm computes again.

The recursion is not structural: it goes to a callee.  The measure is the rank of (T-RANK) (`Plan.lean`): a
callee that is inlined is alone in its SCC and does not call itself, so it is outside the SCC of the caller, and a
direct callee of the code nomm that leaves the SCC goes down in the rank (`downU`).  That it is outside takes two
facts of the table, named and marked in `InlOK`: (S-CLASS) and (CALLS-SELF).

Results:

* `inlWalk_ret`: the walk returns when the recursion returns at every candidate, and keeps "no `%10` at the axis
  0" and "every callee is a bell of the code table";
* **`inlinedM_ret`**: `+inlined` returns on every bell of the code table, from the fuel `rk b + 1` on;
* `withInl`, **`members_inl`**: in the table whose `inl` is the model, `Members` ((T-MEMBER)) is "every member is a
  bell of the code table": "`+inlined` returns" is no longer assumed;
* `sccOrd`, **`sccOK_inl`**: with `order` the model of `Order.lean`, `SccOK` is that and (SOFT-RET);
* **`compileUnaryTop_ret`**: `compileUnaryAll_ret` (`Plan.lean`) with `+inlined` and `order` computed.

EXECUTED against the Hoon (scratch `total/t14/rows/Or1.lean`): `inlinedM` against the REAL `+inlined` (run from an
empty `inl.cache`) on each of the 83 bells of the tie table.  No file of `lemmas/Fin` is edited. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## The model -/

/-- `inline-max` (Hoon 3297). -/
def inlineMax : Nat := 48

/-- The trap of `+nomm-size` (Hoon 3303 to 3322): `n` is the count so far; it stops above `inline-max`. -/
def nommSizeGo : Nomm → Nat → Nat
  | Nomm.cons p q, n => if inlineMax < n then n else nommSizeGo q (nommSizeGo p (n + 1))
  | Nomm.n0 _, n => if inlineMax < n then n else n + 1
  | Nomm.n1 _, n => if inlineMax < n then n else n + 1
  | Nomm.n2 p q _, n => if inlineMax < n then n else nommSizeGo q (nommSizeGo p (n + 1))
  | Nomm.n3 p, n => if inlineMax < n then n else nommSizeGo p (n + 1)
  | Nomm.n4 p, n => if inlineMax < n then n else nommSizeGo p (n + 1)
  | Nomm.n5 p q, n => if inlineMax < n then n else nommSizeGo q (nommSizeGo p (n + 1))
  | Nomm.n6 p q r, n => if inlineMax < n then n else nommSizeGo r (nommSizeGo q (nommSizeGo p (n + 1)))
  | Nomm.n7 p q, n => if inlineMax < n then n else nommSizeGo q (nommSizeGo p (n + 1))
  | Nomm.n10 _ v q, n => if inlineMax < n then n else nommSizeGo q (nommSizeGo v (n + 1))
  | Nomm.n11s _ q _, n => if inlineMax < n then n else nommSizeGo q (n + 1)
  | Nomm.n11d _ h q _, n => if inlineMax < n then n else nommSizeGo q (nommSizeGo h (n + 1))
  | Nomm.n12 p q, n => if inlineMax < n then n else nommSizeGo q (nommSizeGo p (n + 1))
  | Nomm.mean p _ q _ _, n => if inlineMax < n then n else nommSizeGo q (nommSizeGo p (n + 1))

/-- **`+nomm-size`** (Hoon 3300). -/
def nommSize (nm : Nomm) : Nat := nommSizeGo nm 0

/-- The callee is no hot jet, is alone in its SCC and does not call itself (Hoon 3360 to 3363, and `!(hot c)` of
3358). -/
def inlCand (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c : Bell) : Bool :=
  (T.hot c).isNone && (match (S c).1 with
    | [_] => true
    | _ => false) && !((T.calls c).contains c)

/-- `+inlined` goes into the callee `c` of `[%2 p q [c k]]`: no memo key, `q` safe to drop (3358), and
`inlCand`. -/
def inlTry (T : Drv.Tab) (S : Bell → List Bell × List Bell) (q : Nomm) (c : Bell) (k : Option Noun) : Bool :=
  k.isNone && safeFolFol q && inlCand T S c

/-- **The walk of `+inlined`** over a nomm (Hoon 3343 to 3413); `rec c` is `inlined-loop(b c)`. -/
def inlWalk (T : Drv.Tab) (S : Bell → List Bell × List Bell) (rec : Bell → Option Nomm) : Nomm → Option Nomm
  | Nomm.cons p q => (inlWalk T S rec p).bind fun a => (inlWalk T S rec q).map fun d => Nomm.cons a d
  | Nomm.n0 a => some (Nomm.n0 a)
  | Nomm.n1 x => some (Nomm.n1 x)
  | Nomm.n2 p q info =>
    (inlWalk T S rec p).bind fun p' => (inlWalk T S rec q).bind fun q' =>
      match info with
      | Option.none => some (Nomm.n2 p' q' Option.none)
      | some (c, k) =>
        if inlTry T S q c k then
          (rec c).map fun m => if inlineMax < nommSize m then Nomm.n2 p' q' (some (c, k)) else Nomm.n7 p' m
        else some (Nomm.n2 p' q' (some (c, k)))
  | Nomm.n3 p => (inlWalk T S rec p).map Nomm.n3
  | Nomm.n4 p => (inlWalk T S rec p).map Nomm.n4
  | Nomm.n5 p q => (inlWalk T S rec p).bind fun a => (inlWalk T S rec q).map fun d => Nomm.n5 a d
  | Nomm.n6 p q r =>
    (inlWalk T S rec p).bind fun a => (inlWalk T S rec q).bind fun d => (inlWalk T S rec r).map fun e =>
      Nomm.n6 a d e
  | Nomm.n7 p q => (inlWalk T S rec p).bind fun a => (inlWalk T S rec q).map fun d => Nomm.n7 a d
  | Nomm.n10 ax v q => (inlWalk T S rec v).bind fun a => (inlWalk T S rec q).map fun d => Nomm.n10 ax a d
  | Nomm.n11s tag q body => (inlWalk T S rec q).map fun d => Nomm.n11s tag d body
  | Nomm.n11d tag h q body =>
    (inlWalk T S rec h).bind fun a => (inlWalk T S rec q).map fun d => Nomm.n11d tag a d body
  | Nomm.n12 p q => (inlWalk T S rec p).bind fun a => (inlWalk T S rec q).map fun d => Nomm.n12 a d
  | Nomm.mean p b q body k =>
    (inlWalk T S rec p).bind fun a => (inlWalk T S rec q).map fun d => Nomm.mean a b d body k

/-- **`+inlined`** (Hoon 3324) on the bell `b`, at most `n` deep through the callees. -/
def inlinedM (T : Drv.Tab) (S : Bell → List Bell × List Bell) : Nat → Bell → Option Nomm
  | 0, _ => Option.none
  | n + 1, b => (T.code b).bind (inlWalk T S (inlinedM T S n))

/-! ## The walk returns -/

/-- **The walk of `+inlined` returns** when the recursion returns at every candidate; it keeps "no `%10` at the
axis 0" and "every callee is one of `C`" (`C`: the bells of the code table), given them of the nomm and of what the
recursion hands back. -/
theorem inlWalk_ret {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rec : Bell → Option Nomm} {C : Bell → Prop} :
    ∀ nm : Nomm, Axis10 nm → (∀ k, k ∈ callB nm → C k) →
      (∀ c, c ∈ infoB nm → inlCand T S c = true → ∃ m, rec c = some m ∧ Axis10 m ∧ ∀ k, k ∈ callB m → C k) →
      ∃ r, inlWalk T S rec nm = some r ∧ Axis10 r ∧ ∀ k, k ∈ callB r → C k := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ihp h10.1 (fun k hk => hc k (List.mem_append_left _ hk))
      (fun c hc' => hr c (List.mem_append_left _ hc'))
    obtain ⟨d, hd, d1, d2⟩ := ihq h10.2 (fun k hk => hc k (List.mem_append_right _ hk))
      (fun c hc' => hr c (List.mem_append_right _ hc'))
    refine ⟨Nomm.cons a d, by simp only [inlWalk, ha, hd, Option.bind_some, Option.map_some], ⟨a1, d1⟩,
      fun k hk => ?_⟩
    rcases List.mem_append.mp hk with h | h
    · exact a2 k h
    · exact d2 k h
  | n0 a => intro _ _ _; exact ⟨Nomm.n0 a, rfl, trivial, fun _ h => nomatch h⟩
  | n1 x => intro _ _ _; exact ⟨Nomm.n1 x, rfl, trivial, fun _ h => nomatch h⟩
  | n2 p q info ihp ihq =>
    intro h10 hc hr
    cases info with
    | none =>
      obtain ⟨a, ha, a1, a2⟩ := ihp h10.1 (fun k hk => hc k (List.mem_append_left _ hk))
        (fun c hc' => hr c (List.mem_append_left _ hc'))
      obtain ⟨d, hd, d1, d2⟩ := ihq h10.2 (fun k hk => hc k (List.mem_append_right _ hk))
        (fun c hc' => hr c (List.mem_append_right _ hc'))
      refine ⟨Nomm.n2 a d Option.none, by simp only [inlWalk, ha, hd, Option.bind_some], ⟨a1, d1⟩, fun k hk => ?_⟩
      rcases List.mem_append.mp hk with h | h
      · exact a2 k h
      · exact d2 k h
    | some ck =>
      obtain ⟨c, key⟩ := ck
      obtain ⟨a, ha, a1, a2⟩ := ihp h10.1 (fun k hk => hc k (List.mem_cons_of_mem _ (List.mem_append_left _ hk)))
        (fun c' hc' => hr c' (List.mem_cons_of_mem _ (List.mem_append_left _ hc')))
      obtain ⟨d, hd, d1, d2⟩ := ihq h10.2 (fun k hk => hc k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))
        (fun c' hc' => hr c' (List.mem_cons_of_mem _ (List.mem_append_right _ hc')))
      have keep : Axis10 (Nomm.n2 a d (some (c, key))) ∧ ∀ k, k ∈ callB (Nomm.n2 a d (some (c, key))) → C k := by
        refine ⟨⟨a1, d1⟩, fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with e | h
        · rw [e]; exact hc c List.mem_cons_self
        · rcases List.mem_append.mp h with h | h
          · exact a2 k h
          · exact d2 k h
      cases ht : inlTry T S q c key with
      | false =>
        refine ⟨Nomm.n2 a d (some (c, key)), ?_, keep⟩
        simp only [inlWalk, ha, hd, Option.bind_some, ht, Bool.false_eq_true, if_false]
      | true =>
        have hcand : inlCand T S c = true := by
          unfold inlTry at ht
          simp only [Bool.and_eq_true] at ht
          exact ht.2
        obtain ⟨m, hm, m1, m2⟩ := hr c List.mem_cons_self hcand
        by_cases hsz : inlineMax < nommSize m
        · refine ⟨Nomm.n2 a d (some (c, key)), ?_, keep⟩
          simp only [inlWalk, ha, hd, Option.bind_some, ht, if_true, hm, Option.map_some, hsz]
        · refine ⟨Nomm.n7 a m, ?_, ⟨a1, m1⟩, fun k hk => ?_⟩
          · simp only [inlWalk, ha, hd, Option.bind_some, ht, if_true, hm, Option.map_some, hsz, if_false]
          · rcases List.mem_append.mp hk with h | h
            · exact a2 k h
            · exact m2 k h
  | n3 p ih =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ih h10 hc hr
    exact ⟨Nomm.n3 a, by simp only [inlWalk, ha, Option.map_some], a1, a2⟩
  | n4 p ih =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ih h10 hc hr
    exact ⟨Nomm.n4 a, by simp only [inlWalk, ha, Option.map_some], a1, a2⟩
  | n5 p q ihp ihq =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ihp h10.1 (fun k hk => hc k (List.mem_append_left _ hk))
      (fun c hc' => hr c (List.mem_append_left _ hc'))
    obtain ⟨d, hd, d1, d2⟩ := ihq h10.2 (fun k hk => hc k (List.mem_append_right _ hk))
      (fun c hc' => hr c (List.mem_append_right _ hc'))
    refine ⟨Nomm.n5 a d, by simp only [inlWalk, ha, hd, Option.bind_some, Option.map_some], ⟨a1, d1⟩,
      fun k hk => ?_⟩
    rcases List.mem_append.mp hk with h | h
    · exact a2 k h
    · exact d2 k h
  | n6 p q r ihp ihq ihr =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ihp h10.1 (fun k hk => hc k (List.mem_append_left _ hk))
      (fun c hc' => hr c (List.mem_append_left _ hc'))
    obtain ⟨d, hd, d1, d2⟩ := ihq h10.2.1 (fun k hk => hc k (List.mem_append_right _ (List.mem_append_left _ hk)))
      (fun c hc' => hr c (List.mem_append_right _ (List.mem_append_left _ hc')))
    obtain ⟨e, he, e1, e2⟩ := ihr h10.2.2 (fun k hk => hc k (List.mem_append_right _ (List.mem_append_right _ hk)))
      (fun c hc' => hr c (List.mem_append_right _ (List.mem_append_right _ hc')))
    refine ⟨Nomm.n6 a d e, by simp only [inlWalk, ha, hd, he, Option.bind_some, Option.map_some], ⟨a1, d1, e1⟩,
      fun k hk => ?_⟩
    rcases List.mem_append.mp hk with h | h
    · exact a2 k h
    · rcases List.mem_append.mp h with h | h
      · exact d2 k h
      · exact e2 k h
  | n7 p q ihp ihq =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ihp h10.1 (fun k hk => hc k (List.mem_append_left _ hk))
      (fun c hc' => hr c (List.mem_append_left _ hc'))
    obtain ⟨d, hd, d1, d2⟩ := ihq h10.2 (fun k hk => hc k (List.mem_append_right _ hk))
      (fun c hc' => hr c (List.mem_append_right _ hc'))
    refine ⟨Nomm.n7 a d, by simp only [inlWalk, ha, hd, Option.bind_some, Option.map_some], ⟨a1, d1⟩,
      fun k hk => ?_⟩
    rcases List.mem_append.mp hk with h | h
    · exact a2 k h
    · exact d2 k h
  | n10 ax v q ihv ihq =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ihv h10.2.1 (fun k hk => hc k (List.mem_append_left _ hk))
      (fun c hc' => hr c (List.mem_append_left _ hc'))
    obtain ⟨d, hd, d1, d2⟩ := ihq h10.2.2 (fun k hk => hc k (List.mem_append_right _ hk))
      (fun c hc' => hr c (List.mem_append_right _ hc'))
    refine ⟨Nomm.n10 ax a d, by simp only [inlWalk, ha, hd, Option.bind_some, Option.map_some], ⟨h10.1, a1, d1⟩,
      fun k hk => ?_⟩
    rcases List.mem_append.mp hk with h | h
    · exact a2 k h
    · exact d2 k h
  | n11s tag q body ih =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ih h10 hc hr
    exact ⟨Nomm.n11s tag a body, by simp only [inlWalk, ha, Option.map_some], a1, a2⟩
  | n11d tag h q body ihh ihq =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ihh h10.1 (fun k hk => hc k (List.mem_append_left _ hk))
      (fun c hc' => hr c (List.mem_append_left _ hc'))
    obtain ⟨d, hd, d1, d2⟩ := ihq h10.2 (fun k hk => hc k (List.mem_append_right _ hk))
      (fun c hc' => hr c (List.mem_append_right _ hc'))
    refine ⟨Nomm.n11d tag a d body, by simp only [inlWalk, ha, hd, Option.bind_some, Option.map_some], ⟨a1, d1⟩,
      fun k hk => ?_⟩
    rcases List.mem_append.mp hk with h | h
    · exact a2 k h
    · exact d2 k h
  | n12 p q ihp ihq =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ihp h10.1 (fun k hk => hc k (List.mem_append_left _ hk))
      (fun c hc' => hr c (List.mem_append_left _ hc'))
    obtain ⟨d, hd, d1, d2⟩ := ihq h10.2 (fun k hk => hc k (List.mem_append_right _ hk))
      (fun c hc' => hr c (List.mem_append_right _ hc'))
    refine ⟨Nomm.n12 a d, by simp only [inlWalk, ha, hd, Option.bind_some, Option.map_some], ⟨a1, d1⟩,
      fun k hk => ?_⟩
    rcases List.mem_append.mp hk with h | h
    · exact a2 k h
    · exact d2 k h
  | mean p b q body key ihp ihq =>
    intro h10 hc hr
    obtain ⟨a, ha, a1, a2⟩ := ihp h10.1 (fun k hk => hc k (List.mem_cons_of_mem _ (List.mem_append_left _ hk)))
      (fun c hc' => hr c (List.mem_append_left _ hc'))
    obtain ⟨d, hd, d1, d2⟩ := ihq h10.2 (fun k hk => hc k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))
      (fun c hc' => hr c (List.mem_append_right _ hc'))
    refine ⟨Nomm.mean a b d body key, by simp only [inlWalk, ha, hd, Option.bind_some, Option.map_some], ⟨a1, d1⟩,
      fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with e | h
    · rw [e]; exact hc b List.mem_cons_self
    · rcases List.mem_append.mp h with h | h
      · exact a2 k h
      · exact d2 k h

/-! ## `+inlined` returns -/

/-- **What `+inlined` takes of the table besides the rank**, each clause OURS and executed on the 83 bells of the
tie table (`total/t14/rows/Or1.lean`, 0 false each).
`cls`, (S-CLASS): the SCC of a member of an SCC is that SCC (a fact of `+scc-of`: the SCCs are classes).
`self`, (CALLS-SELF): a bell whose code nomm calls the bell itself directly is in its own `calls.long-ska` (a
clause of (CALLS-COVER)).
`closed`, (T-CLOSED-M): the callees of a nomm of the code table, direct calls AND `%mean`s, are bells of the code
table ((T-CLOSED) of `TabOK` with the `%mean`s; it is (U-CLOSED) of `compileUnary_ret` at every bell). -/
structure InlOK (T : Drv.Tab) (S : Bell → List Bell × List Bell) : Prop where
  cls : ∀ b k, k ∈ (S b).1 → (S k).1 = (S b).1
  self : ∀ b m, T.code b = some m → b ∈ infoB m → b ∈ T.calls b
  closed : ∀ b m, T.code b = some m → ∀ k, k ∈ callB m → ∃ m', T.code k = some m'

/-- **A candidate of `+inlined` goes down in the rank**: it is alone in its SCC and does not call itself, so it
is not in the SCC of the caller ((S-CLASS), (CALLS-SELF)), and it is a direct callee of the code nomm. -/
theorem inlCand_rank {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat}
    (hself : ∀ b, b ∈ (S b).1) (hdU : ∀ b k, k ∈ asksU T S b → rk k < rk b) (hi : InlOK T S) {b : Bell}
    {m : Nomm} (hm : T.code b = some m) {c : Bell} (hc : c ∈ infoB m) (hcand : inlCand T S c = true) :
    rk c < rk b := by
  unfold inlCand at hcand
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hcand
  obtain ⟨⟨hhot, hone⟩, hcalls⟩ := hcand
  by_cases hs : c ∈ (S b).1
  · exfalso
    have e := hi.cls b c hs
    have hbb := hself b
    have hcc := hself c
    rw [← e] at hbb
    cases hl : (S c).1 with
    | nil => rw [hl] at hcc; cases hcc
    | cons x xs =>
      cases xs with
      | nil =>
        rw [hl] at hbb hcc
        have e1 : b = x := List.mem_singleton.mp hbb
        have e2 : c = x := List.mem_singleton.mp hcc
        have e3 : b = c := e1.trans e2.symm
        subst e3
        exact hcalls (hi.self b m hm hc)
      | cons y ys => rw [hl] at hone; cases hone
  · exact hdU b c (mem_asksU hm hc hhot hs)

/-- **`+inlined` returns on every bell of the code table**, from the fuel `rk b + 1` on, with a nomm that has no
`%10` at the axis 0 and whose callees (direct calls and `%mean`s) are bells of the code table.  Hypotheses:
(T-A10) of `TabOK` (HOON), the clauses `self` and `downU` of (T-RANK) (OURS), `InlOK` (OURS). -/
theorem inlinedM_ret {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat}
    (h10 : ∀ b m, T.code b = some m → Axis10 m) (hself : ∀ b, b ∈ (S b).1)
    (hdU : ∀ b k, k ∈ asksU T S b → rk k < rk b) (hi : InlOK T S) :
    ∀ (n : Nat) (b : Bell), (∃ m, T.code b = some m) → rk b < n →
      ∃ r, inlinedM T S n b = some r ∧ Axis10 r ∧ ∀ k, k ∈ callB r → ∃ m', T.code k = some m'
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, b, ⟨m, hm⟩, hn => by
    obtain ⟨r, hr, r1, r2⟩ := inlWalk_ret (T := T) (S := S) (rec := inlinedM T S n)
      (C := fun k => ∃ m', T.code k = some m') m (h10 b m hm) (hi.closed b m hm) (fun c hc hcand => by
        have := inlCand_rank hself hdU hi hm hc hcand
        exact inlinedM_ret h10 hself hdU hi n c (hi.closed b m hm c (infoB_sub_callB m c hc)) (by omega))
    exact ⟨r, by simp only [inlinedM, hm, Option.bind_some, hr], r1, r2⟩

/-! ## The table with `+inlined` and `order` computed -/

/-- **The table whose `inl` is the model of `+inlined`** (at the fuel of `inlinedM_ret`). -/
def withInl (T : Drv.Tab) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) : Drv.Tab :=
  { T with inl := fun b => inlinedM T S (rk b + 1) b }

/-- **(T-MEMBER) without "`+inlined` returns"**: in the table whose `inl` is the model, `Members` holds of every
list of bells of the code table. -/
theorem members_inl {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat}
    (h10 : ∀ b m, T.code b = some m → Axis10 m) (hself : ∀ b, b ∈ (S b).1)
    (hdU : ∀ b k, k ∈ asksU T S b → rk k < rk b) (hi : InlOK T S) {order : List Bell}
    (hcode : ∀ b, b ∈ order → ∃ m, T.code b = some m) : Members (withInl T S rk) order := fun b hb => by
  obtain ⟨r, hr, r1, r2⟩ := inlinedM_ret h10 hself hdU hi (rk b + 1) b (hcode b hb) (Nat.lt_succ_self _)
  exact ⟨hcode b hb, r, hr, r1, r2⟩

/-- **The SCC of a bell with its two orders**: `scc b` is `~(tap in scc)` of what `+scc-of` gives, and the second
order is the model of `order` (`Order.lean`). -/
def sccOrd (T : Drv.Tab) (scc : Bell → List Bell) (b : Bell) : List Bell × List Bell :=
  (scc b, (orderM T (scc b)).getD [])

theorem sccOrd_mem (T : Drv.Tab) (scc : Bell → List Bell) (b x : Bell) : x ∈ (sccOrd T scc b).2 ↔ x ∈ scc b := by
  obtain ⟨o, ho, h⟩ := orderM_ret T (scc b)
  simp only [sccOrd, ho, Option.getD_some]
  exact h x

/-- **`SccOK` with `+inlined` and `order` computed**: (T-MEMBER) and (L-SAME) are theorems; what is left is
(T-SCC-CODE), OURS (every member of the SCC is a bell of the code table: `+scc-of` walks `calls.long-ska` from a
bell of the table; row of `total/t14/rows/Or1.lean`, 0 false of 83), and (SOFT-RET), the other track's debt. -/
theorem sccOK_inl {T : Drv.Tab} {scc : Bell → List Bell} {rk : Bell → Nat}
    (h10 : ∀ b m, T.code b = some m → Axis10 m) (hself : ∀ b, b ∈ scc b)
    (hdU : ∀ b k, k ∈ asksU T (sccOrd T scc) b → rk k < rk b) (hi : InlOK T (sccOrd T scc)) {b : Bell}
    (hcode : ∀ x, x ∈ scc b → ∃ m, T.code x = some m)
    (hsoft : SoftRet (withInl T (sccOrd T scc) rk) (scc b)) :
    SccOK (withInl T (sccOrd T scc) rk) (sccOrd T scc b) :=
  ⟨members_inl h10 hself hdU hi (fun x hx => hcode x ((sccOrd_mem T scc b x).mp hx)),
    fun x hx => (sccOrd_mem T scc b x).mpr hx, hsoft⟩

/-- **`+compile-unary` returns at every `func` of the code table, with `+inlined` and `order` computed.**
`Tm` is the table with the model of `+inlined`, the SCC of a bell comes with the model of `order`, and the list of
SCCs is the plan (`Plan.lean`).  Hypotheses, each named and marked:
* `TabOK Tm` (`DrvStatic.lean`: (T-A10) HOON, (T-CLOSED) OURS, (T-FLAG) OURS, (T-LESS) HOON, (T-HOT) OURS);
* (T-RANK) `AskRank Tm S rk`, OURS;
* `InlOK T S`: (S-CLASS), (CALLS-SELF), (T-CLOSED-M), OURS;
* (T-SCC-CODE), OURS: the members of the SCC of a bell of the code table are bells of the code table;
* (SOFT-RET) at the SCC of every bell of the code table: the other track's debt;
* the needs of the cache of the start strictly normal (true of the empty cache).
No (L-ORDER), no (U-ORDER), no (L-SAME), no (T-MEMBER), no (U-CLOSED). -/
theorem compileUnaryTop_ret {T : Drv.Tab} {scc : Bell → List Bell} {rk : Bell → Nat}
    (ht : TabOK (withInl T (sccOrd T scc) rk)) (hr : AskRank (withInl T (sccOrd T scc) rk) (sccOrd T scc) rk)
    (hi : InlOK T (sccOrd T scc))
    (hcode : ∀ b, (∃ m, T.code b = some m) → ∀ x, x ∈ scc b → ∃ m, T.code x = some m)
    (hsoft : ∀ b, (∃ m, T.code b = some m) → SoftRet (withInl T (sccOrd T scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : T.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS (withInl T (sccOrd T scc) rk)) (hco : Drv.CacheOK c) :
    ∃ fuel r, ∀ j,
      Drv.compileAll (withInl T (sccOrd T scc) rk) (fuel + j)
          (planU (withInl T (sccOrd T scc) rk) (sccOrd T scc) n func) c log = some r ∧
        (Drv.compileUnary (withInl T (sccOrd T scc) rk) (fuel + j) (scc func)
          ((orderM T (scc func)).getD []) func r.1 r.2).isSome = true := by
  have hdU : ∀ b k, k ∈ asksU T (sccOrd T scc) b → rk k < rk b := fun b k hk => hr.downU b k hk
  exact compileUnaryAll_ret ht hr
    (fun k hk => sccOK_inl (T := T) (scc := scc) (fun b m h => ht.a10 b m h) hr.self hdU hi (hcode k hk)
      (hsoft k hk)) hfunc (hi.closed func nm hfunc) hn c log hc hts hco

end Formalization.SkaModel.Total

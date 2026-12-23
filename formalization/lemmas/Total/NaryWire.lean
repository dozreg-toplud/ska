import lemmas.Total.PreWire
import lemmas.Total.PreOptN
import lemmas.Total.SccArm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# A predicate of the straights by arguments, through the driver (track TOT, run twenty-one, task 2)

The theorems that the driver returns (`DrvFinal.lean`, `Plan.lean`, `UnaryStable.lean`, `SccArm.lean`,
`InstanceXRet.lean`) carry ONE fact about the straights of `nary.cache`: their needs are strictly normal
(`NaryOK`).  Here the same road carries any predicate `Q` of a bell and its straight that every compile by
arguments establishes under the statics of the compile:

* `MemberQ Q`: `member` at `%done` gives a straight with `Q`, under `SndOK`, (HINTED), (CALLED), (N10-AXIS);
* `NaryQ Q nary`: every entry of a table has `Q`;
* **`naryQ_unaryArm`**, **`naryQ_sccArm`**: `+compile-unary` and `+compile-scc` of the instance leave a
  `nary.cache` whose every entry has `Q`, when the cache they were handed had; premises: `MemberQ Q`, (SOFT-RET)
  and the facts of the state under which the arms are proved to return.

The statics of a compile are those of `finalStatics`; they are the reason for the road: an entry is `memberDone` in
an environment of the run, and (CALLED) there is a fact about the run (the needs in `map-local` and in the cache
are strictly normal, the callees outside the SCC are in the cache).

At `Q := fun _ s => OptOK s` and `MemberOpt` (`PreOptN.lean`) this is (OPT-INV) of the straights by arguments.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

/-! ## The predicate -/

/-- Every straight of a table has `Q` at its bell. -/
def NaryQ (Q : Bell → Straight TM → Prop) (nary : Drv.Tbl (Straight TM)) : Prop :=
  ∀ k s, Drv.get nary k = some s → Q k s

/-- **A compile by arguments gives a straight with `Q`**, under the statics of the compile (run twenty-six: with
`EnvStat` of the environment and strictly normal socks of the callees in front; `doneMember_q` supplies both by
`done_stat`). -/
def MemberQ (Q : Bell → Straight TM → Prop) : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd)
    (out : MemOut TM), EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    (∀ p, prev = some p → SNormO p) →
    memberDone env (sndOf code) b nm keep was prev NeedOrd.none = some out → Q b out.str

theorem memberQ_opt (h : MemberOpt) : MemberQ (fun _ s => OptOK s) :=
  fun env code b nm keep was prev out => h env code b nm keep was prev out

theorem naryQ_prune {Q : Bell → Straight TM → Prop} {c0 c : Drv.Cache} (keep : List Bell) (h : NaryQ Q c.nary) :
    NaryQ Q (pruneC c0 c keep).nary := by
  intro k s hk
  unfold pruneC at hk
  rw [get_filter_key (fun b => (Drv.get c0.nary b).isSome || decide (b ∈ keep))] at hk
  split at hk
  · exact h k s hk
  · cases hk

/-- The straights that `+compile-scc-in` hands back of a cached SCC are those of the cache. -/
theorem get_cachedQ {Q : Bell → Straight TM → Prop} {nary : Drv.Tbl (Straight TM)} (hn : NaryQ Q nary) :
    ∀ scc : List Bell, NaryQ Q (scc.filterMap (fun b => (Drv.get nary b).map fun s => (b, s)))
  | [], _, _, h => by cases h
  | b :: l, k, s, h => by
    cases hb : Drv.get nary b with
    | none =>
      have e : (b :: l).filterMap (fun b => (Drv.get nary b).map fun s => (b, s))
          = l.filterMap (fun b => (Drv.get nary b).map fun s => (b, s)) := by
        simp [hb]
      rw [e] at h
      exact get_cachedQ hn l k s h
    | some s0 =>
      have e : (b :: l).filterMap (fun b => (Drv.get nary b).map fun s => (b, s))
          = (b, s0) :: l.filterMap (fun b => (Drv.get nary b).map fun s => (b, s)) := by
        simp [hb]
      rw [e] at h
      have h' : (if b = k then some s0 else
          Drv.get (l.filterMap (fun b => (Drv.get nary b).map fun s => (b, s))) k) = some s := h
      by_cases ek : b = k
      · rw [if_pos ek] at h'
        cases h'
        exact ek ▸ hn b _ hb
      · rw [if_neg ek] at h'; exact get_cachedQ hn l k s h'

/-! ## The final pass -/

section
variable {Q : Bell → Straight TM → Prop}

/-- **The straight of a `%done` compile of a member has `Q`.** -/
theorem doneMember_q (hQ : MemberQ Q) {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) {b : Bell} (hb : b ∈ order) (keep : Bool)
    (ml : Drv.Tbl NeedOrd) (c : Drv.Cache) (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c.nary = c0.nary)
    (hsame : ∀ b, b ∈ scc → b ∈ order) (hts : TabS T) (hco : Drv.CacheOK c)
    {r : MemOut TM × Drv.Tbl NeedOrd × Drv.Cache} (h : Drv.doneMember T scc keep b ml c = some r) :
    Q b r.1.str := by
  obtain ⟨nm, cape, dat, hinl, hcd, hh, hca, h10⟩ := finalStatics ht hm ho hb ml c hml hc
  unfold Drv.doneMember at h
  rw [hinl] at h
  simp only [Option.bind_some, Option.map_eq_some_iff] at h
  obtain ⟨o, ho', rfl⟩ := h
  obtain ⟨hst, hno⟩ := done_stat ht hm hsame hts hb hinl hml hco
  exact hQ _ T.code b nm keep _ _ o hst hno (sofOK_envOf T scc ml [] c) hh hca h10 (fun p hp => hml b p hp) ho'

/-- The fold of the final pass: the straights it makes have `Q`. -/
theorem finalFold_q (hQ : MemberQ Q) {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) (htl : SoftRet T scc)
    (hsame : ∀ b, b ∈ scc → b ∈ order) (hts : TabS T) (keep : Bool) :
    ∀ (l : List Bell), (∀ b, b ∈ l → b ∈ order ∧ b ∈ scc) → ∀ x : Drv.FinSt,
      (∀ k n, Drv.get x.1 k = some n → SNormO n) → x.2.2.1.nary = c0.nary → Drv.CacheOK x.2.2.1 →
      NaryQ Q x.2.1 → ∀ x', l.foldlM (Drv.finalOne T scc keep) x = some x' → NaryQ Q x'.2.1
  | [], _, x, _, _, _, hq, x', h => by
    have e : x' = x := (Option.some.inj h).symm
    rw [e]
    exact hq
  | b :: l, hl, x, hml, hc, hco, hq, x', h => by
    obtain ⟨hbo, hbs⟩ := hl b (List.mem_cons_self ..)
    obtain ⟨r, hr, hn, e1, e2⟩ := doneMember_ret ht hm ho htl hbo hbs keep x.1 x.2.2.1 hml hc hsame hts hco
    have hco' : Drv.CacheOK r.2.2 :=
      (Drv.doneMember_ok (o := r.1) (ml' := r.2.1) (c' := r.2.2) hr (tblOK_of_snorm hml) hco).2.1
    have h1 : Drv.finalOne T scc keep x b
        = some (r.2.1, Drv.put x.2.1 b r.1.str, r.2.2,
            ⟨scc, x.1, [], x.2.2.1, b, Drv.Kind.done, keep⟩ :: x.2.2.2) := by
      unfold Drv.finalOne
      rw [hr]
      rfl
    rw [List.foldlM_cons, h1] at h
    refine finalFold_q hQ ht hm ho htl hsame hts keep l (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      (r.2.1, Drv.put x.2.1 b r.1.str, r.2.2, ⟨scc, x.1, [], x.2.2.1, b, Drv.Kind.done, keep⟩ :: x.2.2.2)
      ?_ e2 hco' ?_ x' h
    · intro k n hk
      have hk' : Drv.get r.2.1 k = some n := hk
      rw [e1] at hk'
      by_cases e : b = k
      · subst e; rw [get_put_self] at hk'; cases hk'; exact hn
      · rw [get_put_ne _ e] at hk'; exact hml k n hk'
    · intro k s hk
      have hk' : Drv.get (Drv.put x.2.1 b r.1.str) k = some s := hk
      by_cases e : b = k
      · subst e
        rw [get_put_self] at hk'
        cases hk'
        exact doneMember_q hQ ht hm ho hbo keep x.1 x.2.2.1 hml hc hsame hts hco hr
      · rw [get_put_ne _ e] at hk'; exact hq k s hk'

/-- **The final pass**: the straights it hands back and those of the `nary.cache` it leaves have `Q`. -/
theorem final_q (hQ : MemberQ Q) {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (htl : SoftRet T scc) (hsame : ∀ b, b ∈ scc → b ∈ order)
    (hq : NaryQ Q c.nary) (keep : Bool) (ml : Drv.Tbl NeedOrd) (c1 : Drv.Cache) (log : List Drv.Ev)
    (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c1.nary = c.nary) (hts : TabS T)
    (hco : Drv.CacheOK c1)
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (h : Drv.final T scc keep ml c1 log = some r) :
    NaryQ Q r.2.1.nary ∧ NaryQ Q r.1 := by
  obtain ⟨x, hx, cx, -, -⟩ := finalFold_ret ht hm ho htl hsame hts keep scc (fun b hb => ⟨hsame b hb, hb⟩)
    (ml, [], c1, log) hml hc hco (fun _ _ h => by cases h)
  have fq : NaryQ Q x.2.1 := finalFold_q hQ ht hm ho htl hsame hts keep scc (fun b hb => ⟨hsame b hb, hb⟩)
    (ml, [], c1, log) hml hc hco (fun _ _ h => by cases h) x hx
  have e : r = (x.2.1, { x.2.2.1 with nary := x.2.1 ++ x.2.2.1.nary }, x.2.2.2) := by
    unfold Drv.final at h
    rw [hx] at h
    exact (Option.some.inj h).symm
  subst e
  refine ⟨?_, fq⟩
  intro k s hk
  have hk' : Drv.get (x.2.1 ++ x.2.2.1.nary) k = some s := hk
  rw [get_append] at hk'
  cases h1 : Drv.get x.2.1 k with
  | some s' => rw [h1] at hk'; cases hk'; exact fq k _ h1
  | none => rw [h1, cx] at hk'; exact hq k s hk'

/-! ## `+compile-scc-in` and the list of SCCs -/

/-- **`Drv.compileScc`**: past a bound, the `nary.cache` it leaves and the straights it hands back have `Q`. -/
theorem compileScc_q (hQ : MemberQ Q) {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (htl : SoftRet T scc) (hsame : ∀ b, b ∈ scc → b ∈ order)
    (hts : TabS T) (hco : Drv.CacheOK c) (hq : NaryQ Q c.nary) (log : List Drv.Ev) :
    ∃ fuel, ∀ n r, Drv.compileScc T (fuel + n) scc order c log = some r → NaryQ Q r.2.1.nary ∧ NaryQ Q r.1 := by
  cases h1 : scc.all (fun b => (Drv.get c.nary b).isSome) with
  | true =>
    refine ⟨0, fun n r h => ?_⟩
    have e : r = (scc.filterMap (fun b => (Drv.get c.nary b).map fun s => (b, s)), c, log) := by
      unfold Drv.compileScc at h
      rw [h1] at h
      exact (Option.some.inj h).symm
    subst e
    exact ⟨hq, get_cachedQ hq scc⟩
  | false =>
    cases h2 : Drv.alone T scc with
    | true =>
      refine ⟨0, fun n r h => ?_⟩
      have h' : Drv.final T scc false [] c log = some r := by
        unfold Drv.compileScc at h
        rw [h1, h2] at h
        simpa using h
      exact final_q hQ ht hm ho htl hsame hq false [] c log (fun _ _ h => by cases h) rfl hts hco h'
    | false =>
      obtain ⟨m, fuel, x, hmay, hx, hxn, hxc⟩ := compileScc_sweeps ht hm ho log
      refine ⟨fuel, fun n r h => ?_⟩
      have h' : Drv.final T scc true x.1 x.2.1 x.2.2 = some r := by
        unfold Drv.compileScc at h
        rw [h1, h2] at h
        simpa only [Bool.false_eq_true, if_false, hmay, Option.bind_some, hx n] using h
      exact final_q hQ ht hm ho htl hsame hq true x.1 x.2.1 x.2.2 hxn hxc hts
        (sweeps_cok hco hmay (hx 0)).2 h'

/-- **`Drv.compileAll`**: past a bound, the `nary.cache` it leaves has `Q`. -/
theorem compileAll_q (hQ : MemberQ Q) {T : Drv.Tab} (ht : TabOK T) (hts : TabS T) : ∀ (l : List (List Bell × List Bell))
    (c : Drv.Cache) (log : List Drv.Ev),
    (∀ so, so ∈ l → Members T so.2 ∧ (∀ b, b ∈ so.1 → b ∈ so.2) ∧ SoftRet T so.1) →
    ListOrder T l (fun k => (Drv.get c.nary k).isSome = true) → NaryOK c.nary → Drv.CacheOK c → NaryQ Q c.nary →
    ∃ fuel, ∀ n r, Drv.compileAll T (fuel + n) l c log = some r → NaryQ Q r.1.nary
  | [], c, log, _, _, _, _, hq => ⟨0, fun n r h => by
      have e : r = (c, log) := (Option.some.inj h).symm
      rw [e]
      exact hq⟩
  | (scc, order) :: l, c, log, hl, hord, hn, hco, hq => by
    obtain ⟨hm, hsame, htl⟩ := hl (scc, order) (List.mem_cons_self ..)
    have ho : OrderOK T scc order c.nary := fun b hb nm hi k hk hh hs => by
      have := hord.1 b hb nm hi k hk hh hs
      obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp this
      exact ⟨s, hs', hn k s hs'⟩
    obtain ⟨f1, r1, hr, p1, p2, -⟩ := compileScc_ret ht hm ho htl hsame hn hts hco log
    obtain ⟨f1', hq1⟩ := compileScc_q hQ ht hm ho htl hsame hts hco hq log
    have q1 : NaryQ Q r1.2.1.nary := (hq1 f1 r1 (by rw [Nat.add_comm]; exact hr f1')).1
    obtain ⟨f2, h2⟩ := compileAll_q hQ ht hts l r1.2.1 r1.2.2 (fun so hso => hl so (List.mem_cons_of_mem _ hso))
      (ListOrder.mono l p2 hord.2) p1 (compileScc_cok hco (hr 0)).2 q1
    refine ⟨f1 + f2, fun n r h => ?_⟩
    have e1 : f1 + f2 + n = f1 + (f2 + n) := by omega
    have e2 : f1 + f2 + n = f2 + (f1 + n) := by omega
    have h' : ((Drv.compileScc T (f1 + f2 + n) scc order c log).bind fun r =>
        Drv.compileAll T (f1 + f2 + n) l r.2.1 r.2.2) = some r := h
    rw [show Drv.compileScc T (f1 + f2 + n) scc order c log = some r1 from by rw [e1]; exact hr _] at h'
    simp only [Option.bind_some] at h'
    rw [e2] at h'
    exact h2 _ r h'

/-- `Drv.compileUnary`: past a bound, the `nary.cache` it leaves has `Q`. -/
theorem compileUnary_q (hQ : MemberQ Q) {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T)
    (hm : Members T order) {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (htl : SoftRet T scc)
    (hsame : ∀ b, b ∈ scc → b ∈ order) (hts : TabS T) (hco : Drv.CacheOK c) (hq : NaryQ Q c.nary)
    (log : List Drv.Ev) {func : Bell} :
    ∃ fuel, ∀ n u, Drv.compileUnary T (fuel + n) scc order func c log = some u → NaryQ Q u.2.1.nary := by
  obtain ⟨fuel, h⟩ := compileScc_q hQ ht hm ho htl hsame hts hco hq log
  refine ⟨fuel, fun n u hu => ?_⟩
  unfold Drv.compileUnary at hu
  obtain ⟨r, hr, hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨nm, -, hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hu
  exact (h n r hr).1

/-- `compilePlan_ret` with a predicate of the entries of `nary.cache`. -/
theorem compilePlan_q (hQ : MemberQ Q) {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat}
    (ht : TabOK T) (hr : AskRank T S rk) (hg : ∀ k, (∃ m, T.code k = some m) → SccOK T (S k)) {b : Bell}
    (hb : ∃ m, T.code b = some m) {n : Nat} (hn : rk b ≤ n) (c : Drv.Cache) (log : List Drv.Ev)
    (hc : NaryOK c.nary) (hts : TabS T) (hco : Drv.CacheOK c) (hq : NaryQ Q c.nary) :
    ∃ fuel, ∀ j r, Drv.compileAll T (fuel + j) (plan T S n b) c log = some r → NaryQ Q r.1.nary :=
  compileAll_q hQ ht hts (plan T S n b) c log (fun so hso => plan_code hg n hb hso) (plan_order hr n b hn _) hc
    hco hq

end

/-- `compileUnaryAll_stable` with a predicate of the entries of `nary.cache` in the place of `NaryOK`. -/
theorem compileUnaryAll_q {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat}
    (ht : TabOK T) (hr : AskRank T S rk) (hg : ∀ k, (∃ m, T.code k = some m) → SccOK T (S k)) {func : Bell}
    {nm : Nomm} (hcode : T.code func = some nm) (hcl : ∀ k, k ∈ callB nm → ∃ m', T.code k = some m') {n : Nat}
    (hn : rk func ≤ n) (c : Drv.Cache) (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS T)
    (hco : Drv.CacheOK c) (hq : NaryQ Q c.nary) :
    ∃ fuel, ∀ j r u, Drv.compileAll T (fuel + j) (planU T S n func) c log = some r →
      Drv.compileUnary T (fuel + j) (S func).1 (S func).2 func r.1 r.2 = some u → NaryQ Q u.2.1.nary := by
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
  obtain ⟨f1', hq1⟩ := compileAll_q hQ ht hts (planU T S n func) c log
    (fun so hso => by
      obtain ⟨k, hk, hso⟩ := List.mem_flatMap.mp hso
      exact plan_code hg n (hcodeK k hk) hso)
    (listOrder_flatMap _ _ (fun k hk P => plan_order hr n k (hrank k hk) P) _) hc hco hq
  have qr : NaryQ Q r.1.nary := hq1 f1 r (by rw [Nat.add_comm]; exact h1 f1')
  obtain ⟨f4, h4⟩ := compileUnary_q hQ ht hfg.1 ho hfg.2.2 hfg.2.1 hts (compileAll_cok _ _ _ _ hco (h1 0)) qr r.2
    (func := func)
  refine ⟨f1 + f4, fun j r' u e1 e2 => ?_⟩
  have e : f1 + f4 + j = f1 + (f4 + j) := by omega
  rw [e, h1] at e1
  cases e1
  exact h4 (f1 + j) u (by rw [show f4 + (f1 + j) = f1 + f4 + j from by omega]; exact e2)

/-- `compileUnaryTop_stable` with a predicate of the entries of `nary.cache` in the place of `NaryOK`. -/
theorem compileUnaryTop_q {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {T : Drv.Tab} {scc : Bell → List Bell} {rk : Bell → Nat}
    (ht : TabOK (withInl T (sccOrd T scc) rk)) (hr : AskRank (withInl T (sccOrd T scc) rk) (sccOrd T scc) rk)
    (hi : InlOK T (sccOrd T scc))
    (hcode : ∀ b, (∃ m, T.code b = some m) → ∀ x, x ∈ scc b → ∃ m, T.code x = some m)
    (hsoft : ∀ b, (∃ m, T.code b = some m) → SoftRet (withInl T (sccOrd T scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : T.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS (withInl T (sccOrd T scc) rk)) (hco : Drv.CacheOK c)
    (hq : NaryQ Q c.nary) :
    ∃ fuel, ∀ j r u,
      Drv.compileAll (withInl T (sccOrd T scc) rk) (fuel + j)
          (planU (withInl T (sccOrd T scc) rk) (sccOrd T scc) n func) c log = some r →
        Drv.compileUnary (withInl T (sccOrd T scc) rk) (fuel + j) (scc func)
          ((orderM T (scc func)).getD []) func r.1 r.2 = some u → NaryQ Q u.2.1.nary := by
  have hdU : ∀ b k, k ∈ asksU T (sccOrd T scc) b → rk k < rk b := fun b k hk => hr.downU b k hk
  exact compileUnaryAll_q hQ ht hr
    (fun k hk => sccOK_inl (T := T) (scc := scc) (fun b m h => ht.a10 b m h) hr.self hdU hi (hcode k hk)
      (hsoft k hk)) hfunc (hi.closed func nm hfunc) hn c log hc hts hco hq

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- `compileUnaryScan_stable` with a predicate of the entries of `nary.cache` in the place of `NaryOK`. -/
theorem compileUnaryScan_q {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {lib : Lib} {L : LongB M} (hI : InvB lib L)
    (hcov : CallsCover L.code)
    {fl : Bell → Option Bool} {cole : Bell → Option Noun} {scc : Bell → List Bell} {rk : Bell → Nat}
    (hflag : ∀ b m, realOf L.code b = some m → ∃ pu, fl b = some pu)
    (hr : AskRank (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
      (sccOrd (scanTab L fl cole) scc) rk)
    (hcls : ∀ b k, k ∈ scc b → scc k = scc b)
    (hcode : ∀ b, (∃ m, realOf L.code b = some m) → ∀ x, x ∈ scc b → ∃ m, realOf L.code x = some m)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hco : Drv.CacheOK c) (hq : NaryQ Q c.nary) :
    ∃ fuel, ∀ j r u,
      Drv.compileAll (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (fuel + j)
          (planU (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
            (sccOrd (scanTab L fl cole) scc) n func) c log = some r →
        Drv.compileUnary (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (fuel + j) (scc func)
          ((orderM (scanTab L fl cole) (scc func)).getD []) func r.1 r.2 = some u → NaryQ Q u.2.1.nary := by
  have ht : TabOK (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) :=
    { a10 := scan_a10 hI
      closed := fun b m hb k hk => scan_closed hI b m hb k (infoB_sub_callB _ _ hk)
      flag := hflag
      less := scan_less hI
      hot := fun b nd h => by simp [withInl, scanTab] at h }
  have hi : InlOK (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) :=
    { cls := fun b k hk => hcls b k hk
      self := by
        intro b m hb hin
        have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
        show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
        rw [he]
        exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
      closed := scan_closed hI }
  exact compileUnaryTop_q hQ ht hr hi hcode hsoft hfunc hn c log hc (scan_tabS hI _ _ _ _) hco hq

/-- `unaryRunP_parts` with a predicate of the entries of `nary.cache` in the place of `NaryOK`. -/
theorem unaryRunP_q {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j sccs scc) (sccX fS L sccs scc b))
    {inl : M Bell Nomm} (hinl : InlInv L j inl) (c0 : Drv.Cache) (hc : NaryOK c0.nary)
    (hco : Drv.CacheOK c0) (hq : NaryQ Q c0.nary) :
    ∃ fuel, ∀ k r u,
      Drv.compileAll (tabX fS L j sccs scc inl) (fuel + k)
          (planU (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) (Treap.tap L.code).length func) c0 [] = some r →
        Drv.compileUnary (tabX fS L j sccs scc inl) (fuel + k) (tapKeys scc) (ordX fS L j sccs scc func).2 func
          r.1 r.2 = some u → NaryQ Q u.2.1.nary := by
  rw [tabX_eq hinl (sccX_sccT hfS hS hin hscc)]
  have hs : SccIs L.code (sccX fS L sccs scc) := sccX_is hfS hS hin hscc
  have e : tabX0 fS L j sccs scc =
      withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  have hflag : ∀ b m, realOf L.code b = some m → ∃ pu, flagX j b = some pu := by
    intro b m hb
    obtain ⟨en, hen, -⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨p, hp⟩ := hfl b en hen
    exact ⟨p.1, by simp [flagX, hp]⟩
  have hsoft' : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code))
        (sccX fS L sccs scc b) := by
    intro b hb
    have h := hsoft b hb
    rw [e] at h
    exact h
  obtain ⟨fuel, hr⟩ := compileUnaryScan_q hQ hI hcov (fl := flagX j)
    (cole := fun b => Treap.get j.cole b) (scc := sccX fS L sccs scc) (rk := rkOf L.code) hflag
    (askRank_scan hI hcov hs _ _) (sccIs_cls hs) (sccIs_code hs) hsoft' hfunc (rkOf_le L.code func) c0 [] hc hco hq
  have hfm : func ∈ tapKeys scc :=
    (mem_tapKeys scc func).mpr ((has_iff scc func).mp ((hscc func).mpr ⟨CReach.refl _, CReach.refl _⟩))
  have ef : tapKeys scc = sccX fS L sccs scc func := by simp [sccX, hfm]
  refine ⟨fuel, fun k r u e1 e2 => ?_⟩
  unfold ordX tab0X at e1 e2
  rw [e] at e1 e2
  rw [ef] at e2
  exact hr k r u e1 e2

/-- `compilePlanScan_stable` with a predicate of the entries of `nary.cache`. -/
theorem compilePlanScan_q {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {fl : Bell → Option Bool} {cole : Bell → Option Noun} {scc : Bell → List Bell} {rk : Bell → Nat}
    (hflag : ∀ b m, realOf L.code b = some m → ∃ pu, fl b = some pu)
    (hr : AskRank (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
      (sccOrd (scanTab L fl cole) scc) rk)
    (hcls : ∀ b k, k ∈ scc b → scc k = scc b)
    (hcode : ∀ b, (∃ m, realOf L.code b = some m) → ∀ x, x ∈ scc b → ∃ m, realOf L.code x = some m)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hco : Drv.CacheOK c) (hq : NaryQ Q c.nary) :
    ∃ fuel, ∀ j r,
      Drv.compileAll (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (fuel + j)
        (plan (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
          (sccOrd (scanTab L fl cole) scc) n func) c log = some r → NaryQ Q r.1.nary := by
  have ht : TabOK (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) :=
    { a10 := scan_a10 hI
      closed := fun b m hb k hk => scan_closed hI b m hb k (infoB_sub_callB _ _ hk)
      flag := hflag
      less := scan_less hI
      hot := fun b nd h => by simp [withInl, scanTab] at h }
  have hi : InlOK (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) :=
    { cls := fun b k hk => hcls b k hk
      self := by
        intro b m hb hin
        have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
        show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
        rw [he]
        exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
      closed := scan_closed hI }
  have hdU : ∀ b k, k ∈ asksU (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) b → rk k < rk b :=
    fun b k hk => hr.downU b k hk
  exact compilePlan_q hQ ht hr
    (fun k hk => sccOK_inl (T := scanTab L fl cole) (scc := scc) (fun b m h => ht.a10 b m h) hr.self hdU hi
      (hcode k hk) (hsoft k hk)) (b := func) ⟨nm, hfunc⟩ hn c log hc (scan_tabS hI _ _ _ _) hco hq


/-- `sccRunP_parts` with a predicate of the entries of `nary.cache`. -/
theorem sccRunP_q {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j sccs scc) (sccX fS L sccs scc b))
    {inl : M Bell Nomm} (hinl : InlInv L j inl) (c0 : Drv.Cache) (hc : NaryOK c0.nary)
    (hco : Drv.CacheOK c0) (hq : NaryQ Q c0.nary) :
    ∃ fuel, ∀ k r,
      Drv.compileAll (tabX fS L j sccs scc inl) (fuel + k)
        (plan (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) (Treap.tap L.code).length func) c0 [] = some r →
      NaryQ Q r.1.nary := by
  rw [tabX_eq hinl (sccX_sccT hfS hS hin hscc)]
  have hs : SccIs L.code (sccX fS L sccs scc) := sccX_is hfS hS hin hscc
  have e : tabX0 fS L j sccs scc =
      withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  have hflag : ∀ b m, realOf L.code b = some m → ∃ pu, flagX j b = some pu := by
    intro b m hb
    obtain ⟨en, hen, -⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨p, hp⟩ := hfl b en hen
    exact ⟨p.1, by simp [flagX, hp]⟩
  have hsoft' : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code))
        (sccX fS L sccs scc b) := by
    intro b hb
    have h := hsoft b hb
    rw [e] at h
    exact h
  obtain ⟨fuel, hr⟩ := compilePlanScan_q hQ hI hcov (fl := flagX j)
    (cole := fun b => Treap.get j.cole b) (scc := sccX fS L sccs scc) (rk := rkOf L.code) hflag
    (askRank_scan hI hcov hs _ _) (sccIs_cls hs) (sccIs_code hs) hsoft' hfunc (rkOf_le L.code func) c0 [] hc hco hq
  refine ⟨fuel, fun k r h => ?_⟩
  unfold ordX tab0X at h
  rw [e] at h
  exact hr k r h

/-! ## The instance -/

/-- **The driver of `+compile-unary` of the instance leaves a `nary.cache` with `Q`**, when the cache of the state
had. -/
theorem naryQ_unaryRunX {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {lib : Lib}
    (hsoft : SoftRetX M R lib sccFuelX) {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)}
    {scc : M Bell Unit} {func : Bell} {nm : Nomm} (hI : InvB lib L) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags) (hfunc : realOf L.code func = some nm)
    (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hc : NaryOK (Treap.tap c.nary))
    (hco : Drv.CacheOK ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩) (hq : NaryQ Q (Treap.tap c.nary))
    {u : Straight TM × Drv.Cache × List Drv.Ev}
    (hu : unaryRunX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
        (unaFuelX (R := R) sccFuelX func scc L j c) = some u) : NaryQ Q u.2.1.nary := by
  have hs := hsoft L j c.sccs scc hI hcov hin hfl hS
  obtain ⟨f1, r, u1, -, h1⟩ := unaryRunP_parts sccFuelX_ok hI hcov hin hfl hfunc hS hscc hs hinl
    ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ hc hco
  obtain ⟨f2, h2⟩ := unaryRunP_q hQ sccFuelX_ok hI hcov hin hfl hfunc hS hscc hs hinl
    ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ hc hco hq
  have hoq : NaryQ Q u1.2.1.nary :=
    h2 f1 r u1 (by rw [Nat.add_comm]; exact (h1 f2).1) (by rw [Nat.add_comm]; exact (h1 f2).2)
  obtain ⟨N, keep, hd⟩ := demandRun_stable
    (cands := asksU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) func ++
      asksOf (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc func)) h1
  have hrun : ∀ k, unaryRunX sccFuelX L j c.sccs scc c.rest.inl func
      ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ (N + k) =
        some (u1.1, pruneC ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ u1.2.1 keep, u1.2.2) := hd
  have hP : ∃ n, UnaryFuelX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ n :=
    ⟨N + 0, by rw [hrun 0]; rfl, fun k => by rw [Nat.add_assoc, hrun, hrun]⟩
  have hsp := fuelOf_spec hP
  have hu' : unaryRunX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
      (fuelOf (UnaryFuelX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩)) =
        some (u1.1, pruneC ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ u1.2.1 keep, u1.2.2) := by
    rw [← hsp.2 N, Nat.add_comm]
    exact hrun _
  unfold unaFuelX at hu
  rw [hu'] at hu
  cases hu
  exact naryQ_prune keep hoq

/-- **The driver of `+compile-scc` of the instance leaves a `nary.cache` with `Q`**, when the cache of the state
had. -/
theorem naryQ_sccRunX {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {lib : Lib}
    (hsoft : SoftRetX M R lib sccFuelX) {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)}
    {scc : M Bell Unit} {func : Bell} {nm : Nomm} (hI : InvB lib L) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags) (hfunc : realOf L.code func = some nm)
    (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hc : NaryOK (Treap.tap c.nary))
    (hco : Drv.CacheOK ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩) (hq : NaryQ Q (Treap.tap c.nary))
    {u : Drv.Cache × List Drv.Ev}
    (hu : sccRunX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
        (sccCFuelX (R := R) sccFuelX func scc L j c) = some u) : NaryQ Q u.1.nary := by
  have hs := hsoft L j c.sccs scc hI hcov hin hfl hS
  obtain ⟨N0, r, -, -, hr⟩ := sccRunP_parts sccFuelX_ok hI hcov hin hfl hfunc hS hscc hs hinl
    ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ hc hco
  obtain ⟨f2, h2⟩ := sccRunP_q hQ sccFuelX_ok hI hcov hin hfl hfunc hS hscc hs hinl
    ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ hc hco hq
  have qr : NaryQ Q r.1.nary := h2 N0 r (by rw [Nat.add_comm]; exact hr f2)
  obtain ⟨N, keep, -, hd⟩ := demandScc_stable (roots := tapKeys scc) hr
  have hrun : ∀ k, sccRunX sccFuelX L j c.sccs scc c.rest.inl func
      ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ (N + k) =
        some (pruneC ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ r.1 keep, r.2) := hd
  have hP : ∃ n, SccFuelC sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ n :=
    ⟨N + 0, by rw [hrun 0]; rfl, fun k => by rw [Nat.add_assoc, hrun, hrun]⟩
  have hsp := fuelOf_spec hP
  have hu' : sccRunX sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
      (fuelOf (SccFuelC sccFuelX L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩)) =
        some (pruneC ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ r.1 keep, r.2) := by
    rw [← hsp.2 N, Nat.add_comm]
    exact hrun _
  unfold sccCFuelX at hu
  rw [hu'] at hu
  cases hu
  exact naryQ_prune keep qr

/-- A predicate of the entries of a map of the state, on its list. -/
theorem naryQ_tap {Q : Bell → Straight TM → Prop} {m : M Bell (Straight TM)}
    (h : ∀ k s, Treap.get m k = some s → Q k s) : NaryQ Q (Treap.tap m) :=
  fun k s hk => h k s ((Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk))

/-- The write-back of a table with `Q` into a map with `Q`. -/
theorem writeBack_q {Q : Bell → Straight TM → Prop} {m : M Bell (Straight TM)} {l : Drv.Tbl (Straight TM)}
    (hm : ∀ k s, Treap.get m k = some s → Q k s) (hl : NaryQ Q l) :
    ∀ k s, Treap.get (writeBack l m) k = some s → Q k s := by
  intro k s hk
  unfold writeBack at hk
  rw [get_foldr_put] at hk
  cases hg : Drv.get l k with
  | some v =>
    rw [hg] at hk
    cases hk
    exact hl k _ hg
  | none =>
    rw [hg] at hk
    exact hm k s hk

/-- **`+compile-unary` of the instance leaves a `nary.cache` whose every entry has `Q`**, when the cache it was
handed had. -/
theorem naryQ_unaryArm {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {lib : Lib}
    (hsoft : SoftRetX M R lib sccFuelX) {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)}
    {scc : M Bell Unit} {func : Bell} {nm : Nomm} (hI : InvB lib L) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags) (hfunc : realOf L.code func = some nm)
    (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hc : NaryOK (Treap.tap c.nary))
    (hco : Drv.CacheOK ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩)
    (hq : ∀ k s, Treap.get c.nary k = some s → Q k s) {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX sccFuelX (unaFuelX sccFuelX) func scc L j h c = some u) :
    ∀ k s, Treap.get u.2.nary k = some s → Q k s := by
  unfold unaryArmX at hu
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
  exact writeBack_q hq (naryQ_unaryRunX hQ hsoft hI hcov hin hfl hfunc hS hscc hinl hc hco (naryQ_tap hq) hw)

/-- **`+compile-scc` of the instance leaves a `nary.cache` whose every entry has `Q`**, when the cache it was
handed had; `scc` is the class of a bell `b` with code. -/
theorem naryQ_sccArm {Q : Bell → Straight TM → Prop} (hQ : MemberQ Q) {lib : Lib}
    (hsoft : SoftRetX M R lib sccFuelX) {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)}
    {scc : M Bell Unit} {b : Bell} {nm : Nomm} (hI : InvB lib L) (hcov : CallsCover L.code)
    (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags) (hb : realOf L.code b = some nm)
    (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code b x ∧ CReach L.code x b)
    (hinl : InlInv L j c.rest.inl) (hc : NaryOK (Treap.tap c.nary))
    (hco : Drv.CacheOK ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩)
    (hq : ∀ k s, Treap.get c.nary k = some s → Q k s) {h : H}
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)}
    (hu : sccArmX sccFuelX (sccCFuelX sccFuelX) scc L j h c = some u) :
    ∀ k s, Treap.get u.2.nary k = some s → Q k s := by
  unfold sccArmX at hu
  cases htk : tapKeys scc with
  | nil =>
    simp only [htk, List.head?_nil, Option.some.injEq] at hu
    subst hu
    exact hq
  | cons func rest =>
    have hfm : func ∈ tapKeys scc := by
      rw [htk]
      exact List.mem_cons_self ..
    have hbm : b ∈ tapKeys scc :=
      (mem_tapKeys scc b).mpr ((has_iff scc b).mp ((hscc b).mpr ⟨CReach.refl _, CReach.refl _⟩))
    obtain ⟨hf1, hf2⟩ := (hscc func).mp ((has_iff scc func).mpr ((mem_tapKeys scc func).mp hfm))
    have hscc' : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func := fun x => by
      rw [hscc x]
      exact ⟨fun h => ⟨hf2.trans h.1, h.2.trans hf1⟩, fun h => ⟨hf1.trans h.1, h.2.trans hf2⟩⟩
    have hs := sccX_is sccFuelX_ok hS hin hscc
    have ef : sccX sccFuelX L c.sccs scc b = tapKeys scc := by simp [sccX, hbm]
    obtain ⟨nf, hfunc⟩ := sccIs_code hs b ⟨nm, hb⟩ func (by rw [ef]; exact hfm)
    simp only [htk, List.head?_cons] at hu
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
    exact writeBack_q hq (naryQ_sccRunX hQ hsoft hI hcov hin hfl hfunc hS hscc' hinl hc hco (naryQ_tap hq) hw)

end Formalization.SkaModel.Total

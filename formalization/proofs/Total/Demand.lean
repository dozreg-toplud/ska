import proofs.Total.Plan

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The cache exactly the Hoon's: what is compiled is what was asked

The Hoon compiles a callee outside the SCC ON DEMAND: `+callee-need` (Hoon 5388) calls `+callee-compiled` (5403 to
4684) when a compile asks the need of a bell that has no straight in `nary.cache`.  A pure call whose product is not
used is dropped before that (4070 to 4079, and 4527 in `+run-shape`), so a callee named in the nomm of a member is not
always compiled.  A driver that compiles every SCC of the list `planU` (the callees the nomm names) has a `nary.cache`
and a `sure.cache` that hold bells which the Hoon's do not.

WHY NOT A DRIVER THAT STOPS AT THE BELL.  The compile of a member is `runModel` in a `CallEnv` whose `need` is a
function `Bell → Option NeedOrd`; where it gives `none` the model gives `none`, and it does not say WHICH bell it
stopped at.  No run of that model on other answers tells either: an answer made up for a bell changes what the run
asks behind it.  So a driver that compiles "the bell the compile stopped at" would need a run model that hands the
bell back.

WHAT IS DONE HERE.  The plan is compiled as before, callees first (`compileAllD`: `Drv.compileAll`, and beside it
what each SCC really asked).  **A compile asks the need of `k` iff the same compile, in the same cache without the
straight of `k`, does not return** (`askedScc`, `askedU`): the two runs are one run up to the first ask of `k`.
Then the cache keeps, of what the plan compiled, the SCCs that the compiles of the SCC of `func`, of `func` by
subject, and of the kept SCCs asked (`wanted`, a walk of the list from its end: callers come after their callees),
and the entries of the cache of the start (`pruneC`).

Results (the proofs of this file take no premise but the monotonicity of the driver in its fuel):

* `compileAllD_fst`: the cache and the log of `compileAllD` are those of `Drv.compileAll`;
* `compileScc_mono`, `compileUnary_mono`: more fuel does not move a result of the driver;
* `EvC`, the functions of the fuel that do not move from some fuel on, with its closure lemmas;
* **`demandRun_stable`**: where the driver on the plan returns one result from some fuel on, so does `demandRun`,
  and the `nary` it leaves is `NaryOK`.

No file of `proofs/Sound/Compile` is edited; of it only the model `FinEnvDef.lean` is read. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

/-! ## The definitions -/

/-- `nary.cache` without the straight of one bell. -/
def delKey (c : Drv.Cache) (k : Bell) : Drv.Cache :=
  { c with nary := c.nary.filter fun p => !decide (p.1 = k) }

/-- **The bells whose need the compile of an SCC asked**, of the bells outside it that the nomm of its members
names: those without whose straight the compile does not return. -/
def askedScc (T : Drv.Tab) (n : Nat) (so : List Bell × List Bell) (c : Drv.Cache) : List Bell :=
  (asksOf T so).filter fun k => (Drv.compileScc T n so.1 so.2 (delKey c k) []).isNone

/-- **`Drv.compileAll`, and beside it what each SCC of the list asked**: the members of the SCC with the bells
asked by its compile (none where the SCC was in the cache already: `Drv.compileScc` then returns at once, Hoon
3556 to 3559). -/
def compileAllD (T : Drv.Tab) (n : Nat) : List (List Bell × List Bell) → Drv.Cache → List Drv.Ev →
    Option ((Drv.Cache × List Drv.Ev) × List (List Bell × List Bell))
  | [], c, log => some ((c, log), [])
  | so :: l, c, log =>
    (Drv.compileScc T n so.1 so.2 c log).bind fun r =>
      (compileAllD T n l r.2.1 r.2.2).map fun q => (q.1, (so.1, askedScc T n so c) :: q.2)

/-- **The bells that are compiled in the Hoon**: the roots, and what the SCCs with a wanted member asked, with
their members.  The list is walked from its end: an SCC stands in front of the SCCs whose compiles ask it. -/
def wanted (edges : List (List Bell × List Bell)) (roots : List Bell) : List Bell :=
  edges.foldr (fun e W => if e.1.any (fun m => decide (m ∈ W)) then e.1 ++ (e.2 ++ W) else W) roots

/-- **The cache with what the Hoon compiled**: the entries of the bells of the cache of the start, and of the
bells kept.  `rets` is the driver's table as it is: the driver does not write it (`Drv.compileAll_rets`), and
the arms of the instance do not read it back (they write `rets.cache` of the state by `retsBack`). -/
def pruneC (c0 c : Drv.Cache) (keep : List Bell) : Drv.Cache :=
  { nary := c.nary.filter fun p => (Drv.get c0.nary p.1).isSome || decide (p.1 ∈ keep)
    sure := c.sure.filter fun p => (Drv.get c0.sure p.1).isSome || decide (p.1 ∈ keep)
    rets := c.rets }

/-- **The bells whose need `+compile-unary` of `func` asked** (the compile of its SCC and the code by subject), of
the candidates `cands`. -/
def askedU (T : Drv.Tab) (n : Nat) (scc order : List Bell) (func : Bell) (cands : List Bell) (c : Drv.Cache) :
    List Bell :=
  cands.filter fun k => (Drv.compileUnary T n scc order func (delKey c k) []).isNone

/-- **`+compile-unary` with the cache the Hoon leaves**: the list `pl` compiled callees first, `func` compiled
with its SCC `scc`, and of the cache only the SCCs that were asked (`wanted`) beside the cache of the start. -/
def demandRun (T : Drv.Tab) (n : Nat) (pl : List (List Bell × List Bell)) (cands : List Bell)
    (scc order : List Bell) (func : Bell) (c : Drv.Cache) : Option (Straight TM × Drv.Cache × List Drv.Ev) :=
  (compileAllD T n pl c []).bind fun q =>
    (Drv.compileUnary T n scc order func q.1.1 q.1.2).map fun u =>
      (u.1, pruneC c u.2.1 (wanted q.2 (scc ++ askedU T n scc order func cands q.1.1)), u.2.2)

/-! ## `compileAllD` is `Drv.compileAll` -/

theorem compileAllD_fst (T : Drv.Tab) (n : Nat) : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev), (compileAllD T n l c log).map Prod.fst = Drv.compileAll T n l c log
  | [], _, _ => rfl
  | so :: l, c, log => by
    obtain ⟨scc, order⟩ := so
    show ((Drv.compileScc T n scc order c log).bind fun r =>
      (compileAllD T n l r.2.1 r.2.2).map fun q => (q.1, (scc, askedScc T n (scc, order) c) :: q.2)).map Prod.fst =
      (Drv.compileScc T n scc order c log).bind fun r => Drv.compileAll T n l r.2.1 r.2.2
    cases Drv.compileScc T n scc order c log with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, Option.map_map]
      rw [← compileAllD_fst T n l r.2.1 r.2.2]
      rfl

/-! ## The driver is monotone in its fuel -/

/-- **More fuel does not move a result of `Drv.compileScc`.** -/
theorem compileScc_mono (T : Drv.Tab) (n : Nat) (scc order : List Bell) (c : Drv.Cache) (log : List Drv.Ev)
    (r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev) (h : Drv.compileScc T n scc order c log = some r) :
    Drv.compileScc T (n + 1) scc order c log = some r := by
  unfold Drv.compileScc at h ⊢
  split
  · rename_i hc; rw [ite_eq_left hc] at h; exact h
  · rename_i hc
    rw [ite_eq_right hc] at h
    split
    · rename_i ha; rw [ite_eq_left ha] at h; exact h
    · rename_i ha
      rw [ite_eq_right ha] at h
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨m, hm, x, hx, hf⟩ := h
      exact ⟨m, hm, x, sweepLoop_mono _ _ _ _ _ _ _ _ hx, hf⟩

/-- **More fuel does not move a result of `Drv.compileUnary`.** -/
theorem compileUnary_mono (T : Drv.Tab) (n : Nat) (scc order : List Bell) (func : Bell) (c : Drv.Cache)
    (log : List Drv.Ev) (u : Straight TM × Drv.Cache × List Drv.Ev)
    (h : Drv.compileUnary T n scc order func c log = some u) :
    Drv.compileUnary T (n + 1) scc order func c log = some u := by
  unfold Drv.compileUnary at h ⊢
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [compileScc_mono T n scc order c log r hr]
  exact h

/-! ## Functions of the fuel that do not move from some fuel on -/

/-- **A function of the fuel that does not move from some fuel on.** -/
def EvC {α : Type} (f : Nat → α) : Prop := ∃ N v, ∀ j, f (N + j) = v

theorem EvC.const {α : Type} (v : α) : EvC (fun _ : Nat => v) := ⟨0, v, fun _ => rfl⟩

/-- A function of the fuel and of a value that does not move, at a value that does not move. -/
theorem EvC.subst {α β : Type} {f : Nat → α} {g : Nat → α → β} (hf : EvC f) (hg : ∀ v, EvC (fun n => g n v)) :
    EvC (fun n => g n (f n)) := by
  obtain ⟨N1, v, h1⟩ := hf
  obtain ⟨N2, w, h2⟩ := hg v
  refine ⟨N1 + N2, w, fun j => ?_⟩
  show g (N1 + N2 + j) (f (N1 + N2 + j)) = w
  rw [show N1 + N2 + j = N1 + (N2 + j) from by omega, h1, show N1 + (N2 + j) = N2 + (N1 + j) from by omega]
  exact h2 _

theorem EvC.map {α β : Type} {f : Nat → α} (g : α → β) (hf : EvC f) : EvC (fun n => g (f n)) :=
  EvC.subst (g := fun _ v => g v) hf (fun v => EvC.const (g v))

/-- A function to `Option` that more fuel does not move once it returns. -/
theorem EvC.of_mono {α : Type} {f : Nat → Option α} (h : ∀ n r, f n = some r → f (n + 1) = some r) : EvC f := by
  have hadd : ∀ n r, f n = some r → ∀ j, f (n + j) = some r := by
    intro n r hn j
    induction j with
    | zero => exact hn
    | succ j ih => exact h _ _ ih
  by_cases hex : ∃ n r, f n = some r
  · obtain ⟨n, r, hn⟩ := hex
    exact ⟨n, some r, hadd n r hn⟩
  · refine ⟨0, none, fun j => ?_⟩
    cases hj : f (0 + j) with
    | none => rfl
    | some r => exact absurd ⟨_, r, hj⟩ hex

theorem EvC.bindO {α β : Type} {f : Nat → Option α} {g : Nat → α → Option β} (hf : EvC f)
    (hg : ∀ r, EvC (fun n => g n r)) : EvC (fun n => (f n).bind (g n)) :=
  EvC.subst (g := fun n v => v.bind (g n)) hf (fun v => by
    cases v with
    | none => exact EvC.const none
    | some r => exact hg r)

theorem EvC.filter {κ : Type} {p : Nat → κ → Bool} : ∀ (l : List κ), (∀ k, k ∈ l → EvC (fun n => p n k)) →
    EvC (fun n => l.filter (p n))
  | [], _ => EvC.const []
  | k :: l, h => by
    have h1 := h k List.mem_cons_self
    have h2 := EvC.filter l (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    have := EvC.subst (g := fun n (b : Bool) => if b then k :: l.filter (p n) else l.filter (p n)) h1 (fun b => by
      cases b with
      | false => exact h2
      | true => exact EvC.map (fun x => k :: x) h2)
    have e : (fun n => (k :: l).filter (p n)) =
        fun n => if p n k = true then k :: l.filter (p n) else l.filter (p n) := by
      funext n
      rw [List.filter_cons]
    rw [e]
    exact this

theorem evC_compileScc (T : Drv.Tab) (scc order : List Bell) (c : Drv.Cache) (log : List Drv.Ev) :
    EvC (fun n => Drv.compileScc T n scc order c log) :=
  EvC.of_mono (fun n r h => compileScc_mono T n scc order c log r h)

theorem evC_compileUnary (T : Drv.Tab) (scc order : List Bell) (func : Bell) (c : Drv.Cache) (log : List Drv.Ev) :
    EvC (fun n => Drv.compileUnary T n scc order func c log) :=
  EvC.of_mono (fun n r h => compileUnary_mono T n scc order func c log r h)

theorem evC_askedScc (T : Drv.Tab) (so : List Bell × List Bell) (c : Drv.Cache) :
    EvC (fun n => askedScc T n so c) :=
  EvC.filter _ (fun k _ => EvC.map Option.isNone (evC_compileScc T so.1 so.2 (delKey c k) []))

theorem evC_askedU (T : Drv.Tab) (scc order : List Bell) (func : Bell) (cands : List Bell) (c : Drv.Cache) :
    EvC (fun n => askedU T n scc order func cands c) :=
  EvC.filter _ (fun k _ => EvC.map Option.isNone (evC_compileUnary T scc order func (delKey c k) []))

theorem evC_compileAllD (T : Drv.Tab) : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache) (log : List Drv.Ev),
    EvC (fun n => compileAllD T n l c log)
  | [], c, log => EvC.const _
  | so :: l, c, log => by
    refine EvC.subst (g := fun n (a : List Bell) => (Drv.compileScc T n so.1 so.2 c log).bind fun r =>
      (compileAllD T n l r.2.1 r.2.2).map fun q => (q.1, (so.1, a) :: q.2)) (evC_askedScc T so c) (fun a => ?_)
    exact EvC.bindO (evC_compileScc T so.1 so.2 c log) (fun r => EvC.map _ (evC_compileAllD T l r.2.1 r.2.2))

/-- **`demandRun` does not move from some fuel on**, whatever it is run on. -/
theorem evC_demandRun (T : Drv.Tab) (pl : List (List Bell × List Bell)) (cands scc order : List Bell) (func : Bell)
    (c : Drv.Cache) : EvC (fun n => demandRun T n pl cands scc order func c) := by
  unfold demandRun
  refine EvC.bindO (evC_compileAllD T pl c []) (fun q => ?_)
  refine EvC.subst (g := fun n (a : List Bell) => (Drv.compileUnary T n scc order func q.1.1 q.1.2).map fun u =>
    (u.1, pruneC c u.2.1 (wanted q.2 (scc ++ a)), u.2.2)) (evC_askedU T scc order func cands q.1.1) (fun a => ?_)
  exact EvC.map _ (evC_compileUnary T scc order func q.1.1 q.1.2)

/-! ## The cache that is kept -/

theorem get_filter_key {α : Type} (P : Bell → Bool) : ∀ (l : Drv.Tbl α) (k : Bell),
    Drv.get (l.filter fun p => P p.1) k = if P k then Drv.get l k else none
  | [], k => by simp [Drv.get]
  | (k', v) :: l, k => by
    rw [List.filter_cons]
    by_cases hk : k' = k
    · subst hk
      cases hp : P k' with
      | true => simp [Drv.get]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [get_filter_key P l k', hp]
        rfl
    · cases hp : P k' with
      | true =>
        simp only [ite_true, Drv.get, ite_eq_right hk]
        exact get_filter_key P l k
      | false =>
        simp only [Bool.false_eq_true, ite_false, Drv.get, ite_eq_right hk]
        exact get_filter_key P l k

theorem naryOK_prune {c0 c : Drv.Cache} (keep : List Bell) (h : NaryOK c.nary) : NaryOK (pruneC c0 c keep).nary := by
  intro k s hk
  unfold pruneC at hk
  rw [get_filter_key (fun b => (Drv.get c0.nary b).isSome || decide (b ∈ keep))] at hk
  split at hk
  · exact h k s hk
  · cases hk

/-- **Where the driver on the list returns one result from some fuel on, so does `demandRun`**: the same straight
and log, and of the cache what was asked. -/
theorem demandRun_stable {T : Drv.Tab} {pl : List (List Bell × List Bell)} {cands scc order : List Bell}
    {func : Bell} {c : Drv.Cache} {N0 : Nat} {r : Drv.Cache × List Drv.Ev}
    {u : Straight TM × Drv.Cache × List Drv.Ev}
    (h : ∀ j, Drv.compileAll T (N0 + j) pl c [] = some r ∧
      Drv.compileUnary T (N0 + j) scc order func r.1 r.2 = some u) :
    ∃ N keep, ∀ j, demandRun T (N + j) pl cands scc order func c = some (u.1, pruneC c u.2.1 keep, u.2.2) := by
  obtain ⟨N, v, hv⟩ := evC_demandRun T pl cands scc order func c
  have h0 : demandRun T (N + N0) pl cands scc order func c = v := hv N0
  obtain ⟨h1, h2⟩ := h N
  rw [show N0 + N = N + N0 from by omega] at h1 h2
  have h3 := compileAllD_fst T (N + N0) pl c []
  rw [h1] at h3
  obtain ⟨q, hq, hq1⟩ := Option.map_eq_some_iff.mp h3
  subst hq1
  unfold demandRun at h0
  rw [hq] at h0
  simp only [Option.bind_some, h2, Option.map_some] at h0
  refine ⟨N, wanted q.2 (scc ++ askedU T (N + N0) scc order func cands q.1.1), fun j => ?_⟩
  exact (hv j).trans h0.symm

end Formalization.SkaModel.Total

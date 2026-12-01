import lemmas.Ska.SccLoopSoft2Shape
import lemmas.Ska.SccLoopDfs
import lemmas.Ska.SofModel

/-! # A model of the final table of the SCC loop (track M, 2026-12-01)

What `+compile-scc-in` (`desk/lib/nock-compilation.hoon`, lines 3447 to 3724) leaves for every
bell of a code table, as a function of the table alone: the need of the bell's `nary.cache`
entry, its `sure.cache` entry, and the data of its `%done` compile.

**The definition, in words.**  A bell `c` is *below* a bell `b` when `b` reaches `c` through
`calls` and `c` does not reach `b` (`c` is in another SCC, a callee's).  The table is defined by
recursion on that relation.  At a bell `b`, with the table known at every bell below it:
1. the environment of the compile of `b`'s SCC answers at the bells below `b` with the table's need
   and sure need, and nowhere else (`envBelow`): this is `+callee-compiled` (4621 to 4629) and
   `+callee-sure` (4601 to 4604) at a callee outside the SCC;
2. the loop model `compileSccIn` (`Ska/SccLoop.lean`: the `%may` sweep, the sweeps to the fixed
   point, the final pass; or the final pass alone for one bell that does not call itself) runs on
   the configuration of that SCC at that environment, from NO entry in `map-local` and NO entry of
   `sure.cache` at the members (`St.empty`);
3. the table at `b` is what that run leaves at `b`: `ml` (the need of the entry), `sure`, and, from
   the ghost fields of the model's state, the event of `b`'s `%done` compile (`finEv`) and the views
   it read (`rd`).

The recursion is `tabRun` (on a fuel, the depth of the nesting), `tabAt s rk` is `tabRun` at the
fuel `rk b + 1` for a rank `rk` that falls along `below`.  PROVED: `tabRun_stable` (every larger
fuel gives the same), `tabAt_eq` (THE FIXED POINT EQUATION: the table at `b` is the loop on `b`'s
SCC at the table below `b`), `tabAt_rank` (it does not depend on the rank).  No congruence of the
member compile is used: the environment is masked to the bells below, so two fuels give the SAME
environment, as functions.

The configuration is a parameter (`TabSrc.cfg`), so the same recursion runs on the pill's sets
(`Glue/TabOf.lean`: `cfgRealSS2`, the model that tracks I and K link to the pill) and on computable
ones (`Ska/TabModelCheck.lean`: the check against the real compiler).

**The test `sof`** (3976 to 3983) reads `b-sur`, which is `+callee-sure` of the callee: `sure.cache`
at that moment.  `CallEnv.sof` does not take it, and `envView` does not change `sof`.  The sweeps do
not read `CallEnv.sof` (`+run-shape` has its own test, `softTest`), and the final pass (`keep` `&`,
every member with an entry) does not change `sure.cache` (`final_sure`).  So `cfgSof` runs the loop
twice: once to find what the members read first thing after the sweeps, and once with the test
`sofTest` at those sure needs (at the bells below, at the table's). -/

namespace Formalization.SkaModel.SccLoop

open Nock Formalization.Hoon Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-! ## The fuel of the loop does not matter -/

section Loop

variable {B N : Type} [DecidableEq B] [DecidableEq N]

/-- **The loop on more fuel gives the same.** -/
theorem loop_mono (c : Cfg B N) (top : B → N) :
    ∀ (n : Nat) (st s : St B N), loop c top n st = some s → ∀ m, n ≤ m → loop c top m st = some s
  | 0, _, _, h, _, _ => by simp [loop] at h
  | n + 1, st, s, h, m, hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [loop] at h ⊢
    split at h
    · next ha => rw [if_pos ha]; exact loop_mono c top n _ s h m' (by omega)
    · next ha => rw [if_neg ha]; exact h

/-- **`compileSccIn` on more fuel gives the same.** -/
theorem compileSccIn_mono (c : Cfg B N) (done : Bool) (st0 : St B N) {n m : Nat} {s : St B N}
    (h : compileSccIn c done n st0 = some s) (hm : n ≤ m) : compileSccIn c done m st0 = some s := by
  unfold compileSccIn at h ⊢
  cases done with
  | true => exact h
  | false =>
    simp only [Bool.false_eq_true, if_false, Option.map_eq_some_iff] at h ⊢
    obtain ⟨s', h1, h2⟩ := h
    exact ⟨s', loop_mono c _ n _ s' h1 m hm, h2⟩

/-- Two fuels at which `compileSccIn` answers give the same state. -/
theorem compileSccIn_fuel (c : Cfg B N) (done : Bool) (st0 : St B N) {n m : Nat} {s s' : St B N}
    (h : compileSccIn c done n st0 = some s) (h' : compileSccIn c done m st0 = some s') : s = s' := by
  rcases Nat.le_total n m with hl | hl
  · exact Option.some.inj ((compileSccIn_mono c done st0 h hl).symm.trans h')
  · exact Option.some.inj (h.symm.trans (compileSccIn_mono c done st0 h' hl))

/-! ## What the final pass did at a member, read off the ghost state -/

/-- **The event of the `%done` compile of `b`**: the last one of the trace. -/
def finEv (s : St B N) (b : B) : Option (Ev B N) :=
  (s.tr.filter fun e => e.b == b && e.mode == Mode.done).getLast?

/-- **The pessimized need** of `b`'s `%done` compile: `need-pessimized` when the compile found an
entry and `need-pessimized` is not `need-new` (line 3614: `(finish `need-pessimized)`); `none` when
`finish` got `~`. -/
def finPes (s : St B N) (b : B) : Option N :=
  (finEv s b).bind fun e => if e.prev.isSome && e.np != e.nn then some e.np else none

/-- **The final pass with `keep` does not change `sure.cache` where it has an entry**: `member`
puts `u.was` back (line 3549). -/
theorem member_keep_sure (c : Cfg B N) (top : B → N) (b : B) (m : Mode) (st : St B N) (k : B)
    (h : k = b → (st.sure b).isSome) : (member c top b m true st).2.sure k = st.sure k := by
  by_cases hk : k = b
  · subst hk
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h rfl)
    simp only [member, upd_same, hw]
    simp
  · exact (member_ml_ne c top b m true st hk).2.1

theorem final_sure (c : Cfg B N) (st : St B N) (h : ∀ b ∈ c.scc, (st.sure b).isSome) (k : B) :
    (final c true st).sure k = st.sure k := by
  unfold final
  suffices H : ∀ (l : List B) (st' : St B N), (∀ b ∈ l, (st'.sure b).isSome) →
      (l.foldl (fun st b => (member c (fun _ => c.none) b Mode.done true st).2) st').sure k = st'.sure k from
    H c.scc st h
  intro l
  induction l with
  | nil => intro st' _; rfl
  | cons b l ih =>
    intro st' hl
    simp only [List.foldl_cons]
    have e : ∀ x, (member c (fun _ => c.none) b Mode.done true st').2.sure x = st'.sure x := fun x =>
      member_keep_sure c _ b Mode.done st' x fun _ => hl b (List.mem_cons_self ..)
    rw [ih _ (fun x hx => by rw [e x]; exact hl x (List.mem_cons_of_mem _ hx)), e k]

end Loop

/-! ## The recursion over the bells below -/

/-- **What the recursion reads of a code table.**
* `cfg b env`: the configuration of the loop on the SCC of `b`, at the environment `env` of the
  callees outside it;
* `done b`: `b` is alone in its SCC and does not call itself (line 3473);
* `fuel b env`: a fuel of the loop;
* `base`: the fields `pure`, `ring`, `cod`, `sof` of the environment (its `need` and `sure` are
  replaced);
* `below b c`: `b` reaches `c` and `c` does not reach `b`. -/
structure TabSrc where
  cfg : Bell → CallEnv → Cfg Noun NeedOrd
  done : Bell → Bool
  fuel : Bell → CallEnv → Nat
  base : CallEnv
  below : Bell → Bell → Bool

/-- **The environment of the compile of `b`'s SCC**: the need and the sure need that the runs
`run` left at the bells below `b`; nothing elsewhere. -/
def envBelow (s : TabSrc) (b : Bell) (run : Bell → Option (St Noun NeedOrd)) : CallEnv :=
  { s.base with
    need := fun c => if s.below b c then (run c).bind fun x => x.ml c.toNoun else Option.none
    sure := fun c => if s.below b c then ((run c).bind fun x => x.sure c.toNoun).getD NeedOrd.none
      else NeedOrd.none }

/-- **The loop on the SCC of `b`** at an environment, from no entry. -/
def sccRun (s : TabSrc) (b : Bell) (env : CallEnv) : Option (St Noun NeedOrd) :=
  compileSccIn (s.cfg b env) (s.done b) (s.fuel b env) St.empty

/-- **The table, with a fuel for the nesting**: the final state of the loop on the SCC of each
bell. -/
def tabRun (s : TabSrc) : Nat → Bell → Option (St Noun NeedOrd)
  | 0, _ => Option.none
  | n + 1, b => sccRun s b (envBelow s b (tabRun s n))

/-- **The table at a rank**: `tabRun` at the fuel `rk b + 1`. -/
def tabAt (s : TabSrc) (rk : Bell → Nat) (b : Bell) : Option (St Noun NeedOrd) := tabRun s (rk b + 1) b

/-- A rank falls along `below`. -/
def TabSrc.Rk (s : TabSrc) (rk : Bell → Nat) : Prop := ∀ b c, s.below b c = true → rk c < rk b

theorem envBelow_congr (s : TabSrc) (b : Bell) {f g : Bell → Option (St Noun NeedOrd)}
    (h : ∀ c, s.below b c = true → f c = g c) : envBelow s b f = envBelow s b g := by
  have h1 : (fun c => if s.below b c then (f c).bind fun x => x.ml c.toNoun else Option.none) =
      (fun c => if s.below b c then (g c).bind fun x => x.ml c.toNoun else Option.none) := by
    funext c
    by_cases hc : s.below b c = true
    · rw [if_pos hc, if_pos hc, h c hc]
    · rw [if_neg hc, if_neg hc]
  have h2 : (fun c => if s.below b c then ((f c).bind fun x => x.sure c.toNoun).getD NeedOrd.none
        else NeedOrd.none) =
      (fun c => if s.below b c then ((g c).bind fun x => x.sure c.toNoun).getD NeedOrd.none else NeedOrd.none) := by
    funext c
    by_cases hc : s.below b c = true
    · rw [if_pos hc, if_pos hc, h c hc]
    · rw [if_neg hc, if_neg hc]
  show CallEnv.mk _ _ _ _ _ _ = CallEnv.mk _ _ _ _ _ _
  rw [h1, h2]

/-- **Every fuel above the rank gives the same.** -/
theorem tabRun_stable (s : TabSrc) {rk : Bell → Nat} (hrk : s.Rk rk) :
    ∀ (k : Nat) (b : Bell), rk b ≤ k → ∀ n, rk b < n → tabRun s n b = tabAt s rk b := by
  intro k
  induction k with
  | zero =>
    intro b hb n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    show sccRun s b _ = sccRun s b _
    rw [envBelow_congr s b (g := tabRun s (rk b))]
    intro c hc
    have := hrk b c hc
    omega
  | succ k ih =>
    intro b hb n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    show sccRun s b _ = sccRun s b _
    rw [envBelow_congr s b (g := tabRun s (rk b))]
    intro c hc
    have hlt := hrk b c hc
    rw [ih c (by omega) n' (by omega), ih c (by omega) (rk b) hlt]

/-- **THE FIXED POINT EQUATION**: the table at `b` is the loop on the SCC of `b` at the table of
the bells below `b`. -/
theorem tabAt_eq (s : TabSrc) {rk : Bell → Nat} (hrk : s.Rk rk) (b : Bell) :
    tabAt s rk b = sccRun s b (envBelow s b (tabAt s rk)) := by
  show sccRun s b (envBelow s b (tabRun s (rk b))) = _
  rw [envBelow_congr s b (g := tabAt s rk)]
  intro c hc
  exact tabRun_stable s hrk (rk c) c (Nat.le_refl _) (rk b) (hrk b c hc)

/-- **The table does not depend on the rank.** -/
theorem tabAt_rank (s : TabSrc) {rk rk' : Bell → Nat} (h : s.Rk rk) (h' : s.Rk rk') : tabAt s rk = tabAt s rk' := by
  funext b
  rw [← tabRun_stable s h (rk b) b (Nat.le_refl _) (rk b + rk' b + 1) (by omega),
    ← tabRun_stable s h' (rk' b) b (Nat.le_refl _) (rk b + rk' b + 1) (by omega)]

/-- **The environment of the bells below `b`, at the table.** -/
def envT (s : TabSrc) (rk : Bell → Nat) (b : Bell) : CallEnv := envBelow s b (tabAt s rk)

/-- The need of the `nary.cache` entry. -/
def TabSrc.need (s : TabSrc) (rk : Bell → Nat) (b : Bell) : Option NeedOrd :=
  (tabAt s rk b).bind fun x => x.ml b.toNoun

/-- The `sure.cache` entry. -/
def TabSrc.sure (s : TabSrc) (rk : Bell → Nat) (b : Bell) : NeedOrd :=
  ((tabAt s rk b).bind fun x => x.sure b.toNoun).getD NeedOrd.none

/-- The pessimized need of the final pass. -/
def TabSrc.pes (s : TabSrc) (rk : Bell → Nat) (b : Bell) : Option NeedOrd :=
  (tabAt s rk b).bind fun x => finPes x b.toNoun

/-- The views `(vn, vs)` that the `%done` compile of `b` read at the members. -/
def TabSrc.views (s : TabSrc) (rk : Bell → Nat) (b : Bell) : Option ((Noun → NeedOrd) × (Noun → NeedOrd)) :=
  (tabAt s rk b).bind fun x => (x.rd b.toNoun).map fun r => (r.1, r.2.1)

theorem envT_need (s : TabSrc) (rk : Bell → Nat) (b c : Bell) (h : s.below b c = true) :
    (envT s rk b).need c = s.need rk c ∧ (envT s rk b).sure c = s.sure rk c := by
  simp only [envT, envBelow, h, if_true, TabSrc.need, TabSrc.sure]
  exact ⟨trivial, trivial⟩

/-! ## The test `sof` at the callees' sure needs -/

/-- **`sof`** (lines 3976 to 3983) on `(made p sup)`, `p`, `q`, the callee and `b-ned`, with no
memo key: `+sound` fails, and `+need-soft` at `b-sur` (`sure c`) and `less.b-callee` holds or `p` or
`q` is hinted.  A crash of `+need-soft` (the sock `%void`) or of `+hinted` reads as `|`. -/
def sofTest (snd : Nomm → NeedOrd → Bool) (cod : Bell → Option Bool) (sure : Bell → NeedOrd) :
    Nomm → Nomm → Nomm → Bell → NeedOrd → Bool :=
  fun m p q c nd => !(snd m nd) && (orB (needSoft nd (sure c) c.less) (orB (hinted cod p) (hinted cod q))).getD false

/-- What the members read first thing after a run `s1`, and the environment's elsewhere. -/
def sureIn (scc : List Noun) (env : CallEnv) (s1 : Option (St Noun NeedOrd)) : Bell → NeedOrd :=
  fun c => if c.toNoun ∈ scc then (s1.bind fun x => x.sure c.toNoun).getD NeedOrd.none else env.sure c

/-- **The environment with the test `sof` of the final pass**: `mk e` is the configuration at the
environment `e`.  A first run (the test at the environment's sure needs) finds what the members
read first thing; the test is `sofTest` on those. -/
def envSof (scc : List Noun) (snd : Nomm → NeedOrd → Bool) (mk : CallEnv → Cfg Noun NeedOrd) (done : Bool)
    (fuel : Nat) (env : CallEnv) : CallEnv :=
  let s1 := compileSccIn (mk { env with sof := sofTest snd env.cod env.sure }) done fuel St.empty
  { env with sof := sofTest snd env.cod (sureIn scc env s1) }

/-- **The configuration with the test `sof` of the final pass.** -/
def cfgSof (scc : List Noun) (snd : Nomm → NeedOrd → Bool) (mk : CallEnv → Cfg Noun NeedOrd) (done : Bool)
    (fuel : Nat) (env : CallEnv) : Cfg Noun NeedOrd :=
  mk (envSof scc snd mk done fuel env)

end Formalization.SkaModel.SccLoop

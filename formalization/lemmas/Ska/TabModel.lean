import lemmas.Ska.SccLoopSoft2Shape
import lemmas.Ska.SccLoopDfs
import lemmas.Ska.SofModel
import lemmas.Ska.CompHintCls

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
SCC at the table below `b`), `tabAt_rank` (it does not depend on the rank), `tabRun_congr` /
`tabAt_congr` (two sources whose SCC runs agree on a set closed under `below` give the same table
there), `compileSccIn_congr` (the loop reads a configuration at the members only: `CfgAgree`).  No
congruence of the member compile is used: the environment is masked to the bells below, so two fuels give the SAME
environment, as functions.

The configuration is a parameter (`TabSrc.cfg`), so the same recursion runs on the pill's sets
(`Glue/TabOf.lean`: `cfgRealSS2`, the model that tracks I and K link to the pill) and on computable
ones (`Ska/TabModelCheck.lean`: the check against the real compiler).

**The test `sof`** (3976 to 3983) reads `b-sur`, which is `+callee-sure` of the callee: `sure.cache`
at that moment.  `CallEnv.sof` does not take it, and `envView` does not change `sof`.  The sweeps do
not read `CallEnv.sof` (`+run-shape` has its own test, `softTest`), and the final pass (`keep` `&`,
every member with an entry) does not change `sure.cache` (`final_sure`).  So `cfgSof` runs the loop
twice: once to find what the members read first thing after the sweeps, and once with the test at
those sure needs (at the bells below, at the table's).  PROVED (M2): the two runs leave the same
`sure.cache` (`compileSccIn_sure_congr`).  The test is `sofMask`: `sofTest` on the part of the table
the bell reaches.

**L1** (`FinalStill`): the final pass moves no entry.  Under it (`final_still`) the final pass
leaves the entries and `sure.cache` of the sweeps, and every `%done` compile reads the views of the
state the sweeps left. -/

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

/-! ## The loop reads a configuration at the members only -/

/-- **Two configurations agree at the members, on the modes `P`**: the same SCC, order and
`[%none ~]`, the same `kids` along the order, the same `msg`, and the same compile on the modes `P`,
at every bell of the SCC or of the order. -/
structure CfgAgree (P : Mode → Prop) (c1 c2 : Cfg B N) : Prop where
  scc : c1.scc = c2.scc
  order : c1.order = c2.order
  none : c1.none = c2.none
  kids : ∀ b ∈ c1.order, c1.kids b = c2.kids b
  msg : ∀ b, (b ∈ c1.scc ∨ b ∈ c1.order) → c1.msg b = c2.msg b
  comp : ∀ b mode, P mode → (b ∈ c1.scc ∨ b ∈ c1.order) → c1.comp b mode = c2.comp b mode

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (x : β), (∀ y, ∀ a ∈ l, f y a = g y a) → l.foldl f x = l.foldl g x
  | [], _, _ => rfl
  | a :: l, x, h => by
    simp only [List.foldl_cons]
    rw [h x a (List.mem_cons_self ..)]
    exact foldl_congr_mem f g l _ fun y a' ha => h y a' (List.mem_cons_of_mem _ ha)

/-- `member` reads the configuration through `none` and through `msg` and the compile of its bell
in its mode. -/
theorem member_congr (c1 c2 : Cfg B N) (top : B → N) (b : B) (mode : Mode) (keep : Bool) (st : St B N)
    (hn : c1.none = c2.none) (hm : c1.msg b = c2.msg b) (hc : c1.comp b mode = c2.comp b mode) :
    member c1 top b mode keep st = member c2 top b mode keep st := by
  have hv : viewS c1 st = viewS c2 st := by funext k; simp only [viewS, hn]
  simp only [member, hv, hn, hm, hc]

theorem sweepStep_congr {P : Mode → Prop} {c1 c2 : Cfg B N} (h : CfgAgree P c1 c2) (hP : P Mode.must) (top : B → N)
    (st : St B N) (b : B) (hb : b ∈ c1.order) : sweepStep c1 top st b = sweepStep c2 top st b := by
  have hd : dirty c1 st b = dirty c2 st b := by unfold dirty; rw [h.kids b hb]
  have hmem : ∀ keep, member c1 top b Mode.must keep st = member c2 top b Mode.must keep st := fun keep =>
    member_congr c1 c2 top b Mode.must keep st h.none (h.msg b (Or.inr hb)) (h.comp b Mode.must hP (Or.inr hb))
  simp only [sweepStep, hd, h.scc, hmem]

theorem loop_congr {P : Mode → Prop} {c1 c2 : Cfg B N} (h : CfgAgree P c1 c2) (hP : P Mode.must) (top : B → N) :
    ∀ (n : Nat) (st : St B N), loop c1 top n st = loop c2 top n st
  | 0, _ => rfl
  | n + 1, st => by
    have hs : sweep c1 top st = sweep c2 top st := by
      unfold sweep
      rw [← h.order]
      exact foldl_congr_mem _ _ _ _ fun y a ha => sweepStep_congr h hP top y a ha
    simp only [loop, hs, loop_congr h hP top n]

theorem final_congr_cfg {P : Mode → Prop} {c1 c2 : Cfg B N} (h : CfgAgree P c1 c2) (hP : P Mode.done) (keep : Bool)
    (st : St B N) : final c1 keep st = final c2 keep st := by
  unfold final
  rw [← h.scc, ← h.none]
  exact foldl_congr_mem _ _ _ _ fun y a ha =>
    congrArg Prod.snd (member_congr c1 c2 _ a Mode.done keep y h.none (h.msg a (Or.inl ha))
      (h.comp a Mode.done hP (Or.inl ha)))

/-- **The state the sweeps leave**, before the final pass: the `%may` sweep, then the loop. -/
def sweepsOf (c : Cfg B N) (fuel : Nat) (st0 : St B N) : Option (St B N) :=
  let sm := maySweep c st0
  loop c (topOf c sm) fuel { sm with ml := fun _ => none, tick := 0, ran := fun _ => none,
                                     chg := fun _ => none, any := false, rd := fun _ => none }

theorem compileSccIn_sweeps (c : Cfg B N) (fuel : Nat) (st0 : St B N) :
    compileSccIn c false fuel st0 = (sweepsOf c fuel st0).map (final c true) := by
  simp [compileSccIn, sweepsOf]

/-- **The sweeps read the compile on `%may` and `%must` only.** -/
theorem sweepsOf_congr {P : Mode → Prop} {c1 c2 : Cfg B N} (h : CfgAgree P c1 c2) (hm : P Mode.may)
    (hu : P Mode.must) (n : Nat) (st0 : St B N) : sweepsOf c1 n st0 = sweepsOf c2 n st0 := by
  have hms : maySweep c1 st0 = maySweep c2 st0 := by
    unfold maySweep
    rw [← h.order, ← h.none]
    exact foldl_congr_mem _ _ _ _ fun y a ha =>
      congrArg Prod.snd (member_congr c1 c2 _ a Mode.may false y h.none (h.msg a (Or.inr ha))
        (h.comp a Mode.may hm (Or.inr ha)))
  have ht : ∀ sm : St B N, topOf c1 sm = topOf c2 sm := fun sm => by
    funext k; simp only [topOf, h.none]
  unfold sweepsOf
  simp only [hms, ht, loop_congr h hu]

/-- **The loop gives the same on two configurations that agree at the members.** -/
theorem compileSccIn_congr {c1 c2 : Cfg B N} (h : CfgAgree (fun _ => True) c1 c2) (done : Bool) (n : Nat)
    (st0 : St B N) : compileSccIn c1 done n st0 = compileSccIn c2 done n st0 := by
  cases done with
  | true => simp only [compileSccIn, if_true, final_congr_cfg h trivial]
  | false =>
    rw [compileSccIn_sweeps, compileSccIn_sweeps, sweepsOf_congr h trivial trivial,
      funext (final_congr_cfg h trivial true)]

/-- After the sweeps every member has an entry and an entry of `sure.cache`. -/
theorem sweepsOf_entries (c : Cfg B N) {n : Nat} {st0 sl : St B N} (h : sweepsOf c n st0 = some sl)
    (hso : ∀ b ∈ c.scc, b ∈ c.order) : ∀ b ∈ c.scc, (sl.ml b).isSome ∧ (sl.sure b).isSome := fun b hb =>
  have r := loop_reads c _ n _ sl rfl (inv_empty c _ _ fun _ => rfl) h b (hso b hb)
  ⟨r.1, r.2.1⟩

theorem sweepsOf_fuel (c : Cfg B N) (st0 : St B N) {n m : Nat} {s s' : St B N} (h : sweepsOf c n st0 = some s)
    (h' : sweepsOf c m st0 = some s') : s = s' := by
  unfold sweepsOf at h h'
  rcases Nat.le_total n m with hl | hl
  · exact Option.some.inj ((loop_mono c _ n _ s h m hl).symm.trans h')
  · exact Option.some.inj (h.symm.trans (loop_mono c _ m _ s' h' n hl))

/-- **Two configurations that agree on `%may` and `%must` leave the same `sure.cache`**, whatever
their `%done` compiles (and their fuels): the sweeps do not read the `%done` compile, and the final
pass with `keep` puts back what it finds (`final_sure`).  Where the second answers, so does the
first, at the same fuel. -/
theorem compileSccIn_sure_congr {P : Mode → Prop} {c1 c2 : Cfg B N} (h : CfgAgree P c1 c2) (hm : P Mode.may)
    (hu : P Mode.must) (hso : ∀ b ∈ c1.scc, b ∈ c1.order) {m : Nat} {st0 s2 : St B N}
    (h2 : compileSccIn c2 false m st0 = some s2) :
    (∃ s1, compileSccIn c1 false m st0 = some s1) ∧
      ∀ n s1, compileSccIn c1 false n st0 = some s1 → ∀ k, s1.sure k = s2.sure k := by
  rw [compileSccIn_sweeps, Option.map_eq_some_iff] at h2
  obtain ⟨sl, hsl, rfl⟩ := h2
  have hsl1 : sweepsOf c1 m st0 = some sl := (sweepsOf_congr h hm hu m st0).trans hsl
  have hent := sweepsOf_entries c1 hsl1 hso
  refine ⟨⟨final c1 true sl, by rw [compileSccIn_sweeps, hsl1]; rfl⟩, fun n s1 h1 k => ?_⟩
  rw [compileSccIn_sweeps, Option.map_eq_some_iff] at h1
  obtain ⟨sl', hsl', rfl⟩ := h1
  obtain rfl := sweepsOf_fuel c1 st0 hsl' hsl1
  rw [final_sure c1 sl' (fun b hb => (hent b hb).2) k,
    final_sure c2 sl' (fun b hb => (hent b (h.scc ▸ hb)).2) k]

/-! ## The final pass that moves no entry (L1) -/

/-- **L1: the final pass moves no entry.**  On the state `sl` the sweeps left, the `%done` compile
of every member, at the views of `sl`, has a `need-new` whose `+msg-need-ord-kept` with the member's
entry is that entry (`need-pessimized` is `need.u.s-previous`: the compiler's debug assert
`%shape-moved`, lines 3603 to 3610, never fired on the corpus of `tools/hoon/tabdump.py`).  It
follows from `Hyp` of the configuration (`final_member`), which nobody has for the real one. -/
def FinalStill (c : Cfg B N) (sl : St B N) : Prop :=
  ∀ b ∈ c.scc, ∃ p, sl.ml b = some p ∧
    c.msg b (c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)).nn p = p

/-- **L1 from what it rests on**, each asked where the proof uses it:
* `hk`: the `%must` compile of a MEMBER reads the views at its `kids` only;
* `hsh`: on the views of the state `sl` the sweeps left, the `%done` compile of a member finds the
  `need-new` of its `%must` compile.  This is the compiler's debug assert `%shape-mismatch` (lines
  3552 to 3561), at the one state where the assert runs; `Hyp.shape` of `Ska/SccLoop.lean` asks it
  at EVERY pair of views, which is more than the final pass needs (and the `%done` compile of
  `cfgSof` has its test `sof` fixed at the sure needs of `sl`, the `%must` compile reads the view);
* `hms`, `hma`: `+msg-need-ord-kept` is idempotent and absorbs.
(`Hyp c` gives all four: `finalStill_of_hyp`.) -/
theorem finalStill_of (c : Cfg B N) {n : Nat} {st0 sl : St B N} (h : sweepsOf c n st0 = some sl)
    (hso : ∀ b ∈ c.scc, b ∈ c.order) (hkids : ∀ b, ∀ k ∈ c.kids b, k ∈ c.order)
    (hk : ∀ b ∈ c.scc, ∀ vn vs vn' vs', (∀ k ∈ c.kids b, vn k = vn' k ∧ vs k = vs' k) →
      c.comp b Mode.must vn vs = c.comp b Mode.must vn' vs')
    (hsh : ∀ b ∈ c.scc, (c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)).nn =
      (c.comp b Mode.must (viewN (fun _ => c.none) sl) (viewS c sl)).nn)
    (hms : ∀ b n, c.msg b n n = n) (hma : ∀ b n p, c.msg b n (c.msg b n p) = c.msg b n p) : FinalStill c sl := by
  intro b hb
  have hreads := loop_reads c _ n _ sl rfl (inv_empty c _ _ fun _ => rfl) h
  obtain ⟨-, hend⟩ := loop_end c _ n _ sl rfl h
  obtain ⟨r, hr, -⟩ := hend b (hso b hb)
  obtain ⟨vn, vs, hrd, hent⟩ := loop_left c _ n _ sl b (fun hx => by simp at hx) h (by simp [hr])
  obtain ⟨-, -, vn', vs', hrd', hv⟩ := hreads b (hso b hb)
  rw [hrd] at hrd'
  simp only [Option.some.injEq, Prod.mk.injEq] at hrd'
  obtain ⟨rfl, rfl, -⟩ := hrd'
  have hcomp : c.comp b Mode.must vn vs = c.comp b Mode.must (viewN (fun _ => c.none) sl) (viewS c sl) := by
    refine hk b hb _ _ _ _ fun k hkk => ?_
    obtain ⟨h1, h2⟩ := hv k hkk
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hreads k (hkids b k hkk)).1
    exact ⟨by rw [h1]; simp [viewN, hy], h2⟩
  rw [hsh b hb, ← hcomp]
  rcases hent with he | ⟨p, he⟩
  · exact ⟨_, he, hms _ _⟩
  · exact ⟨_, he, hma _ _ _⟩

theorem finalStill_of_hyp (c : Cfg B N) (hy : Hyp c) {n : Nat} {st0 sl : St B N} (h : sweepsOf c n st0 = some sl)
    (hso : ∀ b ∈ c.scc, b ∈ c.order) (hkids : ∀ b, ∀ k ∈ c.kids b, k ∈ c.order) : FinalStill c sl :=
  finalStill_of c h hso hkids (fun b _ => hy.kidsOnly b Mode.must) (fun b _ => hy.shape b _ _) hy.msgSelf hy.msgAbs

/-- One `%done` compile of the final pass under L1: the entries and `sure.cache` stay, the views
read are those of the state the sweeps left, the event has `prev = some p` and `np = p`. -/
theorem member_still (c : Cfg B N) (sl st : St B N) (b : B) (hml : ∀ k, st.ml k = sl.ml k)
    (hsu : ∀ k, st.sure k = sl.sure k) {p : N} (hp : sl.ml b = some p)
    (hmsg : c.msg b (c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)).nn p = p)
    (hs : (sl.sure b).isSome) :
    (∀ k, (member c (fun _ => c.none) b Mode.done true st).2.ml k = sl.ml k) ∧
    (∀ k, (member c (fun _ => c.none) b Mode.done true st).2.sure k = sl.sure k) ∧
    (member c (fun _ => c.none) b Mode.done true st).2.rd = upd st.rd b (some (viewN (fun _ => c.none) sl, viewS c sl,
      c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl))) ∧
    ∃ e : Ev B N, (member c (fun _ => c.none) b Mode.done true st).2.tr = st.tr ++ [e] ∧ e.b = b ∧ e.mode = Mode.done ∧
      e.nn = (c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)).nn ∧ e.prev = some p ∧ e.np = p := by
  have hvn : viewN (fun _ => c.none) st = viewN (fun _ => c.none) sl := by funext k; simp only [viewN, hml k]
  have hvs : viewS c st = viewS c sl := by funext k; simp only [viewS, hsu k]
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hstml : st.ml b = some p := by rw [hml b, hp]
  refine ⟨fun k => ?_, fun k => ?_, ?_, ?_⟩
  · by_cases hk : k = b
    · subst hk; simp only [member, hvn, hvs, hstml, hmsg]; simp [hp]
    · rw [(member_ml_ne c _ b _ _ st hk).1, hml k]
  · by_cases hk : k = b
    · subst hk; simp only [member, hsu k, hw]; simp
    · rw [(member_ml_ne c _ b _ _ st hk).2.1, hsu k]
  · rw [member_rd, hvn, hvs]
  · refine ⟨_, by simp only [member]; rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [hvn, hvs]
    · exact hstml
    · simp only [hvn, hvs, hstml, hmsg]

/-- **The final pass under L1**: it leaves every entry and every entry of `sure.cache` as the
sweeps left them; the views every member's `%done` compile read are those of that state; its event
has the entry as `prev` and as `np`. -/
theorem final_still (c : Cfg B N) (sl : St B N) (hF : FinalStill c sl) (hs : ∀ b ∈ c.scc, (sl.sure b).isSome) :
    (∀ k, (final c true sl).ml k = sl.ml k) ∧ (∀ k, (final c true sl).sure k = sl.sure k) ∧
    ∀ b ∈ c.scc, (final c true sl).rd b = some (viewN (fun _ => c.none) sl, viewS c sl,
        c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)) ∧
      ∃ e p, finEv (final c true sl) b = some e ∧ sl.ml b = some p ∧
        e.nn = (c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)).nn ∧ e.prev = some p ∧ e.np = p := by
  unfold final
  suffices H : ∀ (l : List B) (st : St B N), (∀ b ∈ l, b ∈ c.scc) → (∀ k, st.ml k = sl.ml k) →
      (∀ k, st.sure k = sl.sure k) →
      let s := l.foldl (fun st b => (member c (fun _ => c.none) b Mode.done true st).2) st
      (∀ k, s.ml k = sl.ml k) ∧ (∀ k, s.sure k = sl.sure k) ∧
      ∀ b, (b ∈ l ∨ (st.rd b = some (viewN (fun _ => c.none) sl, viewS c sl,
          c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)) ∧
          ∃ e p, finEv st b = some e ∧ sl.ml b = some p ∧
            e.nn = (c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)).nn ∧ e.prev = some p ∧ e.np = p)) →
        s.rd b = some (viewN (fun _ => c.none) sl, viewS c sl,
          c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)) ∧
        ∃ e p, finEv s b = some e ∧ sl.ml b = some p ∧
          e.nn = (c.comp b Mode.done (viewN (fun _ => c.none) sl) (viewS c sl)).nn ∧ e.prev = some p ∧ e.np = p by
    obtain ⟨h1, h2, h3⟩ := H c.scc sl (fun _ h => h) (fun _ => rfl) (fun _ => rfl)
    exact ⟨h1, h2, fun b hb => h3 b (Or.inl hb)⟩
  intro l
  induction l with
  | nil =>
    intro st _ h1 h2
    exact ⟨h1, h2, fun b hb => hb.elim (fun h => absurd h (by simp)) id⟩
  | cons a l ih =>
    intro st hl h1 h2
    obtain ⟨p, hp, hmsg⟩ := hF a (hl a (List.mem_cons_self ..))
    obtain ⟨m1, m2, m3, e, m4, m5, m6, m7, m8, m9⟩ :=
      member_still c sl st a h1 h2 hp hmsg (hs a (hl a (List.mem_cons_self ..)))
    obtain ⟨r1, r2, r3⟩ := ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m1 m2
    refine ⟨r1, r2, fun b hb => r3 b ?_⟩
    by_cases hba : b = a
    · subst hba
      refine Or.inr ⟨by rw [m3]; simp, e, p, ?_, hp, m7, m8, m9⟩
      unfold finEv
      rw [m4, List.filter_append]
      simp [m5, m6]
    · rcases hb with hb | ⟨hb1, e', p', hb2, hb3⟩
      · exact Or.inl ((List.mem_cons.1 hb).resolve_left hba)
      · refine Or.inr ⟨by rw [m3, upd_ne _ _ hba]; exact hb1, e', p', ?_, hb3⟩
        unfold finEv at hb2 ⊢
        rw [m4, List.filter_append]
        have : ([e].filter fun e => e.b == b && e.mode == Mode.done) = [] := by
          simp only [List.filter_cons, m5, List.filter_nil]
          rw [show (a == b) = false from beq_false_of_ne fun h => hba h.symm]
          rfl
        rw [this, List.append_nil]
        exact hb2

/-- The final pass compiles every member: its views are recorded. -/
theorem final_rd (c : Cfg B N) (keep : Bool) (st : St B N) {b : B} (hb : b ∈ c.scc) :
    ((final c keep st).rd b).isSome := by
  unfold final
  suffices H : ∀ (l : List B) (st : St B N), (b ∈ l ∨ (st.rd b).isSome) →
      ((l.foldl (fun st b => (member c (fun _ => c.none) b Mode.done keep st).2) st).rd b).isSome from
    H c.scc st (Or.inl hb)
  intro l
  induction l with
  | nil => intro st h; exact h.elim (fun h => absurd h (by simp)) id
  | cons a l ih =>
    intro st h
    refine ih _ ?_
    by_cases hba : b = a
    · subst hba; right; rw [member_rd]; simp
    · rcases h with h | h
      · exact Or.inl ((List.mem_cons.1 h).resolve_left hba)
      · right; rw [member_rd, upd_ne _ _ hba]; exact h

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

/-- **The table gives the same on two sources whose SCC runs agree** on a set `P` of bells closed
under `below`: where the runs at the bells below agree, the loop on the SCC of a bell of `P` gives
the same on both sources.  (The frame of the table across a poke, from the frame of one SCC's run.) -/
theorem tabRun_congr (s s' : TabSrc) (P : Bell → Prop) (hP : ∀ b c, P b → s.below b c = true → P c)
    (hrun : ∀ b, P b → ∀ run run' : Bell → Option (St Noun NeedOrd), (∀ c, s.below b c = true → run c = run' c) →
      sccRun s b (envBelow s b run) = sccRun s' b (envBelow s' b run')) :
    ∀ (n : Nat) (b : Bell), P b → tabRun s n b = tabRun s' n b
  | 0, _, _ => rfl
  | n + 1, b, hb => hrun b hb _ _ fun c hc => tabRun_congr s s' P hP hrun n c (hP b c hb hc)

/-- The same at ranks. -/
theorem tabAt_congr (s s' : TabSrc) {rk rk' : Bell → Nat} (hr : s.Rk rk) (hr' : s'.Rk rk') (P : Bell → Prop)
    (hP : ∀ b c, P b → s.below b c = true → P c)
    (hrun : ∀ b, P b → ∀ run run' : Bell → Option (St Noun NeedOrd), (∀ c, s.below b c = true → run c = run' c) →
      sccRun s b (envBelow s b run) = sccRun s' b (envBelow s' b run'))
    (b : Bell) (hb : P b) : tabAt s rk b = tabAt s' rk' b := by
  rw [← tabRun_stable s hr (rk b) b (Nat.le_refl _) (rk b + rk' b + 1) (by omega),
    ← tabRun_stable s' hr' (rk' b) b (Nat.le_refl _) (rk b + rk' b + 1) (by omega)]
  exact tabRun_congr s s' P hP hrun _ b hb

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

/-- **The test on the part of the table that a bell reaches** (`r c`: the bell reaches `c` through
`calls`): `sofTest` with `+sound-far` at depth 3 on the nomms `cod` of the reached bells, `+hinted`
on their flags `pur`, and their sure needs.  A compile of the bell passes the test only nomms whose
bells it reaches, so the mask changes nothing there (RUN: `Ska/TabModelCheck.lean` evaluates the
masked test and gives the compiler's data at every key); and as a FUNCTION the masked test is kept
by a poke that adds entries, which the test on the whole table is not (`sofTest .. madeW ..` in
`Ska/TabModelCheck.lean`). -/
def sofMask (r : Bell → Bool) (cod : Bell → Option Nomm) (pur : Bell → Option Bool) (sure : Bell → NeedOrd) :
    Nomm → Nomm → Nomm → Bell → NeedOrd → Bool :=
  sofTest (fun m d => (soundFar (fun c => if r c then cod c else Option.none) 3 m d).getD false)
    (fun c => if r c then pur c else Option.none) (fun c => if r c then sure c else NeedOrd.none)

/-- The masked test reads the sure needs at the callee only. -/
theorem sofMask_at (r : Bell → Bool) (cod : Bell → Option Nomm) (pur : Bell → Option Bool) {sure sure' : Bell → NeedOrd}
    {c : Bell} (h : sure c = sure' c) (m p q : Nomm) (nd : NeedOrd) :
    sofMask r cod pur sure m p q c nd = sofMask r cod pur sure' m p q c nd := by
  simp only [sofMask, sofTest, h]

/-- The masked test on two tables that agree where the mask holds. -/
theorem sofMask_congr {r r' : Bell → Bool} {cod cod' : Bell → Option Nomm} {pur pur' : Bell → Option Bool}
    {sure sure' : Bell → NeedOrd} (hr : r' = r) (hc : ∀ c, r c = true → cod' c = cod c)
    (hp : ∀ c, r c = true → pur' c = pur c) (hs : ∀ c, r c = true → sure' c = sure c) :
    sofMask r' cod' pur' sure' = sofMask r cod pur sure := by
  subst hr
  have h1 : (fun c => if r' c then cod' c else Option.none) = (fun c => if r' c then cod c else Option.none) := by
    funext c; by_cases h : r' c = true
    · rw [if_pos h, if_pos h, hc c h]
    · rw [if_neg h, if_neg h]
  have h2 : (fun c => if r' c then pur' c else Option.none) = (fun c => if r' c then pur c else Option.none) := by
    funext c; by_cases h : r' c = true
    · rw [if_pos h, if_pos h, hp c h]
    · rw [if_neg h, if_neg h]
  have h3 : (fun c => if r' c then sure' c else NeedOrd.none) = (fun c => if r' c then sure c else NeedOrd.none) := by
    funext c; by_cases h : r' c = true
    · rw [if_pos h, if_pos h, hs c h]
    · rw [if_neg h, if_neg h]
  unfold sofMask
  rw [h1, h2, h3]

/-- What the members read first thing after a run `s1`, and the environment's elsewhere. -/
def sureIn (scc : List Noun) (env : CallEnv) (s1 : Option (St Noun NeedOrd)) : Bell → NeedOrd :=
  fun c => if c.toNoun ∈ scc then (s1.bind fun x => x.sure c.toNoun).getD NeedOrd.none else env.sure c

/-- **The environment with the test `sof` of the final pass**: `tst sure` is the test at the
callees' sure needs `sure`, `mk e` the configuration at the environment `e`.  A first run (the test
at the environment's sure needs) finds what the members read first thing; the test is at those. -/
def envSof (scc : List Noun) (tst : (Bell → NeedOrd) → Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (mk : CallEnv → Cfg Noun NeedOrd) (done : Bool) (fuel : Nat) (env : CallEnv) : CallEnv :=
  let s1 := compileSccIn (mk { env with sof := tst env.sure }) done fuel St.empty
  { env with sof := tst (sureIn scc env s1) }

/-- **The configuration with the test `sof` of the final pass.** -/
def cfgSof (scc : List Noun) (tst : (Bell → NeedOrd) → Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (mk : CallEnv → Cfg Noun NeedOrd) (done : Bool) (fuel : Nat) (env : CallEnv) : Cfg Noun NeedOrd :=
  mk (envSof scc tst mk done fuel env)

/-! ## The mask changes nothing on what a bell reaches (track M3) -/

/-- `+hinted` reads the flags at the direct calls of the nomm. -/
theorem hinted_mask (r : Bell → Bool) (pur : Bell → Option Bool) : ∀ (p : Nomm), (∀ c ∈ callBells p, r c = true) →
    hinted (fun c => if r c then pur c else Option.none) p = hinted pur p
  | Nomm.n0 _, _ => rfl
  | Nomm.n1 _, _ => rfl
  | Nomm.n12 _ _, _ => rfl
  | Nomm.mean _ _ _ _ _, _ => rfl
  | Nomm.n3 p, h => by
    have hp := hinted_mask r pur p (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hp]
  | Nomm.n4 p, h => by
    have hp := hinted_mask r pur p (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hp]
  | Nomm.cons p q, h => by
    have hp := hinted_mask r pur p (fun c hc => h c (by simp [callBells, hc]))
    have hq := hinted_mask r pur q (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hp, hq]
  | Nomm.n5 p q, h => by
    have hp := hinted_mask r pur p (fun c hc => h c (by simp [callBells, hc]))
    have hq := hinted_mask r pur q (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hp, hq]
  | Nomm.n7 p q, h => by
    have hp := hinted_mask r pur p (fun c hc => h c (by simp [callBells, hc]))
    have hq := hinted_mask r pur q (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hp, hq]
  | Nomm.n10 _ p q, h => by
    have hp := hinted_mask r pur p (fun c hc => h c (by simp [callBells, hc]))
    have hq := hinted_mask r pur q (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hp, hq]
  | Nomm.n6 p q t, h => by
    have hp := hinted_mask r pur p (fun c hc => h c (by simp [callBells, hc]))
    have hq := hinted_mask r pur q (fun c hc => h c (by simp [callBells, hc]))
    have ht := hinted_mask r pur t (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hp, hq, ht]
  | Nomm.n11s _ q _, h => by
    have hq := hinted_mask r pur q (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hq]
  | Nomm.n11d _ p q _, h => by
    have hp := hinted_mask r pur p (fun c hc => h c (by simp [callBells, hc]))
    have hq := hinted_mask r pur q (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hp, hq]
  | Nomm.n2 p q Option.none, h => by
    simp only [hinted]
  | Nomm.n2 p q (some (b, k)), h => by
    have hb : r b = true := h b (by simp [callBells])
    have hp := hinted_mask r pur p (fun c hc => h c (by simp [callBells, hc]))
    have hq := hinted_mask r pur q (fun c hc => h c (by simp [callBells, hc]))
    simp only [hinted, hp, hq, hb, if_true]

/-- One depth of `+sound-far` reads the code table at the direct calls of the nomm. -/
theorem sfAt_mask (r : Bell → Bool) (cod : Bell → Option Nomm) (dep : Nat) (rec rec' : Nomm → NeedOrd → Option Bool)
    (hrec : ∀ c n, r c = true → cod c = some n → ∀ nd, rec' n nd = rec n nd) :
    ∀ (m : Nomm) (nd : NeedOrd), (∀ c ∈ callBells m, r c = true) →
      sfAt (fun c => if r c then cod c else Option.none) dep rec' m nd = sfAt cod dep rec m nd
  | Nomm.n0 _, nd, _ => by cases nd <;> rfl
  | Nomm.n1 _, nd, _ => by cases nd <;> rfl
  | Nomm.n3 _, nd, _ => by cases nd <;> rfl
  | Nomm.n4 _, nd, _ => by cases nd <;> rfl
  | Nomm.n5 _ _, nd, _ => by cases nd <;> rfl
  | Nomm.n12 _ _, nd, _ => by cases nd <;> rfl
  | Nomm.n2 _ _ Option.none, nd, _ => by cases nd <;> rfl
  | Nomm.cons p q, nd, h => by
    have hp := fun nd => sfAt_mask r cod dep rec rec' hrec p nd (fun c hc => h c (by simp [callBells, hc]))
    have hq := fun nd => sfAt_mask r cod dep rec rec' hrec q nd (fun c hc => h c (by simp [callBells, hc]))
    cases nd <;> simp only [sfAt, hp, hq]
  | Nomm.n6 _ q t, nd, h => by
    have hq := fun nd => sfAt_mask r cod dep rec rec' hrec q nd (fun c hc => h c (by simp [callBells, hc]))
    have ht := fun nd => sfAt_mask r cod dep rec rec' hrec t nd (fun c hc => h c (by simp [callBells, hc]))
    cases nd <;> simp only [sfAt, hq, ht]
  | Nomm.n7 _ q, nd, h => by
    have hq := fun nd => sfAt_mask r cod dep rec rec' hrec q nd (fun c hc => h c (by simp [callBells, hc]))
    cases nd <;> simp only [sfAt, hq]
  | Nomm.n11s _ q _, nd, h => by
    have hq := fun nd => sfAt_mask r cod dep rec rec' hrec q nd (fun c hc => h c (by simp [callBells, hc]))
    cases nd <;> simp only [sfAt, hq]
  | Nomm.n11d _ _ q _, nd, h => by
    have hq := fun nd => sfAt_mask r cod dep rec rec' hrec q nd (fun c hc => h c (by simp [callBells, hc]))
    cases nd <;> simp only [sfAt, hq]
  | Nomm.mean _ _ q _ _, nd, h => by
    have hq := fun nd => sfAt_mask r cod dep rec rec' hrec q nd (fun c hc => h c (by simp [callBells, hc]))
    cases nd <;> simp only [sfAt, hq]
  | Nomm.n10 _ v q, nd, h => by
    have hv := fun nd => sfAt_mask r cod dep rec rec' hrec v nd (fun c hc => h c (by simp [callBells, hc]))
    have hq := fun nd => sfAt_mask r cod dep rec rec' hrec q nd (fun c hc => h c (by simp [callBells, hc]))
    cases nd <;> simp only [sfAt, hv, hq]
  | Nomm.n2 _ _ (some (b, _)), nd, h => by
    have hb : r b = true := h b (by simp [callBells])
    cases nd <;> simp only [sfAt, hb, if_true]
    all_goals
      split
      · rfl
      · cases e : cod b with
        | none => rfl
        | some n => simp only [Option.bind_some, hrec b n hb e]

/-- **`+sound-far` on the masked code table**: where the mask is closed under the direct calls of
the nomms it covers and holds at the direct calls of the nomm, the mask changes nothing. -/
theorem soundFar_mask (r : Bell → Bool) (cod : Bell → Option Nomm)
    (hcl : ∀ c n, r c = true → cod c = some n → ∀ c' ∈ callBells n, r c' = true) :
    ∀ (d : Nat) (m : Nomm) (nd : NeedOrd), (∀ c ∈ callBells m, r c = true) →
      soundFar (fun c => if r c then cod c else Option.none) d m nd = soundFar cod d m nd
  | 0, m, nd, h => sfAt_mask r cod 0 _ _ (fun _ _ _ _ _ => rfl) m nd h
  | d + 1, m, nd, h =>
    sfAt_mask r cod (d + 1) (soundFar cod d) (soundFar (fun c => if r c then cod c else Option.none) d)
      (fun c n hc hn nd => soundFar_mask r cod hcl d n nd (hcl c n hc hn)) m nd h

/-- **The masked test is the test on the whole table** at every argument whose direct calls the
mask covers: the nomm `m` that `+sound` is asked about (`made`), the formulas `p` and `q` of the
call, and the callee `c`.  (`hcl`: the mask is closed under the direct calls of the nomms it
covers; for `reachB L b` it is the fact that the `calls` of an entry hold the direct calls of its
nomm.) -/
theorem sofMask_eq (r : Bell → Bool) (cod : Bell → Option Nomm) (pur : Bell → Option Bool) (sure : Bell → NeedOrd)
    (hcl : ∀ c n, r c = true → cod c = some n → ∀ c' ∈ callBells n, r c' = true) {m p q : Nomm} {c : Bell}
    (hm : ∀ c ∈ callBells m, r c = true) (hp : ∀ c ∈ callBells p, r c = true) (hq : ∀ c ∈ callBells q, r c = true)
    (hc : r c = true) (nd : NeedOrd) :
    sofMask r cod pur sure m p q c nd = sofTest (fun m d => (soundFar cod 3 m d).getD false) pur sure m p q c nd := by
  simp only [sofMask, sofTest, soundFar_mask r cod hcl 3 m nd hm, hinted_mask r pur p hp, hinted_mask r pur q hq, hc,
    if_true]

end Formalization.SkaModel.SccLoop

import lemmas.Fin.FinEnvDef
import lemmas.Total.MsgKept

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The sweep loop of `+compile-scc-in` ends (track TOT, run thirteen, task 3)

The loop is Hoon lines 3726 to 3763 of `desk/lib/nock-compilation.hoon`; its model is `Drv.sweepLoop`
(`lemmas/Fin/FinEnvDef.lean`, the model only: no proof of `lemmas/Fin` is imported), which takes a fuel, the number
of sweeps.  The sweep schedule, `+sure-of` and `+meet-sure` are Claude-written, so the claim is OURS, and it is
proved here, not assumed:

**`sweepLoop_ends`**: at some fuel `Drv.sweepLoop` returns, under the one named hypothesis `MemberRet` ((M-RET):
every member compile that the loop makes returns; `memberSweep_ret'` of `ShapeRun.lean` gives it from the statics).

The measure (`meas`) has six parts, each a sum over the members in `order`, compared lexicographically (`lt6`):

1. the members with no shape in `map-local` yet;
2. `shMu` of the shapes in `map-local` ((i) "a shape only loses parts": `msgOrdKept_down`);
3. the members with no entry in `sure.cache`;
4. the members whose next compile is free (never compiled, or compiled at or before the last change of a shape,
   `.ned`): a free compile takes what the member reads first thing as it finds it;
5. `suNu` of the entries of `sure.cache` ((ii) "what is read first thing only shrinks while no shape moves":
   `meetSure_down`, at a compile that is not free);
6. the dirty members ((iii) a compile that changes nothing leaves its member clean, and a sweep with no dirty
   member ends the loop).

`dirty_lt`: every compile of a dirty member makes the measure strictly smaller.  A member that is not dirty leaves
the state as it is.  So a sweep either changes nothing, and the loop returns, or ends at a strictly smaller
measure.

Rows, executed before the proof (`total/sw/check.py` on the output of the instrumented COPY `total/sw/lib-sw.hoon`
of the library; sums `sum-sw.txt`, 44 tie programs, and `sum-sw2.txt`, 74 programs): the measure strictly
decreases at each of 116 compiles and from each of 70 sweeps to the next, 0 false; with the sequence of each loop
reversed all 116 steps are false.  No compile in those programs is "not free", so part 5 is executed on the arm
`+meet-sure` only (`check2.py`, 1,521 pairs, 0 false). -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.RunSpec

/-! ## One member compile in a sweep -/

/-- The cape of a sock (`cape.less.b`; a `%void` sock has none, and `member` crashes on it). -/
def capeOf : Sock → Cape
  | Sock.mk c _ => c
  | Sock.void => Cape.no

/-- The shape that a sweep compile finds (the answer of `+bake-need-ord`) is strictly normal. -/
theorem sweepRes_norm {senv : ShapeEnv} {must : Bool} {nm : Nomm} {less : Sock} {r : SweepRes}
    (h : sweepRes senv must nm less = some r) : SNormO r.shape := by
  cases less with
  | void => simp [sweepRes] at h
  | mk cape dat =>
    simp only [sweepRes, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨_, _, _, col, _, shape, hb, sur, _, rfl⟩ := h
    exact bakeNeedOrd_norm _ _ _ hb

/-- **What a sweep compile hands back**: a strictly normal shape; with a previous shape, that shape or one
strictly below it, and `.chg` says whether the shape or `.sur` moved; with a previous `.sur` and `keep`, that `.sur`
or one strictly below it. -/
theorem memberSweep_step {senv : ShapeEnv} {b : Bell} {nm : Nomm} {must keep : Bool} {was prev : Option NeedOrd}
    {topB : NeedOrd} {o : SweepOut} (h : memberSweep senv b nm must keep was prev topB = some o)
    (hp : ∀ p, prev = some p → SNormO p) :
    SNormO o.need ∧
      (∀ p, prev = some p → (o.need = p ∨ shMu (capeOf b.less) o.need < shMu (capeOf b.less) p) ∧
        o.chg = ((o.sur != was.getD NeedOrd.none) || (o.need != p))) ∧
      (∀ w, was = some w → keep = true → SuDown o.sur w) := by
  unfold memberSweep at h
  cases hl : b.less with
  | void => rw [hl] at h; cases h
  | mk cape dat =>
    rw [hl] at h
    dsimp only at h
    cases hr : sweepRes senv must nm (Sock.mk cape dat) with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      simp only [Option.bind_some] at h
      have hrn := sweepRes_norm hr
      have hsur : ∀ w, was = some w → keep = true → SuDown (keptSur false keep was r.sur) w := by
        intro w hw hk
        subst hw; subst hk
        simp only [keptSur, Bool.not_true, Bool.false_eq_true, if_false]
        exact meetSure_down _ _
      cases prev with
      | none =>
        cases h
        exact ⟨hrn, (fun p hp => by cases hp), hsur⟩
      | some p =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨np, hk, rfl⟩ := h
        have hpn := hp p rfl
        refine ⟨msgOrdKept_norm hrn hpn hk, ?_, hsur⟩
        intro p' hp'
        cases hp'
        exact ⟨msgOrdKept_down hrn hpn hk, rfl⟩

/-- `Drv.sweepMember` is `memberSweep` in the environment of the driver, with the two tables written. -/
theorem sweepMember_inv {T : Drv.Tab} {scc : List Bell} {must keep : Bool} {top : Drv.Tbl NeedOrd} {b : Bell}
    {ml : Drv.Tbl NeedOrd} {c : Drv.Cache} {r : SweepOut × Drv.Tbl NeedOrd × Drv.Cache}
    (h : Drv.sweepMember T scc must keep top b ml c = some r) :
    ∃ nm, memberSweep (Drv.senvOf T scc ml top c) b nm must keep (Drv.get c.sure b) (Drv.get ml b)
        ((Drv.get top b).getD NeedOrd.none) = some r.1 ∧ r.2.1 = Drv.put ml b r.1.need ∧
      r.2.2 = { c with sure := Drv.put c.sure b r.1.sur } := by
  unfold Drv.sweepMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨nm, _, o, ho, rfl⟩ := h
  exact ⟨nm, ho, rfl, rfl⟩

/-! ## The tables -/

theorem get_put {α : Type} (l : Drv.Tbl α) (b k : Bell) (v : α) :
    Drv.get (Drv.put l b v) k = if b = k then some v else Drv.get l k := rfl

theorem get_put_self {α : Type} (l : Drv.Tbl α) (b : Bell) (v : α) : Drv.get (Drv.put l b v) b = some v := by
  rw [get_put, if_pos rfl]

theorem get_put_ne {α : Type} (l : Drv.Tbl α) {b k : Bell} (h : b ≠ k) (v : α) :
    Drv.get (Drv.put l b v) k = Drv.get l k := by
  rw [get_put, if_neg h]

/-- Writing the value that is there changes no reading. -/
theorem get_put_same {α : Type} {l : Drv.Tbl α} {b : Bell} {v : α} (h : Drv.get l b = some v) (k : Bell) :
    Drv.get (Drv.put l b v) k = Drv.get l k := by
  by_cases e : b = k
  · subst e; rw [get_put_self, h]
  · rw [get_put_ne l e]

/-! ## Sums over the members -/

/-- The sum of `f` over a list of bells. -/
def sumOf (f : Bell → Nat) : List Bell → Nat
  | [] => 0
  | b :: l => f b + sumOf f l

theorem sumOf_congr {f g : Bell → Nat} : ∀ {l : List Bell}, (∀ b, b ∈ l → f b = g b) → sumOf f l = sumOf g l
  | [], _ => rfl
  | b :: l, h => by
    simp only [sumOf]
    rw [h b (List.mem_cons_self ..), sumOf_congr (fun k hk => h k (List.mem_cons_of_mem _ hk))]

theorem sumOf_le {f g : Bell → Nat} : ∀ {l : List Bell}, (∀ b, b ∈ l → f b ≤ g b) → sumOf f l ≤ sumOf g l
  | [], _ => Nat.le_refl _
  | b :: l, h => by
    simp only [sumOf]
    exact Nat.add_le_add (h b (List.mem_cons_self ..)) (sumOf_le (fun k hk => h k (List.mem_cons_of_mem _ hk)))

/-- A sum that is nowhere larger and smaller at one member is smaller. -/
theorem sumOf_lt {f g : Bell → Nat} : ∀ {l : List Bell}, (∀ b, b ∈ l → f b ≤ g b) → ∀ {b0 : Bell}, b0 ∈ l →
    f b0 < g b0 → sumOf f l < sumOf g l
  | [], _, _, hb, _ => by cases hb
  | b :: l, h, b0, hb, hlt => by
    simp only [sumOf]
    have h1 := h b (List.mem_cons_self ..)
    have h2 : sumOf f l ≤ sumOf g l := sumOf_le (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rcases List.mem_cons.mp hb with e | e
    · subst e; omega
    · have := sumOf_lt (fun k hk => h k (List.mem_cons_of_mem _ hk)) e hlt
      omega

/-! ## The measure -/

/-- 1 for `true`. -/
def ind (c : Bool) : Nat := if c then 1 else 0

/-- **Dirty** (Hoon 3731 to 3734): never compiled, or a callee in the SCC changed at or after the last compile. -/
def dirtyB (T : Drv.Tab) (scc : List Bell) (ran chg : Drv.Tbl Nat) (b : Bell) : Bool :=
  match Drv.get ran b with
  | Option.none => true
  | some r => (Drv.kids T scc b).any fun k => decide (r ≤ (Drv.get chg k).getD 0)

/-- **Free** (Hoon 3742 to 3744): never compiled, or a shape of the SCC changed at or after the last compile. -/
def freeB (ran : Drv.Tbl Nat) (ned : Nat) (b : Bell) : Bool :=
  match Drv.get ran b with
  | Option.none => true
  | some l => decide (l ≤ ned)

/-- Part 1: the member has no shape yet. -/
def m1 (ml : Drv.Tbl NeedOrd) (b : Bell) : Nat := ind (Drv.get ml b).isNone

/-- Part 2: the measure of the member's shape. -/
def m2 (ml : Drv.Tbl NeedOrd) (b : Bell) : Nat :=
  match Drv.get ml b with
  | some n => shMu (capeOf b.less) n
  | Option.none => 0

/-- Part 3: the member has no entry in `sure.cache`. -/
def m3 (su : Drv.Tbl NeedOrd) (b : Bell) : Nat := ind (Drv.get su b).isNone

/-- Part 4: the member's next compile is free. -/
def m4 (ran : Drv.Tbl Nat) (ned : Nat) (b : Bell) : Nat := ind (freeB ran ned b)

/-- Part 5: the measure of what the member reads first thing. -/
def m5 (su : Drv.Tbl NeedOrd) (b : Bell) : Nat :=
  match Drv.get su b with
  | some n => suNu n
  | Option.none => 0

/-- Part 6: the member is dirty. -/
def m6 (T : Drv.Tab) (scc : List Bell) (ran chg : Drv.Tbl Nat) (b : Bell) : Nat := ind (dirtyB T scc ran chg b)

/-- Six natural numbers. -/
abbrev M6 := Nat × Nat × Nat × Nat × Nat × Nat

/-- **The measure of a state of the sweep loop**, from its parts. -/
def measOf (T : Drv.Tab) (scc order : List Bell) (ran : Drv.Tbl Nat) (ned : Nat) (chg : Drv.Tbl Nat)
    (ml su : Drv.Tbl NeedOrd) : M6 :=
  (sumOf (m1 ml) order, sumOf (m2 ml) order, sumOf (m3 su) order, sumOf (m4 ran ned) order, sumOf (m5 su) order,
    sumOf (m6 T scc ran chg) order)

/-- **The measure of a state of the sweep loop.** -/
def meas (T : Drv.Tab) (scc order : List Bell) (x : Drv.Tick × Drv.SwSt) : M6 :=
  measOf T scc order x.1.ran x.1.ned x.1.chg x.2.1 x.2.2.1.sure

/-- **The order of the measures**: lexicographic. -/
def lt6 : M6 → M6 → Prop :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))))).rel

/-- The order is well founded. -/
theorem lt6_wf : WellFounded lt6 :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))))).wf

theorem lt6_1 {a a' : Nat} (h : a < a') (r r' : Nat × Nat × Nat × Nat × Nat) : lt6 (a, r) (a', r') :=
  Prod.Lex.left _ _ h

theorem lt6_2 {a b b' : Nat} (h : b < b') (r r' : Nat × Nat × Nat × Nat) : lt6 (a, b, r) (a, b', r') :=
  Prod.Lex.right _ (Prod.Lex.left _ _ h)

theorem lt6_3 {a b c c' : Nat} (h : c < c') (r r' : Nat × Nat × Nat) : lt6 (a, b, c, r) (a, b, c', r') :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h))

theorem lt6_4 {a b c d d' : Nat} (h : d < d') (r r' : Nat × Nat) : lt6 (a, b, c, d, r) (a, b, c, d', r') :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h)))

theorem lt6_5 {a b c d e e' : Nat} (h : e < e') (f f' : Nat) : lt6 (a, b, c, d, e, f) (a, b, c, d, e', f') :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h))))

theorem lt6_6 {a b c d e f f' : Nat} (h : f < f') : lt6 (a, b, c, d, e, f) (a, b, c, d, e, f') :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h))))

/-! ### The parts under a write -/

theorem m1_put_le (ml : Drv.Tbl NeedOrd) (b : Bell) (v : NeedOrd) (k : Bell) : m1 (Drv.put ml b v) k ≤ m1 ml k := by
  unfold m1
  by_cases e : b = k
  · subst e; rw [get_put_self]; simp [ind]
  · rw [get_put_ne ml e]; exact Nat.le_refl _

theorem m1_put_none {ml : Drv.Tbl NeedOrd} {b : Bell} (h : Drv.get ml b = Option.none) (v : NeedOrd) :
    m1 (Drv.put ml b v) b < m1 ml b := by
  unfold m1
  rw [get_put_self, h]; simp [ind]

theorem m1_put_some {ml : Drv.Tbl NeedOrd} {b : Bell} {p : NeedOrd} (h : Drv.get ml b = some p) (v : NeedOrd)
    (k : Bell) : m1 (Drv.put ml b v) k = m1 ml k := by
  unfold m1
  by_cases e : b = k
  · subst e; rw [get_put_self, h]; rfl
  · rw [get_put_ne ml e]

theorem m2_put_le {ml : Drv.Tbl NeedOrd} {b : Bell} {p v : NeedOrd} (h : Drv.get ml b = some p)
    (hv : shMu (capeOf b.less) v < shMu (capeOf b.less) p) (k : Bell) : m2 (Drv.put ml b v) k ≤ m2 ml k := by
  unfold m2
  by_cases e : b = k
  · subst e; rw [get_put_self, h]; exact Nat.le_of_lt hv
  · rw [get_put_ne ml e]; exact Nat.le_refl _

theorem m2_put_lt {ml : Drv.Tbl NeedOrd} {b : Bell} {p v : NeedOrd} (h : Drv.get ml b = some p)
    (hv : shMu (capeOf b.less) v < shMu (capeOf b.less) p) : m2 (Drv.put ml b v) b < m2 ml b := by
  unfold m2
  rw [get_put_self, h]; exact hv

theorem m3_put_le (su : Drv.Tbl NeedOrd) (b : Bell) (v : NeedOrd) (k : Bell) : m3 (Drv.put su b v) k ≤ m3 su k :=
  m1_put_le su b v k

theorem m3_put_none {su : Drv.Tbl NeedOrd} {b : Bell} (h : Drv.get su b = Option.none) (v : NeedOrd) :
    m3 (Drv.put su b v) b < m3 su b :=
  m1_put_none h v

theorem m3_put_some {su : Drv.Tbl NeedOrd} {b : Bell} {p : NeedOrd} (h : Drv.get su b = some p) (v : NeedOrd)
    (k : Bell) : m3 (Drv.put su b v) k = m3 su k :=
  m1_put_some h v k

theorem m5_put_le {su : Drv.Tbl NeedOrd} {b : Bell} {w v : NeedOrd} (h : Drv.get su b = some w)
    (hv : suNu v < suNu w) (k : Bell) : m5 (Drv.put su b v) k ≤ m5 su k := by
  unfold m5
  by_cases e : b = k
  · subst e; rw [get_put_self, h]; exact Nat.le_of_lt hv
  · rw [get_put_ne su e]; exact Nat.le_refl _

theorem m5_put_lt {su : Drv.Tbl NeedOrd} {b : Bell} {w v : NeedOrd} (h : Drv.get su b = some w)
    (hv : suNu v < suNu w) : m5 (Drv.put su b v) b < m5 su b := by
  unfold m5
  rw [get_put_self, h]; exact hv

/-- A member just compiled, at a tick above `.ned`, is not free. -/
theorem freeB_put_self (ran : Drv.Tbl Nat) {ned t : Nat} (h : ned < t) (b : Bell) :
    freeB (Drv.put ran b t) ned b = false := by
  unfold freeB
  rw [get_put_self]
  simp only [decide_eq_false_iff_not]
  omega

theorem freeB_put_ne (ran : Drv.Tbl Nat) (ned t : Nat) {b k : Bell} (h : b ≠ k) :
    freeB (Drv.put ran b t) ned k = freeB ran ned k := by
  unfold freeB
  rw [get_put_ne ran h]

theorem m4_put_le (ran : Drv.Tbl Nat) {ned t : Nat} (h : ned < t) (b k : Bell) :
    m4 (Drv.put ran b t) ned k ≤ m4 ran ned k := by
  unfold m4
  by_cases e : b = k
  · subst e; rw [freeB_put_self ran h]; simp [ind]
  · rw [freeB_put_ne ran ned t e]; exact Nat.le_refl _

theorem m4_put_lt (ran : Drv.Tbl Nat) {ned t : Nat} (h : ned < t) {b : Bell} (hf : freeB ran ned b = true) :
    m4 (Drv.put ran b t) ned b < m4 ran ned b := by
  unfold m4
  rw [freeB_put_self ran h, hf]; simp [ind]

theorem m4_put_eq (ran : Drv.Tbl Nat) {ned t : Nat} (h : ned < t) {b : Bell} (hf : freeB ran ned b = false)
    (k : Bell) : m4 (Drv.put ran b t) ned k = m4 ran ned k := by
  unfold m4
  by_cases e : b = k
  · subst e; rw [freeB_put_self ran h, hf]
  · rw [freeB_put_ne ran ned t e]

/-- A member just compiled, at a tick above every tick of a change, is not dirty. -/
theorem dirtyB_put_self (T : Drv.Tab) (scc : List Bell) (ran : Drv.Tbl Nat) {chg : Drv.Tbl Nat} {tick : Nat}
    (hchg : ∀ k v, Drv.get chg k = some v → v ≤ tick) (b : Bell) :
    dirtyB T scc (Drv.put ran b (tick + 1)) chg b = false := by
  unfold dirtyB
  rw [get_put_self]
  simp only [List.any_eq_false, decide_eq_true_eq]
  intro k _ hle
  cases hg : Drv.get chg k with
  | none => rw [hg] at hle; simp at hle
  | some v =>
    rw [hg] at hle
    have := hchg k v hg
    simp only [Option.getD_some] at hle
    omega

theorem dirtyB_put_ne (T : Drv.Tab) (scc : List Bell) (ran chg : Drv.Tbl Nat) (t : Nat) {b k : Bell} (h : b ≠ k) :
    dirtyB T scc (Drv.put ran b t) chg k = dirtyB T scc ran chg k := by
  unfold dirtyB
  rw [get_put_ne ran h]

theorem m6_put_le (T : Drv.Tab) (scc : List Bell) (ran : Drv.Tbl Nat) {chg : Drv.Tbl Nat} {tick : Nat}
    (hchg : ∀ k v, Drv.get chg k = some v → v ≤ tick) (b k : Bell) :
    m6 T scc (Drv.put ran b (tick + 1)) chg k ≤ m6 T scc ran chg k := by
  unfold m6
  by_cases e : b = k
  · subst e; rw [dirtyB_put_self T scc ran hchg]; simp [ind]
  · rw [dirtyB_put_ne T scc ran chg _ e]; exact Nat.le_refl _

theorem m6_put_lt (T : Drv.Tab) (scc : List Bell) (ran : Drv.Tbl Nat) {chg : Drv.Tbl Nat} {tick : Nat}
    (hchg : ∀ k v, Drv.get chg k = some v → v ≤ tick) {b : Bell} (hd : dirtyB T scc ran chg b = true) :
    m6 T scc (Drv.put ran b (tick + 1)) chg b < m6 T scc ran chg b := by
  unfold m6
  rw [dirtyB_put_self T scc ran hchg, hd]; simp [ind]

/-! ## A compile of a dirty member makes the measure smaller -/

/-- **Every compile of a dirty member strictly decreases the measure.**  `need`, `sur`: what the compile puts into
`map-local` and `sure.cache`; `ned'`, `chg'`: `.ned` and `.chg` afterwards.  What is asked of the compile: (i) with a
previous shape the new one is it or strictly below it; (ii) with a previous `.sur`, when the compile is not free,
the new one is it or strictly below it; `.ned` stays when the shape stays; `.chg` stays when neither moved. -/
theorem dirty_lt (T : Drv.Tab) (scc order : List Bell) {ran chg : Drv.Tbl Nat} {ned tick : Nat}
    {ml su : Drv.Tbl NeedOrd} {b : Bell} (hb : b ∈ order) (hned : ned ≤ tick)
    (hchg : ∀ k v, Drv.get chg k = some v → v ≤ tick) (hd : dirtyB T scc ran chg b = true)
    {need sur : NeedOrd} {ned' : Nat} {chg' : Drv.Tbl Nat}
    (hsh : ∀ p, Drv.get ml b = some p → need = p ∨ shMu (capeOf b.less) need < shMu (capeOf b.less) p)
    (hsu : ∀ w, Drv.get su b = some w → freeB ran ned b = false → SuDown sur w)
    (hned' : ∀ p, Drv.get ml b = some p → need = p → ned' = ned)
    (hchg' : ∀ p w, Drv.get ml b = some p → need = p → Drv.get su b = some w → sur = w → chg' = chg) :
    lt6 (measOf T scc order (Drv.put ran b (tick + 1)) ned' chg' (Drv.put ml b need) (Drv.put su b sur))
      (measOf T scc order ran ned chg ml su) := by
  unfold measOf
  cases hp : Drv.get ml b with
  | none => exact lt6_1 (sumOf_lt (fun k _ => m1_put_le ml b need k) hb (m1_put_none hp need)) _ _
  | some p =>
    rw [sumOf_congr (l := order) (fun k _ => m1_put_some hp need k)]
    rcases hsh p hp with hdn | hdn
    · subst hdn
      have eml : ∀ k, Drv.get (Drv.put ml b need) k = Drv.get ml k := get_put_same hp
      rw [sumOf_congr (f := m2 (Drv.put ml b need)) (g := m2 ml) (l := order) (fun k _ => by unfold m2; rw [eml])]
      rw [hned' need hp rfl]
      have hlt : ned < tick + 1 := Nat.lt_succ_of_le hned
      cases hw : Drv.get su b with
      | none => exact lt6_3 (sumOf_lt (fun k _ => m3_put_le su b sur k) hb (m3_put_none hw sur)) _ _
      | some w =>
        rw [sumOf_congr (l := order) (fun k _ => m3_put_some hw sur k)]
        cases hf : freeB ran ned b with
        | true => exact lt6_4 (sumOf_lt (fun k _ => m4_put_le ran hlt b k) hb (m4_put_lt ran hlt hf)) _ _
        | false =>
          rw [sumOf_congr (l := order) (fun k _ => m4_put_eq ran hlt hf k)]
          rcases hsu w hw hf with hs | hs
          · subst hs
            have esu : ∀ k, Drv.get (Drv.put su b sur) k = Drv.get su k := get_put_same hw
            rw [sumOf_congr (f := m5 (Drv.put su b sur)) (g := m5 su) (l := order)
              (fun k _ => by unfold m5; rw [esu])]
            rw [hchg' need sur hp rfl hw rfl]
            exact lt6_6 (sumOf_lt (fun k _ => m6_put_le T scc ran hchg b k) hb (m6_put_lt T scc ran hchg hd))
          · exact lt6_5 (sumOf_lt (fun k _ => m5_put_le hw hs k) hb (m5_put_lt hw hs)) _ _
    · exact lt6_2 (sumOf_lt (fun k _ => m2_put_le hp hdn k) hb (m2_put_lt hp hdn)) _ _

/-! ## One member of a sweep -/

/-- `Drv.sweepOne` with the two tests named. -/
theorem sweepOne_eq (T : Drv.Tab) (scc : List Bell) (top : Drv.Tbl NeedOrd) (x : Drv.Tick × Drv.SwSt) (b : Bell) :
    Drv.sweepOne T scc top x b =
      if !dirtyB T scc x.1.ran x.1.chg b then some x else
        (Drv.sweepMember T scc true (!freeB x.1.ran x.1.ned b) top b x.2.1 x.2.2.1).map fun r =>
          (⟨true, x.1.tick + 1,
              if (match Drv.get x.2.1 b with
                | Option.none => true
                | some n => n != r.1.need) then x.1.tick + 1 else x.1.ned,
              Drv.put x.1.ran b (x.1.tick + 1), if r.1.chg then Drv.put x.1.chg b (x.1.tick + 1) else x.1.chg⟩,
            r.2.1, r.2.2, ⟨scc, x.2.1, top, x.2.2.1, b, Drv.Kind.must, !freeB x.1.ran x.1.ned b⟩ :: x.2.2.2) := by
  rfl

theorem ite_le_of {c : Prop} [Decidable c] {a b t : Nat} (ha : a ≤ t) (hb : b ≤ t) : (if c then a else b) ≤ t := by
  split <;> assumption

/-- **The invariant of the loop**: every shape of `map-local` is strictly normal; `.ned` and every tick of
`.chg` are at most `.tick`; `nary.cache` is the one the loop started with. -/
structure SwInv (c0 : Drv.Cache) (x : Drv.Tick × Drv.SwSt) : Prop where
  norm : ∀ b n, Drv.get x.2.1 b = some n → SNormO n
  ned : x.1.ned ≤ x.1.tick
  chg : ∀ k v, Drv.get x.1.chg k = some v → v ≤ x.1.tick
  nary : x.2.2.1.nary = c0.nary

/-- **(M-RET), the named hypothesis of this file: every member compile that the loop makes returns.**  Over every
`map-local` whose shapes are strictly normal and every cache with the `nary.cache` of the start (the loop writes
`sure.cache` only).  OURS as a statement; `memberSweep_ret'` (`ShapeRun.lean`) gives it from the statics of the
driver ((S-CALLED), (SOUND-COD), the sock of the bell not `%void`). -/
def MemberRet (T : Drv.Tab) (scc order : List Bell) (top : Drv.Tbl NeedOrd) (c0 : Drv.Cache) : Prop :=
  ∀ b, b ∈ order → ∀ (keep : Bool) (ml : Drv.Tbl NeedOrd) (c : Drv.Cache),
    (∀ k n, Drv.get ml k = some n → SNormO n) → c.nary = c0.nary →
    (Drv.sweepMember T scc true keep top b ml c).isSome = true

/-- **One member of a sweep**: it returns, the invariant is kept, and the state is the same (the member was not
dirty) or `.any` is set and the measure is strictly smaller. -/
theorem sweepOne_step {T : Drv.Tab} {scc order : List Bell} {top : Drv.Tbl NeedOrd} {c0 : Drv.Cache}
    (hret : MemberRet T scc order top c0) {x : Drv.Tick × Drv.SwSt} (hi : SwInv c0 x) {b : Bell} (hb : b ∈ order) :
    ∃ x', Drv.sweepOne T scc top x b = some x' ∧ SwInv c0 x' ∧
      (x' = x ∨ (x'.1.any = true ∧ lt6 (meas T scc order x') (meas T scc order x))) := by
  rw [sweepOne_eq]
  cases hd : dirtyB T scc x.1.ran x.1.chg b with
  | false => exact ⟨x, by simp, hi, Or.inl rfl⟩
  | true =>
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (hret b hb (!freeB x.1.ran x.1.ned b) x.2.1 x.2.2.1 hi.norm hi.nary)
    obtain ⟨nm, hm, e1, e2⟩ := sweepMember_inv hr
    obtain ⟨f1, f2, f3⟩ := memberSweep_step hm (fun p hp => hi.norm b p hp)
    rw [hr]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Option.map_some]
    refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩, Or.inr ⟨rfl, ?_⟩⟩
    · intro k n hk
      rw [e1] at hk
      by_cases e : b = k
      · subst e; rw [get_put_self] at hk; cases hk; exact f1
      · rw [get_put_ne _ e] at hk; exact hi.norm k n hk
    · exact ite_le_of (Nat.le_refl _) (Nat.le_succ_of_le hi.ned)
    · intro k v hk
      show v ≤ x.1.tick + 1
      have hk' : Drv.get (if r.1.chg then Drv.put x.1.chg b (x.1.tick + 1) else x.1.chg) k = some v := hk
      split at hk'
      · by_cases e : b = k
        · subst e; rw [get_put_self] at hk'; cases hk'; exact Nat.le_refl _
        · rw [get_put_ne _ e] at hk'; exact Nat.le_succ_of_le (hi.chg k v hk')
      · exact Nat.le_succ_of_le (hi.chg k v hk')
    · show r.2.2.nary = c0.nary
      rw [e2]; exact hi.nary
    · show lt6 (measOf T scc order (Drv.put x.1.ran b (x.1.tick + 1)) _ _ r.2.1 r.2.2.sure)
        (measOf T scc order x.1.ran x.1.ned x.1.chg x.2.1 x.2.2.1.sure)
      rw [e1, e2]
      refine dirty_lt T scc order hb hi.ned hi.chg hd (fun p hp => (f2 p hp).1) ?_ ?_ ?_
      · intro w hw hf
        exact f3 w hw (by rw [hf]; rfl)
      · intro p hp he
        rw [hp]
        simp [he]
      · intro p w hp he hw hs
        have hc := (f2 p hp).2
        rw [hw] at hc
        have : r.1.chg = false := by rw [hc]; simp [he, hs]
        rw [this]; rfl

/-! ## A sweep, and the loop -/

/-- **A sweep over members of `order`** returns, keeps the invariant, and either leaves the state as it is or sets
`.any` and ends at a smaller measure. -/
theorem sweepFold_step {T : Drv.Tab} {scc order : List Bell} {top : Drv.Tbl NeedOrd} {c0 : Drv.Cache}
    (hret : MemberRet T scc order top c0) : ∀ (l : List Bell), (∀ b, b ∈ l → b ∈ order) →
    ∀ x : Drv.Tick × Drv.SwSt, SwInv c0 x →
    ∃ x', l.foldlM (Drv.sweepOne T scc top) x = some x' ∧ SwInv c0 x' ∧
      (x' = x ∨ (x'.1.any = true ∧ Relation.TransGen lt6 (meas T scc order x') (meas T scc order x)))
  | [], _, x, hi => ⟨x, rfl, hi, Or.inl rfl⟩
  | b :: l, hl, x, hi => by
    obtain ⟨x1, h1, i1, d1⟩ := sweepOne_step hret hi (hl b (List.mem_cons_self ..))
    obtain ⟨x2, h2, i2, d2⟩ := sweepFold_step hret l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) x1 i1
    refine ⟨x2, ?_, i2, ?_⟩
    · rw [List.foldlM_cons, h1]; exact h2
    · rcases d1 with e1 | ⟨a1, t1⟩
      · rw [← e1]; exact d2
      · rcases d2 with e2 | ⟨a2, t2⟩
        · rw [e2]; exact Or.inr ⟨a1, Relation.TransGen.single t1⟩
        · exact Or.inr ⟨a2, Relation.TransGen.tail t2 t1⟩

/-- **The sweep loop ends**: from a state with `.any` unset that has the invariant, `Drv.sweepLoop` returns at
some fuel, under (M-RET). -/
theorem sweepLoop_ends {T : Drv.Tab} {scc order : List Bell} {top : Drv.Tbl NeedOrd} {c0 : Drv.Cache}
    (hret : MemberRet T scc order top c0) (st : Drv.Tick) (x : Drv.SwSt) (ha : st.any = false)
    (hi : SwInv c0 (st, x)) : ∃ fuel, (Drv.sweepLoop T scc order top fuel st x).isSome = true := by
  have key : ∀ m : M6, ∀ (st : Drv.Tick) (x : Drv.SwSt), meas T scc order (st, x) = m → st.any = false →
      SwInv c0 (st, x) → ∃ fuel, (Drv.sweepLoop T scc order top fuel st x).isSome = true := by
    intro m
    refine (WellFounded.transGen lt6_wf).induction
      (C := fun m => ∀ (st : Drv.Tick) (x : Drv.SwSt), meas T scc order (st, x) = m → st.any = false →
        SwInv c0 (st, x) → ∃ fuel, (Drv.sweepLoop T scc order top fuel st x).isSome = true) m ?_
    intro m ih st x hm ha hi
    obtain ⟨r, hf, ir, dr⟩ := sweepFold_step hret order (fun _ h => h) (st, x) hi
    rcases dr with e | ⟨ar, tr⟩
    · refine ⟨1, ?_⟩
      subst e
      simp only [Drv.sweepLoop, hf, Option.bind_some, ha, Bool.not_false, if_true, Option.isSome_some]
    · rw [hm] at tr
      obtain ⟨k, hk⟩ := ih _ tr { r.1 with any := false } r.2 rfl rfl ⟨ir.norm, ir.ned, ir.chg, ir.nary⟩
      refine ⟨k + 1, ?_⟩
      simp only [Drv.sweepLoop, hf, Option.bind_some, ar, Bool.not_true, Bool.false_eq_true, if_false]
      exact hk
  exact key _ st x rfl ha hi

/-- **The sweep loop of `+compile-scc-in` ends**, from the state it starts in (Hoon 3723: `[| 0 0 ~ ~]`, an empty
`map-local`): at some fuel `Drv.sweepLoop` returns, under (M-RET). -/
theorem sweepLoop_ends0 {T : Drv.Tab} {scc order : List Bell} {top : Drv.Tbl NeedOrd} {c : Drv.Cache}
    (hret : MemberRet T scc order top c) (log : List Drv.Ev) :
    ∃ fuel, (Drv.sweepLoop T scc order top fuel ⟨false, 0, 0, [], []⟩ ([], c, log)).isSome = true :=
  sweepLoop_ends hret _ _ rfl
    ⟨(fun _ _ h => by cases h), Nat.le_refl 0, (fun _ _ h => by cases h), rfl⟩

/-- More fuel does not change what the loop returns. -/
theorem sweepLoop_mono (T : Drv.Tab) (scc order : List Bell) (top : Drv.Tbl NeedOrd) : ∀ (k : Nat) (st : Drv.Tick)
    (x r : Drv.SwSt), Drv.sweepLoop T scc order top k st x = some r →
    Drv.sweepLoop T scc order top (k + 1) st x = some r
  | 0, _, _, _, h => by simp [Drv.sweepLoop] at h
  | k + 1, st, x, r, h => by
    rw [Drv.sweepLoop] at h ⊢
    cases hf : order.foldlM (Drv.sweepOne T scc top) (st, x) with
    | none => rw [hf] at h; cases h
    | some y =>
      rw [hf] at h
      simp only [Option.bind_some] at h ⊢
      split
      · rename_i hc; rw [if_pos hc] at h; exact h
      · rename_i hc; rw [if_neg hc] at h; exact sweepLoop_mono T scc order top k _ _ _ h

/-- What the loop returns has the invariant: a `map-local` of strictly normal shapes, the `nary.cache` of the
start. -/
theorem sweepLoop_inv {T : Drv.Tab} {scc order : List Bell} {top : Drv.Tbl NeedOrd} {c0 : Drv.Cache}
    (hret : MemberRet T scc order top c0) : ∀ (fuel : Nat) (st : Drv.Tick) (x r : Drv.SwSt),
    SwInv c0 (st, x) → Drv.sweepLoop T scc order top fuel st x = some r →
    (∀ k s, Drv.get r.1 k = some s → SNormO s) ∧ r.2.1.nary = c0.nary
  | 0, _, _, _, _, h => by simp [Drv.sweepLoop] at h
  | k + 1, st, x, r, hi, h => by
    obtain ⟨y, hf, iy, _⟩ := sweepFold_step hret order (fun _ h => h) (st, x) hi
    rw [Drv.sweepLoop, hf] at h
    simp only [Option.bind_some] at h
    split at h
    · cases h; exact ⟨hi.norm, hi.nary⟩
    · exact sweepLoop_inv hret k { y.1 with any := false } y.2 r ⟨iy.norm, iy.ned, iy.chg, iy.nary⟩ h

end Formalization.SkaModel.Total

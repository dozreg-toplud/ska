import lemmas.Fin.FinEnvSrc

/-!
# (LOOP-FIX): what the sweep loop hands to the final pass (track FIN, run ten)

A fact of OUR driver model `Drv.sweepLoop` (the dirty marks of `Tick`, Hoon 3726 to 3763), proved, not assumed.

**`sweepLoop_fixed`**: when the loop ends with the state `x`, every member `b` of `order` has a logged `%must`
compile `e` such that

* the state `x` holds what that compile gave: `get x.ml b = some o.need`, `get x.c.sure b = some o.sur`;
* that compile READ, at every bell `k` that is a callee of `b` by `T.calls` or lies outside the SCC, the need
  and the sure entry that the state `x` holds (`nv`, `sv`: the entries as `+callee-need` and `+callee-sure`
  read them, with their defaults); `nary.cache` is the one of `x`.

So the last sweep compile of every member ran in an environment that agrees with the environment of the final
pass at its callees (`sweepLoop_fixed_env`, `sweepLoop_top`: an empty `top` reads the same once every member has
an entry).  With (ENV-CONG) of `sweepRes` this is "the last sweep compile is the sweep compile of the final
state", row E3 of section 59.4.

The invariant `SwFix`: for a member last run at the tick `r`, every bell not changed since (`chg k < r`) reads
as it read then.  `sweepOne` runs a member exactly when a callee in the SCC changed at or after its last run,
and marks it changed (`o.chg`) unless both the need and the sure entry read as before (`sweepMember_out`).  The
loop ends at a sweep that ran no member (`round_clean`).
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- The need of a member of the SCC as `+callee-need` reads it: `map-local`, else `top`, else `[%none ~]`. -/
def nv (top ml : Tbl NeedOrd) (k : Bell) : NeedOrd := (get ml k).getD ((get top k).getD NeedOrd.none)

/-- The sure entry as `+callee-sure` reads it: `[%none ~]` when absent. -/
def sv (c : Cache) (k : Bell) : NeedOrd := (get c.sure k).getD NeedOrd.none

theorem nv_put_ne {top ml : Tbl NeedOrd} {b k : Bell} (v : NeedOrd) (h : b ≠ k) :
    nv top (put ml b v) k = nv top ml k := by
  unfold nv; rw [get_put, if_neg h]

theorem nv_put_eq (top ml : Tbl NeedOrd) (b : Bell) (v : NeedOrd) : nv top (put ml b v) b = v := by
  unfold nv; rw [get_put, if_pos rfl]; rfl

theorem sv_put_ne {c : Cache} {b k : Bell} (v : NeedOrd) (h : b ≠ k) :
    sv { c with sure := put c.sure b v } k = sv c k := by
  unfold sv; show (get (put c.sure b v) k).getD _ = _; rw [get_put, if_neg h]

theorem sv_put_eq (c : Cache) (b : Bell) (v : NeedOrd) : sv { c with sure := put c.sure b v } b = v := by
  unfold sv; show (get (put c.sure b v) b).getD _ = _; rw [get_put, if_pos rfl]; rfl

/-! ## A sweep compile that reports no change changed nothing that is read -/

theorem memberSweep_chg {senv : ShapeEnv} {b : Bell} {nm : Nomm} {must keep : Bool} {was prev : Option NeedOrd}
    {topB : NeedOrd} {o : SweepOut} (h : memberSweep senv b nm must keep was prev topB = some o)
    (hc : o.chg = false) : o.need = prev.getD topB ∧ o.sur = was.getD NeedOrd.none := by
  unfold memberSweep at h
  split at h
  · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨r, -, h⟩ := h
    cases prev with
    | none =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      exact ⟨by rw [h2, h3]; rfl, h1⟩
    | some p =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨np, -, rfl⟩ := h
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hc
      exact ⟨hc.2, hc.1⟩

/-- What `sweepMember` does to the state, and what a compile without a change leaves as it read. -/
theorem sweepMember_out {T : Tab} {scc : List Bell} {must keep : Bool} {top : Tbl NeedOrd} {b : Bell}
    {ml : Tbl NeedOrd} {c : Cache} {o : SweepOut} {ml' : Tbl NeedOrd} {c' : Cache}
    (h : sweepMember T scc must keep top b ml c = some (o, ml', c')) :
    ml' = put ml b o.need ∧ c' = { c with sure := put c.sure b o.sur } ∧
      (o.chg = false → o.need = nv top ml b ∧ o.sur = sv c b) := by
  unfold sweepMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨nm, -, o', hm, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, fun hc => memberSweep_chg hm hc⟩

/-! ## The invariant -/

/-- The last run of the member `b`, at the tick `r`: its compile is logged, the state holds what it gave, and
every bell not changed since reads as it read then. -/
def LastOK (T : Tab) (scc : List Bell) (top : Tbl NeedOrd) (chg : Tbl Nat) (x : SwSt) (b : Bell) (r : Nat) : Prop :=
  ∃ e ∈ x.2.2, e.b = b ∧ e.kind = Kind.must ∧ e.scc = scc ∧ e.top = top ∧ e.c.nary = x.2.1.nary ∧
    (∃ o ml' c', sweepMember T scc true e.keep top b e.ml e.c = some (o, ml', c') ∧
      get x.1 b = some o.need ∧ get x.2.1.sure b = some o.sur) ∧
    ∀ k, (get chg k).getD 0 < r → nv top e.ml k = nv top x.1 k ∧ sv e.c k = sv x.2.1 k

/-- **The invariant of the sweep loop.** -/
def SwFix (T : Tab) (scc : List Bell) (top : Tbl NeedOrd) (y : Tick × SwSt) : Prop :=
  (∀ b r, get y.1.ran b = some r → 1 ≤ r ∧ r ≤ y.1.tick ∧ LastOK T scc top y.1.chg y.2 b r) ∧
  (∀ k t, get y.1.chg k = some t → t ≤ y.1.tick ∧ k ∈ scc)

/-- A run of a member keeps the invariant. -/
theorem run_fix {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} {y : Tick × SwSt} {b : Bell} (hb : b ∈ scc)
    {kp : Bool} {o : SweepOut} {ml' : Tbl NeedOrd} {c' : Cache} (anyv : Bool) (nedv : Nat)
    (hy : SwFix T scc top y) (hs : sweepMember T scc true kp top b y.2.1 y.2.2.1 = some (o, ml', c')) :
    SwFix T scc top
      (⟨anyv, y.1.tick + 1, nedv, put y.1.ran b (y.1.tick + 1),
          if o.chg then put y.1.chg b (y.1.tick + 1) else y.1.chg⟩,
        ml', c', ⟨scc, y.2.1, top, y.2.2.1, b, Kind.must, kp⟩ :: y.2.2.2) := by
  obtain ⟨hml, hc, hch⟩ := sweepMember_out hs
  subst hml; subst hc
  have hA : ∀ k, b ≠ k → get (if o.chg then put y.1.chg b (y.1.tick + 1) else y.1.chg) k = get y.1.chg k := by
    intro k hk
    cases o.chg
    · rfl
    · show get (put y.1.chg b (y.1.tick + 1)) k = _; rw [get_put, if_neg hk]
  have hB : o.chg = true →
      get (if o.chg then put y.1.chg b (y.1.tick + 1) else y.1.chg) b = some (y.1.tick + 1) := by
    intro h; rw [h]
    show get (put y.1.chg b (y.1.tick + 1)) b = _; rw [get_put, if_pos rfl]
  have hC : o.chg = false → get (if o.chg then put y.1.chg b (y.1.tick + 1) else y.1.chg) b = get y.1.chg b := by
    intro h; rw [h]; rfl
  refine ⟨?_, ?_⟩
  · intro b' r hr'
    change get (put y.1.ran b (y.1.tick + 1)) b' = some r at hr'
    rw [get_put] at hr'
    by_cases hbb : b = b'
    · subst hbb
      rw [if_pos rfl] at hr'
      cases hr'
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.le_refl _, ⟨scc, y.2.1, top, y.2.2.1, b, Kind.must, kp⟩,
        List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, ⟨o, _, _, hs, ?_, ?_⟩, ?_⟩
      · show get (put y.2.1 b o.need) b = some o.need; rw [get_put, if_pos rfl]
      · show get (put y.2.2.1.sure b o.sur) b = some o.sur; rw [get_put, if_pos rfl]
      · intro k hk
        change (get (if o.chg then put y.1.chg b (y.1.tick + 1) else y.1.chg) k).getD 0 < y.1.tick + 1 at hk
        show nv top y.2.1 k = nv top (put y.2.1 b o.need) k ∧
          sv y.2.2.1 k = sv { y.2.2.1 with sure := put y.2.2.1.sure b o.sur } k
        by_cases hkb : b = k
        · subst hkb
          cases hoc : o.chg with
          | true => rw [hB hoc] at hk; exact absurd hk (Nat.lt_irrefl _)
          | false =>
            obtain ⟨h1, h2⟩ := hch hoc
            rw [nv_put_eq, sv_put_eq]
            exact ⟨h1.symm, h2.symm⟩
        · rw [nv_put_ne _ hkb, sv_put_ne _ hkb]
          exact ⟨rfl, rfl⟩
    · rw [if_neg hbb] at hr'
      obtain ⟨h1, hle, e, he, e1, e2, e3, e4, e5, ⟨o', m', c'', hs', hg1, hg2⟩, hk⟩ := hy.1 b' r hr'
      refine ⟨h1, Nat.le_succ_of_le hle, e, List.mem_cons_of_mem _ he, e1, e2, e3, e4, e5,
        ⟨o', m', c'', hs', ?_, ?_⟩, ?_⟩
      · show get (put y.2.1 b o.need) b' = _; rw [get_put, if_neg hbb]; exact hg1
      · show get (put y.2.2.1.sure b o.sur) b' = _; rw [get_put, if_neg hbb]; exact hg2
      · intro k hk'
        change (get (if o.chg then put y.1.chg b (y.1.tick + 1) else y.1.chg) k).getD 0 < r at hk'
        show nv top e.ml k = nv top (put y.2.1 b o.need) k ∧
          sv e.c k = sv { y.2.2.1 with sure := put y.2.2.1.sure b o.sur } k
        by_cases hkb : b = k
        · subst hkb
          cases hoc : o.chg with
          | true =>
            rw [hB hoc] at hk'
            have : y.1.tick + 1 < r := hk'
            omega
          | false =>
            rw [hC hoc] at hk'
            obtain ⟨a1, a2⟩ := hk b hk'
            obtain ⟨h1', h2'⟩ := hch hoc
            rw [nv_put_eq, sv_put_eq, a1, a2]
            exact ⟨h1'.symm, h2'.symm⟩
        · rw [hA k hkb] at hk'
          rw [nv_put_ne _ hkb, sv_put_ne _ hkb]
          exact hk k hk'
  · intro k t ht
    change get (if o.chg then put y.1.chg b (y.1.tick + 1) else y.1.chg) k = some t at ht
    show t ≤ y.1.tick + 1 ∧ k ∈ scc
    by_cases hkb : b = k
    · subst hkb
      cases hoc : o.chg with
      | true => rw [hB hoc] at ht; cases ht; exact ⟨Nat.le_refl _, hb⟩
      | false =>
        rw [hC hoc] at ht
        obtain ⟨a, m⟩ := hy.2 _ _ ht
        exact ⟨Nat.le_succ_of_le a, m⟩
    · rw [hA k hkb] at ht
      obtain ⟨a, m⟩ := hy.2 _ _ ht
      exact ⟨Nat.le_succ_of_le a, m⟩

/-- **`sweepOne` keeps the invariant.** -/
theorem sweepOne_fix {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} {y y' : Tick × SwSt} {b : Bell}
    (hb : b ∈ scc) (hy : SwFix T scc top y) (h : sweepOne T scc top y b = some y') : SwFix T scc top y' := by
  unfold sweepOne at h
  cases hr : get y.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
    exact run_fix hb _ _ hy hs
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get y.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, if_true] at h; cases h; exact hy
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, if_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
      exact run_fix hb _ _ hy hs

/-! ## The sweep that runs no member -/

/-- `dirty` of `sweepOne` (Hoon 3733 to 3738): never run, or a callee in the SCC changed at or after the last
run. -/
def dirtyB (T : Tab) (scc : List Bell) (st : Tick) (b : Bell) : Bool :=
  match get st.ran b with
  | Option.none => true
  | some r => (kids T scc b).any fun k => decide (r ≤ (get st.chg k).getD 0)

theorem sweepOne_any {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} {y y' : Tick × SwSt} {b : Bell}
    (h : sweepOne T scc top y b = some y') : (dirtyB T scc y.1 b = false ∧ y' = y) ∨ y'.1.any = true := by
  unfold sweepOne at h
  cases hr : get y.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, -, rfl⟩ := h
    exact Or.inr rfl
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get y.1.chg k).getD 0)) with
    | false =>
      simp only [hr, hd, Bool.not_false, if_true] at h
      cases h
      exact Or.inl ⟨by unfold dirtyB; rw [hr]; exact hd, rfl⟩
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, if_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, -, rfl⟩ := h
      exact Or.inr rfl

theorem any_stays {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} (l : List Bell) (y r : Tick × SwSt)
    (h : l.foldlM (sweepOne T scc top) y = some r) (hy : y.1.any = true) : r.1.any = true :=
  foldlM_inv (sweepOne T scc top) (fun s => s.1.any = true)
    (fun s a s' hs hh => by
      rcases sweepOne_any hh with ⟨-, rfl⟩ | h1
      · exact hs
      · exact h1) l y r hy h

/-- A sweep that ends with `any` off ran no member: the state is the one it began with and no member was
dirty. -/
theorem round_clean {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} :
    ∀ (l : List Bell) (y r : Tick × SwSt), l.foldlM (sweepOne T scc top) y = some r → r.1.any = false →
      r = y ∧ ∀ b ∈ l, dirtyB T scc y.1 b = false
  | [], y, r, h, _ => by
    rw [List.foldlM_nil] at h; cases h
    exact ⟨rfl, fun b hb => by cases hb⟩
  | a :: l, y, r, h, ha => by
    rw [List.foldlM_cons] at h
    cases e : sweepOne T scc top y a with
    | none => rw [e] at h; cases h
    | some y1 =>
      rw [e] at h
      rcases sweepOne_any e with ⟨hd, hyy⟩ | h1
      · subst hyy
        obtain ⟨hr, hall⟩ := round_clean l _ r h ha
        refine ⟨hr, fun b hb => ?_⟩
        cases hb with
        | head => exact hd
        | tail _ hb => exact hall b hb
      · have := any_stays l y1 r h h1
        rw [this] at ha; cases ha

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

/-- **The loop ends in a state that keeps the invariant and in which no member is dirty.** -/
theorem sweepLoop_fix {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} (hord : ∀ b ∈ order, b ∈ scc) :
    ∀ (k : Nat) (st : Tick) (x x' : SwSt), SwFix T scc top (st, x) → sweepLoop T scc order top k st x = some x' →
      ∃ st', SwFix T scc top (st', x') ∧ ∀ b ∈ order, dirtyB T scc st' b = false
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : SwFix T scc top r := foldlM_inv_mem (sweepOne T scc top) (SwFix T scc top) order (st, x) r
      (fun s a s' ha hs hh => sweepOne_fix (hord a ha) hs hh) hx hr
    by_cases ha : (!r.1.any) = true
    · rw [if_pos ha] at h
      cases h
      have ha' : r.1.any = false := by simpa using ha
      obtain ⟨hrr, hall⟩ := round_clean order (st, x) r hr ha'
      exact ⟨st, hx, hall⟩
    · rw [if_neg ha] at h
      exact sweepLoop_fix hord k { r.1 with any := false } r.2 x'
        (show SwFix T scc top ({ r.1 with any := false }, r.2) from hr') h

/-! ## (LOOP-FIX) -/

/-- **(LOOP-FIX).**  When the sweep loop ends, the last `%must` compile of every member is logged, the state
holds what it gave, and it read at every callee of the member (by `T.calls` inside the SCC, any bell outside
it) the need and the sure entry of the final state. -/
theorem sweepLoop_fixed {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} {k : Nat} {x0 x : SwSt}
    (hord : ∀ b ∈ order, b ∈ scc) (h : sweepLoop T scc order top k ⟨false, 0, 0, [], []⟩ x0 = some x) :
    ∀ b ∈ order, ∃ e ∈ x.2.2, e.b = b ∧ e.kind = Kind.must ∧ e.scc = scc ∧ e.top = top ∧
      e.c.nary = x.2.1.nary ∧
      (∃ o ml' c', sweepMember T scc true e.keep top b e.ml e.c = some (o, ml', c') ∧
        get x.1 b = some o.need ∧ get x.2.1.sure b = some o.sur) ∧
      ∀ k, (k ∈ scc → k ∈ T.calls b) → nv top e.ml k = nv top x.1 k ∧ sv e.c k = sv x.2.1 k := by
  have h0 : SwFix T scc top ((⟨false, 0, 0, [], []⟩ : Tick), x0) :=
    ⟨fun b r hr => (by cases hr), fun k t ht => (by cases ht)⟩
  obtain ⟨st', hfix, hclean⟩ := sweepLoop_fix hord k _ x0 x h0 h
  intro b hb
  have hd := hclean b hb
  unfold dirtyB at hd
  cases hr : get st'.ran b with
  | none => rw [hr] at hd; cases hd
  | some r =>
    rw [hr] at hd
    obtain ⟨h1, -, e, he, e1, e2, e3, e4, e5, hout, hk⟩ := hfix.1 b r hr
    refine ⟨e, he, e1, e2, e3, e4, e5, hout, fun k hkc => hk k ?_⟩
    by_cases hks : k ∈ scc
    · have hkk : k ∈ kids T scc b := by
        unfold kids
        exact List.mem_filter.mpr ⟨hkc hks, decide_eq_true hks⟩
      have hn := List.any_eq_false.mp hd k hkk
      have : ¬ r ≤ (get st'.chg k).getD 0 := by simpa using hn
      exact Nat.lt_of_not_le this
    · cases hc : get st'.chg k with
      | none => exact h1
      | some t => exact absurd (hfix.2 k t hc).2 hks

/-- `+callee-need` reads the same of two states that read the same member needs and have one `nary.cache`. -/
theorem needOf_congr {T : Tab} {scc : List Bell} {top ml ml' : Tbl NeedOrd} {c c' : Cache} {k : Bell}
    (h1 : nv top ml k = nv top ml' k) (h2 : c.nary = c'.nary) :
    needOf T scc ml top c k = needOf T scc ml' top c' k := by
  unfold needOf
  split
  · rfl
  · split
    · exact congrArg some h1
    · rw [h2]

/-- **(LOOP-FIX) on the environments**: the environment of the last `%must` compile of a member agrees with the
environment of the state the loop ends in, at every callee of the member. -/
theorem sweepLoop_fixed_env {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} {k : Nat} {x0 x : SwSt}
    (hord : ∀ b ∈ order, b ∈ scc) (h : sweepLoop T scc order top k ⟨false, 0, 0, [], []⟩ x0 = some x) :
    ∀ b ∈ order, ∃ e ∈ x.2.2, e.b = b ∧ e.kind = Kind.must ∧ e.scc = scc ∧ e.top = top ∧
      (∃ o ml' c', sweepMember T scc true e.keep top b e.ml e.c = some (o, ml', c') ∧
        get x.1 b = some o.need ∧ get x.2.1.sure b = some o.sur) ∧
      ∀ k, (k ∈ scc → k ∈ T.calls b) →
        (senvOf T scc e.ml top e.c).need k = (senvOf T scc x.1 top x.2.1).need k ∧
        (senvOf T scc e.ml top e.c).sure k = (senvOf T scc x.1 top x.2.1).sure k := by
  intro b hb
  obtain ⟨e, he, e1, e2, e3, e4, e5, hout, hk⟩ := sweepLoop_fixed hord h b hb
  exact ⟨e, he, e1, e2, e3, e4, hout, fun k hkc => ⟨needOf_congr (hk k hkc).1 e5, (hk k hkc).2⟩⟩

/-- **The final pass reads the needs of the members as the sweeps did**: every member has an entry of
`map-local` when the loop ends, so the empty `top` of the final pass (Hoon 3654) reads the same. -/
theorem sweepLoop_top {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} {k : Nat} {x0 x : SwSt}
    (hord : ∀ b ∈ order, b ∈ scc) (hso : ∀ b ∈ scc, b ∈ order)
    (h : sweepLoop T scc order top k ⟨false, 0, 0, [], []⟩ x0 = some x) (b : Bell) :
    needOf T scc x.1 top x.2.1 b = needOf T scc x.1 [] x.2.1 b := by
  unfold needOf
  split
  · rfl
  · split
    · rename_i hbs
      obtain ⟨e, -, -, -, -, -, -, ⟨o, _, _, -, hg, -⟩, -⟩ := sweepLoop_fixed hord h b (hso b hbs)
      rw [hg]; rfl
    · rfl

end Drv
end Formalization.SkaModel.RunSpec

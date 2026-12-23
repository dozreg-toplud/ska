import lemmas.Fin.FinShapeRunCong
import lemmas.Fin.FinEnvSrc

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-TAB), repaired: the needs that a final compile read are the needs of the table (track FIN, run eleven)

`naryOK_of_run` (`FinEnvSrc.lean`) takes (NEED-TAB) as the hypothesis `hle`: every need that the environment of a
final compile answers, AT EVERY BELL, is the need of the table.  That is false at a lone function: its final
compile runs with an empty `map-local` and `top`, so `+callee-need` answers `[%none ~]` for the member itself
(report, section 61.4, row E5).  The compile never reads that entry.  The repair, in the override form:

* `ovr env b nd`: the environment with the need of the member `b` itself replaced by the need `nd` of the table;
* `TabAt T need e`, (NEED-TAB) at one compile, restated: the environment answers the need of the table at every
  bell OTHER than the member, and at the member itself when the member's nomm calls it;
* `compileAll_tab`: `TabAt` holds at every compile of kind `%done` of a run of the driver, against the table the
  run ends in (`tabNeed c`: `+callee-need` on `nary.cache`; the top has no hot jet).  At a lone function: the
  member is no callee of its own nomm (`SccCov.cov`, (CALLS-COVER), with `alone`).  At a member of a recursive
  SCC: (NEED-FIX) through the final pass (`finalOne_fixed`, from `simAt_member` at the state the sweeps ended
  in, under the totality track's statics), and "the final pass compiles every
  member".  At a bell outside the SCC: `nary.cache` only grows, because an SCC of the list is wholly in the cache
  or wholly out of it (`ListPart`: two SCCs of the list that share a bell have the same members);
* `envOK_ovr`: `EnvOK` of the overridden environment from `EnvOK` and `SureRead` of the driver's;
* **`naryOK_of_tab`**: `NaryOK` of every entry of the table, in the overridden environment ((ENV-CONG) of the
  `+run` model: `memberDone_cong`).  (NEED-TAB) is no hypothesis; the fourth conjunct under `MemberSteps` (the
  need of the bell itself at a pessimized shape) is discharged too.  What is left as premises: `Cls`, (CAPE-NORM)
  (track RN1's), stated ON THE OVERRIDDEN ENVIRONMENT.
* **`naryOK_of_run_stat`**: the same with `EnvOK` and `SureRead` from `env_of_run_stat`.

No hypothesis relates `+run-shape` to `+run` (run fourteen): `SimSum T` is gone; in its place the totality
track's statics of the table and of the list (`Total.TabOK T`, and `ListStat T l c` of `FinEnvStat.lean`:
(T-MEMBER) of every SCC, (L-ORDER) of the list, strictly normal needs in the cache of the start).
-/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-! ## The statement -/

/-- **The need of the table** that a run of the driver leaves: `+callee-need` on `nary.cache` (no hot jet), which
is `Prog.need` of the table of (PROG). -/
def tabNeed (c : Cache) (a : Bell) : Option NeedOrd := (get c.nary a).map (·.need)

/-- **(NEED-TAB) at one compile**: the environment answers the need of the table at every bell other than the
member, and at the member itself when the member's nomm calls it. -/
def TabAt (T : Tab) (need : Bell → Option NeedOrd) (e : Ev) : Prop :=
  (∀ a nd, a ≠ e.b → (e.env T).need a = some nd → need a = some nd) ∧
  (∀ nm, T.inl e.b = some nm → e.b ∈ callsOf nm → ∃ nd, (e.env T).need e.b = some nd ∧ need e.b = some nd)

theorem TabAt.mono {T : Tab} {need need' : Bell → Option NeedOrd} {e : Ev} (h : TabAt T need e)
    (hle : ∀ a nd, need a = some nd → need' a = some nd) : TabAt T need' e :=
  ⟨fun a nd ha hn => hle a nd (h.1 a nd ha hn),
    fun nm hi hc => let ⟨nd, h1, h2⟩ := h.2 nm hi hc; ⟨nd, h1, hle _ nd h2⟩⟩

/-- (NEED-TAB) at every final compile of a log. -/
abbrev LogTab (T : Tab) (c : Cache) (log : List Ev) : Prop :=
  ∀ e ∈ log, e.kind = Kind.done → TabAt T (tabNeed c) e

/-- **What the law takes of one SCC of the list**: the two orders have the same members, and (CALLS-COVER) on
the inlined nomm: a callee of a member's nomm that lies in the SCC is in `calls.long-ska` of the member. -/
structure SccCov (T : Tab) (so : List Bell × List Bell) : Prop where
  ord : ∀ b ∈ so.2, b ∈ so.1
  mem : ∀ b ∈ so.1, b ∈ so.2
  cov : ∀ b ∈ so.2, ∀ nm, T.inl b = some nm → ∀ c ∈ callsOf nm, c ∈ so.1 → c ∈ T.calls b

/-- Two SCCs of the list that share a bell have the same members. -/
def ListPart (l : List (List Bell × List Bell)) : Prop :=
  ∀ so ∈ l, ∀ so' ∈ l, ∀ a, a ∈ so.1 → a ∈ so'.1 → ∀ k ∈ so.1, k ∈ so'.1

/-- An SCC is wholly in `nary.cache` or wholly out of it. -/
def Whole (c : Cache) (scc : List Bell) : Prop :=
  ∀ a ∈ scc, (get c.nary a).isSome = true → ∀ k ∈ scc, (get c.nary k).isSome = true

/-! ## The sweeps add no final compile and keep `nary.cache` -/

abbrev SwKeep (c0 : Cache) (log0 : List Ev) (x : SwSt) : Prop :=
  x.2.1.nary = c0.nary ∧ ∀ e ∈ x.2.2, e ∈ log0 ∨ e.kind ≠ Kind.done

theorem mayOne_keep {T : Tab} {scc : List Bell} {c0 : Cache} {log0 : List Ev} (x : SwSt) (b : Bell) (x' : SwSt)
    (hx : SwKeep c0 log0 x) (h : mayOne T scc x b = some x') : SwKeep c0 log0 x' := by
  unfold mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  refine ⟨(sweepMember_nary hs).trans hx.1, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact Or.inr (fun hk => by cases hk)
  · exact hx.2 e he

theorem sweepOne_keep {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} {c0 : Cache} {log0 : List Ev}
    (x : Tick × SwSt) (b : Bell) (x' : Tick × SwSt) (hx : SwKeep c0 log0 x.2)
    (h : sweepOne T scc top x b = some x') : SwKeep c0 log0 x'.2 := by
  unfold sweepOne at h
  cases hr : get x.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
    refine ⟨(sweepMember_nary hs).trans hx.1, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (fun hk => by cases hk)
    · exact hx.2 e he
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get x.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, if_true] at h; cases h; exact hx
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, if_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
      refine ⟨(sweepMember_nary hs).trans hx.1, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr (fun hk => by cases hk)
      · exact hx.2 e he

theorem sweepLoop_keep {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} {c0 : Cache} {log0 : List Ev} :
    ∀ (k : Nat) (st : Tick) (x x' : SwSt), SwKeep c0 log0 x → sweepLoop T scc order top k st x = some x' →
      SwKeep c0 log0 x'
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : SwKeep c0 log0 r.2 := foldlM_inv (sweepOne T scc top) (fun y => SwKeep c0 log0 y.2)
      (fun s a s' hs hh => sweepOne_keep s a s' hs hh) order (st, x) r hx hr
    by_cases ha : (!r.1.any) = true
    · rw [if_pos ha] at h; cases h; exact hx
    · rw [if_neg ha] at h; exact sweepLoop_keep k _ r.2 x' hr' h

/-! ## The final pass: its compiles, its straights -/

theorem foldlM_reach {σ α : Type} (f : σ → α → Option σ) (R : α → σ → Prop)
    (h1 : ∀ s a s', f s a = some s' → R a s') (h2 : ∀ s a s' b, R b s → f s a = some s' → R b s') :
    ∀ (l : List α) (s s' : σ), l.foldlM f s = some s' → ∀ a ∈ l, R a s'
  | [], _, _, _, a, ha => by cases ha
  | x :: l, s, s', h, a, ha => by
    rw [List.foldlM_cons] at h
    cases e : f s x with
    | none => rw [e] at h; cases h
    | some s1 =>
      rw [e] at h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact foldlM_inv f (R a) (fun s0 a0 s0' hs hh => h2 s0 a0 s0' a hs hh) l s1 s' (h1 s a s1 e) h
      · exact foldlM_reach f R h1 h2 l s1 s' h a ha'

/-- **The fold of the final pass with its compiles**: an invariant `P` of the states is kept, and every compile
the fold logs was run in a state under `P`. -/
theorem finalFold_ev {T : Tab} {scc : List Bell} {keep : Bool} (P : FinSt → Prop) (l : List Bell) (x0 : FinSt)
    (hstep : ∀ z b z', b ∈ l → P z → finalOne T scc keep z b = some z' → P z') (h0 : P x0) {y : FinSt}
    (h : l.foldlM (finalOne T scc keep) x0 = some y) :
    P y ∧ ∀ e ∈ y.2.2.2, e ∈ x0.2.2.2 ∨
      ∃ z b, P z ∧ b ∈ l ∧ e = ⟨scc, z.1, [], z.2.2.1, b, Kind.done, keep⟩ := by
  refine foldlM_inv_mem (finalOne T scc keep)
    (fun y => P y ∧ ∀ e ∈ y.2.2.2, e ∈ x0.2.2.2 ∨
      ∃ z b, P z ∧ b ∈ l ∧ e = ⟨scc, z.1, [], z.2.2.1, b, Kind.done, keep⟩)
    l x0 y ?_ ⟨h0, fun e he => Or.inl he⟩ h
  intro z b z' hb hzz hf
  obtain ⟨hz, hev⟩ := hzz
  refine ⟨hstep z b z' hb hz hf, ?_⟩
  unfold finalOne at hf
  simp only [Option.map_eq_some_iff] at hf
  obtain ⟨⟨o, ml', c'⟩, hd, rfl⟩ := hf
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact Or.inr ⟨z, b, hz, hb, rfl⟩
  · exact hev e he

/-- **What `final` leaves**: the straights of the members, and of no other bell, in front of `nary.cache`; every
compile it logs is a final compile of a member, run on the `nary.cache` it started with. -/
theorem final_parts {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev}
    (h : final T scc keep ml c log = some (fin, c', log')) :
    c'.nary = fin ++ c.nary ∧ (∀ a s, get fin a = some s → a ∈ scc) ∧ (∀ a ∈ scc, (get fin a).isSome = true) ∧
      ∀ e ∈ log', e ∈ log ∨ (e.kind = Kind.done ∧ e.scc = scc ∧ e.top = [] ∧ e.b ∈ scc ∧ e.c.nary = c.nary) := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨hn, hev⟩ := finalFold_ev (T := T) (scc := scc) (keep := keep) (fun z : FinSt => z.2.2.1.nary = c.nary)
    scc (ml, [], c, log)
    (fun z b z' _ hz hh => by
      unfold finalOne at hh
      simp only [Option.map_eq_some_iff] at hh
      obtain ⟨⟨o, ml', c'⟩, hd, rfl⟩ := hh
      exact (doneMember_src hd).1.trans hz) rfl hf
  have hdom : ∀ a s, get fin1 a = some s → a ∈ scc :=
    foldlM_inv_mem (finalOne T scc keep) (fun z : FinSt => ∀ a s, get z.2.1 a = some s → a ∈ scc) scc _ _
      (fun z b z' hb hz hh => by
        unfold finalOne at hh
        simp only [Option.map_eq_some_iff] at hh
        obtain ⟨⟨o, ml', c'⟩, hd, rfl⟩ := hh
        intro a s hg
        change get (put z.2.1 b o.str) a = some s at hg
        rw [get_put] at hg
        by_cases e : b = a
        · exact e ▸ hb
        · rw [if_neg e] at hg; exact hz a s hg) (fun _ _ h => by cases h) hf
  have hall : ∀ a ∈ scc, (get fin1 a).isSome = true :=
    foldlM_reach (finalOne T scc keep) (fun a (z : FinSt) => (get z.2.1 a).isSome = true)
      (fun z b z' hh => by
        unfold finalOne at hh
        simp only [Option.map_eq_some_iff] at hh
        obtain ⟨⟨o, ml', c'⟩, hd, rfl⟩ := hh
        show (get (put z.2.1 b o.str) b).isSome = true
        rw [get_put, if_pos rfl]; rfl)
      (fun z b z' a hz hh => by
        unfold finalOne at hh
        simp only [Option.map_eq_some_iff] at hh
        obtain ⟨⟨o, ml', c'⟩, hd, rfl⟩ := hh
        show (get (put z.2.1 b o.str) a).isSome = true
        rw [get_put]
        by_cases e : b = a
        · rw [if_pos e]; rfl
        · rw [if_neg e]; exact hz) scc _ _ hf
  refine ⟨?_, hdom, hall, ?_⟩
  · show fin1 ++ c1.nary = fin1 ++ c.nary
    rw [hn]
  · intro e he
    rcases hev e he with h | ⟨z, b, hz, hb, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, rfl, hb, hz⟩

/-- **One step of (NEED-FIX) through the final pass** (the step of `final_fixed`, `FinShapeFix.lean`, as a lemma
of its own: the invariant `FinFix` at every state of the fold, not only at its end). -/
theorem finalOne_fixed {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} {k : Nat} {x0 x : SwSt}
    (hT : HotOK T) (htb : Total.TabOK T) (hmb : Total.Members T order) {c0 : Cache}
    (hoo : Total.OrderOK T scc order c0.nary) (hxn : MlN x.1) (hxc : x.2.1.nary = c0.nary)
    (hord : ∀ b ∈ order, b ∈ scc) (hso : ∀ b ∈ scc, b ∈ order)
    (hcov : ∀ b ∈ order, ∀ nm, T.inl b = some nm → ∀ c ∈ callsOf nm, c ∈ scc → c ∈ T.calls b)
    (hst : StOK scc x.1 [] x.2.1)
    (hloop : sweepLoop T scc order top k ⟨false, 0, 0, [], []⟩ x0 = some x)
    (z : FinSt) (b : Bell) (z' : FinSt) (hb : b ∈ scc) (hz0 : FinFix x.1 x.2.1 z)
    (hz : finalOne T scc true z b = some z') : FinFix x.1 x.2.1 z' := by
  obtain ⟨j1, j2, j3, j4⟩ := hz0
  have hbo := hso b hb
  unfold finalOne at hz
  simp only [Option.map_eq_some_iff] at hz
  obtain ⟨⟨o, ml', c'⟩, hd, rfl⟩ := hz
  unfold doneMember at hd
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hd
  obtain ⟨nm, hinl, o', hm, rfl, rfl, rfl⟩ := hd
  rw [envOf_ext (T := T) (scc := scc) (top := []) j1 j2 j3] at hm
  obtain ⟨nm', r0, np, cape, dat, hinl', hl, hr0, hg, hk⟩ := sweep_fixed hord hso hcov hloop b hbo
  rw [hinl] at hinl'
  cases hinl'
  obtain ⟨e, -, -, -, -, -, -, ⟨os, _, _, -, -, hsur⟩, -⟩ := sweepLoop_fixed hord hloop b hbo
  rw [j1 b, hg, j2 b, hsur] at hm
  obtain ⟨r, st, np', hres, hnp, hneed, hsu⟩ := memberDone_need hl hm
  obtain ⟨rs, hrs, hw⟩ := simAt_member hT htb hmb hoo hbo hxn hxc hst hinl hres
  rw [hr0] at hrs
  cases hrs
  have hshape : r0.shape = r.needNew := shape_of_sum hr0 hres hw
  rw [← hshape, hk] at hnp
  cases hnp
  have hsur' : o'.sur = os.sur := by rw [hsu]; rfl
  refine ⟨fun k => ?_, fun k => ?_, j3, fun b' s hs => ?_⟩
  · show get (put z.1 b o'.str.need) k = _
    rw [get_put]
    by_cases hbk : b = k
    · rw [if_pos hbk, hneed, ← hbk, hg]
    · rw [if_neg hbk]; exact j1 k
  · show get (put z.2.2.1.sure b o'.sur) k = _
    rw [get_put]
    by_cases hbk : b = k
    · rw [if_pos hbk, hsur', ← hbk, hsur]
    · rw [if_neg hbk]; exact j2 k
  · change get (put z.2.1 b o'.str) b' = some s at hs
    rw [get_put] at hs
    by_cases hbk : b = b'
    · rw [if_pos hbk] at hs
      cases hs
      rw [← hbk, hg, hneed]
    · rw [if_neg hbk] at hs
      exact j4 b' s hs

/-! ## One SCC -/

theorem alone_one {T : Tab} {scc : List Bell} (h : alone T scc = true) : ∃ b, scc = [b] ∧ b ∉ T.calls b := by
  cases scc with
  | nil => simp [alone] at h
  | cons b t =>
    cases t with
    | cons b' t' => simp [alone] at h
    | nil =>
      refine ⟨b, rfl, fun hb => ?_⟩
      have hk : b ∈ kids T [b] b := List.mem_filter.mpr ⟨hb, by simp⟩
      simp [alone] at h
      exact h hk

/-- The tail of `+compile-scc-in`: (NEED-TAB) and the bells of `nary.cache` behind a `final` that ran on an SCC
with no member in the cache. -/
theorem tab_of_final {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c c0 : Cache}
    {log log0 : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev}
    (hn0 : c0.nary = c.nary) (hlog0 : ∀ e ∈ log0, e ∈ log ∨ e.kind ≠ Kind.done)
    (hnone : ∀ a ∈ scc, get c.nary a = Option.none) (ht : LogTab T c log)
    (h : final T scc keep ml c0 log0 = some (fin, c', log'))
    (hnew : (∀ a nd, tabNeed c a = some nd → tabNeed c' a = some nd) →
      ∀ e ∈ log', e ∉ log0 → e.kind = Kind.done → TabAt T (tabNeed c') e) :
    LogTab T c' log' ∧ ∀ a, (get c'.nary a).isSome = true ↔ ((get c.nary a).isSome = true ∨ a ∈ scc) := by
  obtain ⟨hn, hdom, hall, -⟩ := final_parts h
  rw [hn0] at hn
  have hold : ∀ a s, get c.nary a = some s → get c'.nary a = some s := by
    intro a s hg
    rw [hn, get_append]
    cases hf : get fin a with
    | none => exact hg
    | some v =>
      have := hnone a (hdom a v hf)
      rw [this] at hg
      cases hg
  have hmono : ∀ a nd, tabNeed c a = some nd → tabNeed c' a = some nd := by
    intro a nd hnd
    unfold tabNeed at hnd ⊢
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hnd
    rw [hold a s hs]
    rfl
  refine ⟨?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · intro e he hk
    by_cases hin : e ∈ log0
    · rcases hlog0 e hin with h1 | h1
      · exact (ht e h1 hk).mono hmono
      · exact absurd hk h1
    · exact hnew hmono e he hin hk
  · rw [hn, get_append] at ha
    cases hf : get fin a with
    | none => rw [hf] at ha; exact Or.inl ha
    | some v => exact Or.inr (hdom a v hf)
  · rcases ha with ha | ha
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ha
      rw [hold a s hs]; rfl
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hall a ha)
      rw [hn, get_append, hs]; rfl

/-- **(NEED-TAB) through `+compile-scc-in`**, and the bells of `nary.cache` behind it. -/
theorem compileScc_tab {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (htb : Total.TabOK T) {fuel : Nat}
    {scc order : List Bell} {c : Cache} {log : List Ev} {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev}
    (hmb : Total.Members T order) (hoo : Total.OrderOK T scc order c.nary)
    (hso : SccCov T (scc, order)) (hw : Whole c scc) (hc : CacheOK c) (hl : LogOK log) (ht : LogTab T c log)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) :
    LogTab T c' log' ∧ ∀ a, (get c'.nary a).isSome = true ↔ ((get c.nary a).isSome = true ∨ a ∈ scc) := by
  have hmem := compileScc_mem hc h
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [if_pos hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨ht, fun a => ⟨Or.inl, fun h => h.elim id (fun ha => List.all_eq_true.mp hall a ha)⟩⟩
  · rw [if_neg hall] at h
    have hnone : ∀ a ∈ scc, get c.nary a = Option.none := by
      intro a ha
      cases hg : get c.nary a with
      | none => rfl
      | some s =>
        exfalso
        apply hall
        exact List.all_eq_true.mpr fun k hk => hw a ha (by rw [hg]; rfl) k hk
    by_cases hal : alone T scc = true
    · -- a lone function
      rw [if_pos hal] at h
      obtain ⟨b, rfl, hbc⟩ := alone_one hal
      obtain ⟨-, -, -, hev⟩ := final_parts h
      refine tab_of_final rfl (fun e he => Or.inl he) hnone ht h (fun hmono e he hnin hk => ?_)
      rcases hev e he with h1 | ⟨-, hscc, htop, hb, hnary⟩
      · exact absurd h1 hnin
      · have hb' : e.b = b := List.mem_singleton.mp hb
        refine ⟨fun a nd ha hn => ?_, fun nm hi hcall => ?_⟩
        · apply hmono
          change needOf T e.scc e.ml e.top e.c a = some nd at hn
          unfold needOf at hn
          rw [hhot a, hscc] at hn
          have hne : a ∉ [b] := fun hm => ha ((List.mem_singleton.mp hm).trans hb'.symm)
          simp only [if_neg hne] at hn
          unfold tabNeed
          rw [← hnary]
          exact hn
        · exfalso
          rw [hb'] at hi hcall
          exact hbc (hso.cov b (hso.mem b List.mem_cons_self) nm hi b hcall List.mem_cons_self)
    · -- a recursive SCC
      rw [if_neg hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have h1 : SwOK m := foldlM_inv (mayOne T scc) SwOK (fun s a s' hs hh => mayOne_ok hmem s a s' hs hh)
        order _ m ⟨tblOK_nil, hc, hl⟩ hm
      have h2 : SwOK x := sweepLoop_ok hmem h1.1 fuel _ ([], m.2.1, m.2.2) x ⟨tblOK_nil, h1.2.1, h1.2.2⟩ hx
      have k1 : SwKeep c log m := foldlM_inv (mayOne T scc) (SwKeep c log)
        (fun s a s' hs hh => mayOne_keep s a s' hs hh) order _ m ⟨rfl, fun e he => Or.inl he⟩ hm
      have k2 : SwKeep c log x := sweepLoop_keep fuel _ ([], m.2.1, m.2.2) x ⟨k1.1, k1.2⟩ hx
      have hst : StOK scc x.1 [] x.2.1 := ⟨hmem, h2.1, tblOK_nil, h2.2.1⟩
      obtain ⟨hxn, hxc⟩ := sweeps_stat htb hmb hoo hm hx
      have hT : HotOK T :=
        ⟨fun b nd hb => (by rw [hhot b] at hb; cases hb), fun b nd hb => (by rw [hhot b] at hb; cases hb)⟩
      have hf0 := hf
      obtain ⟨hn, -, hall', -⟩ := final_parts hf
      unfold final at hf
      simp only [Option.map_eq_some_iff] at hf
      obtain ⟨⟨y1, y2, y3, y4⟩, hy, he⟩ := hf
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨hfy, hev⟩ := finalFold_ev (T := T) (scc := scc) (keep := true) (FinFix x.1 x.2.1) scc
        (x.1, [], x.2.1, x.2.2)
        (fun z b z' hb hz hh =>
          finalOne_fixed hT htb hmb hoo hxn hxc hso.ord hso.mem hso.cov hst hx z b z' hb hz hh)
        ⟨fun _ => rfl, fun _ => rfl, rfl, fun b s h => by cases h⟩ hy
      refine tab_of_final k2.1 k2.2 hnone ht hf0 (fun hmono e he hnin hk => ?_)
      rcases hev e he with h1 | ⟨z, b, hz, hb, rfl⟩
      · exact absurd h1 hnin
      · obtain ⟨j1, j2, j3, j4⟩ := hz
        -- what the compile read is what the table holds, at every bell
        have G : ∀ a nd, needOf T scc z.1 [] z.2.2.1 a = some nd →
            tabNeed { y3 with nary := y2 ++ y3.nary } a = some nd := by
          intro a nd hnd
          unfold needOf at hnd
          rw [hhot a] at hnd
          by_cases ha : a ∈ scc
          · simp only [if_pos ha, Option.some.injEq] at hnd
            obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hall' a ha)
            have hx1 := hfy.2.2.2 a s hs
            rw [j1 a, hx1] at hnd
            simp only [Option.getD_some] at hnd
            subst hnd
            unfold tabNeed
            show (get (y2 ++ y3.nary) a).map (·.need) = _
            rw [get_append, hs]
            rfl
          · simp only [if_neg ha] at hnd
            apply hmono
            unfold tabNeed
            rw [← k2.1, ← j3]
            exact hnd
        refine ⟨fun a nd _ hn => G a nd hn, fun nm _ _ => ?_⟩
        have hsome : ∃ nd, needOf T scc z.1 [] z.2.2.1 b = some nd := by
          unfold needOf
          rw [hhot b]
          simp only [if_pos hb]
          exact ⟨_, rfl⟩
        obtain ⟨nd, hnd⟩ := hsome
        exact ⟨nd, hnd, G b nd hnd⟩

/-! ## The run -/

/-- **(NEED-TAB) at every final compile of a run of the driver.** -/
theorem compileAll_tab_from {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (htb : Total.TabOK T) {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Cache) (log : List Ev) (c' : Cache) (log' : List Ev),
      ListStat T l c →
      (∀ so ∈ l, SccCov T so) → ListPart l → (∀ so ∈ l, Whole c so.1) → CacheOK c → LogOK log → LogTab T c log →
      compileAll T fuel l c log = some (c', log') → LogTab T c' log'
  | [], c, log, c', log', _, _, _, _, _, _, ht, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ht
  | (scc, order) :: l, c, log, c', log', hls, hcov, hpart, hw, hc, hl, ht, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    obtain ⟨ht1, hdom⟩ := compileScc_tab hhot htb (hls.mem _ List.mem_cons_self) hls.order
      (hcov _ List.mem_cons_self) (hw _ List.mem_cons_self) hc hl ht h1
    obtain ⟨-, hc1, hl1⟩ := compileScc_ok hc hl h1
    refine compileAll_tab_from hhot htb l c1 log1 c' log' (hls.tail htb h1)
      (fun so hso => hcov so (List.mem_cons_of_mem _ hso))
      (fun so hso so' hso' => hpart so (List.mem_cons_of_mem _ hso) so' (List.mem_cons_of_mem _ hso'))
      (fun so hso a ha hs k hk => ?_) hc1 hl1 ht1 h2
    rcases (hdom a).mp hs with h3 | h3
    · exact (hdom k).mpr (Or.inl (hw so (List.mem_cons_of_mem _ hso) a ha h3 k hk))
    · exact (hdom k).mpr (Or.inr
        (hpart so (List.mem_cons_of_mem _ hso) (scc, order) List.mem_cons_self a ha h3 k hk))

theorem compileAll_tab {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (htb : Total.TabOK T) {fuel : Nat}
    {l : List (List Bell × List Bell)} {c : Cache} {log : List Ev} (hmb : ∀ so, so ∈ l → Total.Members T so.2)
    (hord : Total.ListOrder T l (fun _ => False)) (hcov : ∀ so ∈ l, SccCov T so)
    (hpart : ListPart l) (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) : LogTab T c log :=
  compileAll_tab_from hhot htb l _ _ c log (listStat_empty hmb hord) hcov hpart (fun _ _ a _ hs => by cases hs)
    cacheOK_empty (fun _ h => by cases h) (fun _ h => by cases h) h

/-! ## The overridden environment -/

/-- **The environment of a compile of `b` with the need of `b` itself read from the table.** -/
def ovr (env : CallEnv) (b : Bell) (nd : Option NeedOrd) : CallEnv :=
  withNeed env fun a => if a = b then nd else env.need a

theorem ovr_need (env : CallEnv) (b : Bell) (nd : Option NeedOrd) (a : Bell) :
    (ovr env b nd).need a = if a = b then nd else env.need a := rfl

/-- **`EnvOK` of the overridden environment**: the fields that read `need` at the member ask of the table's need
that it holds no `%lax` and that the bell has a sock; `sure` holds at any need (`envOK_sure`). -/
theorem envOK_ovr {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {b : Bell}
    {nd : Option NeedOrd} (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code)
    (hnl : ∀ n, nd = some n → ordNoLax n = true ∧ b.less ≠ Sock.void)
    (hsl : sureNoLax (env.sure b) = true) : EnvOK (gul := gul) (ovr env b nd) snd code where
  pure := hen.pure
  sound := hen.sound
  sure := envOK_sure (gul := gul) (env := ovr env b nd) hsr
  sof := hen.sof
  nolax := fun a ned hn => by
    rw [ovr_need] at hn
    by_cases hab : a = b
    · rw [if_pos hab] at hn; exact (hnl ned hn).1
    · rw [if_neg hab] at hn; exact hen.nolax a ned hn
  sofThis := hen.sofThis
  surNoLax := fun a ned hn => by
    rw [ovr_need] at hn
    by_cases hab : a = b
    · subst hab; exact hsl
    · rw [if_neg hab] at hn; exact hen.surNoLax a ned hn
  bell := fun a ned hn => by
    rw [ovr_need] at hn
    by_cases hab : a = b
    · rw [if_pos hab] at hn; subst hab; exact (hnl ned hn).2
    · rw [if_neg hab] at hn; exact hen.bell a ned hn

/-! ## The table -/

/-- **`NaryOK` of an entry by arguments of the table the driver builds, with (NEED-TAB) proved**: in the
environment of its final compile with the need of the bell itself read from the table.  Premises: no hot jet (the
top has no `%jets` poke); the totality track's statics (`Total.TabOK T`, (T-MEMBER), (L-ORDER)); of the list of
SCCs `SccCov` and `ListPart`; (ENV) at the final compiles;
and, ON THE OVERRIDDEN ENVIRONMENT, the premises of the tops that are not this track's: `Cls`, (CAPE-NORM). -/
theorem naryOK_of_tab {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache} {log : List Ev}
    (hhot : ∀ a, T.hot a = Option.none) (htb : Total.TabOK T) (hmb : ∀ so, so ∈ l → Total.Members T so.2)
    (hord : Total.ListOrder T l (fun _ => False)) (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l)
    (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) {b : Bell} {nm : Nomm} {s : Straight TM}
    (hg : get c.nary b = some s) (hinl : T.inl b = some nm)
    (hen : ∀ e ∈ log, e.kind = Kind.done → EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (ovr (e.env T) b (tabNeed c b)) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true) :
    NaryOK (gul := gul) (tabNeed c) T.code b nm s := by
  obtain ⟨e, he, hk, hb, nm', out, hnm', hm, rfl⟩ := compileAll_src h b s hg
  rw [hinl] at hnm'
  cases hnm'
  subst hb
  obtain ⟨hcok, hlok⟩ := compileAll_ok l _ _ c log cacheOK_empty (fun _ h => by cases h) h
  have htab : TabAt T (tabNeed c) e := compileAll_tab hhot htb hmb hord hcov hpart h e he hk
  obtain ⟨henv, hsr⟩ := hen e he hk
  obtain ⟨sf, hc⟩ := hcl e he hk rfl
  have htb : tabNeed c e.b = some out.str.need := by unfold tabNeed; rw [hg]; rfl
  have hcong : ∀ a ∈ callsOf nm, (if a = e.b then tabNeed c e.b else (e.env T).need a) = (e.env T).need a := by
    intro a ha
    by_cases hab : a = e.b
    · subst hab
      rw [if_pos rfl]
      obtain ⟨nd, h1, h2⟩ := htab.2 nm hinl ha
      rw [h1, h2]
    · rw [if_neg hab]
  have hm' : memberDone (ovr (e.env T) e.b (tabNeed c e.b)) (sndOf T.code) e.b nm e.keep (get e.c.sure e.b)
      (get e.ml e.b) NeedOrd.none = some out := by
    unfold ovr
    rw [memberDone_cong _ _ _ _ _ _ _ _ _ hcong]
    exact hm
  refine ⟨ovr (e.env T) e.b (tabNeed c e.b), sndOf T.code, sf, e.keep, _, _, _, out, ?_, ?_, hsr, hc, hm', rfl,
    fun pes S => ?_⟩
  · intro a nd hn
    rw [ovr_need] at hn
    by_cases hab : a = e.b
    · rw [if_pos hab] at hn; rw [hab]; exact hn
    · rw [if_neg hab] at hn; exact htab.1 a nd hab hn
  · refine envOK_ovr henv hsr (fun n hn => ?_) (cacheOK_sure (hlok e he).c e.b)
    rw [htb] at hn
    cases hn
    exact hcok.nary e.b out.str hg
  · exact ⟨hrest e he hk rfl out pes S, fun _ => by rw [ovr_need, if_pos rfl]; exact htb⟩

/-- **The same with (ENV) from `env_of_run_stat`**: `NaryOK` of every entry by arguments, from the statics of the
table, (INLINE) (`InlAnnot T`), the totality track's statics (`Total.TabOK T`, (T-MEMBER), (L-ORDER)), the list
premises, and track RN1's four premises on the overridden environment.  Neither (NEED-TAB) nor `RdHyp` nor a law
of `+run-shape` is a hypothesis.  (Until run fourteen: `naryOK_of_run_sim`, with `SimSum T`.) -/
theorem naryOK_of_run_stat {T : Tab} (hhot : ∀ a, T.hot a = Option.none) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : PokeF.FlagTab} {sccs : List (List Bell)}
    (hfl : PokeF.sccLoop T.code (fun _ => none) sccs = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache}
    {log : List Ev} (htb : Total.TabOK T) (hmb : ∀ so, so ∈ l → Total.Members T so.2)
    (hord : Total.ListOrder T l (fun _ => False)) (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l)
    (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) {b : Bell} {nm : Nomm} {s : Straight TM}
    (hg : get c.nary b = some s) (hinl : T.inl b = some nm)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (ovr (e.env T) b (tabNeed c b)) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true) :
    NaryOK (gul := gul) (tabNeed c) T.code b nm s :=
  naryOK_of_tab (gul := gul) hhot htb hmb hord hcov hpart h hg hinl
    (fun e he _ => env_of_run_stat (gul := gul)
      ⟨fun b nd hb => (by rw [hhot b] at hb; cases hb), fun b nd hb => (by rw [hhot b] at hb; cases hb)⟩
      hc hn hfl hf hi htb (fun so hso => (hcov so hso).mem) hmb hord h e he) hcl hrest

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms compileAll_tab
#print axioms envOK_ovr
#print axioms naryOK_of_tab
#print axioms naryOK_of_run_stat
end Axioms

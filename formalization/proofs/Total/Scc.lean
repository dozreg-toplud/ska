import proofs.Total.ScanUnary

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (T-RANK), (S-CLASS), (T-SCC-CODE) are theorems

The graph that `+scc-of` walks is `calls.long-ska` (Hoon 3572 to 3595): `Calls code a c` says that `c` is in the
set `calls` of the entry of `a`.  `CReach` is its reflexive and transitive closure.  `SccIs code scc` says what
`+scc-of` computes (`scoMiss_spec`, `proofs/Sound/Analysis/TarjanSccOfSem.lean`): the SCC of a bell is the list of the bells
it reaches that reach it, and two bells that reach each other have one list.

`rkOf code b` is the rank: the number of bells of the code table that `b` reaches.  A bell that `b` reaches and
that does not reach `b` reaches strictly fewer (`rkOf_lt`): it reaches nothing that `b` does not, and not `b`.

From `SccIs`, `InvB` and `CallsCover` (the callees of a nomm, direct calls and `%mean`s, are in `calls`):

* `sccIs_cls`: (S-CLASS);
* `sccIs_code`: (T-SCC-CODE): a member of the SCC of a bell with code is the bell or has an edge, so has code;
* `inlinedM_retK` (with the transfer asked at the candidates of `+inlined` only) and its corollary
  `inlinedM_retC`: every callee of the nomm that the model of `+inlined` hands back for `b` is reached from `b`;
* **`askRank_scan`**: (T-RANK) `AskRank` at the rank `rkOf`, on the table read off the scan.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake

variable {M : Type → Type → Type} [Treap M]

/-- **The graph of `calls.long-ska`**: `c` is in the set `calls` of the entry of `a`. -/
def Calls (code : M Bell (VarEntry M)) (a c : Bell) : Prop :=
  ∃ e, Treap.get code a = some e ∧ Treap.has e.calls c = true

/-- Reachability in the graph of `calls`. -/
inductive CReach (code : M Bell (VarEntry M)) : Bell → Bell → Prop
  | refl (b : Bell) : CReach code b b
  | step {a b c : Bell} : Calls code a b → CReach code b c → CReach code a c

theorem CReach.trans {code : M Bell (VarEntry M)} {a b c : Bell} (h1 : CReach code a b) (h2 : CReach code b c) :
    CReach code a c := by
  induction h1 with
  | refl => exact h2
  | step e _ ih => exact CReach.step e (ih h2)

theorem CReach.one {code : M Bell (VarEntry M)} {a b : Bell} (h : Calls code a b) : CReach code a b :=
  CReach.step h (CReach.refl b)

/-- A bell that reaches another bell has an entry. -/
theorem CReach.code_of_ne {code : M Bell (VarEntry M)} {a c : Bell} (h : CReach code a c) (hne : a ≠ c) :
    ∃ e, Treap.get code a = some e := by
  cases h with
  | refl => exact absurd rfl hne
  | step e _ => exact ⟨e.choose, e.choose_spec.1⟩

/-- **What `+scc-of` computes**: the SCC of a bell is the list of the bells it reaches that reach it, and two
bells that reach each other have one list. -/
def SccIs (code : M Bell (VarEntry M)) (scc : Bell → List Bell) : Prop :=
  (∀ b x, x ∈ scc b ↔ CReach code b x ∧ CReach code x b) ∧
    ∀ b k, CReach code b k → CReach code k b → scc k = scc b

open Classical in
/-- **The rank**: the number of bells of the code table that `b` reaches. -/
noncomputable def rkOf (code : M Bell (VarEntry M)) (b : Bell) : Nat :=
  ((Treap.tap code).filter fun p => decide (CReach code b p.1)).length

theorem filter_length_le {α : Type} (P Q : α → Bool) : ∀ (l : List α), (∀ x ∈ l, P x = true → Q x = true) →
    (l.filter P).length ≤ (l.filter Q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have ih := filter_length_le P Q l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    cases hp : P x <;> cases hq : Q x
    · simpa [List.filter_cons, hp, hq] using ih
    · simp only [List.filter_cons, hp, hq, ite_true, List.length_cons]; simp; omega
    · rw [hp] at hx; cases hq.symm.trans (hx rfl)
    · simpa [List.filter_cons, hp, hq] using ih

theorem filter_length_lt {α : Type} (P Q : α → Bool) : ∀ (l : List α), (∀ x ∈ l, P x = true → Q x = true) →
    (∃ x ∈ l, Q x = true ∧ P x = false) → (l.filter P).length < (l.filter Q).length
  | [], _, ⟨_, hx, _⟩ => by cases hx
  | x :: l, h, ⟨y, hy, hq, hp⟩ => by
    have hle := filter_length_le P Q l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hx := h x List.mem_cons_self
    rcases List.mem_cons.mp hy with e | hy'
    · subst e
      simp only [List.filter_cons, hq, hp, ite_true, List.length_cons]
      simp; omega
    · have ih := filter_length_lt P Q l (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨y, hy', hq, hp⟩
      cases hpx : P x <;> cases hqx : Q x
      · simpa [List.filter_cons, hpx, hqx] using ih
      · simp only [List.filter_cons, hpx, hqx, ite_true, List.length_cons]; simp; omega
      · rw [hpx] at hx; cases hqx.symm.trans (hx rfl)
      · simpa [List.filter_cons, hpx, hqx] using ih

/-- **The rank goes down strictly** to a bell that is reached and does not reach back. -/
theorem rkOf_lt {code : M Bell (VarEntry M)} {b k : Bell} (h1 : CReach code b k) (h2 : ¬ CReach code k b) :
    rkOf code k < rkOf code b := by
  have hne : b ≠ k := fun e => h2 (e ▸ CReach.refl b)
  obtain ⟨e, he⟩ := h1.code_of_ne hne
  unfold rkOf
  apply filter_length_lt
  · intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    exact h1.trans hx
  · exact ⟨(b, e), (Treap.mem_tap code b e).mpr he, by simp [CReach.refl], by simpa using h2⟩

/-- **(S-CLASS)**: the SCC of a member of an SCC is that SCC. -/
theorem sccIs_cls {code : M Bell (VarEntry M)} {scc : Bell → List Bell} (hs : SccIs code scc) :
    ∀ b k, k ∈ scc b → scc k = scc b :=
  fun b k hk => hs.2 b k ((hs.1 b k).mp hk).1 ((hs.1 b k).mp hk).2

theorem sccIs_self {code : M Bell (VarEntry M)} {scc : Bell → List Bell} (hs : SccIs code scc) (b : Bell) :
    b ∈ scc b := (hs.1 b b).mpr ⟨CReach.refl b, CReach.refl b⟩

/-- **(T-SCC-CODE)**: the members of the SCC of a bell of the code table are bells of the code table. -/
theorem sccIs_code {code : M Bell (VarEntry M)} {scc : Bell → List Bell} (hs : SccIs code scc) :
    ∀ b, (∃ m, realOf code b = some m) → ∀ x, x ∈ scc b → ∃ m, realOf code x = some m := by
  intro b hb x hx
  by_cases e : x = b
  · subst e; exact hb
  · obtain ⟨en, hen⟩ := ((hs.1 b x).mp hx).2.code_of_ne e
    exact ⟨en.nomm, by simp [realOf, hen]⟩

/-- A callee of the nomm of an entry (a direct call or a `%mean`) is an edge of `calls`, under (CALLS-COVER). -/
theorem calls_of_callB {code : M Bell (VarEntry M)} (hcov : CallsCover code) {b : Bell} {m : Nomm}
    (hb : realOf code b = some m) {k : Bell} (hk : k ∈ callB m) : Calls code b k := by
  have hb' : (Treap.get code b).map (·.nomm) = some m := hb
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
  exact ⟨e, he, hcov b e he k hk⟩

/-- **`+inlined` returns, and every callee of its nomm stands in `C` to the bell**, for any `C` that holds of the
callees of the code nomm and passes from an inlined CANDIDATE to the caller (a callee alone in its SCC that does not
call itself: `inlCand`).  A generalisation of `inlinedM_retC` (`proofs/Sound/Compile/FinShapeCover.lean`). -/
theorem inlinedM_retK {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {C : Bell → Bell → Prop}
    (h10 : ∀ b m, T.code b = some m → Axis10 m) (hself : ∀ b, b ∈ (S b).1)
    (hdU : ∀ b k, k ∈ asksU T S b → rk k < rk b) (hi : InlOK T S)
    (hstep : ∀ b m k, T.code b = some m → k ∈ callB m → C b k)
    (htr : ∀ b m c k, T.code b = some m → c ∈ infoB m → inlCand T S c = true → C c k → C b k) :
    ∀ (n : Nat) (b : Bell), (∃ m, T.code b = some m) → rk b < n →
      ∃ r, inlinedM T S n b = some r ∧ Axis10 r ∧ ∀ k, k ∈ callB r → C b k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, b, ⟨m, hm⟩, hn => by
    obtain ⟨r, hr, r1, r2⟩ := inlWalk_ret (T := T) (S := S) (rec := inlinedM T S n)
      (C := fun k => C b k) m (h10 b m hm) (fun k hk => hstep b m k hm hk) (fun c hc hcand => by
        have := inlCand_rank hself hdU hi hm hc hcand
        obtain ⟨r', h1, h2, h3⟩ := inlinedM_retK h10 hself hdU hi hstep htr n c
          (hi.closed b m hm c (infoB_sub_callB m c hc)) (by omega)
        exact ⟨r', h1, h2, fun k hk => htr b m c k hm hc hcand (h3 k hk)⟩)
    exact ⟨r, by simp only [inlinedM, hm, Option.bind_some, hr], r1, r2⟩

/-- `inlinedM_retK` for a `C` that passes from EVERY direct callee to the caller (`inlinedM_ret` of `Inlined.lean`
with one more clause). -/
theorem inlinedM_retC {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {C : Bell → Bell → Prop}
    (h10 : ∀ b m, T.code b = some m → Axis10 m) (hself : ∀ b, b ∈ (S b).1)
    (hdU : ∀ b k, k ∈ asksU T S b → rk k < rk b) (hi : InlOK T S)
    (hstep : ∀ b m k, T.code b = some m → k ∈ callB m → C b k)
    (htr : ∀ b m c k, T.code b = some m → c ∈ infoB m → C c k → C b k) :
    ∀ (n : Nat) (b : Bell), (∃ m, T.code b = some m) → rk b < n →
      ∃ r, inlinedM T S n b = some r ∧ Axis10 r ∧ ∀ k, k ∈ callB r → C b k :=
  inlinedM_retK h10 hself hdU hi hstep (fun b m c k hm hc _ h => htr b m c k hm hc h)

/-- The clauses `InlOK` of the table read off the scan, from `SccIs`, `InvB` and (CALLS-COVER). -/
theorem inlOK_scan {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) (fl : Bell → Option Bool) (cole : Bell → Option Ring) :
    InlOK (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) where
  cls := fun b k hk => sccIs_cls hs b k hk
  self := by
    intro b m hb hin
    have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
    show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
    rw [he]
    exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
  closed := scan_closed hI

/-- The clause `downU` of (T-RANK) on the table read off the scan. -/
theorem downU_scan {L : LongB M} (hcov : CallsCover L.code) {scc : Bell → List Bell} (hs : SccIs L.code scc)
    (fl : Bell → Option Bool) (cole : Bell → Option Ring) :
    ∀ b k, k ∈ asksU (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) b → rkOf L.code k < rkOf L.code b := by
  intro b k hk
  unfold asksU at hk
  cases hc : (scanTab L fl cole held).code b with
  | none => rw [hc] at hk; cases hk
  | some nm =>
    rw [hc] at hk
    obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
    have hns : k ∉ scc b := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hk2
      exact hk2.2
    have hr : CReach L.code b k := CReach.one (calls_of_callB hcov hc (infoB_sub_callB nm k hk1))
    exact rkOf_lt hr (fun hkb => hns ((hs.1 b k).mpr ⟨hr, hkb⟩))

/-- **(T-RANK) is a theorem**: `AskRank` at the rank `rkOf`, on the table read off the scan with the model of
`+inlined`, from `InvB`, (CALLS-COVER) and `SccIs`. -/
theorem askRank_scan {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) (fl : Bell → Option Bool) (cole : Bell → Option Ring) :
    AskRank (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code))
      (sccOrd (scanTab L fl cole held) scc) (rkOf L.code) where
  self := fun b => sccIs_self hs b
  downU := downU_scan hcov hs fl cole
  down := by
    intro b k hk
    unfold asksOf at hk
    obtain ⟨m, hm, hk⟩ := List.mem_flatMap.mp hk
    have hmb : m ∈ scc b := (sccOrd_mem _ scc b m).mp hm
    cases hin : (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code)).inl m with
    | none => rw [hin] at hk; cases hk
    | some nm =>
      rw [hin] at hk
      obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
      have hns : k ∉ scc b := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hk2
        exact hk2.2
      have hin' : inlinedM (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code m + 1) m = some nm := hin
      have hcm : ∃ m', (scanTab L fl cole held).code m = some m' := by
        cases hc : (scanTab L fl cole held).code m with
        | none => simp [inlinedM, hc] at hin'
        | some m' => exact ⟨m', rfl⟩
      obtain ⟨r, hr, -, hrc⟩ := inlinedM_retC (T := scanTab L fl cole held) (S := sccOrd (scanTab L fl cole held) scc)
        (rk := rkOf L.code) (C := fun a c => CReach L.code a c) (scan_a10 hI) (fun b => sccIs_self hs b)
        (downU_scan hcov hs fl cole) (inlOK_scan hI hcov hs fl cole)
        (fun a m' c ha hc => CReach.one (calls_of_callB hcov ha hc))
        (fun a m' c x ha hc hx => (CReach.one (calls_of_callB hcov ha (infoB_sub_callB m' c hc))).trans hx)
        (rkOf L.code m + 1) m hcm (Nat.lt_succ_self _)
      rw [hin'] at hr
      cases hr
      have hmk : CReach L.code m k := hrc k (needB_sub_callB _ nm k hk1)
      have hbk : CReach L.code b k := ((hs.1 b m).mp hmb).1.trans hmk
      exact rkOf_lt hbk (fun hkb => hns ((hs.1 b k).mpr ⟨hbk, hkb⟩))

end Formalization.SkaModel.Total

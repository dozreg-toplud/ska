import lemmas.Fin.FinShapeTab
import lemmas.Total.Scc
import lemmas.Total.Plan

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The list premises of (NEED-TAB) from the totality track's theorems (track FIN, run eleven)

`compileAll_tab` (`FinShapeTab.lean`) takes of the list of SCCs: `SccCov` of each (the two orders have the same
members; (CALLS-COVER) read on the INLINED nomm: a callee of a member's nomm that lies in the SCC is in
`calls.long-ska` of the member) and `ListPart` (two SCCs of the list that share a bell have the same members).
Here they are theorems of the table read off the scan with the model of `+inlined`, from what the totality track
proved (`lemmas/Total`: `InvB`, `CallsCover`, `SccIs`, `inlWalk_ret`, `inlOK_scan`, `downU_scan`, `sccOrd_mem`,
`plan_mem`; imported, not copied).

* `inlinedM_retK` is the totality track's (`lemmas/Total/Scc.lean`, taken over from this file in its run
  nineteen; the copy that stood here is deleted in run thirteen).
* `cover_inl`: a callee of the inlined nomm of `b` that lies in the SCC of `b` is in `T.calls b`: a callee that
  came in through an inlined candidate `c` and lies in the SCC of `b` would put `c` into that SCC, and a
  candidate is alone in its SCC and does not call itself.
* `cover_scan`, **`sccCov_scan`**: on the table of the scan.  **`listPart_plan`**: `ListPart` of a plan.
* **`compileAll_tab_scan`**: (NEED-TAB), restated, at every final compile of a run of the driver over a plan of
  the table of the scan.  No law of `+run-shape` is a hypothesis (run fourteen); the totality track's statics that
  took the place of `SimSum` are its theorems on that table (`scan_a10`, `scan_closed`, `scan_less`,
  `members_inl`, `askRank_scan`, `plan_order`), with (T-FLAG) `hflag` as it takes it.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.Total

/-- A candidate of `+inlined` among the direct callees of `b` is not in the SCC of `b`. -/
theorem inlCand_out {T : Tab} {S : Bell → List Bell × List Bell} (hself : ∀ b, b ∈ (S b).1) (hi : InlOK T S)
    {b : Bell} {m : Nomm} (hm : T.code b = some m) {c : Bell} (hc : c ∈ infoB m)
    (hcand : inlCand T S c = true) : c ∉ (S b).1 := by
  intro hs
  unfold inlCand at hcand
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hcand
  obtain ⟨⟨-, hone⟩, hcalls⟩ := hcand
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

/-- **(CALLS-COVER) on the inlined nomm**: a callee of the nomm that the model of `+inlined` gives `b`, lying in
the SCC of `b`, is in `calls` of `b`.  `R` is reachability in the graph of `calls`. -/
theorem cover_inl {T : Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {R : Bell → Bell → Prop}
    (h10 : ∀ b m, T.code b = some m → Axis10 m) (hself : ∀ b, b ∈ (S b).1)
    (hdU : ∀ b k, k ∈ asksU T S b → rk k < rk b) (hi : InlOK T S)
    (hcal : ∀ b m k, T.code b = some m → k ∈ callB m → k ∈ T.calls b ∧ R b k)
    (hRt : ∀ a b c, R a b → R b c → R a c) (hRs : ∀ b k, R b k → R k b → k ∈ (S b).1)
    (hSr : ∀ b k, k ∈ (S b).1 → R k b) :
    ∀ b nm, (withInl T S rk).inl b = some nm → ∀ c ∈ callsOf nm, c ∈ (S b).1 → c ∈ T.calls b := by
  intro b nm hin c hc hcs
  have hin' : inlinedM T S (rk b + 1) b = some nm := hin
  have hcm : ∃ m, T.code b = some m := by
    cases hcb : T.code b with
    | none => simp [inlinedM, hcb] at hin'
    | some m => exact ⟨m, rfl⟩
  obtain ⟨r, hr, -, hrc⟩ := inlinedM_retK (T := T) (S := S) (rk := rk)
    (C := fun a k => R a k ∧ (k ∈ (S a).1 → k ∈ T.calls a)) h10 hself hdU hi
    (fun a m k ha hk => ⟨(hcal a m k ha hk).2, fun _ => (hcal a m k ha hk).1⟩)
    (fun a m c' k ha hc' hcand hck => by
      have hac : R a c' := (hcal a m c' ha (infoB_sub_callB m c' hc')).2
      refine ⟨hRt a c' k hac hck.1, fun hk => ?_⟩
      exact absurd (hRs a c' hac (hRt c' k a hck.1 (hSr a k hk))) (inlCand_out hself hi ha hc' hcand))
    (rk b + 1) b hcm (Nat.lt_succ_self _)
  rw [hin'] at hr
  cases hr
  rw [callsOf_eq] at hc
  exact (hrc c hc).2 hcs

section Scan

variable {M : Type → Type → Type} [Treap M]

/-- (CALLS-COVER) on the inlined nomm, on the table read off the scan. -/
theorem cover_scan {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) (fl : Bell → Option Bool) (cole : Bell → Option Noun) :
    ∀ b nm, (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code)).inl b = some nm →
      ∀ c ∈ callsOf nm, c ∈ scc b → c ∈ (scanTab L fl cole).calls b :=
  cover_inl (T := scanTab L fl cole) (S := sccOrd (scanTab L fl cole) scc) (rk := rkOf L.code)
    (R := fun a c => CReach L.code a c) (scan_a10 hI) (fun b => sccIs_self hs b) (downU_scan hcov hs fl cole)
    (inlOK_scan hI hcov hs fl cole)
    (fun b m k hb hk => by
      have hc := calls_of_callB hcov hb hk
      refine ⟨?_, CReach.one hc⟩
      obtain ⟨e, he, hh⟩ := hc
      show k ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
      rw [he]
      exact (mem_tap_keys e.calls k).mpr hh)
    (fun _ _ _ h1 h2 => h1.trans h2) (fun b k h1 h2 => (hs.1 b k).mpr ⟨h1, h2⟩)
    (fun b k hk => ((hs.1 b k).mp hk).2)

/-- **`SccCov` of every SCC of the table of the scan.** -/
theorem sccCov_scan {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) (fl : Bell → Option Bool) (cole : Bell → Option Noun)
    (b0 : Bell) :
    SccCov (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code))
      (sccOrd (scanTab L fl cole) scc b0) where
  ord := fun b hb => (sccOrd_mem _ scc b0 b).mp hb
  mem := fun b hb => (sccOrd_mem _ scc b0 b).mpr hb
  cov := fun b hb nm hi c hc hcs => by
    have hbs : b ∈ scc b0 := (sccOrd_mem _ scc b0 b).mp hb
    have e : scc b = scc b0 := sccIs_cls hs b0 b hbs
    exact cover_scan hI hcov hs fl cole b nm hi c hc (e ▸ hcs)

end Scan

/-- **`ListPart` of a list of SCCs of a table whose SCCs are classes.** -/
theorem listPart_of_cls {S : Bell → List Bell × List Bell} (hcls : ∀ b k, k ∈ (S b).1 → (S k).1 = (S b).1)
    {l : List (List Bell × List Bell)} (hl : ∀ so ∈ l, ∃ k, so = S k) : ListPart l := by
  intro so hso so' hso' a ha ha' k hk
  obtain ⟨k1, rfl⟩ := hl so hso
  obtain ⟨k2, rfl⟩ := hl so' hso'
  have e1 := hcls k1 a ha
  have e2 := hcls k2 a ha'
  rw [← e2, e1]
  exact hk

/-- **`ListPart` of a plan** (the list the totality track runs the driver over). -/
theorem listPart_plan {T : Tab} {S : Bell → List Bell × List Bell}
    (hcls : ∀ b k, k ∈ (S b).1 → (S k).1 = (S b).1) (n : Nat) (b : Bell) : ListPart (plan T S n b) :=
  listPart_of_cls hcls fun so hso =>
    let ⟨k, _, hk⟩ := plan_mem (T := T) (S := S) (Q := fun _ => True) (fun _ _ _ _ => trivial) n b trivial so hso
    ⟨k, hk⟩

section Scan2

variable {M : Type → Type → Type} [Treap M]

/-- **(NEED-TAB), restated, at every final compile of a run of the driver over a plan of the table of the scan**:
the list premises and the statics of the table are the totality track's theorems.  Left as hypotheses: (T-FLAG)
`hflag` (every bell of the code table has a flag; the totality track takes it the same way), the bell `b0` is of
the code table, and the fuel `n` of the plan reaches its rank. -/
theorem compileAll_tab_scan {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) (fl : Bell → Option Bool) (cole : Bell → Option Noun)
    (hflag : ∀ b m, realOf L.code b = some m → ∃ pu, fl b = some pu)
    {fuel n : Nat} {b0 : Bell} (hb0 : ∃ m, realOf L.code b0 = some m) (hn : rkOf L.code b0 ≤ n)
    {c : Cache} {log : List Ev}
    (h : compileAll (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code)) fuel
      (plan (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code))
        (sccOrd (scanTab L fl cole) scc) n b0) ⟨[], []⟩ [] = some (c, log)) :
    LogTab (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code)) c log := by
  have htb : Total.TabOK (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code)) :=
    { a10 := scan_a10 hI
      closed := fun b m hb k hk => scan_closed hI b m hb k (infoB_sub_callB _ _ hk)
      flag := hflag
      less := scan_less hI
      hot := fun b nd h => by simp [withInl, scanTab] at h }
  have hmemK : ∀ k, (∃ m, realOf L.code k = some m) →
      Members (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code))
        (sccOrd (scanTab L fl cole) scc k).2 := fun k hk =>
    members_inl (T := scanTab L fl cole) (S := sccOrd (scanTab L fl cole) scc) (rk := rkOf L.code)
      (scan_a10 hI) (fun b => sccIs_self hs b) (downU_scan hcov hs fl cole) (inlOK_scan hI hcov hs fl cole)
      (fun x hx => sccIs_code hs k hk x ((sccOrd_mem _ scc k x).mp hx))
  refine compileAll_tab (fun _ => rfl) htb (fun so hso => ?_)
    (plan_order (askRank_scan hI hcov hs fl cole) n b0 hn _) (fun so hso => ?_)
    (listPart_plan (fun b k hk => sccIs_cls hs b k hk) n b0) h
  · obtain ⟨k, hk, rfl⟩ := plan_mem
      (T := withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code))
      (S := sccOrd (scanTab L fl cole) scc) (Q := fun k => ∃ m, realOf L.code k = some m)
      (fun b k hb hk => asksOf_code (hmemK b hb) hk) n b0 hb0 so hso
    exact hmemK k hk
  · obtain ⟨k, -, rfl⟩ := plan_mem
      (T := withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) (rkOf L.code))
      (S := sccOrd (scanTab L fl cole) scc) (Q := fun _ => True) (fun _ _ _ _ => trivial) n b0 trivial so hso
    exact sccCov_scan hI hcov hs fl cole k

end Scan2

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms cover_inl
#print axioms sccCov_scan
#print axioms listPart_plan
#print axioms compileAll_tab_scan
end Axioms

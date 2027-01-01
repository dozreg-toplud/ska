import proofs.Sound.Run.RunSoftDone
import proofs.Sound.Run.SoftBlocks

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `softRecord`: phase I of the fold of `+soft-done`


`softRecord` takes the requests one by one; a request at a soft label is recorded as `+kern` would record it at
a soft entry (`+re`, then `kernGateS`), and its noun is put into the new register.

1. `softRecord_step`: one request at a soft label, by `kern_gate_soft` (the walk with records, no op in front of
   a block) and `runSoft_prepB` (the run of a state with other records): the run of the state before under the
   request is the run of the state behind without it, on the store with the new register.
2. `softRecord_run`: the induction over the requests.
3. `RecPre`, `recordLaw_of`: `RecordLaw` from `StOK` and the premises on the requests; `soft_done_rec`:
   `soft_done` without the hypothesis `RecordLaw`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {mine : Formalization.SkaModel.Rets}
variable {gul : Noun}

/-! ## 1. One request at a soft label -/

set_option maxHeartbeats 1600000 in
/-- **One step of `softRecord` at a soft label**: `+re` gives the register `re-gen`, `kernGateS` records the
request at the call of the label and retires the label; no op is put in front of a block.  The run of the state
before under the requests `A ++ q :: B` is the run of the state behind under `A ++ B` on the store where the new
register holds the noun of the request, when no request of `A` is at a soft label, none of `B` is at the label of
`q`, and the needs of the requests name registers below `re-gen`. -/
theorem softRecord_step {s s1 : GenSf TM} (hok : StOK s) {q : Req} {p : SoftPart} {x : Nat}
    (hp : HoonMap.get s.sofp q.o = some p)
    (h : (do let x ← liftS re; kernGateS x q.o q.o q.sur; pure x : CMS TM Nat) s = some (x, s1))
    (hnd : (flattenNeed q.sur.ned).Nodup) (hlt : ∀ y ∈ flattenNeed q.sur.ned, y < s.g.re)
    (hnc : ∀ y ∈ flattenNeed q.sur.ned, HoonMap.get s.g.cond y = none) :
    x = s.g.re ∧ StOK s1 ∧ s.g.re < s1.g.re ∧ s1.g.bo = s.g.bo ∧
    (∀ k, k < s.g.re → HoonMap.get s1.g.cond k = HoonMap.get s.g.cond k) ∧
    (∀ l, HoonMap.get s1.sofp l = if l = q.o then none else HoonMap.get s.sofp l) ∧
    ∀ (O : Oracle σ) (scry : Noun) (A B : List Req),
      (∀ a ∈ A, HoonMap.get s.sofp a.o = none) → (∀ b ∈ B, b.o ≠ q.o) →
      (∀ q' ∈ A ++ B, ∀ y ∈ flattenNeed q'.sur.ned, y < s.g.re) →
      ∀ (t : Jmp), t.there < s.g.bo → (∀ r ∈ t.args.filterMap id, r < s.g.re) → ∀ (st : σ) (m : Regs) (tr : Trace),
        runSoft O (unpM s.g) (softX O scry s (A ++ q :: B)) (A ++ q :: B) scry st m tr t =
          runSoft O (unpM s1.g) (softX O scry s1 (A ++ B)) (A ++ B) scry st
            (HoonMap.put m s.g.re (some q.v)) tr t := by
  -- `+re`, then the gate
  obtain ⟨r', sa, e1, hk⟩ := bind_some h
  obtain ⟨g1, e1', hs1⟩ := liftS_some e1
  have e1'' : some (s.g.re, ({ s.g with re := s.g.re + 1 } : Gen TM)) = some (r', g1) := e1'
  cases e1''
  rw [hs1] at hk
  obtain ⟨u, s3, hg, hpure⟩ := bind_some hk
  have hpure' : some (s.g.re, s3) = some (x, s1) := hpure
  cases hpure'
  cases u
  have hok1 : StOK (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _)
  have hregs1 : regsOf [(⟨q.o, q.sur, q.v, whole⟩ : Req)] = flattenNeed q.sur.ned := by simp [regsOf]
  obtain ⟨⟨R, hwk⟩, _⟩ := kern_gate_soft s.g.re q.o q.v q.o q.sur _ s1 p hg hp
    ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
    ⟨hok.nodrop, Nat.le_succ _, by rw [hregs1]; exact hnd, by rw [hregs1]; exact hlt,
      fun k e hk => Nat.lt_succ_of_lt (hok.cond k e hk).1, by rw [hregs1]; exact hnc⟩
    (fun y e he z hz => Nat.lt_succ_of_lt ((hok.soft.regs y e he).1 z hz))
  have hre : s.g.re + 1 ≤ s1.g.re := hwk.re_le
  have hcond : ∀ k, k < s.g.re → HoonMap.get s1.g.cond k = HoonMap.get s.g.cond k :=
    fun k hk => hwk.cond_old k (Nat.lt_succ_of_lt hk)
  have hsofp : ∀ l, HoonMap.get s1.sofp l = if l = q.o then none else HoonMap.get s.sofp l := by
    intro l
    rw [hwk.sofp l]
    by_cases hl : l = q.o
    · rw [ite_eq_left hl, ite_eq_left (by rw [hl]; simp)]
    · rw [ite_eq_right hl, ite_eq_right (by simpa using hl)]
  have hsoft : ∀ y, HoonMap.get s1.soft y = (HoonMap.get s.soft y).map fun e => { e with req := R y ++ e.req } :=
    fun y => hwk.soft y
  refine ⟨rfl, hwk.ok hok1 (NoPl.nil _), by omega, hwk.bo, hcond, hsofp, ?_⟩
  intro O scry A B hA hB hreg t ht hta st m tr
  obtain ⟨rank, hrank, _⟩ := hok.acyc
  have hStable : Stable s.g.re (fun a : Regs => read s.g.re a = some q.v) := by
    intro a a' ha hab
    show read s.g.re a' = some q.v
    rw [read_congr (hab s.g.re (Nat.le_refl _))]; exact ha
  have hregA : ∀ q' ∈ A, ∀ y ∈ flattenNeed q'.sur.ned, y < s.g.re :=
    fun q' hq' => hreg q' (List.mem_append.2 (Or.inl hq'))
  have hregB : ∀ q' ∈ B, ∀ y ∈ flattenNeed q'.sur.ned, y < s.g.re :=
    fun q' hq' => hreg q' (List.mem_append.2 (Or.inr hq'))
  -- the soft labels behind
  have hA1 : ∀ a ∈ A, HoonMap.get s1.sofp a.o = none := by
    intro a ha
    rw [hsofp]; split
    · rfl
    · exact hA a ha
  have hB1 : ∀ b ∈ B, HoonMap.get s1.sofp b.o = HoonMap.get s.sofp b.o := by
    intro b hb
    rw [hsofp, ite_eq_right (hB b hb)]
  refine runSoft_prepB hStable (fun y => y < s.g.bo) (fun _ => []) (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ st m _ tr t ht hta
    (Agree.put_right (Agree.refl _ _) _ _ (Nat.le_refl _)) (read_put _ _ _)
  · intro y _
    have := hwk.unpM hok1 y
    rw [this]
    show (HoonMap.get (unpM s.g) y).map _ = _
    cases HoonMap.get (unpM s.g) y <;> rfl
  · intro y b _ hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    exact ((unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)).1
  · intro y _ hby st tr a a' hAg hPa
    have hny : HoonMap.get s.sofp y = none := hok.not_label hby
    have hqy : (q.o == y) = false := by
      cases hq : (q.o == y) with
      | false => rfl
      | true =>
        have : q.o = y := by simpa using hq
        rw [this, hny] at hp; cases hp
    have ef : (A ++ q :: B).filter (·.o == y) = (A ++ B).filter (·.o == y) := by
      rw [List.filter_append, List.filter_append, List.filter_cons_of_neg (by rw [hqy]; simp)]
    rw [ef]
    refine entryRel_of_sem (OpsSem.nil _ _) O scry st tr _ ((A ++ B).filter (·.o == y)) _ a a'
      (FRel.fills _ hAg) ?_ (by rw [List.append_nil])
    intro z hz
    show read s.g.re z = some q.v
    rw [read_congr (fills_get _ a' z hz s.g.re (fun q' hq' hin =>
      Nat.lt_irrefl _ (hreg q' (List.mem_filter.1 hq').1 _ hin)))]
    exact hPa
  · intro y _
    cases he : HoonMap.get s.soft y with
    | none => exact Or.inl ⟨softX_inert he, softX_inert (by rw [hsoft y, he]; rfl)⟩
    | some e =>
      refine Or.inr ⟨rfl, ?_⟩
      refine softX_resp_rec (R := R y) hStable O scry hok (Nat.le_refl _) he
        (by rw [hsoft y, he]; rfl) hcond ?_
        (fun a a' ha e => by show read s.g.re a' = some q.v; rw [read_congr e]; exact ha)
        (fun z hz hm => by
          rcases hwk.rnew y z hz _ hm with h' | ⟨q', hq', h'⟩
          · exact Nat.lt_irrefl _ (Nat.lt_of_succ_le h')
          · rw [List.mem_singleton] at hq'
            subst hq'
            exact Nat.lt_irrefl _ (hlt _ h')) ?_ _ (fun hk => ⟨hok.soft.out y e he hk, rfl⟩)
      · intro a' hPa
        have h1 : TakenR (List.range s.g.re) e.sur e.b.less (pend s [⟨q.o, q.sur, q.v, whole⟩] y)
            ((R y).reverse.mapM (takeRec (unproxy s1.g.cond) a')) := hwk.taken y e he a' hPa
        have eq1 : pend s [(⟨q.o, q.sur, q.v, whole⟩ : Req)] y = pend s [q] y :=
          (pend_one s _ y).trans (pend_one s q y).symm
        rw [eq1] at h1
        have eL : pend s (A ++ q :: B) y = (pend s [q] y).bind fun a => (pend s B y).map fun b => a ++ b := by
          rw [pend_append_none A hA, ← pend_append]; rfl
        have eR : pend s1 (A ++ B) y = pend s B y := by
          rw [pend_append_none A hA1, pend_congr hB1 y]
        rw [eL, eR]
        exact TakenR.append h1 (TakenR.refl _ _ _ _)
      · intro q' hq' hm
        have hq'' := (List.mem_filter.1 hq').1
        exact Nat.lt_irrefl _ (hreg q' hq'' _ hm)

/-! ## 2. The induction over the requests -/

/-- **`softRecord` keeps the run** (phase I of the fold of `+soft-done`): the state behind runs, with its calls
open and under the requests left, as the state before under all the requests, on the store with the new
registers; the state behind is a state of the invariant and no request left is at a soft label.  The needs of
the requests name registers below `re-gen`; the need of a request at a soft label names no register twice and no
proxy; no two requests are at one soft label. -/
theorem softRecord_run (O : Oracle σ) (scry : Noun) (t : Jmp) :
    ∀ (L : List Req) (s : GenSf TM) (store : Regs) (acc : List Req) (sR : GenSf TM) (rq1 : List Req) (store1 : Regs),
      softRecord L s store acc = some (sR, rq1, store1) → StOK s →
      (∀ a ∈ acc, HoonMap.get s.sofp a.o = none) →
      (∀ q ∈ acc.reverse ++ L, ∀ y ∈ flattenNeed q.sur.ned, y < s.g.re) →
      (∀ q ∈ L, (HoonMap.get s.sofp q.o).isSome = true →
        (flattenNeed q.sur.ned).Nodup ∧ ∀ y ∈ flattenNeed q.sur.ned, HoonMap.get s.g.cond y = none) →
      L.Pairwise (fun a b => (HoonMap.get s.sofp a.o).isSome = true → b.o ≠ a.o) →
      t.there < s.g.bo → (∀ r ∈ t.args.filterMap id, r < s.g.re) →
      StOK sR ∧ (∀ q ∈ rq1, HoonMap.get sR.sofp q.o = none) ∧ sR.g.bo = s.g.bo ∧ s.g.re ≤ sR.g.re ∧
        ∀ (st : σ) (tr : Trace),
          runSoft O (unpM s.g) (softX O scry s (acc.reverse ++ L)) (acc.reverse ++ L) scry st store tr t =
            runSoft O (unpM sR.g) (softX O scry sR rq1) rq1 scry st store1 tr t
  | [], s, store, acc, sR, rq1, store1, h, hok, hacc, _, _, _, _, _ => by
    have h' : some (s, acc.reverse, store) = some (sR, rq1, store1) := h
    cases h'
    refine ⟨hok, fun q hq => hacc q (List.mem_reverse.1 hq), rfl, Nat.le_refl _, fun st tr => ?_⟩
    rw [List.append_nil]
  | q :: rest, s, store, acc, sR, rq1, store1, h, hok, hacc, hreg, hnd, hap, ht, hta => by
    rw [softRecord] at h
    obtain ⟨hapq, haprest⟩ := List.pairwise_cons.1 hap
    cases hp : HoonMap.get s.sofp q.o with
    | none =>
      rw [ite_eq_left (by rw [hp]; rfl)] at h
      have e : (q :: acc).reverse ++ rest = acc.reverse ++ q :: rest := by simp
      have := softRecord_run O scry t rest s store (q :: acc) sR rq1 store1 h hok
        (fun a ha => by
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hp
          · exact hacc a ha)
        (by rw [e]; exact hreg)
        (fun q' hq' => hnd q' (List.mem_cons_of_mem _ hq')) haprest ht hta
      rw [e] at this
      exact this
    | some p =>
      rw [ite_eq_right (by rw [hp]; simp)] at h
      cases hm : (do let x ← liftS re; kernGateS x q.o q.o q.sur; pure x : CMS TM Nat) s with
      | none => rw [hm] at h; cases h
      | some xs =>
        obtain ⟨x, s1⟩ := xs
        rw [hm] at h
        have hq := hnd q List.mem_cons_self (by rw [hp]; rfl)
        have hregq : ∀ y ∈ flattenNeed q.sur.ned, y < s.g.re :=
          fun y hy => hreg q (List.mem_append.2 (Or.inr List.mem_cons_self)) y hy
        obtain ⟨rfl, hok1, hre, hbo, hcond, hsofp, hrun⟩ := softRecord_step (σ := σ) hok hp hm hq.1 hregq hq.2
        have hreg1 : ∀ q' ∈ acc.reverse ++ rest, ∀ y ∈ flattenNeed q'.sur.ned, y < s.g.re := by
          intro q' hq' y hy
          refine hreg q' ?_ y hy
          rcases List.mem_append.1 hq' with h1 | h1
          · exact List.mem_append.2 (Or.inl h1)
          · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h1))
        have hsome : ∀ l, (HoonMap.get s1.sofp l).isSome = true → (HoonMap.get s.sofp l).isSome = true := by
          intro l hl
          rw [hsofp] at hl
          split at hl
          · cases hl
          · exact hl
        obtain ⟨hokR, hnone, hboR, hreR, hrunR⟩ := softRecord_run O scry t rest s1 _ acc sR rq1 store1 h hok1
          (fun a ha => by
            rw [hsofp]; split
            · rfl
            · exact hacc a ha)
          (fun q' hq' y hy => Nat.lt_trans (hreg1 q' hq' y hy) hre)
          (fun q' hq' hs => by
            have h2 := hnd q' (List.mem_cons_of_mem _ hq') (hsome _ hs)
            exact ⟨h2.1, fun y hy => by
              rw [hcond y (hreg q' (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hq'))) y hy)]
              exact h2.2 y hy⟩)
          (haprest.imp fun hab hs => hab (hsome _ hs))
          (by rw [hbo]; exact ht) (fun r hr => Nat.lt_trans (hta r hr) hre)
        refine ⟨hokR, hnone, by rw [hboR, hbo], Nat.le_trans (Nat.le_of_lt hre) hreR, fun st tr => ?_⟩
        rw [hrun O scry acc.reverse rest (fun a ha => hacc a (List.mem_reverse.1 ha))
          (fun b hb => hapq b hb (by rw [hp]; rfl)) hreg1 t ht hta st store tr]
        exact hrunR st tr

/-! ## 3. `RecordLaw` -/

/-- **What `softRecord` asks of the requests of a run** and of its start jump: the needs name registers of the
state; the need of a request at a soft label names no register twice and no proxy; no two requests are at one
soft label; the start jump is at a label of the state with arguments of the state. -/
structure RecPre (s : GenSf TM) (t : Jmp) (L : List Req) : Prop where
  regs : ∀ q ∈ L, ∀ y ∈ flattenNeed q.sur.ned, y < s.g.re
  lab : ∀ q ∈ L, (HoonMap.get s.sofp q.o).isSome = true →
    (flattenNeed q.sur.ned).Nodup ∧ ∀ y ∈ flattenNeed q.sur.ned, HoonMap.get s.g.cond y = none
  apart : L.Pairwise (fun a b => (HoonMap.get s.sofp a.o).isSome = true → b.o ≠ a.o)
  there : t.there < s.g.bo
  args : ∀ r ∈ t.args.filterMap id, r < s.g.re

/-- **`RecordLaw` proved** (phase I of the fold): from the invariant of the state and `RecPre`. -/
theorem recordLaw_of (w : World σ) {s : GenSf TM} {t : Jmp} {rq : List Req} (hok : StOK s)
    (hpre : RecPre s t (rq ++ w.frames)) : RecordLaw (gul := gul) w s t rq := by
  intro sR rq1 store1 hrec
  obtain ⟨_, hnone, _, _, hrun⟩ := softRecord_run w.O gul t (rq ++ w.frames) s w.store [] sR rq1 store1 hrec hok
    (fun a ha => by cases ha) hpre.regs hpre.lab hpre.apart hpre.there hpre.args
  refine ⟨hnone, fun r hr => ?_⟩
  have := hrun w.st w.trace
  rw [List.reverse_nil, List.nil_append] at this
  rw [← this]; exact hr

/-- **(SOFT-EMIT), open => closed, without `RecordLaw`**: `soft_done` from the invariant, `RecPre`, `CallOK`
at every hybrid state. -/
theorem soft_done_rec {need : Bell → Option NeedOrd} (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req)
    (hok : StOK s) (hpre : RecPre s t (rq ++ w.frames)) (hH : DoneOK mine need w s t rq)
    (hCl : Closes w s rq (mine := mine) = true) (hB : OracleTrace w.O) :
    ∀ r, RunS (gul := gul) w s t rq = some r → ∃ r', Run (gul := gul) (mine := mine) w s t rq = some r' ∧ blur (some r) = blur (some r') :=
  soft_done (gul := gul) w s t rq (recordLaw_of w hok hpre) hH hCl hB

end Formalization.SkaModel.RunSpec

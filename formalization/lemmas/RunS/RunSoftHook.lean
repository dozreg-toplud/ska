import lemmas.RunS.RunSoftSubj

/-! # The hooks of a state, for the fold of `+soft-done` over the calls

Track RN1, item B (Fable 5.2, twenty-sixth run, 2026-12-17).

The law of `+soft-emit` for one call takes facts about the hooks at the blocks of the OTHER calls (`X`, `X'`).
In the fold both are the hooks of a state (`softX`).  This file proves those facts from `softX`:

1. `pend_lt`: the needs of the requests taken at a soft label are needs of the requests (`hrqN`).
2. `softX_keep`: the hooks of a `StOK` state write no register from `re-gen` up (`Hook.Keep`): `softFill` writes
   registers of the needs of the requests, `softJump` of a call of kind 0 writes `pro`, and all of these are
   below `re-gen` (`SoftInv.req`, `SoftInv.regs`, `hrqN`).

Still to prove here for the fold: `Hook.RespD (FailD ..)` of two states with the same call at a block (the
`AgreeD` form of `softX_resp` of `RunPrep.lean`), under (SRC-LIVE) and (NED-LIVE). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- The needs of the requests taken at the soft labels of a call are needs of requests. -/
theorem pend_lt {N : Nat} {s : GenSf TM} {rq : List Req} (hrqN : ∀ q ∈ rq, ∀ y ∈ flattenNeed q.sur.ned, y < N)
    (o : Nat) : ∀ ts, pend s rq o = some ts → ∀ t ∈ ts, ∀ r ∈ flattenNeed t.ned, r < N := by
  intro ts h t ht r hr
  obtain ⟨q, hq, _, _, _, e⟩ := pend_regsB h t ht
  rw [e] at hr
  exact hrqN q hq r hr

/-- **The hooks of a state write no register from `re-gen` up.** -/
theorem softX_keep {s : GenSf TM} (hok : StOK s) (O : Oracle σ) (scry : Noun) {rq : List Req}
    (hrqN : ∀ q ∈ rq, ∀ y ∈ flattenNeed q.sur.ned, y < s.g.re) (x y : Nat) (hy : s.g.re ≤ y) :
    (softX O scry s rq).Keep y x := by
  constructor
  · intro a a' h
    cases he : HoonMap.get s.soft x with
    | none =>
      have h' : (some (some a) : Option (Option Regs)) = some (some a') := by simpa only [softX, he] using h
      cases h'
      rfl
    | some e =>
      have h' : softFill s rq x e a = some (some a') := by simpa only [softX, he] using h
      unfold softFill at h'
      cases ht : takenAt s rq x e a with
      | none => rw [ht] at h'; cases h'
      | some ts =>
        rw [ht] at h'
        simp only [Option.map_some] at h'
        cases hc : cutAll e.sur e.b.less ts with
        | none => rw [hc] at h'; cases h'
        | some c =>
          rw [hc] at h'
          cases h'
          have hreq : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, r < s.g.re :=
            fun q hq => (hok.soft.req x e he q hq).2
          refine ((fillOwn_above _ a (fun z hz => ?_)).trans (fillTries_above _ _ (fun t htt r hr => ?_))) y hy
          · obtain ⟨tk, htk, hr'⟩ := cutAll_own_regs hc z hz
            exact takenAt_regs hreq (pend_lt hrqN x) ht tk htk _ hr'
          · obtain ⟨tk, htk, hr'⟩ := cutAll_regs hc t htt r hr
            exact takenAt_regs hreq (pend_lt hrqN x) ht tk htk r hr'
  · intro st a tr st2 a2 tr2 j2 h
    cases he : HoonMap.get s.soft x with
    | none =>
      have h' : (some Option.none : Option (Option (BOut σ))) = some (some (.inr (st2, a2, tr2, j2))) := by
        simpa only [softX, he] using h
      cases h'
    | some e =>
      have h' : softJump O scry s rq x e st a tr = some (some (.inr (st2, a2, tr2, j2))) := by
        simpa only [softX, he] using h
      unfold softJump at h'
      cases ht : takenAt s rq x e a with
      | none => rw [ht] at h'; cases h'
      | some ts =>
        rw [ht] at h'
        simp only [Option.bind_some] at h'
        cases hc : cutAll e.sur e.b.less ts with
        | none => rw [hc] at h'; cases h'
        | some c =>
          rw [hc] at h'
          simp only [Option.bind_some] at h'
          split at h'
          · cases h'
          · cases hS : subjectOf ((c.tries.filter tryFails).map fun t => (t.1, t.2.1)) a e.ned 1 e.b.less with
            | none => rw [hS] at h'; cases h'
            | some S =>
              rw [hS] at h'
              simp only [Option.bind_some] at h'
              by_cases hk1 : e.kin = 1
              · rw [if_pos hk1] at h'
                cases hO : O.call st e.b true [S] tr scry with
                | none => rw [hO] at h'; cases h'
                | some r => rw [hO] at h'; cases h'
              · rw [if_neg hk1] at h'
                by_cases hk0 : e.kin = 0
                · rw [if_pos hk0] at h'
                  cases hO : O.call st e.b true [S] tr scry with
                  | none => rw [hO] at h'; cases h'
                  | some r =>
                    rw [hO] at h'
                    simp only [Option.bind_some] at h'
                    have hpro : e.pro < s.g.re := (hok.soft.regs x e he).2 hk0
                    cases hr1 : r.1 with
                    | zero p =>
                      rw [hr1] at h'
                      simp only [afterCall, Option.map_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq]
                        at h'
                      rw [← h'.2.1]
                      show HoonMap.get (HoonMap.put a e.pro (some p)) y = _
                      rw [HoonMap.get_put, if_neg (by omega)]
                    | one b =>
                      rw [hr1] at h'
                      simp [afterCall] at h'
                    | two t =>
                      rw [hr1] at h'
                      simp [afterCall] at h'
                · rw [if_neg hk0] at h'
                  by_cases hk2 : e.kin = 2
                  · rw [if_pos hk2] at h'
                    simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h'
                    rw [← h'.2.1]
                  · rw [if_neg hk2] at h'; cases h'

end Formalization.SkaModel.RunSpec

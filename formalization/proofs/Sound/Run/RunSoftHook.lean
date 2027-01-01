import proofs.Sound.Run.RunSoftSubj

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The hooks of a state, for the fold of `+soft-done` over the calls

The law of `+soft-emit` for one call takes facts about the hooks at the blocks of the OTHER calls (`X`, `X'`).
In the fold both are the hooks of a state (`softX`).  This file proves those facts from `softX`:

1. `pend_lt`: the needs of the requests taken at a soft label are needs of the requests (`hrqN`).
2. `softX_keep`: the hooks of a `StOK` state write no register from `re-gen` up (`Hook.Keep`): `softFill` writes
   registers of the needs of the requests, `softJump` of a call of kind 0 writes the registers `pros` of the product,
   and all of these are below `re-gen` (`SoftInv.req`, `SoftInv.pros`, `hrqN`).

3. `softX_respD`: the hooks of two states with the same call at a block respect stores that agree on a set `D`
   (`Hook.RespD`, the `AgreeD` form of `softX_resp` of `RunPrep.lean`), when the sources of the recorded requests, the
   registers of the callee's need and `pros` are in `D`.  For `D = FailD ..` of ANOTHER call these are (SRC-LIVE),
   (NED-LIVE) and (PRO-LIVE). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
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
          · cases hS : subjectOf ((c.tries.filter tryFails).map fun t => (t.1, t.2.1)) a e.ned 1 (softKno e) with
            | none => rw [hS] at h'; cases h'
            | some S =>
              rw [hS] at h'
              simp only [Option.bind_some] at h'
              by_cases hk1 : e.kin = 1
              · rw [ite_eq_left hk1] at h'
                cases hO : O.call st e.b true [S] tr scry with
                | none => rw [hO] at h'; cases h'
                | some r => rw [hO] at h'; cases h'
              · rw [ite_eq_right hk1] at h'
                by_cases hk0 : e.kin = 0
                · rw [ite_eq_left hk0] at h'
                  cases hO : O.call st e.b true [S] tr scry with
                  | none => rw [hO] at h'; cases h'
                  | some r =>
                    rw [hO] at h'
                    simp only [Option.bind_some] at h'
                    have hy' : y ∉ e.pros := fun hm => by
                      have := (hok.soft.pros x e he hk0).1 y hm
                      omega
                    cases ha : afterParts r.2 a tr e.pros e.ret r.1 with
                    | none => rw [ha] at h'; cases h'
                    | some z =>
                      obtain ⟨t, b, tr1, st1⟩ := z
                      rw [ha] at h'
                      simp only [Option.map_some, Option.some.injEq] at h'
                      split at h'
                      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
                        rw [← h'.2.1]
                        exact afterParts_get ha y hy'
                      · cases h'
                · rw [ite_eq_right hk0] at h'
                  by_cases hk2 : e.kin = 2
                  · rw [ite_eq_left hk2] at h'
                    simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h'
                    rw [← h'.2.1]
                  · rw [ite_eq_right hk2] at h'; cases h'

/-! ## 3. The hooks of two states on stores that agree on a set -/

/-- The parts of a product stored in registers of `D`, on two stores that agree on `D`. -/
theorem storeParts_agreeD {D : Nat → Prop} : ∀ (pros : List Nat) (vs : List Noun) (m m' : Regs), AgreeD D m m' →
    (∀ r ∈ pros, D r) →
    AgreeD D (storeParts pros vs m) (storeParts pros vs m') ∧ AboveD D m (storeParts pros vs m) ∧
      AboveD D m' (storeParts pros vs m')
  | [], _, _, _, h, _ => ⟨h, AboveD.refl _ _, AboveD.refl _ _⟩
  | _ :: _, [], _, _, h, _ => ⟨h, AboveD.refl _ _, AboveD.refl _ _⟩
  | p :: ps, v :: vs, m, m', h, hp => by
    have ih := storeParts_agreeD ps vs (store p v m) (store p v m') (h.put p (some v))
      (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    have hp0 : D p := hp p List.mem_cons_self
    exact ⟨ih.1, (AboveD.put D m p (some v) hp0).trans ih.2.1, (AboveD.put D m' p (some v) hp0).trans ih.2.2⟩

/-- `afterParts` on two stores that agree on `D`, the registers of the product in `D`. -/
theorem afterParts_agreeD {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (st : σ) (tr : Trace) {pros : List Nat}
    (ret : Rets) (hd : ∀ r ∈ pros, D r) (ton : Tone) :
    PRelD D m m' (afterParts st m tr pros ret ton) (afterParts st m' tr pros ret ton) := by
  cases ton with
  | zero p =>
    simp only [afterParts]
    cases ret.parts p with
    | none => exact PRelD.same h _ _ _
    | some vs =>
      obtain ⟨a, b, c⟩ := storeParts_agreeD pros vs m m' h hd
      exact ⟨rfl, rfl, rfl, a, b, c⟩
  | one b => exact PRelD.same h _ _ _
  | two t => exact PRelD.same h _ _ _

theorem fillOwn_agreeD {D : Nat → Prop} : ∀ (own : List (Nat × Noun)) (m m' : Regs), AgreeD D m m' →
    AgreeD D (fillOwn own m) (fillOwn own m')
  | [], _, _, h => h
  | a :: own, m, m', h => by
    show AgreeD D (fillOwn own (HoonMap.put m a.1 (some a.2))) (fillOwn own (HoonMap.put m' a.1 (some a.2)))
    exact fillOwn_agreeD own _ _ (h.put _ _)

theorem fillTries_agreeD {D : Nat → Prop} (T : List (Nat × Noun × Need)) (m m' : Regs) (h : AgreeD D m m') :
    AgreeD D (fillTries T m) (fillTries T m') :=
  fun x hx => fillTries_rel T m' m x (Or.inr (h x hx))

theorem subjectOf_agreeD {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (tom : List (Nat × Noun)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock), (∀ r ∈ flattenNeed ned, D r) →
      subjectOf tom m' ned axe k = subjectOf tom m ned axe k
  | Need.none, axe, k, _ => by unfold subjectOf; rfl
  | Need.lax _ _ _ _, axe, k, _ => by unfold subjectOf; rfl
  | Need.this r, axe, k, hr => by
    unfold subjectOf
    dsimp only
    rw [read_agreeD h (hr r (by simp [flattenNeed]))]
  | Need.both r _ _, axe, k, hr => by
    unfold subjectOf
    dsimp only
    rw [read_agreeD h (hr r (by simp [flattenNeed]))]
  | Need.pair hh tt, axe, k, hr => by
    unfold subjectOf
    dsimp only
    rw [subjectOf_agreeD h tom hh _ _ (fun r hx => hr r (by simp [flattenNeed, hx])),
      subjectOf_agreeD h tom tt _ _ (fun r hx => hr r (by simp [flattenNeed, hx]))]

theorem takenAt_agreeD {D : Nat → Prop} {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e : SoftCall}
    (hu : ∀ x ∈ e.req, unproxy s'.g.cond x.1 = unproxy s.g.cond x.1) (hp : pend s' rq' o = pend s rq o)
    (hsrc : ∀ x ∈ e.req, D (unproxy s.g.cond x.1)) {a a' : Regs} (hA : AgreeD D a a') :
    takenAt s' rq' o e a' = takenAt s rq o e a := by
  rw [takenAt_eq, takenAt_eq, hp]
  congr 1
  refine mapM_congr_mem (fun x hx => ?_)
  unfold takeRec
  rw [hu x (List.mem_reverse.1 hx), read_agreeD hA (hsrc x (List.mem_reverse.1 hx))]

/-- **The hooks of two states respect stores that agree on `D`** at the block of the bond of a soft call that
both have, when the hooks read the same and every register that they read, and every register of `pros`, is in `D`. -/
theorem softX_respD {D : Nat → Prop} (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some e)
    (hu : ∀ x ∈ e.req, unproxy s'.g.cond x.1 = unproxy s.g.cond x.1) (hp : pend s' rq' o = pend s rq o)
    (hsrc : ∀ x ∈ e.req, D (unproxy s.g.cond x.1))
    (hned : ∀ r ∈ flattenNeed e.ned, D r) (hpro : e.kin = 0 → ∀ r ∈ e.pros, D r)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.RespD D J (softX O scry s rq) (softX O scry s' rq') o := by
  constructor
  · intro a a' hA
    simp only [softX, he, he', softFill]
    rw [takenAt_agreeD hu hp hsrc hA]
    cases ht : takenAt s rq o e a with
    | none => trivial
    | some ts =>
      simp only [Option.map_some]
      cases hc : cutAll e.sur e.b.less ts with
      | none => trivial
      | some c =>
        simp only [Option.map_some]
        exact fillTries_agreeD _ _ _ (fillOwn_agreeD _ _ _ hA)
  · intro st tr a a' hA
    simp only [softX, he, he', softJump]
    rw [takenAt_agreeD hu hp hsrc hA]
    cases ht : takenAt s rq o e a with
    | none => trivial
    | some ts =>
      simp only [Option.bind_some]
      cases hc : cutAll e.sur e.b.less ts with
      | none => trivial
      | some c =>
        simp only [Option.bind_some]
        split
        · trivial
        · rw [subjectOf_agreeD hA _ e.ned 1 (softKno e) hned]
          cases hS : subjectOf ((c.tries.filter tryFails).map fun t => (t.1, t.2.1)) a e.ned 1 (softKno e) with
          | none => trivial
          | some S =>
            simp only [Option.bind_some]
            by_cases hk1 : e.kin = 1
            · simp only [ite_eq_left hk1]
              cases O.call st e.b true [S] tr scry with
              | none => trivial
              | some r => exact rfl
            · simp only [ite_eq_right hk1]
              by_cases hk0 : e.kin = 0
              · simp only [ite_eq_left hk0]
                cases O.call st e.b true [S] tr scry with
                | none => trivial
                | some r =>
                  simp only [Option.bind_some]
                  rcases (afterParts_agreeD hA r.2 tr e.ret (hpro hk0) r.1).cases with
                    ⟨g1, g2⟩ | ⟨t, b, b', tr1, st1, g1, g2, hB, _, _⟩
                  · rw [g1, g2]; trivial
                  · rw [g1, g2]
                    simp only [Option.map_some]
                    cases t with
                    | zero v => exact ⟨rfl, rfl, rfl, hB, hJ hk1⟩
                    | one v => exact rfl
                    | two v => exact rfl
              · simp only [ite_eq_right hk0]
                by_cases hk2 : e.kin = 2
                · simp only [ite_eq_left hk2]
                  exact ⟨rfl, rfl, rfl, hA, hJ hk1⟩
                · simp only [ite_eq_right hk2]; trivial

end Formalization.SkaModel.RunSpec

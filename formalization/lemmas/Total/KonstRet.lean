import lemmas.Total.ShapeRun
import lemmas.Fin.FinEnvDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+mean-konst` returns on a bell of the code table (track RN1, the fifth Hoon round, 2026-12-22)

Since the round of 2026-12-22 `+mean-konst` (Hoon 4603) takes the bell alone and runs `+eval-finalized` on it
(`Drv.konstOf`, `PokeF.meanKonstF`).  `+run-shape` and `+run` call it at every `%mean`, so the return of a sweep
compile asks that it returns on the bell of every `%mean` of the nomm.

* `efGo_retI`: the trap `nomm-loop` of `+eval-finalized` returns on a nomm with no `%10` at axis `0` whose DIRECT
  callees have flags.  (The text of `efGo_ret` of `SccLoopRet.lean`, which asks flags of the bells of the
  `%mean`s too and comes after `DrvStatic.lean` in the import order; the trap reads the flag of a `%2` only.)
* **`konstOf_ret`**: `Drv.konstOf T b` returns on a bell of the code table, from three clauses of `TabOK`
  ((T-A10), (T-CLOSED), (T-FLAG)), given as hypotheses because `TabOK` is stated in `DrvStatic.lean`, which
  imports this file.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeF Formalization.SkaModel.RunSpec

/-- **`+eval-finalized`'s trap returns** on a nomm with no `%10` at axis `0` whose direct callees have flags. -/
theorem efGo_retI (ft : FlagTab) :
    ∀ (n : Nomm) (s : Sock), Axis10 n → (∀ c ∈ infoB n, ∃ p, ft c = some p) → ∃ r, efGo ft s n = some r := by
  intro n
  induction n with
  | cons p q ihp ihq =>
    intro s hn hi
    obtain ⟨rp, hp⟩ := ihp s hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hp, hq]
  | n0 p =>
    intro s _ _
    by_cases h : p = 0
    · simp [efGo, h]
    · have ht : ∃ t, So.pull s p = some t := by
        unfold So.pull
        cases s <;> simp [h]
      obtain ⟨t, ht⟩ := ht
      simp [efGo, h, ht, haveO]
  | n1 p => intro s _ _; exact ⟨_, rfl⟩
  | n2 p q info ihp ihq =>
    intro s hn hi
    cases info with
    | none =>
      obtain ⟨⟨s1, p1, p2⟩, hp⟩ := ihp s hn.1 (fun c hc => hi c (by simp [infoB, hc]))
      obtain ⟨⟨s2, q1, q2⟩, hq⟩ := ihq s hn.2 (fun c hc => hi c (by simp [infoB, hc]))
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [efGo, hp, hq, andS]
    | some i =>
      obtain ⟨b, k⟩ := i
      obtain ⟨⟨s1, p1, p2⟩, hp⟩ := ihp s hn.1 (fun c hc => hi c (by simp [infoB, hc]))
      obtain ⟨⟨s2, q1, q2⟩, hq⟩ := ihq s hn.2 (fun c hc => hi c (by simp [infoB, hc]))
      obtain ⟨⟨x1, x2⟩, hx⟩ := hi b (by simp [infoB])
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> cases x1 <;> cases x2 <;> simp [efGo, hp, hq, andS, hx]
  | n3 p ihp =>
    intro s hn hi
    obtain ⟨rp, hp⟩ := ihp s hn (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hp]
  | n4 p _ => intro s _ _; exact ⟨_, rfl⟩
  | n5 p q ihp ihq =>
    intro s hn hi
    obtain ⟨⟨s1, p1, p2⟩, hp⟩ := ihp s hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨⟨s2, q1, q2⟩, hq⟩ := ihq s hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [efGo, hp, hq, andS]
  | n6 p q r _ ihq ihr =>
    intro s hn hi
    obtain ⟨rq, hq⟩ := ihq s hn.2.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rr, hr⟩ := ihr s hn.2.2 (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hq, hr]
  | n7 p q ihp ihq =>
    intro s hn hi
    obtain ⟨rp, hp⟩ := ihp s hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq rp.1 hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hp, hq]
  | n10 a v q ihv ihq =>
    intro s hn hi
    obtain ⟨rv, hv⟩ := ihv s hn.2.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hn.2.2 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨d, hd⟩ := darn_ret rq.1 rv.1 hn.1
    simp [efGo, hv, hq, haveO, hn.1, hd]
  | n11s tag q body ihq =>
    intro s hn hi
    obtain ⟨rq, hq⟩ := ihq s hn (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hq]
  | n11d tag hh q body ihh ihq =>
    intro s hn hi
    obtain ⟨rh, hh'⟩ := ihh s hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hh', hq]
  | n12 p q _ _ => intro s _ _; exact ⟨_, rfl⟩
  | mean p b q body k ihp ihq =>
    intro s hn hi
    obtain ⟨rp, hp⟩ := ihp s hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hp, hq]

/-- **`+mean-konst` returns on a bell of the code table**: from (T-A10), (T-CLOSED) and (T-FLAG) of the table. -/
theorem konstOf_ret {T : Drv.Tab} (ha : ∀ b m, T.code b = some m → Axis10 m)
    (hc : ∀ b m, T.code b = some m → ∀ k, k ∈ infoB m → ∃ m', T.code k = some m')
    (hf : ∀ b m, T.code b = some m → ∃ pu, T.flag b = some pu) {b : Bell} {m : Nomm} (hm : T.code b = some m) :
    ∃ r, Drv.konstOf T b = some r := by
  obtain ⟨r, hr⟩ := efGo_retI (fun c => (T.flag c).map fun p => (p, false)) m b.less (ha b m hm) (fun c hcm => by
    obtain ⟨m', hm'⟩ := hc b m hm c hcm
    obtain ⟨pu, hpu⟩ := hf c m' hm'
    exact ⟨(pu, false), by simp [hpu]⟩)
  exact ⟨if r.2.1 then known r.1 else Option.none, by simp [Drv.konstOf, meanKonstF, hm, hr]⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.konstOf_ret

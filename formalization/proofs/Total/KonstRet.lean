import proofs.Total.ShapeRun
import proofs.Sound.Compile.FinEnvDef
import proofs.Sound.Analysis.WellFormedFacts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+mean-konst` returns on a bell of the code table

`+mean-konst` takes the bell alone and runs `+eval-finalized` on it (`Drv.konstOf`, `PokeF.meanKonstF`).
`+run-shape` and `+run` call it at every `%mean`, so the return of a sweep compile asks that it returns on the bell of
every `%mean` of the nomm.

* `efGo_wf`: the sock that the trap `nomm-loop` of `+eval-finalized` returns is well formed when the sock of the
  subject is (`WellFormed`: no part is a cell cape over atom data).
* `efGo_retI`: the trap returns on a WELL-FORMED subject sock and a nomm with no `%10` at axis `0` whose DIRECT
  callees have flags.  (The text of `efGo_ret` of `SccLoopRet.lean`, which asks flags of the bells of the
  `%mean`s too and comes after `DrvStatic.lean` in the import order; the trap reads the flag of a `%2` only.)
  The trap passes the join of a `%6` and the edit of a `%10` through `+fold-dark`, which crashes on a cell cape
  over atom data.  Example: on the sock `[[& |] 5]` the nomm `[%6 [%0 1] [%0 1] [%0 1]]` joins the sock with
  itself and `+fold-dark` of it crashes; so the premise on the sock cannot be left out.
* **`konstOf_ret`**: `Drv.konstOf T b` returns on a bell of the code table with a well-formed sock, from three
  clauses of `TabOK` ((T-A10), (T-CLOSED), (T-FLAG)), given as hypotheses because `TabOK` is stated in
  `DrvStatic.lean`, which imports this file; the sock of the bell is the clause (T-WF) there.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeF Formalization.SkaModel.RunSpec

/-- **The sock that `+eval-finalized`'s trap returns is well formed** when the sock of the subject is: every case
builds it by an operation that keeps well-formedness (the folding cons, `+pull:so`, `+purr:so` and `+darn:so`
behind `+fold-dark`). -/
theorem efGo_wf (ft : FlagTab) :
    ∀ (n : Nomm) (s : Sock) (r : Sock × Bool × Bool), WellFormed s → efGo ft s n = some r → WellFormed r.1 := by
  intro n
  induction n with
  | cons p q ihp ihq =>
    intro s r hs h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rp, hp, rq, hq, rfl⟩ := h
    exact wf_knitFold (ihp s rp hs hp) (ihq s rq hs hq)
  | n0 p =>
    intro s r hs h
    simp only [efGo] at h
    split at h
    · cases h; exact wf_void
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, x, -, rfl⟩ := h
      exact wf_pull hs ht
  | n1 p => intro s r _ h; cases h; exact wf_yes _
  | n2 p q info _ _ =>
    intro s r _ h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pu, -, to, -, rfl⟩ := h
    exact wf_dunno
  | n3 p _ =>
    intro s r _ h
    simp only [efGo, Option.map_eq_some_iff] at h
    obtain ⟨x, -, rfl⟩ := h
    exact wf_dunno
  | n4 p _ => intro s r _ h; cases h; exact wf_dunno
  | n5 p q _ _ =>
    intro s r _ h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pu, -, to, -, rfl⟩ := h
    exact wf_dunno
  | n6 p q r' _ ihq ihr =>
    intro s r hs h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, n, hn, t, ht, rfl⟩ := h
    exact wf_foldDark (wf_purr (ihq s y hs hy) (ihr s n hs hn)) ht
  | n7 p q ihp ihq =>
    intro s r hs h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rp, hp, rq, hq, rfl⟩ := h
    exact ihq rp.1 rq (ihp s rp hs hp) hq
  | n10 a v q ihv ihq =>
    intro s r hs h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨don, hd, rec, hr, got, -, t, ⟨d, hdn, hfd⟩, rfl⟩ := h
    exact wf_foldDark (wf_darn (ihq s rec hs hr) (ihv s don hs hd) hdn) hfd
  | n11s tag q body ihq =>
    intro s r hs h
    simp only [efGo, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ihq s x hs hx
  | n11d tag hh q body _ ihq =>
    intro s r hs h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨tok, -, fol, hf, rfl⟩ := h
    exact ihq s fol hs hf
  | n12 p q _ _ => intro s r _ h; cases h; exact wf_dunno
  | mean p b q body k _ ihq =>
    intro s r hs h
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨tok, -, fol, hf, rfl⟩ := h
    exact ihq s fol hs hf

/-- **`+eval-finalized`'s trap returns** on a well-formed subject sock and a nomm with no `%10` at axis `0` whose
direct callees have flags. -/
theorem efGo_retI (ft : FlagTab) :
    ∀ (n : Nomm) (s : Sock), WellFormed s → Axis10 n → (∀ c ∈ infoB n, ∃ p, ft c = some p) →
      ∃ r, efGo ft s n = some r := by
  intro n
  induction n with
  | cons p q ihp ihq =>
    intro s hs hn hi
    obtain ⟨rp, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hp, hq]
  | n0 p =>
    intro s _ _ _
    by_cases h : p = 0
    · simp [efGo, h]
    · have ht : ∃ t, So.pull s p = some t := by
        unfold So.pull
        cases s <;> simp [h]
      obtain ⟨t, ht⟩ := ht
      simp [efGo, h, ht, haveO]
  | n1 p => intro s _ _ _; exact ⟨_, rfl⟩
  | n2 p q info ihp ihq =>
    intro s hs hn hi
    cases info with
    | none =>
      obtain ⟨⟨s1, p1, p2⟩, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [infoB, hc]))
      obtain ⟨⟨s2, q1, q2⟩, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [infoB, hc]))
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [efGo, hp, hq, andS]
    | some i =>
      obtain ⟨b, k, a⟩ := i
      obtain ⟨⟨s1, p1, p2⟩, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [infoB, hc]))
      obtain ⟨⟨s2, q1, q2⟩, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [infoB, hc]))
      obtain ⟨⟨x1, x2⟩, hx⟩ := hi b (by simp [infoB])
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> cases x1 <;> cases x2 <;> simp [efGo, hp, hq, andS, hx]
  | n3 p ihp =>
    intro s hs hn hi
    obtain ⟨rp, hp⟩ := ihp s hs hn (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hp]
  | n4 p _ => intro s _ _ _; exact ⟨_, rfl⟩
  | n5 p q ihp ihq =>
    intro s hs hn hi
    obtain ⟨⟨s1, p1, p2⟩, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨⟨s2, q1, q2⟩, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [efGo, hp, hq, andS]
  | n6 p q r _ ihq ihr =>
    intro s hs hn hi
    obtain ⟨rq, hq⟩ := ihq s hs hn.2.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rr, hr⟩ := ihr s hs hn.2.2 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨t, ht⟩ := foldDark_some (wf_purr (efGo_wf ft q s rq hs hq) (efGo_wf ft r s rr hs hr))
    simp [efGo, hq, hr, ht]
  | n7 p q ihp ihq =>
    intro s hs hn hi
    obtain ⟨rp, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq rp.1 (efGo_wf ft p s rp hs hp) hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hp, hq]
  | n10 a v q ihv ihq =>
    intro s hs hn hi
    obtain ⟨rv, hv⟩ := ihv s hs hn.2.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hs hn.2.2 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨d, hd⟩ := darn_ret rq.1 rv.1 hn.1
    obtain ⟨t, ht⟩ := foldDark_some (wf_darn (efGo_wf ft q s rq hs hq) (efGo_wf ft v s rv hs hv) hd)
    simp [efGo, hv, hq, haveO, hn.1, hd, ht]
  | n11s tag q body ihq =>
    intro s hs hn hi
    obtain ⟨rq, hq⟩ := ihq s hs hn (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hq]
  | n11d tag hh q body ihh ihq =>
    intro s hs hn hi
    obtain ⟨rh, hh'⟩ := ihh s hs hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hh', hq]
  | n12 p q _ _ => intro s _ _ _; exact ⟨_, rfl⟩
  | mean p b q body k ihp ihq =>
    intro s hs hn hi
    obtain ⟨rp, hp⟩ := ihp s hs hn.1 (fun c hc => hi c (by simp [infoB, hc]))
    obtain ⟨rq, hq⟩ := ihq s hs hn.2 (fun c hc => hi c (by simp [infoB, hc]))
    simp [efGo, hp, hq]

/-- **`+mean-konst` returns on a bell of the code table** whose sock is well formed: from (T-A10), (T-CLOSED) and
(T-FLAG) of the table. -/
theorem konstOf_ret {T : Drv.Tab} (ha : ∀ b m, T.code b = some m → Axis10 m)
    (hc : ∀ b m, T.code b = some m → ∀ k, k ∈ infoB m → ∃ m', T.code k = some m')
    (hf : ∀ b m, T.code b = some m → ∃ pu, T.flag b = some pu) {b : Bell} {m : Nomm} (hm : T.code b = some m)
    (hw : WellFormed b.less) : ∃ r, Drv.konstOf T b = some r := by
  obtain ⟨r, hr⟩ := efGo_retI (fun c => (T.flag c).map fun p => (p, false)) m b.less hw (ha b m hm) (fun c hcm => by
    obtain ⟨m', hm'⟩ := hc b m hm c hcm
    obtain ⟨pu, hpu⟩ := hf c m' hm'
    exact ⟨(pu, false), by simp [hpu]⟩)
  exact ⟨if r.2.1 then known r.1 else Option.none, by simp [Drv.konstOf, meanKonstF, hm, hr]⟩

end Formalization.SkaModel.Total

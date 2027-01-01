import proofs.Sound.Compile.FinShapeLoop
import proofs.Total.KeptIdem

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (ENV-CONG) of `+run-shape`, and (NEED-FIX) on the sweep side

* **(ENV-CONG)** `runShape_cong`, `sweepRes_cong`: `+run-shape` reads its environment only at the callees of
  the nomm.  Two environments with one `pure`, one code table, one `rets` and one `mine`, whose `need`, `sure` and
  `jet` agree at the
  bells that the nomm calls directly (`callsOf`: the bells of its `%2` with a known callee and of its `%mean`),
  give the same walk, hence the same `sweepRes`.

* **(NEED-FIX) on the sweep side** `sweep_fixed`: when the sweep loop ends in the state `x`, the `%must` sweep compile
  of every member IN THE ENVIRONMENT OF THE FINAL PASS (the state `x`, an empty `top`) returns, and what `member`
  stores for its shape is the shape that `map-local` holds for the member already: the kept collapse of the two
  under the lore of the bell (`msgOrdKept r.shape np ⟨cape, hel⟩ = some kp`) and then `+held-out` under `fre`
  (`heldOut kp fre = some np`).  From (LOOP-FIX) (`sweepLoop_fixed_env`, `sweepLoop_top`), (ENV-CONG) and (K-IDEM)
  of `proofs/Total/KeptIdem.lean`, which needs the invariant of `map-local` (`Total.MlFree`).  The premise `hcov` is
  `CallsCover` of `proofs/Total` read on the inlined nomm: a callee of the member's nomm that lies in the SCC is in
  `T.calls` of the member.

The same for the final compile of `+run` (`memberRes`) is (SHAPE-SIM), `simAt` of `FinShapeSim.lean`.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- The bells that `+run-shape` reads the environment at: the callees of the direct calls and of the `%mean`s. -/
def callsOf : Nomm → List Bell
  | Nomm.cons p q => callsOf p ++ callsOf q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q Option.none => callsOf p ++ callsOf q
  | Nomm.n2 p q (some (b, _)) => b :: (callsOf p ++ callsOf q)
  | Nomm.n3 p => callsOf p
  | Nomm.n4 p => callsOf p
  | Nomm.n5 p q => callsOf p ++ callsOf q
  | Nomm.n6 p q r => callsOf p ++ (callsOf q ++ callsOf r)
  | Nomm.n7 p q => callsOf p ++ callsOf q
  | Nomm.n10 _ v q => callsOf v ++ callsOf q
  | Nomm.n11s _ q _ => callsOf q
  | Nomm.n11d _ h q _ => callsOf h ++ callsOf q
  | Nomm.n12 p q => callsOf p ++ callsOf q
  | Nomm.mean p b q _ _ => b :: (callsOf p ++ callsOf q)

section Cong

variable {S : Type} [HoonSet S]
variable (n n' : Bell → Option NeedOrd) (s s' : Bell → NeedOrd) (j j' : Bell → Bool)
variable (pu : Bell → Option Bool) (cd : Bell → Option Nomm) (kn : Bell → Option Bool)
variable (rt : Bell → Option Rets) (mi : Rets)

/-- The two environments read the same at a bell. -/
def Same (b : Bell) : Prop := n b = n' b ∧ s b = s' b ∧ j b = j' b

/-- **(ENV-CONG) of `+run-shape`.** -/
theorem runShape_cong : ∀ (nm : Nomm), (∀ b ∈ callsOf nm, Same n n' s s' j j' b) →
    runShape (S := S) ⟨n, s, j, pu, cd, kn, rt, mi⟩ nm = runShape ⟨n', s', j', pu, cd, kn, rt, mi⟩ nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    cases goal <;> (conv => lhs; rw [runShape]) <;> (conv => rhs; rw [runShape]) <;> simp only [hp, hq] <;> rfl
  | n0 ax =>
    intro h
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
  | n1 k =>
    intro h
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
  | n2 p q info ihp ihq =>
    intro h
    funext goal
    cases info with
    | none =>
      have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
      have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq]
      rfl
    | some bk =>
      obtain ⟨b, k, ka⟩ := bk
      have hp := ihp fun c hc =>
        h c (by simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc))
      have hq := ihq fun c hc =>
        h c (by simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      obtain ⟨hn, hs, hj⟩ := h b (by simp only [callsOf]; exact List.mem_cons_self)
      conv => lhs; rw [runShape.eq_def]
      conv => rhs; rw [runShape.eq_def]
      dsimp only
      simp only [hp, hq, hn, hs, hj]
      rfl
  | n3 p ihp =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact hb)
    funext goal
    cases goal with
    | next l =>
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp]
    | done =>
      rw [runShape, runShape]
      all_goals first | (intro l e; cases e) | (simp only [hp])
    | pick =>
      rw [runShape, runShape]
      all_goals first | (intro l e; cases e) | (simp only [hp])
  | n4 p ihp =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp]
  | n5 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
    rfl
  | n6 p q r ihp ihq ihr =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb =>
      h b (by simp only [callsOf]; exact List.mem_append_right _ (List.mem_append_left _ hb))
    have hr := ihr fun b hb =>
      h b (by simp only [callsOf]; exact List.mem_append_right _ (List.mem_append_right _ hb))
    funext goal
    cases goal with
    | next l =>
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq, hr]
    | done =>
      rw [runShape, runShape]
      all_goals first | (intro l e; cases e) | (simp only [hp, hq, hr])
    | pick =>
      rw [runShape, runShape]
      all_goals first | (intro l e; cases e) | (simp only [hp, hq, hr])
  | n7 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro h
    have hv := ihv fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hv, hq]
    rfl
  | n11s tag q body ihq =>
    intro h
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hq]
    rfl
  | n11d tag hh q body ihh ihq =>
    intro h
    have hh' := ihh fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hh', hq]
    rfl
  | n12 p q ihp ihq =>
    intro h
    have hp := ihp fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := ihq fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
    rfl
  | mean p b q body k ihp ihq =>
    intro h
    have hp := ihp fun c hc =>
      h c (by simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc))
    have hq := ihq fun c hc =>
      h c (by simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc))
    obtain ⟨hn, -, -⟩ := h b (by simp only [callsOf]; exact List.mem_cons_self)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq, hn]
    rfl

end Cong

/-- **(ENV-CONG) of a sweep compile.** -/
theorem sweepRes_cong {n n' : Bell → Option NeedOrd} {s s' : Bell → NeedOrd} {j j' : Bell → Bool}
    {pu : Bell → Option Bool} {cd : Bell → Option Nomm} {kn : Bell → Option Bool} {rt : Bell → Option Rets}
    {mi : Rets} {nm : Nomm} (h : ∀ b ∈ callsOf nm, Same n n' s s' j j' b) (must : Bool) (less : Sock) :
    sweepRes ⟨n, s, j, pu, cd, kn, rt, mi⟩ must nm less hel fre =
      sweepRes ⟨n', s', j', pu, cd, kn, rt, mi⟩ must nm less hel fre := by
  unfold sweepRes
  rw [runShape_cong n n' s s' j j' pu cd kn rt mi nm h]

/-- (ENV-CONG) on the environments of the driver: two states with one `rets.cache` (the sweeps write
`sure.cache` only), compiled with one `mine.gen`. -/
theorem sweepRes_senv {T : Tab} {scc : List Bell} {ml ml' top top' : Tbl NeedOrd} {c c' : Cache} {nm : Nomm}
    (hr : c.rets = c'.rets)
    (h : ∀ b ∈ callsOf nm, (senvOf T scc ml top c).need b = (senvOf T scc ml' top' c').need b ∧
      (senvOf T scc ml top c).sure b = (senvOf T scc ml' top' c').sure b) (mi : Rets) (must : Bool) (less : Sock) :
    sweepRes ((senvOf T scc ml top c).withMine mi) must nm less hel fre =
      sweepRes ((senvOf T scc ml' top' c').withMine mi) must nm less hel fre := by
  have e1 : senvOf T scc ml top c = { senvOf T scc ml top c with rets := get c'.rets } := by
    rw [← hr]
    rfl
  rw [e1]
  exact sweepRes_cong (n := needOf T scc ml top c) (n' := needOf T scc ml' top' c')
    (s := fun b => (get c.sure b).getD NeedOrd.none) (s' := fun b => (get c'.sure b).getD NeedOrd.none)
    (j := fun b => (T.hot b).isSome) (j' := fun b => (T.hot b).isSome) (pu := T.flag) (cd := T.code)
    (rt := get c'.rets) (mi := mi) (fun b hb => ⟨(h b hb).1, (h b hb).2, rfl⟩) must less

/-- **(NEED-FIX) on the sweep side.**  When the sweep loop ends in `x`, the `%must` sweep compile of every
member in the environment of the final pass returns, and `member` stores for its shape the shape that `map-local`
holds already: the kept collapse of the two under the lore of the bell, then `+held-out`, gives the stored shape
again ((K-IDEM), `Total.keptH_idem`).  `hx0`: the loop started from a `map-local` with the invariant
`Total.MlFree` (the driver starts it from the empty one). -/
theorem sweep_fixed {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} {k : Nat} {x0 x : SwSt}
    (hord : ∀ b ∈ order, b ∈ scc) (hso : ∀ b ∈ scc, b ∈ order)
    (hcov : ∀ b ∈ order, ∀ nm, T.inl b = some nm → ∀ c ∈ callsOf nm, c ∈ scc → c ∈ T.calls b)
    (hx0 : Total.MlFree T x0.1)
    (h : sweepLoop T scc order top k ⟨false, 0, 0, [], []⟩ x0 = some x) :
    ∀ b ∈ order, ∃ nm mi r np cape dat, T.inl b = some nm ∧ mineOf x.2.1 b = some mi ∧
      b.less = Sock.mk cape dat ∧
      sweepRes ((senvOf T scc x.1 [] x.2.1).withMine mi) true nm b.less (T.held b).1 (T.held b).2 = some r ∧
      get x.1 b = some np ∧
      ∃ kp, msgOrdKept r.shape np ⟨cape, (T.held b).1⟩ = some kp ∧ heldOut kp (T.held b).2 = some np := by
  intro b hb
  obtain ⟨e, -, -, -, -, -, ⟨o, ml', c', hs, hg, -⟩, hk, hrets, hfree⟩ := sweepLoop_fixed_env hord hx0 h b hb
  obtain ⟨nm, mi, o', hinl, hmi, hm, he⟩ := sweepMember_some.mp hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨ho, -, -⟩ := he
  rw [ho] at hg
  have hmi' : mineOf x.2.1 b = some mi := by
    unfold mineOf at hmi ⊢
    rw [← hrets]
    exact hmi
  -- the sweep compile of the final pass is the last sweep compile
  have hcong : sweepRes ((senvOf T scc e.ml top e.c).withMine mi) true nm b.less (T.held b).1 (T.held b).2 =
      sweepRes ((senvOf T scc x.1 [] x.2.1).withMine mi) true nm b.less (T.held b).1 (T.held b).2 := by
    refine sweepRes_senv hrets (fun c hc => ?_) mi true b.less
    obtain ⟨h1, h2⟩ := hk c (fun hcs => hcov b hb nm hinl c hc hcs)
    refine ⟨h1.trans ?_, h2⟩
    exact sweepLoop_top hord hso hx0 h c
  unfold memberSweep at hm
  cases hl : b.less with
  | void => rw [hl] at hm; cases hm
  | mk cape dat =>
    rw [hl] at hm hcong
    simp only [Option.bind_eq_some_iff] at hm
    obtain ⟨r, hr0, hm⟩ := hm
    have hr := hr0
    rw [hcong] at hr
    refine ⟨nm, mi, r, o'.need, cape, dat, hinl, hmi', rfl, hr, hg, ?_⟩
    cases hp : get e.ml b with
    | none =>
      rw [hp] at hm
      simp only [Option.some.injEq] at hm
      subst hm
      exact ⟨r.shape, Total.kept_refl _ _, Total.heldOut_of_free _ _ (Total.sweepRes_free hr0)⟩
    | some p =>
      rw [hp] at hm
      simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hm
      obtain ⟨np, ⟨kp, hkp, hh⟩, rfl⟩ := hm
      exact Total.keptH_idem _ _ _ _ _ _ (Total.sweepRes_norm hr0) (Total.sweepRes_free hr0)
        (hfree b p hp).1 (hfree b p hp).2 hkp hh

end Drv
end Formalization.SkaModel.RunSpec

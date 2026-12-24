import lemmas.Fin.FinShapeLoop
import lemmas.Fin.FinShapeMsg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (ENV-CONG) of `+run-shape`, and (NEED-FIX) on the sweep side (track FIN, run ten)

* **(ENV-CONG)** `runShape_cong`, `sweepRes_cong`: `+run-shape` reads its environment only at the callees of
  the nomm.  Two environments with one `pure` and one code table, whose `need`, `sure` and `jet` agree at the
  bells that the nomm calls directly (`callsOf`: the bells of its `%2` with a known callee and of its `%mean`),
  give the same walk, hence the same `sweepRes`.

* **(NEED-FIX) on the sweep side** `sweep_fixed`: when the sweep loop ends in the state `x`, the `%must` sweep
  compile of every member IN THE ENVIRONMENT OF THE FINAL PASS (the state `x`, an empty `top`) returns, and its
  shape meets the shape that `map-local` holds for the member to that shape again:
  `msgOrdKept r.shape np cape = some np`.  From (LOOP-FIX) (`sweepLoop_fixed_env`, `sweepLoop_top`), (ENV-CONG),
  (MSG-IDEM) and (MSG-REFL).  The premise `hcov` is `CallsCover` of the totality track read on the inlined nomm:
  a callee of the member's nomm that lies in the SCC is in `T.calls` of the member.

What is NOT here: the same for the final compile of `+run` (`memberRes`), which is (SHAPE-SIM) with the bake.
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

/-- The two environments read the same at a bell. -/
def Same (b : Bell) : Prop := n b = n' b ∧ s b = s' b ∧ j b = j' b

/-- **(ENV-CONG) of `+run-shape`.** -/
theorem runShape_cong : ∀ (nm : Nomm) (sup : Option Nomm), (∀ b ∈ callsOf nm, Same n n' s s' j j' b) →
    runShape (S := S) ⟨n, s, j, pu, cd, kn⟩ sup nm = runShape ⟨n', s', j', pu, cd, kn⟩ sup nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    cases goal <;> (conv => lhs; rw [runShape]) <;> (conv => rhs; rw [runShape]) <;> simp only [hp, hq] <;> rfl
  | n0 ax =>
    intro sup h
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
  | n1 k =>
    intro sup h
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
  | n2 p q info ihp ihq =>
    intro sup h
    funext goal
    cases info with
    | none =>
      have hp := fun sup => ihp sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
      have hq := fun sup => ihq sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
      conv => lhs; rw [runShape]
      conv => rhs; rw [runShape]
      simp only [hp, hq]
      rfl
    | some bk =>
      obtain ⟨b, k⟩ := bk
      have hp := fun sup => ihp sup fun c hc =>
        h c (by simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc))
      have hq := fun sup => ihq sup fun c hc =>
        h c (by simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      obtain ⟨hn, hs, hj⟩ := h b (by simp only [callsOf]; exact List.mem_cons_self)
      conv => lhs; rw [runShape.eq_def]
      conv => rhs; rw [runShape.eq_def]
      dsimp only
      simp only [hp, hq, hn, hs, hj]
      rfl
  | n3 p ihp =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [callsOf]; exact hb)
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
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [callsOf]; exact hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp]
  | n5 p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
    rfl
  | n6 p q r ihp ihq ihr =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb =>
      h b (by simp only [callsOf]; exact List.mem_append_right _ (List.mem_append_left _ hb))
    have hr := fun sup => ihr sup fun b hb =>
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
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
  | n10 a v q ihv ihq =>
    intro sup h
    have hv := fun sup => ihv sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hv, hq]
    rfl
  | n11s tag q body ihq =>
    intro sup h
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [callsOf]; exact hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hq]
    rfl
  | n11d tag hh q body ihh ihq =>
    intro sup h
    have hh' := fun sup => ihh sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hh', hq]
    rfl
  | n12 p q ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_left _ hb)
    have hq := fun sup => ihq sup fun b hb => h b (by simp only [callsOf]; exact List.mem_append_right _ hb)
    funext goal
    conv => lhs; rw [runShape]
    conv => rhs; rw [runShape]
    simp only [hp, hq]
    rfl
  | mean p b q body k ihp ihq =>
    intro sup h
    have hp := fun sup => ihp sup fun c hc =>
      h c (by simp only [callsOf]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc))
    have hq := fun sup => ihq sup fun c hc =>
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
    {pu : Bell → Option Bool} {cd : Bell → Option Nomm} {kn : Bell → Option Bool} {nm : Nomm}
    (h : ∀ b ∈ callsOf nm, Same n n' s s' j j' b) (must : Bool) (less : Sock) :
    sweepRes ⟨n, s, j, pu, cd, kn⟩ must nm less = sweepRes ⟨n', s', j', pu, cd, kn⟩ must nm less := by
  unfold sweepRes
  rw [runShape_cong n n' s s' j j' pu cd kn nm Option.none h]

/-- (ENV-CONG) on the environments of the driver. -/
theorem sweepRes_senv {T : Tab} {scc : List Bell} {ml ml' top top' : Tbl NeedOrd} {c c' : Cache} {nm : Nomm}
    (h : ∀ b ∈ callsOf nm, (senvOf T scc ml top c).need b = (senvOf T scc ml' top' c').need b ∧
      (senvOf T scc ml top c).sure b = (senvOf T scc ml' top' c').sure b) (must : Bool) (less : Sock) :
    sweepRes (senvOf T scc ml top c) must nm less = sweepRes (senvOf T scc ml' top' c') must nm less :=
  sweepRes_cong (n := needOf T scc ml top c) (n' := needOf T scc ml' top' c')
    (s := fun b => (get c.sure b).getD NeedOrd.none) (s' := fun b => (get c'.sure b).getD NeedOrd.none)
    (j := fun b => (T.hot b).isSome) (j' := fun b => (T.hot b).isSome) (pu := T.flag) (cd := T.code)
    (fun b hb => ⟨(h b hb).1, (h b hb).2, rfl⟩) must less

/-- **(NEED-FIX) on the sweep side.**  When the sweep loop ends in `x`, the `%must` sweep compile of every
member in the environment of the final pass returns, and its shape meets the member's shape in `map-local` to
that shape again. -/
theorem sweep_fixed {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} {k : Nat} {x0 x : SwSt}
    (hord : ∀ b ∈ order, b ∈ scc) (hso : ∀ b ∈ scc, b ∈ order)
    (hcov : ∀ b ∈ order, ∀ nm, T.inl b = some nm → ∀ c ∈ callsOf nm, c ∈ scc → c ∈ T.calls b)
    (h : sweepLoop T scc order top k ⟨false, 0, 0, [], []⟩ x0 = some x) :
    ∀ b ∈ order, ∃ nm r np cape dat, T.inl b = some nm ∧ b.less = Sock.mk cape dat ∧
      sweepRes (senvOf T scc x.1 [] x.2.1) true nm b.less = some r ∧ get x.1 b = some np ∧
      msgOrdKept r.shape np cape = some np := by
  intro b hb
  obtain ⟨e, -, -, -, -, -, ⟨o, ml', c', hs, hg, -⟩, hk⟩ := sweepLoop_fixed_env hord h b hb
  unfold sweepMember at hs
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hs
  obtain ⟨nm, hinl, o', hm, rfl, -, -⟩ := hs
  -- the sweep compile of the final pass is the last sweep compile
  have hcong : sweepRes (senvOf T scc e.ml top e.c) true nm b.less =
      sweepRes (senvOf T scc x.1 [] x.2.1) true nm b.less := by
    refine sweepRes_senv (fun c hc => ?_) true b.less
    obtain ⟨h1, h2⟩ := hk c (fun hcs => hcov b hb nm hinl c hc hcs)
    refine ⟨h1.trans ?_, h2⟩
    exact sweepLoop_top hord hso h c
  unfold memberSweep at hm
  cases hl : b.less with
  | void => rw [hl] at hm; cases hm
  | mk cape dat =>
    rw [hl] at hm hcong
    simp only [Option.bind_eq_some_iff] at hm
    obtain ⟨r, hr, hm⟩ := hm
    rw [hcong] at hr
    refine ⟨nm, r, o'.need, cape, dat, hinl, rfl, hr, hg, ?_⟩
    cases hp : get e.ml b with
    | none =>
      rw [hp] at hm
      simp only [Option.some.injEq] at hm
      subst hm
      exact msgKept_refl _ _
    | some p =>
      rw [hp] at hm
      simp only [Option.map_eq_some_iff] at hm
      obtain ⟨np, hnp, rfl⟩ := hm
      exact msgKept_idem _ _ _ _ hnp

end Drv
end Formalization.SkaModel.RunSpec

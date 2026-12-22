import lemmas.Bwd.BwdFin
import lemmas.Fin.FinMono

/-! # (BWD), part ten: the code by subject (track BWD, run one, 2026-12-22)

The twin of `fin_mono` (`Fin/FinMono.lean`): the steps between the straight of `+compile-unary` and the open code
of the state after `+run` at `mono` `&` ((STRAIGHT), the law of `+kerf`, the request against the store) relate a
run of the code to a run of the code, so they pass the converse as they are.  The proof below is the proof of
`fin_mono` up to its last step, COPIED (no edit of `lemmas/Fin`), with (RUN-BWD) at the root in the place of RN1's
top.

* `RunBwdDoneH`: **(RUN-BWD) at the root, `mono` `&`** (a NAMED PREMISE, not proved).
* `finMonoBwdX_of_run`: (BWD) of the code by subject for the exact oracles, from it. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy
variable {σ : Type}

/-- **(RUN-BWD) at the root call of `+run`, `mono` `&`** (a NAMED PREMISE): `s1` is the state after `+run` of `nm`
toward `%done` at `mono` `&` and `nex` what it hands back.  For an exact oracle and a subject that the annotation
fits: when the code of `s1`, from `nex.th` under the requests of the need about the subject, returns, the
reference returns. -/
def RunBwdDoneH (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (s1 : GenSf TM) (nex : NextL LS) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
    OracleX O code env.need → Fits code nm subj →
    (Run (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz whole)).isSome = true →
    ∃ fuel, (nommF libT (A 0) code fuel trace subj nm).isSome = true

/-- **(BWD) of the code by subject for the exact oracles**, from (RUN-BWD) at the root, the law of `+kerf` and
(STRAIGHT). -/
theorem finMonoBwdX_of_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str)
    (hR : ∀ nex s1, runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      RunBwdDoneH env code nm s1 nex) :
    FinMonoBwdX env.need code nm str := by
  unfold unaryDone at h
  cases hr : runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) with
  | none => rw [hr] at h; cases h
  | some x =>
    obtain ⟨nex, s1⟩ := x
    rw [hr] at h
    cases hk : kerfS nex s1 with
    | none =>
      have h' : (kerfS nex s1).bind (fun (x : (Nat × Nat) × GenSf TM) =>
          toStraightF x.2.g.cond x.2.g.blocks (Need.this x.1.2) x.1.1) = some str := h
      rw [hk] at h'; cases h'
    | some y =>
      obtain ⟨⟨o, sub⟩, s2⟩ := y
      have hstr : toStraightF s2.g.cond s2.g.blocks (Need.this sub) o = some str := by
        have h' : (kerfS nex s1).bind (fun (x : (Nat × Nat) × GenSf TM) =>
            toStraightF x.2.g.cond x.2.g.blocks (Need.this x.1.2) x.1.1) = some str := h
        rw [hk] at h'; exact h'
      have hP := post_gen0_mono env snd code nm hc hen nex s1 hr
      have hok1 := hP.ok
      -- no soft call is open behind the run
      obtain ⟨hsoft1, _⟩ := liftS_soft (m := runLCHR env snd true Option.none nm CGoalL.done [])
        (s := GenSf.ofGen gen0) (s' := s1) (a := nex) hr
      have hsn1 : SoftNone s1 := fun x => by rw [hsoft1]; exact HoonMap.get_empty x
      have hsf1 : softFree s1 = true := softFree_of_none hsn1
      have hK := kerf_lawS (laz := nex.laz) (th := nex.th) hk hok1 (Post.goalN stOK_gen0 (show GoalOK _ CGoalL.done from trivial) hP) hP.keys
        (fun q _ p _ c hc => by rw [hsn1 p.o] at hc; cases hc)
      have hok2 := hK.ok
      have hsf2 : softFree s2 = true := softFree_of_none (fun x => hK.soft_keys x (hsn1 x))
      -- the side conditions of (STRAIGHT): no block jumps to the label 0 or to the block of `+kerf`
      have hth0 : nex.th.there ≠ 0 := by
        intro e
        obtain ⟨bt, hbt, _⟩ := hP.th_blk
        have hfr := hP.frame 0 (Nat.succ_pos 0)
        rw [e, hfr, get_unpM,
          show HoonMap.get (GenSf.ofGen (gen0 : Gen TM)).g.blocks 0 = none from HoonMap.get_empty 0] at hbt
        cases hbt
      have hbo : 0 < s1.g.bo := Nat.lt_of_lt_of_le (Nat.succ_pos 0) hP.bo_le
      have hn0 : NoJmp s2 0 := hK.jumps 0 hbo (fun e => hth0 e.symm)
        (hP.jumps 0 (Nat.succ_pos 0) (fun hp => hp) (noJmp_gen0 0))
      have hno : NoJmp s2 o := hK.nojmp (by rw [hK.o_eq]; exact NoJmp.of_ge hok1 (Nat.le_refl _))
      have hSt : StraightLaw s2.g (Need.this sub) o str :=
        straight_law_of hstr (List.pairwise_singleton _ _)
          (fun r hr' => by
            have e : r = sub := List.mem_singleton.1 hr'
            rw [e]; exact hK.ncond)
          (fun k b hb => hn0.blk k b hb) (fun k b hb => hno.blk k b hb)
      intro σ O st trace subj hO hF hrun0
      rw [hSt.2 O st trace (A 0) subj [subj] (HoonMap.put HoonMap.empty sub (some subj)) rfl rfl] at hrun0
      have hnl2 : NoLabel s2 := hok2.noLabel hsf2
      -- (STRAIGHT): the straight is the open code of the state behind `+kerf` from its block, the subject in `sub`
      have e1 : (runFrom O (unpM s2.g) [] (A 0) st (HoonMap.put HoonMap.empty sub (some subj)) trace (jmp0 o)).map
          (·.1) = Run ⟨O, st, HoonMap.put HoonMap.empty sub (some subj), [], trace⟩ s2 (jmp0 o) [] :=
        (Run_softFree ⟨O, st, HoonMap.put HoonMap.empty sub (some subj), [], trace⟩ s2 (jmp0 o) [] hsf2 hnl2).symm
      -- the store that holds the subject against the request at the block
      have hfr : (World.enter O st trace).frames = [] := rfl
      have e2 : RunS ⟨O, st, HoonMap.put HoonMap.empty sub (some subj), [], trace⟩ s2 (jmp0 o) [] =
          RunS (World.enter O st trace) s2 (jmp0 o) [⟨o, ⟨Need.this sub, HoonSet.empty⟩, subj, whole⟩] := by
        refine RunS_prep2 (s := s2) (s' := s2) hok2 (Stable.true _) (fun _ => [])
          (fun x => by cases HoonMap.get (unpM s2.g) x <;> rfl) rfl rfl (fun _ _ => rfl) (fun _ _ _ => rfl) o hK.blk
          (get_soft_of_softFree hsf2 o) (World.enter O st trace) (HoonMap.put HoonMap.empty sub (some subj))
          [⟨o, ⟨Need.this sub, HoonSet.empty⟩, subj, whole⟩] []
          (labsU_of_labs (by rw [labs_nil_of (fun q _ => hnl2 q.o), labs_nil_of (fun q _ => hnl2 q.o)])) ?_ ?_ ?_
        · rw [labs_nil_of (fun q _ => hnl2 q.o)]; intro q hq; cases hq
        · intro x hx st' tr a a' hA _
          have hf : (([⟨o, ⟨Need.this sub, HoonSet.empty⟩, subj, whole⟩] : List Req) ++
              (World.enter O st trace).frames).filter (·.o == x) = [] := by
            rw [hfr, List.append_nil]
            exact List.filter_eq_nil_iff.2 (fun e he hex => by
              rw [List.mem_singleton] at he
              subst he
              have e' : o = x := by simpa using hex
              exact hx e'.symm)
          rw [hf]
          exact entryRel_same O (A 0) st' tr rfl hA
        · have hf : (([⟨o, ⟨Need.this sub, HoonSet.empty⟩, subj, whole⟩] : List Req) ++
              (World.enter O st trace).frames).filter (·.o == o) =
              [⟨o, ⟨Need.this sub, HoonSet.empty⟩, subj, whole⟩] := by
            rw [hfr, List.append_nil]
            exact filter_cons_eq (⟨o, ⟨Need.this sub, HoonSet.empty⟩, subj, whole⟩ : Req) []
          rw [hf, fills_cons, fillReq_this]
          exact ⟨_, _, rfl, rfl, Agree.refl _ _, trivial⟩
      -- the law of `+kerf`
      have e3 := hK.run (World.enter O st trace) subj whole []
        ⟨fun k x hk' => (by
            rw [show HoonMap.get (World.enter O st trace).store k = none from HoonMap.get_empty k] at hk'
            cases hk'),
          fun q hq => (by rw [hfr] at hq; cases hq)⟩
        (fun l hl => by cases hl) (List.pairwise_singleton _ _)
        (fun q _ hs' => by rw [hok1.noLabel hsf1 q.o] at hs'; cases hs')
      have hr1 : riders o [(ofSure ⟨Need.this sub, HoonSet.empty⟩, subj, whole)] =
          [⟨o, ⟨Need.this sub, HoonSet.empty⟩, subj, whole⟩] := rfl
      have hr2 : riders nex.th.there [(nex.laz, subj, whole)] = about subj nex.th.there nex.laz whole := by
        unfold riders
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hr1, hr2] at e3
      have h2 : (Run ⟨O, st, HoonMap.put HoonMap.empty sub (some subj), [], trace⟩ s2 (jmp0 o) []).isSome = true := by
        rw [← e1, Option.isSome_map]; exact hrun0
      rw [← RunS_free _ hok2 hsf2, e2, e3, RunS_free _ hok1 hsf1] at h2
      exact hR nex s1 hr O st trace subj hO hF h2

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms finMonoBwdX_of_run

import lemmas.Fin.FinAdapt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (FIN) at `mono` `&`: the code of a function of its whole subject (track FIN, run five, task 6)

The finish of the code by subject is `+compile-unary` (Hoon 3416 to 3445): after `+compile-scc-in` for the n-ary
map, `+run` with `mono` `&` toward `[%done ~]` from the bunt of `line-short` (3440), `+kerf` of the `next` handed
back (3443), and `+to-straight` of `[%next [[this+sub ~] ~] ~ o]` (3445).  No `+coerce-lazy`, no `+bake-need`, no
`+soft-done`, no pessimized shape: the function takes its subject whole, in one register.

`unaryDone` is that composition, of models that exist: `runModel true` (a `liftS` of `runLCHR`), `kerfS` (the
model of `+kerf` that reads `sofp.gen`, as the Hoon does at 5118), `toStraightF`.

THE TIE TO THE HOON.  `unaryDone` is READ against Hoon 3416 to 3445 and NOT executed against the Hoon: no recorded
output of `+compile-unary` was found in the sets or among the tools of the relink.  It has the text of the linked
model `finishLUR (runLCHR env snd true ~)` (`lemmas/Ska/CompRingRunEq.lean`, tied to the pill's `+compile-unary`
by `cu_gate_hintM` of `lemmas/Compiler/CompUnaryHint.lean` under its hypotheses), which is in the other tree of
models and cannot be imported here; `finishLUR` has `kerf` where `unaryDone` has `kerfS`.  Executed (harness
`fin/hf`, part 15, `full23.sum`, every set, 48,976 nomms): `monoKerf`, the straight with `kerfS` is the straight
with `kerf`, 0 false; `monoSoft`, no soft call or label behind the run, 0 false; `monoDone`, the law below,
1,872,824 runs, 0 different.

No soft call is opened at `mono` `&`: of the three sites of `+soft-new`, Hoon 4057 and 4069 are behind `?.  mono`,
and 4337 is behind 4311 (`mono` with no known product: the trap is pushed as it is) and, with a known product,
behind `+sound` of the need `[%none ~]`, which is `&` (8003).  The model agrees by construction (`liftS`).

The sock of the bell is not read: `+compile-unary` passes the bell to the door `comp` only, and the arms it runs
read of it the code entry alone (`+mean-konst`, 4605, of a callee).  So (FIN) at `mono` `&` has neither
`SkaModel.Fits` nor (CAPE-NORM), and `Cls` is not a hypothesis either (`Cls.all_H`: every nomm).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **The finish of the code by subject** (`+compile-unary`, Hoon 3432 to 3445): `+run` with `mono` `&` toward
`%done` from `gen0`, `+kerf`, `+to-straight` of the need `[%this sub]` at the block of `+kerf`.  Read against the
Hoon, not executed against it (see the head of the file). -/
def unaryDone (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Option (Straight TM) :=
  (runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, s1) =>
    (kerfS nex s1).bind fun ((o, sub), s2) => toStraightF s2.g.cond s2.g.blocks (Need.this sub) o

/-- **(FIN) at `mono` `&`.**  `str` is the code by subject of a function whose nomm is `nm`: its need is the whole
subject, and for every oracle that answers the calls as Nock does and every subject that the annotation of `nm`
fits, on which Nock returns with `fuel`: the code, entered at block 0 with the subject in register 0, gives what
Nock gives, up to the content of mean frames.  No sock, no shape. -/
def FinMono (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) : Prop :=
  str.need = NeedOrd.this ∧
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat),
    OracleOK O code env.need → Fits (gul := gul) code nm subj →
    (nommF libT gul code fuel trace subj nm).isSome = true →
    blur ((execEntry libT O st str [subj] trace gul).map (·.1)) = blur (nommF libT gul code fuel trace subj nm)

/-- **(FIN) at `mono` `&`, the oracle by fuel.**  `FinMono` with `OracleAt O code need fuel 0`:
the code by subject has no fall (`slackOf true` = 0).  (Moved here from `FinProgDef.lean` in run seven, the same text, so that
`fin_mono` can conclude it.) -/
def FinMonoAt (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) : Prop :=
  str.need = NeedOrd.this ∧
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat),
    OracleAt (gul := gul) O code need fuel 0 → Fits (gul := gul) code nm subj →
    (nommF libT gul code fuel trace subj nm).isSome = true →
    blur ((execEntry libT O st str [subj] trace gul).map (·.1)) = blur (nommF libT gul code fuel trace subj nm)

/-- **The post of (RUN) at `mono` `&` at the state that a compile starts from**, for every nomm. -/
theorem post_gen0_mono (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (nex : NextL LS) (s1 : GenSf TM)
    (h : runModel true env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    Post (GenSf.ofGen gen0) s1 CGoalL.done [] nex := by
  have h' : runH env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := h
  exact ((closes_H (gul := gul) env snd code hc hen EntClass.noSoft (Cls.all_H nm false none) rfl).flat CGoalL.done [] _ s1 nex h'
    trivial (fun o => HoonMap.get_empty o) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩).2.1

/-- **`fin_mono` up to its last step** (split off on 2026-12-22 for track BWD, which enters here with the converse
of (RUN) in the place of (RUN)): the straight of `+compile-unary`, entered with the subject, is the open code of the
state `s1` behind `+run` at `mono` `&` toward `%done`, from the block that `+run` hands back, under the requests of
its need about the subject ((STRAIGHT), the law of `+kerf`, the request against the store).  No oracle premise, no
fuel, no premise on the subject. -/
theorem fin_mono_open (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str) :
    ∃ nex s1, runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) ∧
      softFree s1 = true ∧ str.need = NeedOrd.this ∧
      ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
        (execEntry libT O st str [subj] trace gul).map (·.1) =
          Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz whole) := by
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
      have hP := post_gen0_mono (gul := gul) env snd code nm hc hen nex s1 hr
      have hok1 := hP.ok
      -- no soft call is open behind the run
      obtain ⟨hsoft1, _⟩ := liftS_soft (m := runLCHR env snd true Option.none nm CGoalL.done [])
        (s := GenSf.ofGen gen0) (s' := s1) (a := nex) hr
      have hsn1 : SoftNone s1 := fun x => by rw [hsoft1]; exact HoonMap.get_empty x
      have hsf1 : softFree s1 = true := softFree_of_none hsn1
      have hK := kerf_lawS (gul := gul) (laz := nex.laz) (th := nex.th) hk hok1 (Post.goalN stOK_gen0 (show GoalOK _ CGoalL.done from trivial) hP) hP.keys
        (fun q _ p _ c hc => by rw [hsn1 p.o] at hc; cases hc) hP.norm hP.normB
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
      refine ⟨nex, s1, rfl, hsf1, hSt.1, ?_⟩
      intro σ O st trace subj
      have hnl2 : NoLabel s2 := hok2.noLabel hsf2
      -- (STRAIGHT): the straight is the open code of the state behind `+kerf` from its block, the subject in `sub`
      rw [hSt.2 O st trace gul subj [subj] (HoonMap.put HoonMap.empty sub (some subj)) rfl rfl]
      have e1 : (runFrom O (unpM s2.g) [] gul st (HoonMap.put HoonMap.empty sub (some subj)) trace (jmp0 o)).map
          (·.1) = Run (gul := gul) ⟨O, st, HoonMap.put HoonMap.empty sub (some subj), [], trace⟩ s2 (jmp0 o) [] :=
        (Run_softFree ⟨O, st, HoonMap.put HoonMap.empty sub (some subj), [], trace⟩ s2 (jmp0 o) [] hsf2 hnl2).symm
      -- the store that holds the subject against the request at the block
      have hfr : (World.enter O st trace).frames = [] := rfl
      have e2 : RunS (gul := gul) ⟨O, st, HoonMap.put HoonMap.empty sub (some subj), [], trace⟩ s2 (jmp0 o) [] =
          RunS (gul := gul) (World.enter O st trace) s2 (jmp0 o) [⟨o, ⟨Need.this sub, HoonSet.empty⟩, subj, whole⟩] := by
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
          exact entryRel_same O gul st' tr rfl hA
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
          fun q hq => (by rw [hfr] at hq; cases hq), by wold_good⟩
        (fun l hl => by cases hl) (List.pairwise_singleton _ _)
        (fun q _ hs' => by rw [hok1.noLabel hsf1 q.o] at hs'; cases hs')
      have hr1 : riders o [(ofSure ⟨Need.this sub, HoonSet.empty⟩, subj, whole)] =
          [⟨o, ⟨Need.this sub, HoonSet.empty⟩, subj, whole⟩] := rfl
      have hr2 : riders nex.th.there [(nex.laz, subj, whole)] = about subj nex.th.there nex.laz whole := by
        unfold riders
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hr1, hr2] at e3
      rw [e1, ← RunS_free _ hok2 hsf2, e2, e3, RunS_free _ hok1 hsf1]

/-- **(FIN) at `mono` `&` is a theorem**, for every nomm: from the top of (RUN) at `mono` `&` toward `%done`
(`all_lawRUN_H_done`), the law of `+kerf` (`kerf_lawS`) and (STRAIGHT) (`straight_law_of`). -/
theorem fin_mono (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str) : FinMonoAt (gul := gul) env.need code nm str := by
  obtain ⟨nex, s1, hr, hsf1, hneed, hopen⟩ := fin_mono_open (gul := gul) env snd code nm hc hen h
  refine ⟨hneed, ?_⟩
  intro σ O st trace subj fuel hO hF hs
  -- (RUN) at `mono` `&`
  obtain ⟨f', hrun⟩ := all_lawRUN_H_done (gul := gul) env snd code nm hc hen (GenSf.ofGen gen0) s1 [] nex hr stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩ hsf1
    (World.enter O st trace) subj fuel whole rfl hO hF hs
  have hrun' : blur (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz whole)) =
      blur (nommF libT gul code fuel trace subj nm) := by
    unfold Eqn.holdsIn at hrun
    rw [if_pos hsf1] at hrun
    unfold Eqn.holds Eqn.blur eqRUN RunNex at hrun
    simp only [World.enter, riders, List.flatMap_nil, List.append_nil] at hrun
    cases hn : nommF libT gul code fuel trace subj nm with
    | none => rw [hn] at hrun; exact hrun
    | some t =>
      rw [hn] at hrun
      cases t <;> exact hrun
  rw [hopen O st trace subj]
  exact hrun'

end Formalization.SkaModel.RunSpec

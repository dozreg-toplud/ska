import proofs.Link.Compile.Class
import proofs.Link.Compile.Closing

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The member steps of the class from the links of `+run` / `+run-shape`

`armGrowK_many` (`ClassIx.lean`) takes an arm's theorem (`ArmGrowK`) for each member step of the compile of a class:
`mayOneE`, `sweepOneE`, `finalOneE`.  The Nock of `member` (Hoon 4143 to 4291) calls the gate `+run` (at `%done`,
3638) or the gate `+run-shape` (in a sweep, 3627) and reads the cache through nothing else but `(~(get by sure.cache)
b)` behind the walk (3649).  Here the member steps are derived, on the MODEL's side, from the links of the two gates:

  `ArmGrow R P E B (fun C => runLCS2 (Drv.envOf T scc ml [] (over run C)) (sndOf T.code) nm CGoalL.done [])
     (GenSf.ofGen gen0) c rs (NRun nm rs)`

and the same for `runShape (Drv.senvOf T scc ml top (over run C)) nm GoalS.done` from `rsSt0`.  The Nock's
side of the gate (`NRun nm rs c'`: the product with the cache `c'`) is abstract and is handed on unchanged.

* `doneS_eq`, `sweepS_eq`: the restated functions as a function of the walk's environment and of the read of
  `sure.cache`.
* `memberDone_congr`, `memberDone_none`, `memberSweep_congr`, `memberSweep_none`: the model of `member` reads
  the environment through the walk and through `ring` only (the shape walk: through the walk only).
* **`doneS_arm`**, **`sweepS_arm`**: the member step from the gate's link, where the entry of `sure.cache` at
  the member is the same under the environment of the Nock's cache and under the driving one (both have none:
  the view of the closing induction strips the members, `stripS_sure_in`).
* **`finalOneE_arm`**: the step of the final pass in the form of `hM`, `hS`, `hF`
  of `armGrowK_many`, with the Nock's side still the gate's.

Nothing of the Nock of `member` is here: its trap, `+inlined`, the arms behind the walk and the passes are the
Nock's side of `BodyLink` (`bodyLink_drv`, `BodyPill.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

/-! ## The model of `member` reads the environment through the walk -/

theorem memberRes_none {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock} {hel fre : Cape}
    (hrun : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = Option.none) :
    memberRes env snd nm less hel fre = Option.none := by
  unfold memberRes
  cases less with
  | void => rfl
  | mk cape d =>
    rw [hrun]
    rfl

/-- Where the walk does not return, `member` at `%done` does not. -/
theorem memberDone_none {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {hel fre : Cape} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd}
    (hrun : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = Option.none) :
    memberDone env snd b nm hel fre keep was prev topB = Option.none := by
  unfold memberDone
  rw [memberRes_none hrun]
  generalize b.less = l
  cases l <;> rfl

/-- **`member` at `%done` under two environments** with the same walk and the same rings. -/
theorem memberDone_congr {env env' : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {hel fre : Cape} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} (hring : env.ring = env'.ring) (hmine : env.mine = env'.mine)
    (hrun : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) =
      runModel false env' snd nm CGoalL.done [] (GenSf.ofGen gen0)) :
    memberDone env snd b nm hel fre keep was prev topB = memberDone env' snd b nm hel fre keep was prev topB := by
  unfold memberDone memberRes
  rw [hrun, hring, hmine]

theorem sweepRes_none {senv : ShapeEnv} {must : Bool} {nm : Nomm} {less : Sock} {hel fre : Cape}
    (hrun : runShape (S := LS) senv nm GoalS.done rsSt0 = Option.none) :
    sweepRes senv must nm less hel fre = Option.none := by
  unfold sweepRes
  cases less with
  | void => rfl
  | mk cape d =>
    rw [hrun]
    rfl

/-- Where the shape walk does not return, `member` in a sweep does not. -/
theorem memberSweep_none {senv : ShapeEnv} {b : Bell} {nm : Nomm} {hel fre : Cape} {must keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd}
    (hrun : runShape (S := LS) senv nm GoalS.done rsSt0 = Option.none) :
    memberSweep senv b nm hel fre must keep was prev topB = Option.none := by
  unfold memberSweep
  rw [sweepRes_none hrun]
  generalize b.less = l
  cases l <;> rfl

/-- **`member` in a sweep under two environments** with the same shape walk. -/
theorem memberSweep_congr {senv senv' : ShapeEnv} {b : Bell} {nm : Nomm} {hel fre : Cape} {must keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd}
    (hrun : runShape (S := LS) senv nm GoalS.done rsSt0 =
      runShape (S := LS) senv' nm GoalS.done rsSt0) :
    memberSweep senv b nm hel fre must keep was prev topB = memberSweep senv' b nm hel fre must keep was prev topB := by
  unfold memberSweep sweepRes
  rw [hrun]

/-! ## The restated functions, as functions of the walk -/

/-- The counterpart of `member` at `%done`, with the cache it hands on dropped. -/
theorem doneS_eq (T : Drv.Tab) (scc : List Bell) (keep : Bool) (b : Bell) (C : Drv.Cache) (x : ESw) :
    doneS T scc keep b C x = (T.inl b).bind fun nm => (Drv.mineOf C b).bind fun r =>
      (memberDone ((Drv.envOf T scc x.1 [] (over x.2 C)).withMine r) (sndOf T.code) b nm (T.held b).1 (T.held b).2 keep
        (Drv.get (over x.2 C).sure b) (Drv.get x.1 b) NeedOrd.none).map fun o =>
          (o, Drv.put x.1 b o.str.need, Drv.put x.2 b o.sur) := by
  unfold doneS Drv.doneMember
  cases T.inl b with
  | none => rfl
  | some nm =>
    simp only [Option.bind_some]
    show Option.map _ ((Drv.mineOf C b).bind _) = _
    cases Drv.mineOf C b with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, Option.map_map]
      rfl

/-- The counterpart of `member` in a sweep, with the cache it hands on dropped. -/
theorem sweepS_eq (T : Drv.Tab) (scc : List Bell) (must keep : Bool) (top : Drv.Tbl NeedOrd) (b : Bell)
    (C : Drv.Cache) (x : ESw) :
    sweepS T scc must keep top b C x = (T.inl b).bind fun nm => (Drv.mineOf C b).bind fun r =>
      (memberSweep ((Drv.senvOf T scc x.1 top (over x.2 C)).withMine r) b nm (T.held b).1 (T.held b).2 must keep
        (Drv.get (over x.2 C).sure b) (Drv.get x.1 b) ((Drv.get top b).getD NeedOrd.none)).map fun o =>
          (o, Drv.put x.1 b o.need, Drv.put x.2 b o.sur) := by
  unfold sweepS Drv.sweepMember
  cases T.inl b with
  | none => rfl
  | some nm =>
    simp only [Option.bind_some]
    show Option.map _ ((Drv.mineOf C b).bind _) = _
    cases Drv.mineOf C b with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, Option.map_map]
      rfl

/-- The entry of `sure.cache` under the running sure needs, at two caches that have the same entry. -/
theorem get_over_sure {run : Drv.Tbl NeedOrd} {C C' : Drv.Cache} {b : Bell}
    (h : Drv.get C.sure b = Drv.get C'.sure b) :
    Drv.get (over run C).sure b = Drv.get (over run C').sure b := by
  show Drv.get (run ++ C.sure) b = Drv.get (run ++ C'.sure) b
  rw [Total.get_append, Total.get_append, h]

/-- A member step at `%done` that returns has a nomm and a walk that returns. -/
theorem doneS_run {T : Drv.Tab} {scc : List Bell} {keep : Bool} {b : Bell} {V : Drv.Cache} {x : ESw}
    {y : MemOut TM × ESw} (h : doneS T scc keep b V x = some y) :
    ∃ nm r rs, T.inl b = some nm ∧ Drv.mineOf V b = some r ∧
      runLCS2 (S := LS) (Map := TM) ((Drv.envOf T scc x.1 [] (over x.2 V)).withMine r) (sndOf T.code) nm
        CGoalL.done [] (GenSf.ofGen gen0) = some rs := by
  rw [doneS_eq] at h
  obtain ⟨nm, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.mp h
  cases hr : runModel false ((Drv.envOf T scc x.1 [] (over x.2 V)).withMine r) (sndOf T.code) nm CGoalL.done []
      (GenSf.ofGen gen0) with
  | none =>
    rw [memberDone_none hr] at ho
    cases ho
  | some rs => exact ⟨nm, r, rs, hi, hm, hr⟩

/-- A member step in a sweep that returns has a nomm and a shape walk that returns. -/
theorem sweepS_run {T : Drv.Tab} {scc : List Bell} {must keep : Bool} {top : Drv.Tbl NeedOrd} {b : Bell}
    {V : Drv.Cache} {x : ESw} {y : SweepOut × ESw} (h : sweepS T scc must keep top b V x = some y) :
    ∃ nm r rs, T.inl b = some nm ∧ Drv.mineOf V b = some r ∧
      runShape (S := LS) ((Drv.senvOf T scc x.1 top (over x.2 V)).withMine r) nm GoalS.done rsSt0 = some rs := by
  rw [sweepS_eq] at h
  obtain ⟨nm, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.mp h
  cases hr : runShape (S := LS) ((Drv.senvOf T scc x.1 top (over x.2 V)).withMine r) nm GoalS.done rsSt0 with
  | none =>
    rw [memberSweep_none hr] at ho
    cases ho
  | some rs => exact ⟨nm, r, rs, hi, hm, hr⟩

/-! ## The member steps from the links of the gates -/

section Arm

variable {κ : Type} {R : κ → List Bell → κ → Prop} {P : κ → Prop} {E : κ → Drv.Cache}
  {B : List Bell → κ → Drv.Cache → Prop} {T : Drv.Tab} {scc X : List Bell}

/-- **`member` at `%done` from the link of the gate `+run`** (`mono` `|`).  `hrun` is the gate's theorem, asked where
the walk under the driving cache `V` returns, with the shape `r` of the member's own product (`mine.gen`);
`NRun nm r rs c'` is its Nock side.  `hEs`, `hVs`: the member has no entry of `sure.cache` in the environment of a
Nock cache nor in `V`.  `hEr`, `hBr`: all these caches have the table of shapes of `V`. -/
theorem doneS_arm {keep : Bool} {b : Bell} {V : Drv.Cache} {x : ESw} {y : MemOut TM × ESw} {c : κ}
    {NRun : Nomm → Rets → NextL LS × GenSf TM → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ r, Drv.mineOf V b = some r → ∀ rs,
      runLCS2 (S := LS) (Map := TM) ((Drv.envOf T scc x.1 [] (over x.2 V)).withMine r) (sndOf T.code) nm
        CGoalL.done [] (GenSf.ofGen gen0) = some rs →
      ArmGrow R P E B (fun C => runLCS2 (S := LS) (Map := TM)
        ((Drv.envOf T scc x.1 [] (over x.2 C)).withMine r) (sndOf T.code) nm
        CGoalL.done []) (GenSf.ofGen gen0) c rs (NRun nm r rs))
    (hEs : ∀ c', P c' → Drv.get (E c').sure b = Option.none) (hVs : Drv.get V.sure b = Option.none)
    (hEr : ∀ c', P c' → (E c').rets = V.rets) (hBr : ∀ a c' e2, P c' → B a c' e2 → e2.rets = V.rets)
    (h : doneS T scc keep b V x = some y) :
    ArmGrowK R P E B (fun C x => doneS T scc keep b C x) x c y
      (fun c' => ∃ nm r rs, T.inl b = some nm ∧ Drv.mineOf V b = some r ∧
        runLCS2 (S := LS) (Map := TM) ((Drv.envOf T scc x.1 [] (over x.2 V)).withMine r) (sndOf T.code) nm
          CGoalL.done [] (GenSf.ofGen gen0) = some rs ∧ NRun nm r rs c') := by
  obtain ⟨nm, r, rs, hi, hm, hr⟩ := doneS_run h
  obtain ⟨c', asks, hR, hP', hG, hN⟩ := hrun nm hi r hm rs hr
  refine ⟨c', asks, hR, hP', ⟨?_, fun e2 h2 => ?_⟩, nm, r, rs, hi, hm, hr, hN⟩
  · show doneS T scc keep b (E c') x = some y
    have hm' : Drv.mineOf (E c') b = some r := by unfold Drv.mineOf; rw [hEr c' hP']; exact hm
    rw [← h, doneS_eq, doneS_eq, hi]
    simp only [Option.bind_some]
    rw [hm, hm']
    simp only [Option.bind_some]
    rw [get_over_sure ((hEs c' hP').trans hVs.symm),
      memberDone_congr (env := (Drv.envOf T scc x.1 [] (over x.2 (E c'))).withMine r)
        (env' := (Drv.envOf T scc x.1 [] (over x.2 V)).withMine r) rfl rfl (hG.1.trans hr.symm)]
  · show doneS T scc keep b e2 x = Option.none
    have hm' : Drv.mineOf e2 b = some r := by unfold Drv.mineOf; rw [hBr asks c' e2 hP' h2]; exact hm
    rw [doneS_eq, hi]
    simp only [Option.bind_some]
    rw [hm']
    simp only [Option.bind_some]
    rw [memberDone_none (env := (Drv.envOf T scc x.1 [] (over x.2 e2)).withMine r) (hG.2 e2 h2)]
    rfl

/-- **`member` in a sweep from the link of the gate `+run-shape`.** -/
theorem sweepS_arm {must keep : Bool} {top : Drv.Tbl NeedOrd} {b : Bell} {V : Drv.Cache} {x : ESw}
    {y : SweepOut × ESw} {c : κ} {NRun : Nomm → Rets → Laze LS × RSt LS → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ r, Drv.mineOf V b = some r → ∀ rs,
      runShape (S := LS) ((Drv.senvOf T scc x.1 top (over x.2 V)).withMine r) nm GoalS.done rsSt0 = some rs →
      ArmGrow R P E B (fun C => runShape (S := LS) ((Drv.senvOf T scc x.1 top (over x.2 C)).withMine r) nm
        GoalS.done) rsSt0 c rs (NRun nm r rs))
    (hEs : ∀ c', P c' → Drv.get (E c').sure b = Option.none) (hVs : Drv.get V.sure b = Option.none)
    (hEr : ∀ c', P c' → (E c').rets = V.rets) (hBr : ∀ a c' e2, P c' → B a c' e2 → e2.rets = V.rets)
    (h : sweepS T scc must keep top b V x = some y) :
    ArmGrowK R P E B (fun C x => sweepS T scc must keep top b C x) x c y
      (fun c' => ∃ nm r rs, T.inl b = some nm ∧ Drv.mineOf V b = some r ∧
        runShape (S := LS) ((Drv.senvOf T scc x.1 top (over x.2 V)).withMine r) nm GoalS.done rsSt0 = some rs ∧
        NRun nm r rs c') := by
  obtain ⟨nm, r, rs, hi, hm, hr⟩ := sweepS_run h
  obtain ⟨c', asks, hR, hP', hG, hN⟩ := hrun nm hi r hm rs hr
  refine ⟨c', asks, hR, hP', ⟨?_, fun e2 h2 => ?_⟩, nm, r, rs, hi, hm, hr, hN⟩
  · show sweepS T scc must keep top b (E c') x = some y
    have hm' : Drv.mineOf (E c') b = some r := by unfold Drv.mineOf; rw [hEr c' hP']; exact hm
    rw [← h, sweepS_eq, sweepS_eq, hi]
    simp only [Option.bind_some]
    rw [hm, hm']
    simp only [Option.bind_some]
    rw [get_over_sure ((hEs c' hP').trans hVs.symm),
      memberSweep_congr (senv := (Drv.senvOf T scc x.1 top (over x.2 (E c'))).withMine r)
        (senv' := (Drv.senvOf T scc x.1 top (over x.2 V)).withMine r) (hG.1.trans hr.symm)]
  · show sweepS T scc must keep top b e2 x = Option.none
    have hm' : Drv.mineOf e2 b = some r := by unfold Drv.mineOf; rw [hBr asks c' e2 hP' h2]; exact hm
    rw [sweepS_eq, hi]
    simp only [Option.bind_some]
    rw [hm']
    simp only [Option.bind_some]
    rw [memberSweep_none (senv := (Drv.senvOf T scc x.1 top (over x.2 e2)).withMine r) (hG.2 e2 h2)]
    rfl

/-- **One member of the final pass** (`hF` of `armGrowK_many`), from the link of `+run`. -/
theorem finalOneE_arm {keep : Bool} {b : Bell} {V : Drv.Cache} {x y : EFin} {c : κ}
    {NRun : Nomm → Rets → NextL LS × GenSf TM → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ r, Drv.mineOf V b = some r → ∀ rs,
      runLCS2 (S := LS) (Map := TM) ((Drv.envOf T scc x.1 [] (over x.2.2 V)).withMine r) (sndOf T.code) nm
        CGoalL.done [] (GenSf.ofGen gen0) = some rs →
      ArmGrow R P E B (fun C => runLCS2 (S := LS) (Map := TM)
        ((Drv.envOf T scc x.1 [] (over x.2.2 C)).withMine r) (sndOf T.code) nm
        CGoalL.done []) (GenSf.ofGen gen0) c rs (NRun nm r rs))
    (hEs : ∀ c', P c' → Drv.get (E c').sure b = Option.none) (hVs : Drv.get V.sure b = Option.none)
    (hEr : ∀ c', P c' → (E c').rets = V.rets) (hBr : ∀ a c' e2, P c' → B a c' e2 → e2.rets = V.rets)
    (h : finalOneE T scc keep V x b = some y) :
    ArmGrowK R P E B (fun C x => finalOneE T scc keep C x b) x c y
      (fun c' => ∃ nm r rs, T.inl b = some nm ∧ Drv.mineOf V b = some r ∧
        runLCS2 (S := LS) (Map := TM) ((Drv.envOf T scc x.1 [] (over x.2.2 V)).withMine r) (sndOf T.code) nm
          CGoalL.done [] (GenSf.ofGen gen0) = some rs ∧ NRun nm r rs c') := by
  have h' : (doneS T scc keep b V (x.1, x.2.2)).map
      (fun r => ((r.2.1, Drv.put x.2.1 b r.1.str, r.2.2) : EFin)) = some y := h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
  have h1 := (doneS_arm (x := (x.1, x.2.2)) hrun hEs hVs hEr hBr hr).map
    (fun r => ((r.2.1, Drv.put x.2.1 b r.1.str, r.2.2) : EFin))
  exact (ArmGrowK.pre (g := x) (fun x : EFin => ((x.1, x.2.2) : ESw)) h1).congr (fun e => rfl)

end Arm

/-! ## At the closing induction

The three member steps at the instance of `closing` (`Closing.lean`): the class of `x`, its relations `RX`, `PX`,
`BX` and its view `viewX`.  The two side hypotheses are theorems there: the view strips the sure needs of the
members (`stripS_sure_in`), and the driving cache holds none (the clause of `BodyLink`, from `class_drive`). -/

section ArmX

variable {κ : Type} {co : κ → Drv.Cache} {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 U : Drv.Cache}

end ArmX

end Formalization.Link

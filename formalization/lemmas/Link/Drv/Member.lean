import lemmas.Link.Drv.Class
import lemmas.Link.Drv.Closing

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The member steps of the class from the links of `+run` / `+run-shape` (track DRV, run three)

`armGrowK_class` (`Class.lean`) takes an arm's theorem (`ArmGrowK`) for each member step of the compile of a
class: `mayOneE`, `sweepOneE`, `finalOneE`.  The Nock of `member` (Hoon 3494 to 3638) calls the gate `+run`
(at `%done`, 3551) or the gate `+run-shape` (in a sweep, 3540) and reads the cache through nothing else but
`(~(get by sure.cache) b)` behind the walk (3565).  Here the member steps are derived, on the MODEL's side,
from the links of the two gates in the text handed to track PIL (`S/drv/FOR-PIL-RUNTRAP.md`):

  `ArmGrow R P E B (fun C => runLCS2 (Drv.envOf T scc ml [] (over run C)) (sndOf T.code) none nm CGoalL.done [])
     (GenSf.ofGen gen0) c rs (NRun nm rs)`

and the same for `runShape (Drv.senvOf T scc ml top (over run C)) none nm GoalS.done` from `rsSt0`.  The Nock's
side of the gate (`NRun nm rs c'`: the product with the cache `c'`) is abstract and is handed on unchanged.

* `doneS_eq`, `sweepS_eq`: the twins as a function of the walk's environment and of the read of `sure.cache`.
* `memberDone_congr`, `memberDone_none`, `memberSweep_congr`, `memberSweep_none`: the model of `member` reads
  the environment through the walk and through `ring` only (the shape walk: through the walk only).
* **`doneS_arm`**, **`sweepS_arm`**: the member step from the gate's link, where the entry of `sure.cache` at
  the member is the same under the environment of the Nock's cache and under the driving one (both have none:
  the view of the closing induction strips the members, `stripS_sure_in`).
* **`mayOneE_arm`**, **`sweepOneE_arm`**, **`finalOneE_arm`**: the three steps in the form of `hM`, `hS`, `hF`
  of `armGrowK_class`, with the Nock's side still the gate's.

Nothing of the Nock of `member` is here: its trap, `+inlined`, the arms behind the walk and the passes are the
Nock's side of `BodyLink`, not written.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

/-! ## The model of `member` reads the environment through the walk -/

/-- `+run` at `mono` `|` is `runLCS2`. -/
theorem runModel_false (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) :
    runModel false env snd sup nm goal region = runLCS2 env snd sup nm goal region := rfl

theorem memberRes_none {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = Option.none) :
    memberRes env snd nm less = Option.none := by
  unfold memberRes
  cases less with
  | void => rfl
  | mk cape d =>
    rw [hrun]
    rfl

/-- Where the walk does not return, `member` at `%done` does not. -/
theorem memberDone_none {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = Option.none) :
    memberDone env snd b nm keep was prev topB = Option.none := by
  unfold memberDone
  rw [memberRes_none hrun]
  generalize b.less = l
  cases l <;> rfl

/-- **`member` at `%done` under two environments** with the same walk and the same rings. -/
theorem memberDone_congr {env env' : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} (hring : env.ring = env'.ring)
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) =
      runModel false env' snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)) :
    memberDone env snd b nm keep was prev topB = memberDone env' snd b nm keep was prev topB := by
  unfold memberDone memberRes
  rw [hrun, hring]

theorem sweepRes_none {senv : ShapeEnv} {must : Bool} {nm : Nomm} {less : Sock}
    (hrun : runShape (S := LS) senv Option.none nm GoalS.done rsSt0 = Option.none) :
    sweepRes senv must nm less = Option.none := by
  unfold sweepRes
  cases less with
  | void => rfl
  | mk cape d =>
    rw [hrun]
    rfl

/-- Where the shape walk does not return, `member` in a sweep does not. -/
theorem memberSweep_none {senv : ShapeEnv} {b : Bell} {nm : Nomm} {must keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd}
    (hrun : runShape (S := LS) senv Option.none nm GoalS.done rsSt0 = Option.none) :
    memberSweep senv b nm must keep was prev topB = Option.none := by
  unfold memberSweep
  rw [sweepRes_none hrun]
  generalize b.less = l
  cases l <;> rfl

/-- **`member` in a sweep under two environments** with the same shape walk. -/
theorem memberSweep_congr {senv senv' : ShapeEnv} {b : Bell} {nm : Nomm} {must keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd}
    (hrun : runShape (S := LS) senv Option.none nm GoalS.done rsSt0 =
      runShape (S := LS) senv' Option.none nm GoalS.done rsSt0) :
    memberSweep senv b nm must keep was prev topB = memberSweep senv' b nm must keep was prev topB := by
  unfold memberSweep sweepRes
  rw [hrun]

/-! ## The twins, as functions of the walk -/

/-- The twin of `member` at `%done`, with the cache it hands on dropped. -/
theorem doneS_eq (T : Drv.Tab) (scc : List Bell) (keep : Bool) (b : Bell) (C : Drv.Cache) (x : ESw) :
    doneS T scc keep b C x = (T.inl b).bind fun nm =>
      (memberDone (Drv.envOf T scc x.1 [] (over x.2 C)) (sndOf T.code) b nm keep (Drv.get (over x.2 C).sure b)
        (Drv.get x.1 b) NeedOrd.none).map fun o => (o, Drv.put x.1 b o.str.need, Drv.put x.2 b o.sur) := by
  unfold doneS Drv.doneMember
  cases T.inl b with
  | none => rfl
  | some nm =>
    simp only [Option.bind_some, Option.map_map]
    rfl

/-- The twin of `member` in a sweep, with the cache it hands on dropped. -/
theorem sweepS_eq (T : Drv.Tab) (scc : List Bell) (must keep : Bool) (top : Drv.Tbl NeedOrd) (b : Bell)
    (C : Drv.Cache) (x : ESw) :
    sweepS T scc must keep top b C x = (T.inl b).bind fun nm =>
      (memberSweep (Drv.senvOf T scc x.1 top (over x.2 C)) b nm must keep (Drv.get (over x.2 C).sure b)
        (Drv.get x.1 b) ((Drv.get top b).getD NeedOrd.none)).map fun o =>
          (o, Drv.put x.1 b o.need, Drv.put x.2 b o.sur) := by
  unfold sweepS Drv.sweepMember
  cases T.inl b with
  | none => rfl
  | some nm =>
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
    ∃ nm rs, T.inl b = some nm ∧
      runLCS2 (S := LS) (Map := TM) (Drv.envOf T scc x.1 [] (over x.2 V)) (sndOf T.code) Option.none nm CGoalL.done []
        (GenSf.ofGen gen0) = some rs := by
  rw [doneS_eq] at h
  obtain ⟨nm, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.mp h
  cases hr : runModel false (Drv.envOf T scc x.1 [] (over x.2 V)) (sndOf T.code) Option.none nm CGoalL.done []
      (GenSf.ofGen gen0) with
  | none =>
    rw [memberDone_none hr] at ho
    cases ho
  | some rs => exact ⟨nm, rs, hi, hr⟩

/-- A member step in a sweep that returns has a nomm and a shape walk that returns. -/
theorem sweepS_run {T : Drv.Tab} {scc : List Bell} {must keep : Bool} {top : Drv.Tbl NeedOrd} {b : Bell}
    {V : Drv.Cache} {x : ESw} {y : SweepOut × ESw} (h : sweepS T scc must keep top b V x = some y) :
    ∃ nm rs, T.inl b = some nm ∧
      runShape (S := LS) (Drv.senvOf T scc x.1 top (over x.2 V)) Option.none nm GoalS.done rsSt0 = some rs := by
  rw [sweepS_eq] at h
  obtain ⟨nm, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.mp h
  cases hr : runShape (S := LS) (Drv.senvOf T scc x.1 top (over x.2 V)) Option.none nm GoalS.done rsSt0 with
  | none =>
    rw [memberSweep_none hr] at ho
    cases ho
  | some rs => exact ⟨nm, rs, hi, hr⟩

/-! ## The member steps from the links of the gates -/

section Arm

variable {κ : Type} {R : κ → List Bell → κ → Prop} {P : κ → Prop} {E : κ → Drv.Cache}
  {B : List Bell → κ → Drv.Cache → Prop} {T : Drv.Tab} {scc X : List Bell}

/-- **`member` at `%done` from the link of the gate `+run`** (`mono` `|`).  `hrun` is the gate's theorem in the
text handed to track PIL, asked where the walk under the driving cache `V` returns; `NRun nm rs c'` is its Nock
side.  `hEs`, `hVs`: the member has no entry of `sure.cache` in the environment of a Nock cache nor in `V`. -/
theorem doneS_arm {keep : Bool} {b : Bell} {V : Drv.Cache} {x : ESw} {y : MemOut TM × ESw} {c : κ}
    {NRun : Nomm → NextL LS × GenSf TM → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ rs,
      runLCS2 (S := LS) (Map := TM) (Drv.envOf T scc x.1 [] (over x.2 V)) (sndOf T.code) Option.none nm CGoalL.done []
        (GenSf.ofGen gen0) = some rs →
      ArmGrow R P E B (fun C => runLCS2 (S := LS) (Map := TM)
        (Drv.envOf T scc x.1 [] (over x.2 C)) (sndOf T.code) Option.none nm
        CGoalL.done []) (GenSf.ofGen gen0) c rs (NRun nm rs))
    (hEs : ∀ c', P c' → Drv.get (E c').sure b = Option.none) (hVs : Drv.get V.sure b = Option.none)
    (h : doneS T scc keep b V x = some y) :
    ArmGrowK R P E B (fun C x => doneS T scc keep b C x) x c y
      (fun c' => ∃ nm rs, T.inl b = some nm ∧
        runLCS2 (S := LS) (Map := TM) (Drv.envOf T scc x.1 [] (over x.2 V)) (sndOf T.code) Option.none nm CGoalL.done []
          (GenSf.ofGen gen0) = some rs ∧ NRun nm rs c') := by
  obtain ⟨nm, rs, hi, hr⟩ := doneS_run h
  obtain ⟨c', asks, hR, hP', hG, hN⟩ := hrun nm hi rs hr
  refine ⟨c', asks, hR, hP', ⟨?_, fun e2 h2 => ?_⟩, nm, rs, hi, hr, hN⟩
  · show doneS T scc keep b (E c') x = some y
    rw [← h, doneS_eq, doneS_eq, hi]
    simp only [Option.bind_some]
    rw [get_over_sure ((hEs c' hP').trans hVs.symm),
      memberDone_congr (env := Drv.envOf T scc x.1 [] (over x.2 (E c')))
        (env' := Drv.envOf T scc x.1 [] (over x.2 V)) rfl (hG.1.trans hr.symm)]
  · show doneS T scc keep b e2 x = Option.none
    rw [doneS_eq, hi]
    simp only [Option.bind_some]
    rw [memberDone_none (env := Drv.envOf T scc x.1 [] (over x.2 e2)) (hG.2 e2 h2)]
    rfl

/-- **`member` in a sweep from the link of the gate `+run-shape`.** -/
theorem sweepS_arm {must keep : Bool} {top : Drv.Tbl NeedOrd} {b : Bell} {V : Drv.Cache} {x : ESw}
    {y : SweepOut × ESw} {c : κ} {NRun : Nomm → Laze LS × RSt LS → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ rs,
      runShape (S := LS) (Drv.senvOf T scc x.1 top (over x.2 V)) Option.none nm GoalS.done rsSt0 = some rs →
      ArmGrow R P E B (fun C => runShape (S := LS) (Drv.senvOf T scc x.1 top (over x.2 C)) Option.none nm
        GoalS.done) rsSt0 c rs (NRun nm rs))
    (hEs : ∀ c', P c' → Drv.get (E c').sure b = Option.none) (hVs : Drv.get V.sure b = Option.none)
    (h : sweepS T scc must keep top b V x = some y) :
    ArmGrowK R P E B (fun C x => sweepS T scc must keep top b C x) x c y
      (fun c' => ∃ nm rs, T.inl b = some nm ∧
        runShape (S := LS) (Drv.senvOf T scc x.1 top (over x.2 V)) Option.none nm GoalS.done rsSt0 = some rs ∧
        NRun nm rs c') := by
  obtain ⟨nm, rs, hi, hr⟩ := sweepS_run h
  obtain ⟨c', asks, hR, hP', hG, hN⟩ := hrun nm hi rs hr
  refine ⟨c', asks, hR, hP', ⟨?_, fun e2 h2 => ?_⟩, nm, rs, hi, hr, hN⟩
  · show sweepS T scc must keep top b (E c') x = some y
    rw [← h, sweepS_eq, sweepS_eq, hi]
    simp only [Option.bind_some]
    rw [get_over_sure ((hEs c' hP').trans hVs.symm),
      memberSweep_congr (senv := Drv.senvOf T scc x.1 top (over x.2 (E c')))
        (senv' := Drv.senvOf T scc x.1 top (over x.2 V)) (hG.1.trans hr.symm)]
  · show sweepS T scc must keep top b e2 x = Option.none
    rw [sweepS_eq, hi]
    simp only [Option.bind_some]
    rw [memberSweep_none (senv := Drv.senvOf T scc x.1 top (over x.2 e2)) (hG.2 e2 h2)]
    rfl

/-- **One member of the `%may` roll** (`hM` of `armGrowK_class`), from the link of `+run-shape`. -/
theorem mayOneE_arm {b : Bell} {V : Drv.Cache} {x y : ESw} {c : κ}
    {NRun : Nomm → Laze LS × RSt LS → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ rs,
      runShape (S := LS) (Drv.senvOf T scc x.1 [] (over x.2 V)) Option.none nm GoalS.done rsSt0 = some rs →
      ArmGrow R P E B (fun C => runShape (S := LS) (Drv.senvOf T scc x.1 [] (over x.2 C)) Option.none nm
        GoalS.done) rsSt0 c rs (NRun nm rs))
    (hEs : ∀ c', P c' → Drv.get (E c').sure b = Option.none) (hVs : Drv.get V.sure b = Option.none)
    (h : mayOneE T scc V x b = some y) :
    ArmGrowK R P E B (fun C x => mayOneE T scc C x b) x c y
      (fun c' => ∃ nm rs, T.inl b = some nm ∧
        runShape (S := LS) (Drv.senvOf T scc x.1 [] (over x.2 V)) Option.none nm GoalS.done rsSt0 = some rs ∧
        NRun nm rs c') := by
  have h' : (sweepS T scc false false [] b V x).map (fun r => r.2) = some y := h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
  exact (sweepS_arm hrun hEs hVs hr).map (fun r => r.2)

/-- **One member of the final pass** (`hF` of `armGrowK_class`), from the link of `+run`. -/
theorem finalOneE_arm {keep : Bool} {b : Bell} {V : Drv.Cache} {x y : EFin} {c : κ}
    {NRun : Nomm → NextL LS × GenSf TM → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ rs,
      runLCS2 (S := LS) (Map := TM) (Drv.envOf T scc x.1 [] (over x.2.2 V)) (sndOf T.code) Option.none nm CGoalL.done []
        (GenSf.ofGen gen0) = some rs →
      ArmGrow R P E B (fun C => runLCS2 (S := LS) (Map := TM)
        (Drv.envOf T scc x.1 [] (over x.2.2 C)) (sndOf T.code) Option.none nm
        CGoalL.done []) (GenSf.ofGen gen0) c rs (NRun nm rs))
    (hEs : ∀ c', P c' → Drv.get (E c').sure b = Option.none) (hVs : Drv.get V.sure b = Option.none)
    (h : finalOneE T scc keep V x b = some y) :
    ArmGrowK R P E B (fun C x => finalOneE T scc keep C x b) x c y
      (fun c' => ∃ nm rs, T.inl b = some nm ∧
        runLCS2 (S := LS) (Map := TM) (Drv.envOf T scc x.1 [] (over x.2.2 V)) (sndOf T.code) Option.none nm CGoalL.done []
          (GenSf.ofGen gen0) = some rs ∧ NRun nm rs c') := by
  have h' : (doneS T scc keep b V (x.1, x.2.2)).map
      (fun r => ((r.2.1, Drv.put x.2.1 b r.1.str, r.2.2) : EFin)) = some y := h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
  have h1 := (doneS_arm (x := (x.1, x.2.2)) hrun hEs hVs hr).map
    (fun r => ((r.2.1, Drv.put x.2.1 b r.1.str, r.2.2) : EFin))
  exact (ArmGrowK.pre (g := x) (fun x : EFin => ((x.1, x.2.2) : ESw)) h1).congr (fun e => rfl)

/-- A member of a `%must` sweep either is skipped (not dirty) or is `member` in a sweep, whatever the cache. -/
theorem sweepOneE_form (T : Drv.Tab) (scc : List Bell) (top : Drv.Tbl NeedOrd) (x : Drv.Tick × ESw) (b : Bell) :
    ∃ (d kp : Bool) (k : SweepOut × ESw → Drv.Tick × ESw), ∀ C,
      sweepOneE T scc top C x b =
        if d = true then some x else (sweepS T scc true kp top b C x.2).map k :=
  ⟨_, _, _, fun _ => rfl⟩

/-- **One member of a `%must` sweep** (`hS` of `armGrowK_class`), from the link of `+run-shape`: the member is
skipped and the cache is as it was, or the step is the gate's. -/
theorem sweepOneE_arm (L : GrowLaws (CacheLe X) R E B) {top : Drv.Tbl NeedOrd} {b : Bell} {V : Drv.Cache}
    {x y : Drv.Tick × ESw} {c : κ} {NRun : Nomm → Laze LS × RSt LS → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ rs,
      runShape (S := LS) (Drv.senvOf T scc x.2.1 top (over x.2.2 V)) Option.none nm GoalS.done rsSt0 = some rs →
      ArmGrow R P E B (fun C => runShape (S := LS) (Drv.senvOf T scc x.2.1 top (over x.2.2 C)) Option.none nm
        GoalS.done) rsSt0 c rs (NRun nm rs))
    (hEs : ∀ c', P c' → Drv.get (E c').sure b = Option.none) (hVs : Drv.get V.sure b = Option.none)
    (hP : P c) (h : sweepOneE T scc top V x b = some y) :
    ArmGrowK R P E B (fun C x => sweepOneE T scc top C x b) x c y
      (fun c' => (c' = c ∧ y = x) ∨ ∃ nm rs, T.inl b = some nm ∧
        runShape (S := LS) (Drv.senvOf T scc x.2.1 top (over x.2.2 V)) Option.none nm GoalS.done rsSt0 = some rs ∧
        NRun nm rs c') := by
  obtain ⟨d, kp, k, hk⟩ := sweepOneE_form T scc top x b
  rw [hk V] at h
  cases d with
  | true =>
    rw [if_pos rfl] at h
    cases h
    exact (armGrowK_const (m := fun _ : Drv.Tick × ESw => some x) L hP rfl (Or.inl ⟨rfl, rfl⟩)).congr
      (fun e => (hk e).trans (if_pos rfl))
  | false =>
    rw [if_neg Bool.false_ne_true] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := ((sweepS_arm hrun hEs hVs hr).map k).run
      (run' := fun c' => (c' = c ∧ k r = x) ∨ ∃ nm rs, T.inl b = some nm ∧
        runShape (S := LS) (Drv.senvOf T scc x.2.1 top (over x.2.2 V)) Option.none nm GoalS.done rsSt0 = some rs ∧
        NRun nm rs c') (fun c' _ hc' => Or.inr hc')
    exact (ArmGrowK.pre (g := x) (fun x : Drv.Tick × ESw => x.2) h1).congr
      (fun e => (hk e).trans (if_neg Bool.false_ne_true))

end Arm

/-! ## At the closing induction

The three member steps at the instance of `closing` (`Closing.lean`): the class of `x`, its relations `RX`, `PX`,
`BX` and its view `viewX`.  The two side hypotheses are theorems there: the view strips the sure needs of the
members (`stripS_sure_in`), and the driving cache holds none (the clause of `BodyLink`, from `class_drive`). -/

section ArmX

variable {κ : Type} {co : κ → Drv.Cache} {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 U : Drv.Cache}

/-- **`hM` of `armGrowK_class` at the closing induction**, from the link of `+run-shape`. -/
theorem mayOneE_armX {x b : Bell} (hb : b ∈ (S x).1) {V : Drv.Cache}
    (hVS : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) {e y : ESw} {c : κ}
    {NRun : Nomm → Laze LS × RSt LS → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ rs,
      runShape (S := LS) (Drv.senvOf T (S x).1 e.1 [] (over e.2 V)) Option.none nm GoalS.done rsSt0 = some rs →
      ArmGrow (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
        (fun C => runShape (S := LS) (Drv.senvOf T (S x).1 e.1 [] (over e.2 C)) Option.none nm GoalS.done) rsSt0 c
        rs (NRun nm rs))
    (h : mayOneE T (S x).1 V e b = some y) :
    ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
      (fun C e => mayOneE T (S x).1 C e b) e c y
      (fun c' => ∃ nm rs, T.inl b = some nm ∧
        runShape (S := LS) (Drv.senvOf T (S x).1 e.1 [] (over e.2 V)) Option.none nm GoalS.done rsSt0 = some rs ∧
        NRun nm rs c') :=
  mayOneE_arm hrun (fun c' _ => stripS_sure_in hb) (hVS b hb) h

/-- **`hS` of `armGrowK_class` at the closing induction**, from the link of `+run-shape`. -/
theorem sweepOneE_armX {x b : Bell} (hb : b ∈ (S x).1) {V : Drv.Cache}
    (hVS : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) {top : Drv.Tbl NeedOrd} {e y : Drv.Tick × ESw} {c : κ}
    {NRun : Nomm → Laze LS × RSt LS → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ rs,
      runShape (S := LS) (Drv.senvOf T (S x).1 e.2.1 top (over e.2.2 V)) Option.none nm GoalS.done rsSt0 =
        some rs →
      ArmGrow (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
        (fun C => runShape (S := LS) (Drv.senvOf T (S x).1 e.2.1 top (over e.2.2 C)) Option.none nm GoalS.done)
        rsSt0 c rs (NRun nm rs))
    (hP : PX co T S c0 U x c) (h : sweepOneE T (S x).1 top V e b = some y) :
    ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
      (fun C e => sweepOneE T (S x).1 top C e b) e c y
      (fun c' => (c' = c ∧ y = e) ∨ ∃ nm rs, T.inl b = some nm ∧
        runShape (S := LS) (Drv.senvOf T (S x).1 e.2.1 top (over e.2.2 V)) Option.none nm GoalS.done rsSt0 =
          some rs ∧ NRun nm rs c') :=
  sweepOneE_arm (growLaws_X co T S x) hrun (fun c' _ => stripS_sure_in hb) (hVS b hb) hP h

/-- **`hF` of `armGrowK_class` at the closing induction**, from the link of `+run` (`mono` `|`). -/
theorem finalOneE_armX {x b : Bell} (hb : b ∈ (S x).1) {V : Drv.Cache}
    (hVS : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) {keep : Bool} {e y : EFin} {c : κ}
    {NRun : Nomm → NextL LS × GenSf TM → κ → Prop}
    (hrun : ∀ nm, T.inl b = some nm → ∀ rs,
      runLCS2 (S := LS) (Map := TM) (Drv.envOf T (S x).1 e.1 [] (over e.2.2 V)) (sndOf T.code) Option.none nm
        CGoalL.done [] (GenSf.ofGen gen0) = some rs →
      ArmGrow (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
        (fun C => runLCS2 (S := LS) (Map := TM) (Drv.envOf T (S x).1 e.1 [] (over e.2.2 C)) (sndOf T.code)
          Option.none nm CGoalL.done []) (GenSf.ofGen gen0) c rs (NRun nm rs))
    (h : finalOneE T (S x).1 keep V e b = some y) :
    ArmGrowK (RX co T S x) (PX co T S c0 U x) (viewX co S x) (BX co S x)
      (fun C e => finalOneE T (S x).1 keep C e b) e c y
      (fun c' => ∃ nm rs, T.inl b = some nm ∧
        runLCS2 (S := LS) (Map := TM) (Drv.envOf T (S x).1 e.1 [] (over e.2.2 V)) (sndOf T.code) Option.none nm
          CGoalL.done [] (GenSf.ofGen gen0) = some rs ∧ NRun nm rs c') :=
  finalOneE_arm hrun (fun c' _ => stripS_sure_in hb) (hVS b hb) h

end ArmX

end Formalization.Link

#print axioms Formalization.Link.mayOneE_armX
#print axioms Formalization.Link.sweepOneE_armX
#print axioms Formalization.Link.finalOneE_armX

#print axioms Formalization.Link.doneS_arm
#print axioms Formalization.Link.sweepS_arm
#print axioms Formalization.Link.mayOneE_arm
#print axioms Formalization.Link.finalOneE_arm
#print axioms Formalization.Link.sweepOneE_arm

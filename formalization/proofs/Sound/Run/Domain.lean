import proofs.Sound.Run.RunNext

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Lazy
variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]

/-- The compiler knows a layout at each program point. Index the execution part of
the induction by the subjects admitted there. The state and block invariants
remain independent of the subject, including for an empty domain. -/
def FlatEqOn {Dom : Type} (project : Dom → Noun) (ans : CallAns) (gul : Noun) (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (goal : CGoalL LS)
    (sa sb : GenSf TM) (nex : NextL LS) : Prop :=
  ∀ {σ : Type} (w : World σ) (argD : Dom), let subj := project argD; ∀ (rs : List Rider) (fuel : Nat) (f : Form),
    WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs → DoneRiders goal rs →
    OracleAtA w.O ans gul code env fuel 0 → Fits (gul := gul) code nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommA libT gul ans fuel w.trace subj nm).isSome = true →
    ∃ f', (eqRUNSA ans gul w code fuel sa sb nm goal nex subj f f' rs).blur.holds

def NextEqOn {Dom : Type} (project : Dom → Noun) (ans : CallAns) (gul : Noun) (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (laz : Lazy LS) (th : Jmp)
    (sa sb : GenSf TM) (nex : NextL LS) : Prop :=
  ∀ {σ : Type} (w : World σ) (argD : Dom), let subj := project argD; ∀ (rs : List Rider) (fuel : Nat) (f : Form),
    WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
    LabApart sa laz (ridersE rs ++ w.frames) →
    OracleAtA w.O ans gul code env fuel 0 → Fits (gul := gul) code nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommA libT gul ans fuel w.trace subj nm).isSome = true →
    ∃ f', (eqRUNSA ans gul w code fuel sa sb nm (CGoalL.next laz th) nex subj f f' rs).blur.holds

def FlatOn {Dom : Type} (project : Dom → Noun) (ans : CallAns) (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop)
    (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv)
    (code : Bell → Option Nomm) (nm : Nomm) : Prop :=
  ∀ (goal : CGoalL LS) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run goal region sa = some (nex, sb) → Flat goal →
    pre sa → StOK sa → GoalOK sa goal → StatPre sa goal region →
      pre sb ∧ Post sa sb goal region nex ∧ FlatEqOn project ans gul env code nm goal sa sb nex ∧ G sb nex.laz

def NextOn {Dom : Type} (project : Dom → Noun) (ans : CallAns) (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop) (run : CGoalL LS → List Nat → CMS TM (NextL LS))
    (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run (CGoalL.next laz th) region sa = some (nex, sb) →
    pre sa → StOK sa → GoalN sa laz th → G sa laz → StatPre sa (CGoalL.next laz th) region →
      pre sb ∧ PostN sa sb laz th region nex ∧ NextEqOn project ans gul env code nm laz th sa sb nex ∧ G sb nex.laz

structure LawOn {Dom : Type} (project : Dom → Noun) (ans : CallAns) (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop)
    (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) : Prop where
  flat : FlatOn project ans gul G pre run env code nm
  next : NextOn project ans gul G pre run env code nm

end Formalization.SkaModel.RunSpec

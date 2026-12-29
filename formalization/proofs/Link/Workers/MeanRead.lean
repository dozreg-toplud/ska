import proofs.Link.Run.RunTrapMeanAndCall
import proofs.Total.RetRun

namespace Formalization.Link
open Nock SkaModel SkaModel.Comp
open SkaModel.Raw.RawStGenCheck Lazy
variable {ε κ ι : Type}

theorem step_mean_read (RR : Total.RunFn) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (p : Nomm) (b : Bell)
    (q : Nomm) (body : Noun) (k : Option Noun) (goal : CGoalL LS) (region : List Nat)
    (hk : meanKonst env b = Option.none) :
    Total.stepS env snd RR (Nomm.mean p b q body k) goal region =
      ((fun s => (env.need b).map fun v => (v, s) : CMS TM NeedOrd) >>= fun bNed => do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let subV := flattenNeed subNed
        let nex ← liftS (simpleNextL goal)
        let nex ← liftS (pastIfL snd nex q region)
        let epil ← liftS (emit ⟨[], [Pole.hme b subV body], Termin.hop nex.th⟩)
        let nexFol1 ← RR q (CGoalL.next nex.laz (jmp0 epil)) region
        let nexFol2 ← liftS (lazyBound nexFol1 region)
        let prol ← liftS (emit ⟨[], [Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
        let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
        let nexArg ← (if snd p bNed then pure nexArg0 else do
          softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
          softBond nexArg0 region : CMS TM (NextL LS))
        let nexTrap ← RR p (CGoalL.next nexArg.laz nexArg.th) region
        copyLS nexTrap nexFol2.laz) := by
  rw [Total.stepS]
  simp only [hk]
  cases hn : env.need b with
  | none => rw [read_none_bind]
  | some v => rw [read_some_bind]

theorem armGrow_workerMean (RR : ε → Total.RunFn) {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε}
    (W : RunLawsM Le P E env e0) {c : κ} (hP : P c) {snd : Nomm → NeedOrd → Bool} {p : Nomm}
    {b : Bell} {q : Nomm} {body : Noun} {k : Option Noun} {goal : CGoalL LS} {region : List Nat}
    (hk0 : (env e0).konst b = Option.none) {g : GenSf TM} {r : NextL LS × GenSf TM} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e =>
      ((fun s => ((env e).need b).map fun v => (v, s) : CMS TM NeedOrd) >>= fun bNed =>
        if snd p bNed then do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [Pole.hme b (flattenNeed subNed) body], Termin.hop nex.th⟩)
          let nexFol1 ← RR e q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [Pole.hmp b (flattenNeed subNed) body], Termin.hop nexFol2.th⟩)
          let nexTrap ← RR e p (CGoalL.next (Lazy.ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol)) region
          copyLS nexTrap nexFol2.laz
        else do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [Pole.hme b (flattenNeed subNed) body], Termin.hop nex.th⟩)
          let nexFol1 ← RR e q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [Pole.hmp b (flattenNeed subNed) body], Termin.hop nexFol2.th⟩)
          softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
          let nexArg ← softBond (⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩ : NextL LS) region
          let nexTrap ← RR e p (CGoalL.next nexArg.laz nexArg.th) region
          copyLS nexTrap nexFol2.laz)) g c r run) :
    ArmGrow R P E B (fun e => Total.stepS (env e) snd (RR e) (Nomm.mean p b q body k) goal region) g c r run :=
  armGrow_congr L h (fun e hl => by
    rw [step_mean_read (RR e) (env e) snd p b q body k goal region
      (by show (env e).konst b = Option.none; rw [W.konst hP hl]; exact hk0)]
    exact congrFun (bind_congr (fun bNed => by cases hsn : snd p bNed <;> simp)) g)

def resumeWorker (RR : Total.RunFn) := RR

end Formalization.Link

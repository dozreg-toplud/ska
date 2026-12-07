import lemmas.Ska.UnaryRun
import lemmas.Ska.DownParVRunAt

/-!
# `DownPar` of the whole-subject straight from the steps at `DI` (track U3, 2026-12-07)

`Raw.LUEnd` (`Ska/TotInvUnary.lean`) asked `DownPar` of the state `+kerf` hands to `+to-straight` at the
end of the whole-subject run (`LUFin`: the run, then `+kerf`).  It is a theorem from the steps at `DI`
(`DownParVRun.lean`), as `runEndDPV_at` gives `RunEndDPV` for the n-ary run: `kur_runH`
(`UnaryRun.lean`) over the goal stack at `DI` read at the empty soft map, from `di_gen0`, then `+kerf`
(`kur_kerfReg`), and `DPV` forgets its virtual parameters (`downPar_of_downParV`).  Track U4: plugged into
`totParts_finishLUCH` (the field `LUEnd.downPar` is gone).

Track U4: the steps at `DI` read the `%6` arm's run at `+sect` (`SixHist`, track C9j); on this side its branch
runs are the whole-subject run lifted into the soft run (the run kind `runKH`), not `runLCS2`.  So the
n-ary side's premises of `+sect` (`DISoftAt`, `RunCondAt`, `BodyKeepAt`, `DISectCount`: facts of `runLCS2`
runs, `runOK_runLCS2`) do not apply here; what is open is `DISectF` at `runKH` (the run facts `SectFacts` at
every `+sect` of the whole-subject run), at the cond ghost (`CondCk`: `DIRst` and `hck` are theorems).

* **`kuStepsGS_DI`**: the steps at `DI` with every proved `di_*` plugged in (the assembly of
  `runEndDPV_at`) at the run kind `runKH`; it asks only `DISect` there, `DIRst` and a ghost for each `cond`.
* **`di_luFin`**: `DI` at the `LUFin` state (stated by its run and `+kerf`; the kerned register's tree at
  `+kerf`'s hop), from a bundle at `DI` and `MonoKeep` at `DI`.
* **`downPar_luFin`**: `DownPar` of the `LUFin` state from `UnaryDIOpen`: `DISectF` at `runKH` (OPEN) and
  `MonoKeep` at `DI` (OPEN, EXECUTED by `checks/Ska/UnaryEndCheck.lean`, `gateM`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The steps at `DI`** from the open `+sect` facts: `kuStepsGS_of` with every proved `di_*` plugged
in (the assembly of `runEndDPV_at`, which is `runEndDPV_of` at it); track U4: at the whole-subject run's
history (`True`, `runKH`). -/
theorem kuStepsGS_DI {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} (hsect : DISect (S := S) Ck runKH)
    (hrst : DIRst (S := S) Ck) (hck : ∀ (g : CGoalL S) (c : Map (Nat × List Nat)) (γ : Γ), ∃ γ', Ck γ' g c) :
    KUStepsGS S Map (DI (Γ := Γ) (Map := Map)) (fun _ => []) Ck True runKH :=
  kuStepsGS_of (DI := DI) (Rq := fun _ => []) (Ck := Ck)
    di_same
    (fun _ _ _ _ _ _ _ hn _ _ _ ho e D gx => di_forl hn ho e D gx)
    (fun nex R γ Gs s x s' hll e D _ => di_collapse nex R γ Gs s x s' hll e D)
    di_past di_copy di_tail di_split di_into di_simpleNext di_pastIf di_lazyBound di_copyAll di_leaf
    di_hop di_fork
    (fun laz th R γ Gs hth _ s x s' e D gx => di_forkSure laz th R γ Gs hth s x s' e D gx)
    hsect di_hopJoin di_pastFork
    (fun o laz l0 R γ Gs s x s' hll e D _ => di_lazyShut o laz l0 R γ Gs s x s' hll e D)
    (fun nex R γ Gs hth s x s' hll e D _ => di_kerf nex R γ Gs hth s x s' hll e D)
    (fun nex region R γ Gs hn s x s' e D _ => di_softBond nex region R γ Gs hn s x s' e D)
    (fun prol b subNed t aux region R γ Gs s x s' e D _ => di_meanBond prol b subNed t aux region R γ Gs s x s' e D)
    (fun th som laz R γ Gs hth s o s' e D _ => di_mede th som laz R γ Gs hth s o s' e D)
    di_leap
    (fun laz th R γ Gs s _ D => di_drop laz th R γ Gs s D)
    hrst hck

/-- **`DI` at the state the whole-subject finish hands to `+to-straight`** (no ring): `kur_runH` at `DI`
from `di_gen0`, then `+kerf` (`kur_kerfReg`); the kerned register's tree at `+kerf`'s hop is the stack. -/
theorem di_luFin {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    (Kd : KUStepsGS S Map (DI (Γ := Γ) (Map := Map)) (fun _ => []) Ck True runKH) (γ : Γ)
    (Mk : MonoKeep (fun (Gs : List (GEl S Γ)) (g : Comp.Gen Map) => DI Gs (GenSf.ofGen g))) {env : CallEnv}
    (hr : ∀ b, env.ring b = Option.none) {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL S} {g1 : Comp.Gen Map}
    {o sub : Nat} {g : Comp.Gen Map} (h1 : runLCH (S := S) env snd true Option.none nm CGoalL.done [] gen0 = some (nex, g1))
    (h2 : kerf nex g1 = some ((o, sub), g)) :
    DI [(CGoalL.next (ofSure ⟨Need.this sub, HoonSet.empty⟩) (jmp0 o), ([] : List (Lazy S)), γ)] (GenSf.ofGen g) := by
  have K := kur_runH gFam_DI Kd Mk (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps)
    (fun _ => kuStepsS dAx_noD) env hr snd (fun _ => false) nm Option.none [] γ [] CGoalL.done [] goalJ_done
  obtain ⟨l, -, c, hq, hi⟩ := K gen0 nex g1 trivial h1
  have g0 : GXD noD (gen0 : Comp.Gen Map) ([] ++ []) := gxd_of_gxl (gxl_nil _)
  have D1 := hi (di_gen0 γ) g0
  have G : GXD noD g1 ([] ++ sarR nex.laz) := gxd_of_countX g0 l c
  have hj : NoA nex.th := runJ_runLCH env hr snd true nm Option.none CGoalL.done [] gen0 nex g1 goalJ_done h1
  exact (kur_kerfReg Kd dAx_noD (P := LG nex.goal) nex hj (fun _ h => h) [] γ [] g1 (o, sub) g hq h2).2.2.2.2 D1 G

/-- **What `DownPar` of the whole-subject straight asks** (track U3; track U4: at the cond ghost `CondCk`,
whose `DIRst` and `hck` are theorems, `diRst_cond`, `ckAny_cond`): `sect`, the run facts of `+sect` at the
whole-subject run's history (`DISectF` at `runKH`: OPEN; the n-ary side's `DISectF` is reduced to `runLCS2`
facts, which do not apply here); `mono`: the call blocks of `mono` `&` keep `DI` (OPEN, EXECUTED at the 346
states' runs by `checks/Ska/UnaryEndCheck.lean`, `gateM`). -/
structure UnaryDIOpen (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop where
  sect : DISectF (S := S) (Map := Map) (CondCk (S := S)) runKH
  mono : MonoKeep (fun (Gs : List (GEl S (Comp.Gen Map × CGoalL S))) (g : Comp.Gen Map) => DI Gs (GenSf.ofGen g))

/-- **`DownPar` of the `LUFin` state** (`Ska/TotInvUnary.lean`: the run, then `+kerf`; no ring) from the open
steps at `DI` (`UnaryDIOpen`). -/
theorem downPar_luFin (hO : UnaryDIOpen S Map) {env : CallEnv} (hr : ∀ b, env.ring b = Option.none)
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL S} {g1 : Comp.Gen Map} {o sub : Nat} {g : Comp.Gen Map}
    (h1 : runLCH (S := S) env snd true Option.none nm CGoalL.done [] gen0 = some (nex, g1))
    (h2 : kerf nex g1 = some ((o, sub), g)) : Opt.DownPar g.blocks :=
  downPar_of_downParV (di_luFin (kuStepsGS_DI (diSect_of hO.sect) diRst_cond ckAny_cond) (gen0, CGoalL.done) hO.mono
    hr h1 h2).dpv

#check @kuStepsGS_DI
#check @di_luFin
#check @UnaryDIOpen
#check @downPar_luFin
#print axioms downPar_luFin

end Raw
end SkaModel
end Formalization

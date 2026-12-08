import lemmas.Ska.UnaryRunMono
import lemmas.Ska.RawStRunLCH
import lemmas.Ska.BodyKeepRun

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
* **`downPar_luFin`**: `DownPar` of the `LUFin` state from `UnaryDIOpen`; `MonoKeep` at `DI` is the theorem
  `monoKeep_DI` (`UnaryRunMono.lean`, track U5).

Track U5: `DISectF` at `runKH` is reduced as on the n-ary side (`diSectF_of`, `diSectCond_of`, now over the run
kind `Rk`), from `RunOK` of the branch runs (`runOKK_runKH`: `runOK_runLCH` lifted, `runOK_liftS`), so
`UnaryDIOpen` asks the n-ary side's premises: `DISoftAt` (the SAME premise) and `RunCondAt`, `BodyKeepAt`,
`DISectCount` at `runKH`.

Track U6: the three `runKH` premises are EXECUTED on the whole-subject runs (`checks/Ska/SectCountCheck.lean`,
a stack-aware copy of the run with the calculus' goal stack): `RunCondAt` and `BodyKeepAt` hold at every
sub-run of the 346 runs of `checks/Ska/UnaryEndCheck.lean`, `DISectCount` (no drop case any more: `RG.drop`)
at every `+sect` where its antecedent holds (28 runs reach one).  `DISectCond` itself holds there and is
vacuous on these runs (no `+sect` of them threads a definition).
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

/-- **A lifted `CM` run meets its post at every soft map** (track U5) from its `RunOK` at the empty one: the
soft map rides along (`SoftI.keep`: the run keeps every block off the goal's entries, which no `plain` / `last`
is), and the result's entries are new or the goal's, so no `plain` / `last`. -/
theorem runOK_liftS {r : CGoalL S → List Nat → CM Map (NextL S)} (h : RunOK id (fun _ => softNil) r) :
    RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) (fun goal region => liftS (r goal region)) := by
  intro goal region s nex s' e R pre
  obtain ⟨e', hs⟩ := liftS_run e
  have P := h goal region s.g nex s'.g e' R
    ⟨pre.fit, pre.args, pre.ent, softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  show RunPost goal s.g s'.g nex s.soft s'.soft
  rw [hs]
  exact { P with
    soft := pre.soft.keep R P.keep P.fr.bo pre.sep
    grow := fun x hx => Or.inl hx
    sep := fun x hx hp => by
      rcases (P.ent x hx).2.2 with h1 | h1
      · exact absurd (pre.soft.pl hp) (Nat.not_lt.mpr h1)
      · exact pre.sep x hp h1 }

/-- **The whole-subject run's `%6` branch runs meet their post** (track U5): `runOK_runLCH` lifted. -/
theorem runOKK_runKH : RunOKK (S := S) (Map := Map) runKH :=
  fun env snd sup q => runOK_liftS (runOK_runLCH (noRing env) snd true q sup)

/-- **What `DownPar` of the whole-subject straight asks** (track U3; track U4: at the cond ghost `CondCk`,
whose `DIRst` and `hck` are theorems, `diRst_cond`, `ckAny_cond`).  Track U5: its field `mono` (the call blocks
of `mono` `&` keep `DI`) is the theorem `monoKeep_DI`, and its field `sect` (`DISectF` at `runKH`) is reduced as
on the n-ary side (`diSectF_of`, `diSectCond_of` at `runOKK_runKH`) to the n-ary side's premises:
* `soft`: the soft clause where a `%6` arm forks (`DISoftAt`, the SAME premise as the n-ary side's; OPEN);
* `rc`: the run clause of the branch runs (`RunCondAt` at `runKH`; OPEN, EXECUTED at every sub-run of the 346
  unary runs, track U6);
* `bk`: the step facts of the body frame (`BodyStepOpen`, OPEN; the body half EXECUTED at every step, track U7);
  track U9: the body frame of the branch runs (`BodyKeepAt` at `runKH`) is the theorem `bodyKeepAt_runKH` from it;
* `cnt`: the count at `+sect` (`DISectCount` at `runKH`; OPEN, EXECUTED at every `+sect` of those runs with the
  calculus' goal stack, track U6). -/
structure UnaryDIOpen (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] [MapKeys Map] :
    Prop where
  soft : DISoftAt (S := S) (Map := Map)
  rc : RunCondAt (S := S) (Map := Map) runKH
  bk : BodyStepOpen (S := S) (Map := Map)
  cnt : DISectCount (S := S) (Map := Map) (CondCk (S := S)) runKH

/-- **`DownPar` of the `LUFin` state** (`Ska/TotInvUnary.lean`: the run, then `+kerf`; no ring) from the open
steps at `DI` (`UnaryDIOpen`). -/
theorem downPar_luFin [MapKeys Map] (hO : UnaryDIOpen S Map) {env : CallEnv} (hr : ∀ b, env.ring b = Option.none)
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL S} {g1 : Comp.Gen Map} {o sub : Nat} {g : Comp.Gen Map}
    (h1 : runLCH (S := S) env snd true Option.none nm CGoalL.done [] gen0 = some (nex, g1))
    (h2 : kerf nex g1 = some ((o, sub), g)) : Opt.DownPar g.blocks :=
  downPar_of_downParV (di_luFin (kuStepsGS_DI (diSect_of (diSectF_of hO.soft
    (diSectCond_of hO.soft hO.rc (bodyKeepAt_runKH hO.bk) hO.cnt runOKK_runKH) runOKK_runKH)) diRst_cond ckAny_cond)
    (gen0, CGoalL.done)
    monoKeep_DI hr h1 h2).dpv

#check @kuStepsGS_DI
#check @di_luFin
#check @UnaryDIOpen
#check @runOK_liftS
#check @runOKK_runKH
#check @downPar_luFin
#print axioms downPar_luFin

end Raw
end SkaModel
end Formalization

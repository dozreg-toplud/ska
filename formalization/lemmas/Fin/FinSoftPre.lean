import lemmas.Fin.FinAdapt
import lemmas.Fin.FinClsSide
import lemmas.Fin.FinReqNorm
import lemmas.Total.SoftFold

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `SoftPre` of the totality track: what it takes of the state behind `+run` (track FIN, run eighteen)

`Total.SoftPre` (`lemmas/Total/SoftFold.lean`) is the ONE premise left of the steps behind the walk of a compile by
arguments (`finishOpt_of_softPre`, `lemmas/Total/CoerceMid.lean`): at the state s3 behind `+coerce-lazy`, the
invariant of the open calls `PreR`, (TRIES-ANY-RE) `TriesAll`, and `StartOK` of every open call at the entry jump.
Its hypotheses are the STATICS of the compile (`SofOK`, `Hinted`, `Called`, `Axis10`, `PreOptN`) and the three
equations of the steps (the run of `+run` from `gen0`, `+shape-collapse`, `+coerce-lazy`).

This file is the join between that statement and the theorems of the track of the walk (RN1).

* `S1All need s1 nex`: EVERYTHING the fold over `+coerce-lazy` takes of the state `s1` that `+run` hands back
  with the `next` `nex`: thirteen facts (eleven until run twenty-three, which added the two of the normal form,
  `rnorm` and `enorm`), each a theorem of `+run` of the track of the walk TODAY, but under the premises of its
  law (`CodeOK`, `EnvOK`, `SureRead`, `Cls`), not under the statics.  The field comments name the theorem.
* `S1All.walk` (THEOREM): from `S1All` and the two equations behind the run, the checked walk returns with the
  state of the model, and `PreR`, `TriesAll`, `StartOK` hold at s3.  (`s1Pre_of`, `walkIn_of_s1`, `walk_T`: the
  chain of `MemberSteps.walkT_of` of `FinAdapt.lean`, without the later steps of a `MemberSteps`.)
* `s1All_of_cls` (THEOREM): `S1All` under the premises of the law.  So `softPre_cls`: the conclusion of
  `SoftPre` is a THEOREM at every compile whose table and environment have `CodeOK`, `EnvOK`, `SureRead`, `Cls`.
* `SoftPreC`, `softPreC` (THEOREM): `Total.SoftPre` with FIVE premises more is proved: `CodeOK`, `EnvOK`,
  `SureRead`, the socks of the bells of the calls and `%mean`s of the nomm normal, and no bell with a need has a
  `%void` sock.  (`Cls` is no premise: it follows from `Called`, which `SoftPre` has, and the two facts of the
  socks, `Drv.clsSide_of_called`, `Cls.of_side`.)
* `S1Static` (NAMED, NOT PROVED): `S1All` under the statics of `SoftPre`.  `softPre_of_static : S1Static →
  Total.SoftPre` (THEOREM).

**The join, in one line**: `Total.SoftPre` asks under the statics what the track of the walk has under the
premises of its law.  Either `S1Static` is proved (the thirteen facts of `+run` without `CodeOK`, `EnvOK`,
`SureRead`, `Cls`; they are facts of the shape of the code, but today each is read off the closure of the law),
or the consumers of `SoftPre` (`FinishOpt`, `MemberOpt`, the instance of the step of `+optimize`) take the five
premises of `SoftPreC`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-- **Everything the fold over `+coerce-lazy` takes of the state behind `+run`** (`s`, with the `next` `nex`).
Each field is a theorem of `+run` of the track of the walk under `CodeOK`, `EnvOK`, `SureRead`, `Cls`
(`s1All_of_cls`); the name of the theorem is in the comment of the field. -/
structure S1All (need : Bell → Option NeedOrd) (s : GenSf TM) (nex : NextL LS) : Prop where
  /-- the static part (`run_preStS`, `lemmas/RunS/RunSoftLeaves.lean`) -/
  st : PreStS s nex
  /-- the strict cover of every recorded request (`run_reqCov`, `lemmas/RunS/RunSoftShape.lean`) -/
  cov : ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqCov e q
  /-- (REQ-NODES) (`run_reqN`, `lemmas/RunS/RunSoftShape.lean`) -/
  nod : ReqN s
  /-- fact (F) of every recorded request (`run_reqFree`, `lemmas/RunS/RunBondPos.lean`) -/
  rfree : ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqFree s o e q
  /-- the register half of `EntOK.free` (`run_free`, `lemmas/RunS/RunSoftRest.lean`) -/
  free : ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
    HoonMap.get s.sofp x = none → ∀ d ∈ flattenNeed sur.ned, ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
      FreeOf s (PendP s nex.laz) o2 e2 d
  /-- the kind 2 half of `NoPE` (`run_epi`, `lemmas/RunS/RunSoftRest.lean`) -/
  epi : ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
    ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → ∀ ep body, e2.kin = 2 → e2.aux = some (ep, body) → ep ≠ x
  /-- (EPI-DOM) (`run_before`, `lemmas/RunS/RunSoftRest.lean`) -/
  bef : ∀ x e, HoonMap.get s.soft x = some e → e.kin = 2 → ∀ epil body, e.aux = some (epil, body) →
    ¬ Before s x epil nex.th.there
  /-- the pre-record invariant (`run_preR_of_none`, `lemmas/RunS/RunBondPos.lean`) -/
  pre : PreR need s (PendP s nex.laz)
  /-- (REQ-SHAPE) (`run_reqSh`, `lemmas/RunS/RunSoftShape.lean`) -/
  sh : ReqShAll s
  /-- (BOND-POS) (`run_bondPos`, `lemmas/RunS/RunBondPos.lean`) -/
  pos : BondPos s
  /-- the three clauses of an entry at a soft label (`run_entR`, `lemmas/RunS/RunSoftShape.lean`) -/
  entR : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    EntR c.ned p.node e.sure.ned p.pre
  /-- (REQ-NORM): the need of every recorded request is normal (`run_reqNorm`, `lemmas/RunS/RunSoftShape.lean`) -/
  rnorm : ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, NormT q.2.1
  /-- (ENT-NORM): the need of every lazy entry at a soft label is normal (`run_entNorm`,
  `lemmas/RunS/RunSoftShape.lean`) -/
  enorm : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → NormT e.sure.ned

/-- **`S1All` under the premises of the law of the walk**: every field is a theorem of `+run` at the state that a
compile starts from (the adapters of `FinAdapt.lean`, at the equation of the run in the place of a
`MemberSteps`). -/
theorem s1All_of_cls {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    S1All env.need s1 nex where
  st := run_preStS env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  cov := fun o e he q hq => (run_reqCov env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (ReqShAll.none fun x => HoonMap.get_empty x) o e he q hq).1
  nod := run_reqN env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (ReqN.ofNone fun x => HoonMap.get_empty x)
  rfree := run_reqFree env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (fun x => HoonMap.get_empty x)
  free := run_free env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  epi := run_epi env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  bef := run_before env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩ (fun _ => rfl)
  pre := run_preR_of_none env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (fun x => HoonMap.get_empty x)
  sh := run_reqSh env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (ReqShAll.none fun x => HoonMap.get_empty x)
  pos := (run_bondPos env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (ReqN.ofNone fun x => HoonMap.get_empty x) (BondPos.none fun x => HoonMap.get_empty x)
    (RecW.ofNone fun x => HoonMap.get_empty x)).1
  entR := run_entR env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
  rnorm := run_reqNorm env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (fun x => HoonMap.get_empty x)
  enorm := run_entNorm env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex hrun stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩

/-- **`S1Pre` from `S1All`** (`s1Pre_of`). -/
theorem S1All.s1Pre {need : Bell → Option NeedOrd} {s : GenSf TM} {nex : NextL LS} (A : S1All need s nex) :
    S1Pre need s (PendP s nex.laz) nex.th.there nex.laz :=
  s1Pre_of A.st A.cov A.nod A.rfree A.free A.epi A.bef A.pre

/-- **The fold over `+coerce-lazy` from `S1All`**: the checked walk returns with the state of the model, and at
that state `PreR`, `TriesAll` and `StartOK` of every open call at the entry jump hold (the conclusion of
`Total.SoftPre`), (REQ-SHAPE) of the recorded requests (`RI.sh` of the walk; its third conjunct is the fact
`pre` of `RetPre`), and the nodes of the recorded requests of an open call pairwise apart (`ReqsOK.nodes` of
`RI.reqs` of the walk: the first conjunct of (REQ-NODES), kept by every ask; from it the fact `once` of `RetPre`,
run twenty-two). -/
theorem S1All.walk {need : Bell → Option NeedOrd} {s1 : GenSf TM} {nex : NextL LS} (A : S1All need s1 nex)
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hcol : collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    coerceLazyLT nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3) ∧
      (∃ P, PreR need s3 P ∧ TriesAll s3 ∧
        ∀ x e, HoonMap.get s3.soft x = some e → StartOK ⟨s3.g, s3.soft, HoonMap.empty⟩ x e (jmp0 nex.th.there)) ∧
      ReqShAll s3 ∧
      ∀ o e, HoonMap.get s3.soft o = some e → e.req.Pairwise fun a b => NApart a.2.2.1 b.2.2.1 := by
  have R := A.st
  have h1 := A.s1Pre
  have hf := collapseShapeS_fresh hcol
  have hw := walkIn_of_s1 (nedF := nedF) h1 hf.1 hf.2.1 hf.2.2
  have hR1 : RI s1 (PendP s1 nex.laz) :=
    ⟨fun o e he => ReqsOK.mk (A.nod.1 o e he) (A.cov o e he) (A.rfree o e he), A.sh,
      fun o c hc' bO hbO op hop y hy => Or.inl ((BondPos.raw A.pos R.ok o c hc' bO hbO op hop y hy).2)⟩
  have hR2 : RI ⟨g2, s1.soft, s1.sofp⟩ (PendP s1 nex.laz) :=
    (grow_R R.ok hR1 hf.1 0 [] (fun r hr => nomatch hr)).shrink (fun _ _ hh => Or.inl hh)
  have hK : (nex.laz.ents.map (·.o)).Nodup := by
    have := R.keys
    unfold KeysOK entries at this
    rw [List.map_map] at this
    exact this
  obtain ⟨T, P', hW, hX, hRI, -⟩ := walk_T hco hw.1 hR2 R.ok.dom.nodes R.thNoLab hK
    (fun e he => ⟨fun p hp c hc' => (A.entR e he p hp c hc').shape,
      fun p hp c hc' q hq => A.nod.2 e.o p hp c hc' q hq, fun p hp c hc' => A.entR e he p hp c hc'⟩)
  exact ⟨T, ⟨P', hW.pre, hW.tries, fun x e he => hX.start HoonMap.empty he (hw.2.1 x)⟩, hRI.sh,
    fun o e he => (hRI.reqs o e he).nodes⟩

/-- **(REQ-NORM) across `+coerce-lazy`, from `S1All`** (run twenty-two; no hypothesis beside `S1All` since run
twenty-three): every request that `+run` recorded has a normal need (the field `rnorm`, (REQ-NORM) at `s1`) and
the sure need of every lazy entry at a soft label is normal (the field `enorm`, (ENT-NORM)), so every recorded
request of every open call of `s3` has a normal need: the fact `norm` of `RetPre`.  The two fields are the walk
track's theorems `run_reqNorm` and `run_entNorm`; the pass inside `+coerce-lazy` is `walk_norm`
(`lemmas/Fin/FinReqNorm.lean`).  "No `%lax`" of the entries at soft labels is `EntOK.nolax`; the block of the
`next` is no soft label. -/
theorem S1All.walkNorm {need : Bell → Option NeedOrd} {s1 : GenSf TM} {nex : NextL LS} (A : S1All need s1 nex)
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    ∀ o c, HoonMap.get s3.soft o = some c → ∀ q ∈ c.req, NormT q.2.1 :=
  walk_norm hco (fun p hp => by have := A.st.thNoLab; rw [this] at hp; cases hp)
    (fun e he p hp => ⟨(A.s1Pre.ents e he).nolax p hp, A.enorm e he p hp⟩) A.rnorm

/-- **The conclusion of `Total.SoftPre` is a theorem under the premises of the law of the walk**: at every
compile whose code table and environment have `CodeOK`, `EnvOK`, `SureRead` and `Cls` of the nomm. -/
theorem softPre_cls {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hcol : collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    ∃ P, PreR env.need s3 P ∧ TriesAll s3 ∧
      ∀ x e, HoonMap.get s3.soft x = some e → StartOK ⟨s3.g, s3.soft, HoonMap.empty⟩ x e (jmp0 nex.th.there) :=
  ((s1All_of_cls (gul := gul) hc hen hsr hcl hrun).walk hcol hco).2.1

/-- **`Total.SoftPre` with the premises of the law of the walk**: `CodeOK` of the table, `EnvOK` and `SureRead`
of the environment, normal socks at the bells of the calls and `%mean`s of the nomm ((CAPE-NORM)), and no `%void`
sock at a bell with a need.  A THEOREM (`softPreC`). -/
def SoftPreC (gul : Noun := A 0) : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
    (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM),
    CodeOK libT code → EnvOK (gul := gul) env (Comp.sndOf code) code → SureRead (gul := gul) env code →
    (∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true) → (∀ a n, env.need a = some n → a.less ≠ Sock.void) →
    Total.SofOK env (Comp.sndOf code) → Total.Hinted env.cod nm → Total.Called env nm → Total.Axis10 nm →
    runModel false env (Comp.sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    Total.PreOptN nex s1 →
    collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
    coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
    ∃ P, PreR env.need s3 P ∧ TriesAll s3 ∧
      ∀ x e, HoonMap.get s3.soft x = some e → StartOK ⟨s3.g, s3.soft, HoonMap.empty⟩ x e (jmp0 nex.th.there)

/-- **`SoftPreC` is a theorem.** -/
theorem softPreC : SoftPreC (gul := gul) := by
  intro env code nm nex s1 cape nedF g2 s3 hc hen hsr hnorm hv _ _ hcal _ hrun _ hcol hco
  exact softPre_cls (gul := gul) hc hen hsr
    (Cls.of_side nm (Drv.clsSide_of_called (fun a n h => ⟨n, h⟩) (fun _ => rfl) hv nm hcal hnorm) none) hrun hcol hco

/-- **(S1-STATIC), NAMED, NOT PROVED: what `Total.SoftPre` takes of the track of the walk.**  `S1All` of the state
that `+run` hands back, under the STATICS of a compile by arguments (the hypotheses of `Total.SoftPre` in front
of its two equations).  The track of the walk has every field under `CodeOK`, `EnvOK`, `SureRead`, `Cls`
(`s1All_of_cls`); under the statics all thirteen are owed.  (Since run eighteen `S1All` under the statics is the
theorem `s1All_env`, `lemmas/Fin/FinSoftStatic.lean`.) -/
def S1Static : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    Total.SofOK env (Comp.sndOf code) → Total.Hinted env.cod nm → Total.Called env nm → Total.Axis10 nm →
    runModel false env (Comp.sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    Total.PreOptN nex s1 → S1All env.need s1 nex

/-- **`Total.SoftPre` from (S1-STATIC).** -/
theorem softPre_of_static (h : S1Static) : Total.SoftPre := by
  intro env code nm nex s1 cape nedF g2 s3 _ _ hsof hh hc ha hrun hpre hcol hco
  exact ((h env code nm nex s1 hsof hh hc ha hrun hpre).walk hcol hco).2.1

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.s1All_of_cls
#print axioms Formalization.SkaModel.RunSpec.S1All.walk
#print axioms Formalization.SkaModel.RunSpec.S1All.walkNorm
#print axioms Formalization.SkaModel.RunSpec.softPre_cls
#print axioms Formalization.SkaModel.RunSpec.softPre_of_static
#print axioms Formalization.SkaModel.RunSpec.softPreC

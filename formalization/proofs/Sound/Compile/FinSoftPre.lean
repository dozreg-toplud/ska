import proofs.Sound.Compile.FinAdapt
import proofs.Sound.Compile.FinClsSide
import proofs.Sound.Compile.FinReqNorm
import proofs.Total.SoftFold

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What the fold behind `+run` takes of the state that `+run` leaves

`Total.SoftPre` (`proofs/Total/SoftFold.lean`) speaks of a compile by arguments behind `+run`: at the state s3 behind
`+coerce-lazy` it asks for the invariant of the open calls `PreR`, for `TriesAll` (`TriesAt` of every open
call), and for `StartOK` of every open call at the entry jump.  This file is the join between that statement and the
facts that the induction over `+run` proves of the state s1 it leaves.

* `S1All mine need s1 nex`: EVERYTHING the fold over `+coerce-lazy` takes of the state `s1` that `+run` hands back
  with the `next` `nex`: thirteen facts, each a theorem about `+run`.  The field comments name the theorem.
* `S1All.walk`: from `S1All` and the two equations behind the run, the checked walk returns with the
  state of the model, and `PreR`, `TriesAll`, `StartOK` hold at s3.
* `s1All_of_cls`: `S1All` under the premises of the law of `+run` (`CodeOK`, `EnvOK`, `SureRead`, `Cls`).

`SoftPre` has only static premises (`SofOK`, `Hinted`, `Called`, `Axis10`, `PreOptN`) and none of the premises of the
law.  `S1All` under static premises is `s1All_static` (`proofs/Sound/Run/RunS1Static.lean`), and `SoftPre` itself is the
theorem `softPre` (`proofs/Sound/Compile/FinSoftStatic.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-- **Everything the fold over `+coerce-lazy` takes of the state behind `+run`** (`s`, with the `next` `nex`).  Each
field is a theorem of `+run` of `proofs/Sound/Run` under `CodeOK`, `EnvOK`, `SureRead`, `Cls` (`s1All_of_cls`); the
name of the theorem is in the comment of the field. -/
structure S1All (mine : Rets) (need : Bell → Option NeedOrd) (s : GenSf TM) (nex : NextL LS) : Prop where
  /-- the static part (`run_preStS`, `proofs/Sound/Run/RunSoftLeaves.lean`) -/
  st : PreStS s nex
  /-- the strict cover of every recorded request (`run_reqCov`, `proofs/Sound/Run/RunSoftShape.lean`) -/
  cov : ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqCov e q
  /-- (REQ-NODES) (`run_reqN`, `proofs/Sound/Run/RunSoftShape.lean`) -/
  nod : ReqN s
  /-- fact (F) of every recorded request (`run_reqFree`, `proofs/Sound/Run/RunBondPos.lean`) -/
  rfree : ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqFree s o e q
  /-- the register half of `EntOK.free` (`run_free`, `proofs/Sound/Run/RunSoftRest.lean`) -/
  free : ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
    HoonMap.get s.sofp x = none → ∀ d ∈ flattenNeed sur.ned, ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
      FreeOf s (PendP s nex.laz) o2 e2 d
  /-- the kind 2 half of `NoPE` (`run_epi`, `proofs/Sound/Run/RunSoftRest.lean`) -/
  epi : ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
    ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → ∀ ep body, e2.kin = 2 → e2.epil = some (ep, body) → ep ≠ x
  /-- (EPI-DOM) (`run_before`, `proofs/Sound/Run/RunSoftRest.lean`) -/
  bef : ∀ x e, HoonMap.get s.soft x = some e → e.kin = 2 → ∀ epil body, e.epil = some (epil, body) →
    ¬ Before s x epil nex.th.there
  /-- the pre-record invariant (`run_preR_of_none`, `proofs/Sound/Run/RunBondPos.lean`) -/
  pre : PreR mine need s (PendP s nex.laz)
  /-- (REQ-SHAPE) (`run_reqSh`, `proofs/Sound/Run/RunSoftShape.lean`) -/
  sh : ReqShAll s
  /-- (BOND-POS) (`run_bondPos`, `proofs/Sound/Run/RunBondPos.lean`) -/
  pos : BondPos s
  /-- the three clauses of an entry at a soft label (`run_entR`, `proofs/Sound/Run/RunSoftShape.lean`) -/
  entR : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    EntR c.ned p.node e.sure.ned p.pre
  /-- (REQ-NORM): the need of every recorded request is normal (`run_reqNorm`, `proofs/Sound/Run/RunSoftShape.lean`) -/
  rnorm : ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, NormT q.2.1
  /-- (ENT-NORM): the need of every lazy entry at a soft label is normal (`run_entNorm`,
  `proofs/Sound/Run/RunSoftShape.lean`) -/
  enorm : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → NormT e.sure.ned

/-- **`S1All` under the premises of the law of the walk**: every field is a theorem of `+run` at the state that a
compile starts from (the adapters of `FinAdapt.lean`, at the equation of the run in the place of a
`MemberSteps`). -/
theorem s1All_of_cls {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm} {nm : Nomm}
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    S1All env.mine env.need s1 nex where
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
theorem S1All.s1Pre {mine : Rets} {need : Bell → Option NeedOrd} {s : GenSf TM} {nex : NextL LS} (A : S1All mine need s nex) :
    S1Pre mine need s (PendP s nex.laz) nex.th.there nex.laz :=
  s1Pre_of A.st A.cov A.nod A.rfree A.free A.epi A.bef A.pre

/-- **The fold over `+coerce-lazy` from `S1All`**: the checked walk returns with the state of the model, and at that
state `PreR`, `TriesAll` and `StartOK` of every open call at the entry jump hold (the conclusion of `Total.SoftPre`),
(REQ-SHAPE) of the recorded requests (`RI.sh` of the walk; its third conjunct is the fact `pre` of `RetPre`), and the
nodes of the recorded requests of an open call pairwise apart (`ReqsOK.nodes` of `RI.reqs` of the walk: the first
conjunct of (REQ-NODES), kept by every ask; from it the fact `once` of `RetPre`). -/
theorem S1All.walk {mine : Rets} {need : Bell → Option NeedOrd} {s1 : GenSf TM} {nex : NextL LS} (A : S1All mine need s1 nex)
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hcol : collapseShapeS nex ⟨cape, hel⟩ fre s1.g = some ((nedF, nex.laz, nex.th.there), g2))
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    coerceLazyLT nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3) ∧
      (∃ P, PreR mine need s3 P ∧ TriesAll s3 ∧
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

/-- **(REQ-NORM) across `+coerce-lazy`, from `S1All`** (no hypothesis beside `S1All`): every request that `+run`
recorded has a normal need (the field `rnorm`, (REQ-NORM) at `s1`) and the sure need of every lazy entry at a soft
label is normal (the field `enorm`, (ENT-NORM)), so every recorded request of every open call of `s3` has a normal
need: the fact `norm` of `RetPre`.  The two fields are the theorems `run_reqNorm` and `run_entNorm`; the pass inside
`+coerce-lazy` is `walk_norm` (`proofs/Sound/Compile/FinReqNorm.lean`).  "No `%lax`" of the entries at soft labels is
`EntOK.nolax`; the block of the `next` is no soft label. -/
theorem S1All.walkNorm {mine : Rets} {need : Bell → Option NeedOrd} {s1 : GenSf TM} {nex : NextL LS} (A : S1All mine need s1 nex)
    {cape : Cape} {nedF : Need} {g2 : Comp.Gen TM} {s3 : GenSf TM}
    (hco : coerceLazyLS nedF cape nex.th.there nex.laz ({ s1 with g := g2 } : GenSf TM) = some ((), s3)) :
    ∀ o c, HoonMap.get s3.soft o = some c → ∀ q ∈ c.req, NormT q.2.1 :=
  walk_norm hco (fun p hp => by have := A.st.thNoLab; rw [this] at hp; cases hp)
    (fun e he p hp => ⟨(A.s1Pre.ents e he).nolax p hp, A.enorm e he p hp⟩) A.rnorm

end Formalization.SkaModel.RunSpec

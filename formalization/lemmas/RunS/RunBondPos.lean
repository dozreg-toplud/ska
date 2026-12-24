import lemmas.RunS.RunSoftShape
import lemmas.RunS.RunEntStep
import lemmas.RunS.RunBondAlg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# (BOND-POS): fact (F) of the recorded requests, by position in the callee's need (track RN1, Fable 5.2,
thirty-third run, 2026-12-21)

Fact (F) of a recorded request (`ReqFree` of `RunSoftTries.lean`, the field `rfree` of `S1Rest`) says that no op
of the body of the block of the bond names a register of the need of a try of the request.  It speaks of the cut
of the request.  This file states the same by POSITION in the callee's need, which is what the gates of a soft
call can keep, and proves that (F) follows:

* `BelowAt cn a node x`: the register `x` stands strictly below the top of the part of the callee's need `cn`
  at the node `node` (the walk of `ShapeAt`, from the axis `a`);
* `ShapeAt.belowAt`, `shape_triesAt`: a register of the need of a try of a need of (ENT-SHAPE) at a node stands
  strictly below the top of the callee's need at that node, and the node is not 0;
* **(BOND-POS)**, `BondPos s`: no op of the body of the block of the bond of an open call names a register that
  stands strictly below the top of the callee's need at the node of a recorded request of the call, or at the
  node of a soft label of the call (a node 0 is no part of the callee's subject and is left out);
* **`reqFree_of_bondPos`**: (BOND-POS) and (REQ-SHAPE) give (F) of every recorded request.

(BOND-POS) is NOT proved of `+run` here: it is a candidate clause, EXECUTED as the rows `s7BondPosR` (the nodes
of the recorded requests) and `s7BondPosL` (the nodes of the soft labels) of the harness H66
(`relink/h66/mkh66.py`); the counts are in section 4.89 of the report.  The clause over the labels is what an
induction over the gates needs: a request is recorded at the node of a label that is retired (or under it), so
the half over the requests alone is not kept by a step.  Why it is kept, read and not proved: a gate puts into
the bond only ops that name the register at the top of an entry at a label of the call and the registers at the
tops of its halves (`con` of a split), or the registers of the known leaves of the entry (`imm` of `+mede`);
by (ENT-SHAPE) each is the register at the top of the callee's need at a node at or under the node of the label,
or no register of the callee's need at all (row `uGEntDecor` / `uNEntDecor` of H66); the callee's need names no
register twice (`CallShape.nodup`), and the nodes of the other labels and of the recorded requests are apart
from the node of the label ((NODES), (LAB-REQ) of `ReqN`).
Since the thirty-fourth run the pure theory that was written here (`BelowAt`, `TopAt`, `RegAt` and their algebra,
`EntR.split`, `softSplit_entR`, `softInto_entR`) is in `RunEntStep.lean`, upstream of the gate specs, and the clauses
`EntR` are in the class of entries (`EntQ` of `RunNext.lean`; `run_entR` of `RunSoftShape.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-- **Every register of the need of a try of a need of (ENT-SHAPE) stands strictly below the top of the
callee's need at the node, and the node is not 0** (`shape_tries` by position). -/
theorem shape_triesAt (sur : NeedOrd) (k : Sock) (cn : Need) (node : Nat) :
    ∀ (e : Need) (pre : Nat), ShapeE cn node e pre →
    ∀ x ∈ triesRegs (cutTops sur k e node pre), node ≠ 0 ∧ BelowAt cn 1 node x
  | Need.none, pre, _, x, hx => by rw [cutTops] at hx; cases hx
  | Need.lax _ _ _ _, pre, _, x, hx => by rw [cutTops] at hx; cases hx
  | Need.this r, pre, _, x, hx => by
    by_cases h1 : pre = 1
    · subst h1; rw [triesRegs_this] at hx; cases hx
    · rw [cutTops, if_neg (fun hc => h1 hc.2)] at hx; cases hx
  | Need.pair h t, pre, hs, x, hx => by
    by_cases hn : node = 0
    · subst hn; rw [cutTops_zero] at hx; cases hx
    rw [ShapeE] at hs
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · exact absurd rfl hn
    · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl] at hx
      cases hx
    · exact ⟨hn, ShapeAt.belowAt cn 1 node _ hs x (tries_inner sur k _ _ x hx)⟩
    · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1] at hx
      by_cases h0 : pre = 0
      · rw [if_pos h0] at hx; cases hx
      · rw [if_neg h0] at hx
        rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · rw [if_pos hc] at hx; exact shape_triesAt sur k cn node h (mas pre) hs x hx
        · rw [if_neg hc] at hx; exact shape_triesAt sur k cn node t (mas pre) hs x hx
  | Need.both r h t, pre, hs, x, hx => by
    by_cases hn : node = 0
    · subst hn; rw [cutTops_zero] at hx; cases hx
    rw [ShapeE] at hs
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · exact absurd rfl hn
    · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl] at hx
      cases hx
    · exact ⟨hn, ShapeAt.belowAt cn 1 node _ hs x (tries_inner sur k _ _ x hx)⟩
    · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1] at hx
      by_cases h0 : pre = 0
      · rw [if_pos h0] at hx; cases hx
      · rw [if_neg h0] at hx
        rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · rw [if_pos hc] at hx; exact shape_triesAt sur k cn node h (mas pre) hs x hx
        · rw [if_neg hc] at hx; exact shape_triesAt sur k cn node t (mas pre) hs x hx

/-- A state with no soft call open has (BOND-POS). -/
theorem BondPos.none {s : GenSf TM} (h : SoftNone s) : BondPos s :=
  fun o c hc => by rw [h o] at hc; cases hc

/-- **(BOND-POS) of the raw blocks**: a register strictly below a top of the callee's need is no proxy, so an op
of the raw block that names it names it in the open code. -/
theorem BondPos.raw {s : GenSf TM} (hB : BondPos s) (hok : StOK s) :
    ∀ o c, HoonMap.get s.soft o = some c → ∀ bO, HoonMap.get s.g.blocks o = some bO →
      ∀ op ∈ bO.body, ∀ y ∈ Opt.poleRegs op,
        (∀ q ∈ c.req, q.2.2.1 ≠ 0 → ¬ BelowAt c.ned 1 q.2.2.1 y) ∧
        ∀ l p, HoonMap.get s.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c.ned 1 p.node y := by
  intro o c hc bO hbO op hop y hy
  have hfix : ∀ n, BelowAt c.ned 1 n y → unproxy s.g.cond y = y := fun n hbel =>
    unproxy_fix ((hok.dom.shape o c hc).nprox y (inner_sub c.ned y (BelowAt.inner c.ned 1 n y hbel)))
  have hU := hB o c hc (renBlob (unproxy s.g.cond) bO) (by rw [get_unpM, hbO]; rfl)
    (renPole (unproxy s.g.cond) op) (List.mem_map_of_mem hop)
  refine ⟨fun q hq hq0 hbel => ?_, fun l p hl hpo hp0 hbel => ?_⟩
  · exact (hU y (by rw [poleRegs_renPole]; exact List.mem_map.2 ⟨y, hy, hfix _ hbel⟩)).1 q hq hq0 hbel
  · exact (hU y (by rw [poleRegs_renPole]; exact List.mem_map.2 ⟨y, hy, hfix _ hbel⟩)).2 l p hl hpo hp0 hbel

/-- **Fact (F) of every recorded request from (BOND-POS) and (REQ-SHAPE)**: the field `rfree` of `S1Rest`
(`lemmas/Fin/FinAdapt.lean`) at a state of (BOND-POS). -/
theorem reqFree_of_bondPos {s : GenSf TM} (hB : BondPos s) (hok : StOK s) (hS : ReqShAll s) :
    ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqFree s o e q := by
  intro o e he q hq bO hbO op hop x hx hxt
  have h := shape_triesAt e.sur e.b.less e.ned q.2.2.1 q.2.1 q.2.2.2 (hS o e he q hq).1 x hxt
  exact (hB.raw hok o e he bO hbO op hop x hx).1 q hq h.1 h.2

/-- **(BOND-POS) IS A THEOREM OF `+run`** (run 34): in the state that `+run` toward `%done` hands back, at every
nomm of `Cls`, `mono` `|`, from a state that has it with (REQ-NODES) (the first state has no soft call), no op of
the open code of the block of the bond of an open call names a register strictly below a top of the callee's
need at the node of a recorded request or of a soft label of the call.  From the (OWN) frame of the law
(`Post.own.old`, its conjunct `BK`), with the pure facts `bAlg`.

**(REC-W) IS A THEOREM OF `+run`** (run 40): the same conjunct `BK` carries (REC-W) since the fortieth run, so
the state handed back has it too: the registers of the records of an open call are distinct, and no op of the
block of its bond writes one. -/
theorem run_bondPos (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hR : ReqN s0) (hB : BondPos s0) (hW : RecW s0) :
    BondPos s1 ∧ RecW s1 := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (gul := gul) (ans := default) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial (EnvIf.any _) hok
    trivial hpre
  exact H.2.1.own.old.2.2.2 bAlg hR ⟨hB, hW⟩

/-- **Fact (F) of every recorded request IS A THEOREM OF `+run`** (run 34): in the state that `+run` toward
`%done` hands back from a state with no soft call open, no op of the body of the block of the bond of an open
call names a register of the need of a try of a recorded request of the call.  It was the field `rfree` of
`S1Rest`. -/
theorem run_reqFree (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : SoftNone s0) :
    ∀ o e, HoonMap.get s1.soft o = some e → ∀ q ∈ e.req, ReqFree s1 o e q := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  have H := (closesPA (gul := gul) (ans := default) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial (EnvIf.any _) hok
    trivial hpre
  exact reqFree_of_bondPos
    (run_bondPos env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre (ReqN.ofNone h0) (BondPos.none h0)
      (RecW.ofNone h0)).1
    H.2.1.ok (H.2.1.own.old.2.1.1 (ReqShAll.none h0))

/-- **(ENV) IS A THEOREM OF `+run`** (run 40): in the state that `+run` toward `%done` hands back from a state
that has it, the record of every open call that is not a deferred `%mean` holds the need of its callee in
`env.need`.  It is the slot `pre` of the laws at `mono` `|` (`EnvIf Ev env.need`, here at `Ev := True`): an old
record keeps its callee, need and kind (`RecK`, from the frame of the recorded requests), and a call is born with
the need that the model read in `env.need` (`EnvIf.born`).  It was the premise `henv` of `run_preR_of`. -/
theorem run_envSoft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hE0 : EnvSoft env.need s0) :
    EnvSoft env.need s1 := by
  have h' : runLCS2 env snd none nm CGoalL.done region s0 = some (nex, s1) := by
    simpa [runModel] using h
  exact ((closesPA (gul := gul) (ans := default) (Ev := True) env snd code hc hen hsr hcl).flat CGoalL.done region s0 s1 nex h' trivial
    (fun _ => hE0) hok trivial hpre).1 trivial

/-- **`S1Rest.pre` IS A THEOREM OF `+run`** (run 40): the pre-record invariant at the state that `+run` toward
`%done` hands back.  The clause `env` of `CallS` of every open call is (ENV) (`run_envSoft`, the slot `pre` of the
laws).  The facts of `last` and `plain` of every open call are (CHAIN), a clause of
the post of every law since the fortieth run (`Post.chainAll`); the START state owes it (`hC0`), from `SoftNone`.  The two write facts of the records (`hnd`, `hRD` of
`preR_of`) are (REC-W) of the state handed back, a theorem since the fortieth run (`run_bondPos`, the frame `BK`
of every law).  (FAM-HOME) and (PEND-FAM) of the state handed back are the field `fam` of the post since the
thirty-ninth run.  What the START state owes: (FAM-HOME), (REQ-NODES), (BOND-POS), (REC-W), (CHAIN), (ENV), all
six from `SoftNone` (`run_preR_of_none`).  The facts of the pending registers are `run_pend`; the labels are
`StOK`. -/
theorem run_preR_of (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (hF0 : FamHome s0) (hR0 : ReqN s0) (hB0 : BondPos s0) (hW0 : RecW s0) (hC0 : Chain s0)
    (hE0 : EnvSoft env.need s0) :
    PreR env.need s1 (PendP s1 nex.laz) := by
  have henv := run_envSoft (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre hE0
  obtain ⟨a1, a2, a3, a4⟩ := run_pend (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre
  have P := (run_done_post (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre).1
  have hC1 : Chain s1 := P.chainAll hok hC0 (fun t ht _ => (ht : False).elim)
  have hS : ∀ o e, HoonMap.get s1.soft o = some e → CallS env.need s1 o e :=
    fun o e he => callS_of P.ok hC1 he (henv o e he)
  obtain ⟨⟨hF, _, hP⟩, _⟩ := P.fam hF0
  obtain ⟨hnd, hRD⟩ := recW_iff.1
    (run_bondPos env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre hR0 hB0 hW0).2
  exact preR_of_fam P.ok hF hP hS hnd hRD a1 a2 a3 a4

/-- `run_preR_of` from a state with no soft call open. -/
theorem run_preR_of_none (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : SoftNone s0) :
    PreR env.need s1 (PendP s1 nex.laz) :=
  run_preR_of (gul := gul) env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre (FamHome.ofNone h0) (ReqN.ofNone h0)
    (BondPos.none h0) (RecW.ofNone h0) (Chain.ofNone h0) (EnvSoft.ofNone h0)

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms run_bondPos
open Formalization.SkaModel.RunSpec in
#print axioms run_preR_of
open Formalization.SkaModel.RunSpec in
#print axioms run_preR_of_none

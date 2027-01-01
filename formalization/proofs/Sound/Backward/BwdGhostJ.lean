import proofs.Sound.Backward.BwdInvJ
import proofs.Sound.Compile.FinGhostTab
import proofs.Total.NeedKeepsI
import proofs.Sound.Backward.BwdGhostRun
import proofs.Sound.Backward.BwdLiftContract

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The joint ghost table: at every library and every scry gate

A ghost table is a table of straights by arguments, kept next to the state in the proof, from which nothing is
removed (`proofs/Sound/Compile/FinGhostTab.lean`).  A library is the four things that the models take from hoon.hoon
without modelling them.

`ContractFwdAt` and `ContractBwd` (`proofs/Sound/Interpreter/Contract.lean`) quantify over the scry gate INSIDE, so
`BellContractAt lib N b mono c` speaks of every gate; the backward half is proved through the libraries
`totL k lib`, so it reads the facts of the compile at every library too.  Facts at ONE library and ONE gate are not
enough for either half (at the gate `A 0` a `%12` always crashes, so `NaryOK`, (SURE-READ), `Fits` say nothing behind
it).  This file has the statements at every library and gate, with ONE ghost table for
all of them (the table is "the cache of the run, then the old table": it depends on neither):

* `GhostJ pk st Q`, `GhostTabJ st Q`: `GhostAt` and `GhostTab` of `FinGhostTab.lean` at every library (as the library of
  the section that they read) and every gate.
* `NeedKeepsJ pk` and `needKeepsJ`: the needs a `%dire` answers with only grow, at the joint invariant.  It is
  `Total.needKeepsI` after `InvJ.at`, since its conclusion names no gate.
* `ghostJ_emptyN`: the empty table is a joint ghost table of the empty state.
* `NaryBornL st Q P b s gul`, `MonoBornL st Q P b s gul`: what is known of an entry at the state where it is made, with ONE
  environment that is right at every library (`NaryOKBL`, `MonoOKBL` of `BwdLiftTop.lean`).
* `NaryCodeL lib pk tab`, `MonoCodeL lib pk tab`: an entry that is made at a state satisfies the contract at the needs the
  poke answers with.  Statements here.  They are proved at the pokes of the model in two halves: forward
  `naryCodeFwdL`, `monoCodeFwdL` (`proofs/Sound/Compile/FwdCode.lean`), backward `naryCodeBwdL`, `monoCodeBwdL`
  (`BwdToneCode.lean`).
* `InvJ.codeOK`: `CodeOK` at every library, of the table of the driver read off a state with the joint invariant.
* `InvJ.needDet`, `InvJ.needDetT`: the reference gives equal outcomes at two subjects that agree on the need, in
  its two directions, at every gate, at the needs of a joint ghost table.
-/

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-! ## The joint forms -/

/-- **`Q` is a ghost table of `st` under `pk`, at every library and gate.** -/
def GhostJ (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H)
    (Q : Bell → Option (Straight TM)) : Prop :=
  ∀ (lib' : Lib) (gul : Noun), @GhostAt lib' ⟨⟩ M _ H pk st Q gul

/-- The clauses (a), (c), (r) of the ghost table at every library and gate. -/
def GhostTabJ (st : StX M H) (Q : Bell → Option (Straight TM)) : Prop :=
  ∀ (lib' : Lib) (gul : Noun), @GhostTab lib' ⟨⟩ M _ H st Q gul

/-- The joint ghost table has the clauses (a), (c), (r) at every library and gate. -/
theorem GhostJ.tab {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (h : GhostJ pk st Q) : GhostTabJ st Q :=
  fun lib' gul => @GhostAt.toGhostTab lib' ⟨⟩ M _ H pk st Q gul (h lib' gul)

/-- **The empty table is a joint ghost table of the empty state.** -/
theorem ghostJ_emptyN (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs)
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (hot : H) :
    GhostJ (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) (fun _ => none) :=
  fun lib' gul => @ghostAt_emptyN lib' ⟨⟩ M _ H gul A0 lib' env fold frozen opt hot

/-! ## The births with one environment at every library -/

/-- **An entry by arguments at its birth, with what the converse takes**: `NaryBorn` at `NaryOKBL`: one environment of
the compile that is right at every library, with (PURE-T) and (SURE-READ-T).  `P` is a table of shapes that has the
shapes the compile read (`rets.cache` of that environment). -/
def NaryBornL (st : StX M H) (Q : Bell → Option (Straight TM)) (P : RetsOf) (b : Bell) (s : Straight TM)
    (gul : Noun) : Prop :=
  ∃ (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit),
    SccT st.long.code (sccX sccFuelX st.long sccs scc) ∧ ∃ nm : Nomm,
      (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).inl b = some nm ∧
      RunSpec.NaryOKBL (gul := gul) (gneed Q) P (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).code b nm s

/-- **An entry by subject at its birth, with what the converse takes**: `MonoBorn` at `MonoOKBL`. -/
def MonoBornL (st : StX M H) (Q : Bell → Option (Straight TM)) (P : RetsOf) (b : Bell) (s : Straight TM)
    (gul : Noun) : Prop :=
  ∃ nm : Nomm, realOf st.long.code b = some nm ∧
    RunSpec.MonoOKBL (gul := gul) (gneed Q) P (realOf st.long.code) nm s

/-- **(NARY-CODE) with the births that the converse takes**.  A statement here.  At the pokes of the instance it
is proved in two halves, forward by `naryCodeFwdL` (`proofs/Sound/Compile/FwdCode.lean`) and backward by
`naryCodeBwdL` (`BwdToneCode.lean`).  The hypothesis on the birth is
`NaryBornL` at every gate.  It is the statement that the backward half can be proved against, since that half
takes `NaryOKBL` at every gate.  `tab` is the table of shapes that code is compiled against, read off a state
(the table `tab` of `Sound`, `proofs/Sound/Interpreter/Contract.lean`). -/
def NaryCodeL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (tab : StX M H → RetsOf) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Q b = some s → (∀ gul, NaryBornL st Q (tab st) b s gul) →
      BellContractAt lib (SkaModel.needOf pk st) (tab st) b false s

/-- **(MONO-CODE) with the births that the converse takes**.  A statement here.  At the pokes of the instance it
is proved in two halves, by `monoCodeFwdL` (`proofs/Sound/Compile/FwdCode.lean`) and `monoCodeBwdL`
(`BwdToneCode.lean`). -/
def MonoCodeL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (tab : StX M H → RetsOf) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Treap.get st.cache.mono b = some s → (∀ gul, MonoBornL st Q (tab st) b s gul) →
      BellContractAt lib (SkaModel.needOf pk st) (tab st) b true s

/-- **The table of shapes has every bell of the code table**, at the states with the joint invariant.  A
statement here: the two halves of the code statements take it of the table `tab` they are stated at (the oracles
they are proved against pack the product of every call by arguments, so they read a shape of every bell with
code).  At the instance the table is `+rets-scc` at the SCC of the bell, which returns at every bell of the code
table (`shapeAt_isSome`, `proofs/Sound/Rets/RetsShape.lean`). -/
def TabCover (tab : StX M H → RetsOf) : Prop :=
  ∀ st : StX M H, InvJ st → ∀ b nm, realOf st.long.code b = some nm → ∃ x, tab st b = some x

/-! ## (NEED-KEEPS) at the joint invariant: a wrapper -/

/-- **(NEED-KEEPS) at the joint invariant**: the needs a `%dire` answers with only grow over a `%dire` and a
`%full` poke. -/
structure NeedKeepsJ (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop where
  dire : ∀ st b m p st', InvJ st → pk st (Ovum.dire b m) = some (p, st') →
    SkaModel.needOf pk st ≤ SkaModel.needOf pk st'
  full : ∀ st s f p st', InvJ st → pk st (Ovum.full s f) = some (p, st') →
    SkaModel.needOf pk st ≤ SkaModel.needOf pk st'

/-- `NeedKeeps` at any gate gives the joint form: its conclusion names no gate. -/
theorem NeedKeeps.toJ {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {gul : Noun}
    (h : NeedKeeps (gul := gul) pk) : NeedKeepsJ pk :=
  ⟨fun st b m p st' hI hp => h.dire st b m p st' (hI.at gul) hp,
    fun st s f p st' hI hp => h.full st s f p st' (hI.at gul) hp⟩

/-- **(NEED-KEEPS) at the joint invariant, at the instance**: `needKeepsI`. -/
theorem needKeepsJ (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) :
    NeedKeepsJ (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) :=
  (Total.needKeepsI (gul := A 0) A0 hsoft hW hWN hF).toFin.toJ

/-! ## Two inputs of the backward clause from the joint invariant -/

/-- `InvK` (the memo, `CodeOKS` of the code table) at every library, from the joint invariant. -/
theorem InvJ.invK {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st) (lib' : Lib) : InvK lib' st.long :=
  @InvP.invK lib' ⟨⟩ M _ st.long (A 0)
    (@InvPS.invP lib' ⟨⟩ M _ st.long (A 0) (@InvM.ps lib' ⟨⟩ M _ H lib' st (A 0) (h lib' (A 0))))

/-- **`CodeOK` at every library** of the table of the driver read off a state with the joint invariant. -/
theorem InvJ.codeOK {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st) (lib' : Lib) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    CodeOK lib' (tabX fS st.long st.jets sccs scc inl).code :=
  (codeOKS_tabX (h.invK lib') fS st.jets sccs scc inl).toCodeOK

/-- **(NEED-DET) at every gate** of the code table of a state with the joint invariant, at the needs of a joint ghost
table: `needDet_real` (at every gate since `det_twelve` is) at the clause `ent` of the table. -/
theorem InvJ.needDet {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st)
    {Q : Bell → Option (Straight TM)} (hQ : GhostTabJ st Q) (gul : Noun) :
    NeedDet (gul := gul) (realOf st.long.code) (gneed Q) :=
  needDet_real (h.invK libS) (hQ libS gul).ent

/-- **(NEED-DET-T) at every gate**, the same way (`needDetT_real`). -/
theorem InvJ.needDetT {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st)
    {Q : Bell → Option (Straight TM)} (hQ : GhostTabJ st Q) (gul : Noun) :
    NeedDetT (gul := gul) (realOf st.long.code) (gneed Q) :=
  needDetT_real (h.invK libS) (hQ libS gul).ent

end QRet
end SkaModel
end Formalization

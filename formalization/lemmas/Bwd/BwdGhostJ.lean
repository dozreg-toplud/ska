import lemmas.Bwd.BwdInvJ
import lemmas.Fin.FinGapC
import lemmas.Total.NeedKeepsI

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The joint ghost table: at every library and every scry gate (track BWD, run four)

`ContractFwdAt` and `ContractBwd` (`lemmas/Ska/Contract.lean`) quantify over the scry gate INSIDE, so
`BellContractAt lib N b mono c` speaks of every gate; the backward half is proved through the libraries
`totL k lib`, so it reads the facts of the compile at every library too.  FIN's `NaryCode` / `MonoCode`
(`lemmas/Fin/FinGapC.lean`) take `InvM`, `GhostAt`, `NaryBorn` at ONE library and ONE gate, which is not enough
for either half (at the gate `A 0` a `%12` always crashes, so `NaryOK`, (SURE-READ), `Fits` say nothing behind
it).  The ruling of the coordinator (2026-12-23): the invariant of the top is the joint one, and the hypotheses of
(NARY-CODE), (MONO-CODE) stand at every library and gate.  This file has the STATEMENTS, with ONE ghost table for
all libraries and gates (the table is "the cache of the run, then the old table": it depends on neither):

* `GhostJ pk st Q`, `GhostTabJ st Q`, `NaryBornJ st Q b s`, `MonoBornJ st Q b s`: FIN's `GhostAt`, `GhostTab`,
  `NaryBorn`, `MonoBorn` at every library (as the SECTION library that they read) and every gate.
* `GhostKeepsJ pk`: FIN's `GhostKeeps` at the joint forms, the disjunction "an old entry, or BORN" OUTSIDE the
  quantifier over libraries and gates (the side of an entry is read off the run's cache).  A DEFINITION; its
  instance at the pokes is NOT proved here.  It does not follow from `ghostKeepsG` at each library and gate: there
  the new table is under `∃` per library and gate.  The plan of the proof is in the report of the track, section
  16.7 (the run and the table once, from a statement free of library and gate; the clauses per library and gate).
* `NaryCodeJ lib pk`, `MonoCodeJ lib pk`: the text proposed for the restated (NARY-CODE), (MONO-CODE).
  DEFINITIONS, named hypotheses of the top as FIN's are.
* `NeedKeepsJ pk` and `needKeepsJ`: (NEED-KEEPS) at the joint invariant, a THEOREM at the instance: its
  conclusion names no gate, so it is the totality track's `needKeepsI` after `InvJ.at`.
* `ghostJ_emptyN`: the empty table is a joint ghost table of the empty state.
* `InvJ.codeOK`, `InvJ.folOK`: `CodeOK` at every library and (FOL) at every library and gate, of the table of the
  driver read off a state with the joint invariant: two of the inputs of `contractBwdG_naryB`
  (`BwdLiftContract.lean`), discharged.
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

/-- An entry by arguments at its birth, at every library and gate. -/
def NaryBornJ (st : StX M H) (Q : Bell → Option (Straight TM)) (b : Bell) (s : Straight TM) : Prop :=
  ∀ (lib' : Lib) (gul : Noun), @NaryBorn lib' ⟨⟩ M _ H st Q b s gul

/-- An entry by subject at its birth, at every library and gate. -/
def MonoBornJ (st : StX M H) (Q : Bell → Option (Straight TM)) (b : Bell) (s : Straight TM) : Prop :=
  ∀ (lib' : Lib) (gul : Noun), @MonoBorn lib' ⟨⟩ M _ H st Q b s gul

/-- The joint ghost table at the section's library and a gate. -/
theorem GhostJ.at {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (h : GhostJ pk st Q) (gul : Noun) : GhostAt (gul := gul) pk st Q :=
  h libS gul

/-- The joint ghost table has the clauses (a), (c), (r) at every library and gate. -/
theorem GhostJ.tab {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (h : GhostJ pk st Q) : GhostTabJ st Q :=
  fun lib' gul => @GhostAt.toGhostTab lib' ⟨⟩ M _ H pk st Q gul (h lib' gul)

/-- **The empty table is a joint ghost table of the empty state.** -/
theorem ghostJ_emptyN (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs)
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (hot : H) :
    GhostJ (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) (fun _ => none) :=
  fun lib' gul => @ghostAt_emptyN lib' ⟨⟩ M _ H gul A0 lib' env fold frozen opt hot

/-! ## The step of the joint ghost table: the statement -/

/-- **The step of the joint ghost table over the pokes.**  FIN's `GhostKeeps` with the invariant, the table and
the births at every library and gate, and ONE new table.  The disjunction of the two clauses on entries is outside
the quantifier over libraries and gates.  NAMED, NOT PROVED at the instance (plan: the report, section 16.7). -/
structure GhostKeepsJ (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop where
  dire : ∀ st Q b m p st', InvJ st → GhostJ pk st Q → pk st (Ovum.dire b m) = some (p, st') →
    ∃ Q', GhostTabJ st' Q' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ SkaModel.needOf pk st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ NaryBornJ st' Q' a s) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s → Treap.get st.cache.mono a = some s ∨ MonoBornJ st' Q' a s
  full : ∀ st Q s f p st', InvJ st → GhostJ pk st Q → pk st (Ovum.full s f) = some (p, st') →
    ∃ Q', GhostTabJ st' Q' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ SkaModel.needOf pk st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ NaryBornJ st' Q' a s) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s → Treap.get st.cache.mono a = some s ∨ MonoBornJ st' Q' a s
  fast : ∀ st Q r q p st', InvJ st → GhostJ pk st Q → pk st (Ovum.fast r q) = some (p, st') →
    ∃ Q', GhostTabJ st' Q' ∧
      (Q' = (fun _ => none) ∨ (Q' = Q ∧ SkaModel.needOf pk st' = SkaModel.needOf pk st))

/-! ## (NARY-CODE), (MONO-CODE) at the joint forms: the text proposed -/

/-- **(NARY-CODE) at the joint forms**, NAMED, NOT PROVED: at a state of the pokes with the joint invariant and a
joint ghost table, an entry of the table that is born at this state at every library and gate satisfies the
contract (which speaks of every gate) at the needs the poke answers with. -/
def NaryCodeJ (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Q b = some s → NaryBornJ st Q b s → BellContractAt lib (SkaModel.needOf pk st) b false s

/-- **(MONO-CODE) at the joint forms**, NAMED, NOT PROVED: the same of an entry of `mono.cache` born at this
state. -/
def MonoCodeJ (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Treap.get st.cache.mono b = some s → MonoBornJ st Q b s →
      BellContractAt lib (SkaModel.needOf pk st) b true s

/-- The restated (NARY-CODE) is WEAKER than FIN's at any one gate (more is assumed): FIN's statement at the
section's library and a gate gives it. -/
theorem NaryCode.toJ {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {gul : Noun}
    (h : NaryCode (gul := gul) lib pk) (hl : lib = libS) : NaryCodeJ lib pk :=
  fun st Q hI hQ b s hb hB => h st Q (hl ▸ hI.at gul) (hQ.at gul) b s hb (hB libS gul)

/-- The same for (MONO-CODE). -/
theorem MonoCode.toJ {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {gul : Noun}
    (h : MonoCode (gul := gul) lib pk) (hl : lib = libS) : MonoCodeJ lib pk :=
  fun st Q hI hQ b s hb hB => h st Q (hl ▸ hI.at gul) (hQ.at gul) b s hb (hB libS gul)

/-! ## (NEED-KEEPS) at the joint invariant: a wrapper -/

/-- **(NEED-KEEPS) at the joint invariant**: the needs a `%dire` answers with only grow over a `%dire` and a
`%full` poke. -/
structure NeedKeepsJ (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop where
  dire : ∀ st b m p st', InvJ st → pk st (Ovum.dire b m) = some (p, st') →
    SkaModel.needOf pk st ≤ SkaModel.needOf pk st'
  full : ∀ st s f p st', InvJ st → pk st (Ovum.full s f) = some (p, st') →
    SkaModel.needOf pk st ≤ SkaModel.needOf pk st'

/-- FIN's `NeedKeeps` at any gate gives the joint form: its conclusion names no gate. -/
theorem NeedKeeps.toJ {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {gul : Noun}
    (h : NeedKeeps (gul := gul) pk) : NeedKeepsJ pk :=
  ⟨fun st b m p st' hI hp => h.dire st b m p st' (hI.at gul) hp,
    fun st s f p st' hI hp => h.full st s f p st' (hI.at gul) hp⟩

/-- **(NEED-KEEPS) at the joint invariant, at the instance**: the totality track's `needKeepsI`. -/
theorem needKeepsJ (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) :
    NeedKeepsJ (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) :=
  (Total.needKeepsI (gul := A 0) A0 hrf hsoft hW hWN hF).toFin.toJ

/-! ## Two inputs of the backward clause from the joint invariant -/

/-- `InvK` (the memo, `CodeOKS` of the code table) at every library, from the joint invariant. -/
theorem InvJ.invK {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st) (lib' : Lib) : InvK lib' st.long :=
  @InvP.invK lib' ⟨⟩ M _ _ st.long st.jets (A 0)
    (@InvPS.invP lib' ⟨⟩ M _ _ st.long st.jets (A 0) (@InvM.ps lib' ⟨⟩ M _ H lib' st (A 0) (h lib' (A 0))))

/-- **`CodeOK` at every library** of the table of the driver read off a state with the joint invariant. -/
theorem InvJ.codeOK {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st) (lib' : Lib) (fS : SccFuel M)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    CodeOK lib' (tabX fS st.long st.jets sccs scc inl).code :=
  (codeOKS_tabX (h.invK lib') fS st.jets sccs scc inl).toCodeOK

/-- **(FOL) at every library and gate** of the table of the driver read off a state with the joint invariant. -/
theorem InvJ.folOK {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st) (lib' : Lib) (gul : Noun)
    (fS : SccFuel M) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm) :
    @FolOK lib' ⟨⟩ (tabX fS st.long st.jets sccs scc inl).code gul :=
  @folOK_tabX lib' ⟨⟩ gul M _ _ st.long (h.invK lib') fS st.jets sccs scc inl

end QRet
end SkaModel
end Formalization

open Formalization.SkaModel.QRet in
#print axioms ghostJ_emptyN
open Formalization.SkaModel.QRet in
#print axioms NaryCode.toJ
open Formalization.SkaModel.QRet in
#print axioms needKeepsJ
open Formalization.SkaModel.QRet in
#print axioms InvJ.codeOK
open Formalization.SkaModel.QRet in
#print axioms InvJ.folOK

import lemmas.Bwd.BwdInvJ
import lemmas.Fin.FinGapC
import lemmas.Total.NeedKeepsI
import lemmas.Bwd.BwdGhostRun
import lemmas.Bwd.BwdLiftContract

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
* `NaryBornL st Q b s gul`, `MonoBornL st Q b s gul`: the births with ONE environment that is right at every
  library and with (PURE-T), (SURE-READ-T) of it (`NaryOKBL`, `MonoOKBL` of `BwdLiftTop.lean`): what the backward
  clause takes of an entry (`contractBwdG_naryB`).  `NaryBornL.toJ`, `MonoBornL.toJ`: at every gate they give
  `NaryBornJ`, `MonoBornJ`.  So the clause of `GhostKeepsJ` that serves BOTH halves of the contract is
  `Q a = some s ∨ ∀ gul, NaryBornL st' Q' a s gul`: `GhostKeepsL` below, with `GhostKeepsL.toJ`.  The run-level
  facts for it are `naryOKBL_of_run_made`, `naryOKBL_ghost_step` (`BwdGhostRun.lean`).
* `InvJ.codeOK`, `InvJ.folOK`: `CodeOK` at every library and (FOL) at every library and gate, of the table of the
  driver read off a state with the joint invariant; `InvJ.needDet`, `InvJ.needDetT`: (NEED-DET) and (NEED-DET-T)
  at every gate, at the needs of a joint ghost table.  Four of the inputs of `contractBwdG_naryB`
  (`BwdLiftContract.lean`), discharged.
* `monoBornL_contractBwd`: THE BACKWARD CLAUSE of the contract of an entry by subject born at a state with the
  joint invariant and a joint ghost table, at every scry gate (`ContractBwdG`), from `contractBwdG_monoB`: every
  input is from the joint forms but `hNm` (a bell with code has a need by subject under the poke) and `htr` (the
  clause on the traces).  `naryOKBL_contractBwd`: the same of an entry by arguments whose nomm is the nomm of the
  code table.  `naryOKBL_contractBwdI`: the general case, the birth at the INLINED nomm ((INLINE) through
  `inl_same`, `lemmas/Ska/AnnotSame.lean`), with FIN's (FIN) and the subject's `Fits` at the inlined nomm taken
  as given.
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

/-! ## The births with one environment at every library -/

/-- **An entry by arguments at its birth, with what the converse takes**: FIN's `NaryBorn` at `NaryOKBL`: one
environment of the compile that is right at every library, with (PURE-T) and (SURE-READ-T). -/
def NaryBornL (st : StX M H) (Q : Bell → Option (Straight TM)) (b : Bell) (s : Straight TM) (gul : Noun) : Prop :=
  ∃ (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit),
    SccT st.long.code (sccX sccFuelX st.long sccs scc) ∧ ∃ nm : Nomm,
      (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).inl b = some nm ∧
      RunSpec.NaryOKBL (gul := gul) (gneed Q) (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).code b nm s

/-- **An entry by subject at its birth, with what the converse takes**: FIN's `MonoBorn` at `MonoOKBL`. -/
def MonoBornL (st : StX M H) (Q : Bell → Option (Straight TM)) (b : Bell) (s : Straight TM) (gul : Noun) : Prop :=
  ∃ nm : Nomm, realOf st.long.code b = some nm ∧
    RunSpec.MonoOKBL (gul := gul) (gneed Q) (realOf st.long.code) nm s

/-- The births with one environment give FIN's births at every library and gate. -/
theorem NaryBornL.toJ {st : StX M H} {Q : Bell → Option (Straight TM)} {b : Bell} {s : Straight TM}
    (h : ∀ gul, NaryBornL st Q b s gul) : NaryBornJ st Q b s := by
  intro lib' gul
  obtain ⟨sccs, scc, hT, nm, hi, hN⟩ := h gul
  exact ⟨sccs, scc, hT, nm, hi, Total.NaryOKBL.toNaryOKL hN lib'⟩

/-- The same for an entry by subject. -/
theorem MonoBornL.toJ {st : StX M H} {Q : Bell → Option (Straight TM)} {b : Bell} {s : Straight TM}
    (h : ∀ gul, MonoBornL st Q b s gul) : MonoBornJ st Q b s := by
  intro lib' gul
  obtain ⟨nm, hnm, env, snd, h1, h2, h3, -, -⟩ := h gul
  exact ⟨nm, hnm, env, snd, h1, h2 lib', h3⟩

/-- **The step of the joint ghost table with the births that both halves of the contract take.**  `GhostKeepsJ`
with `NaryBornL`, `MonoBornL` at every gate in the place of `NaryBornJ`, `MonoBornJ`.  NAMED.  At the instance
it is a THEOREM with one more clause of the invariant, (GK-READ-T) (every entry of `sure.cache` is (SURE-READ-T)),
taken before the poke and given behind it: `GhostKeepsLT`, `ghostKeepsLT` (`BwdGhostL.lean`).  This text, without
that clause, is not proved (the environment of a compile reads `sure.cache` of the start cache). -/
structure GhostKeepsL (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop where
  dire : ∀ st Q b m p st', InvJ st → GhostJ pk st Q → pk st (Ovum.dire b m) = some (p, st') →
    ∃ Q', GhostTabJ st' Q' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ SkaModel.needOf pk st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ ∀ gul, NaryBornL st' Q' a s gul) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s →
        Treap.get st.cache.mono a = some s ∨ ∀ gul, MonoBornL st' Q' a s gul
  full : ∀ st Q s f p st', InvJ st → GhostJ pk st Q → pk st (Ovum.full s f) = some (p, st') →
    ∃ Q', GhostTabJ st' Q' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ SkaModel.needOf pk st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ ∀ gul, NaryBornL st' Q' a s gul) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s →
        Treap.get st.cache.mono a = some s ∨ ∀ gul, MonoBornL st' Q' a s gul
  fast : ∀ st Q r q p st', InvJ st → GhostJ pk st Q → pk st (Ovum.fast r q) = some (p, st') →
    ∃ Q', GhostTabJ st' Q' ∧
      (Q' = (fun _ => none) ∨ (Q' = Q ∧ SkaModel.needOf pk st' = SkaModel.needOf pk st))

/-- The step with the stronger births gives the step with FIN's births. -/
theorem GhostKeepsL.toJ {pk : StX M H → Ovum → Option (Prod TM × StX M H)} (h : GhostKeepsL pk) :
    GhostKeepsJ pk where
  dire := fun st Q b m p st' hI hQ hp =>
    let ⟨Q', hT, hn, hb, hm⟩ := h.dire st Q b m p st' hI hQ hp
    ⟨Q', hT, hn, fun a s ha => (hb a s ha).imp id NaryBornL.toJ, fun a s ha => (hm a s ha).imp id MonoBornL.toJ⟩
  full := fun st Q s f p st' hI hQ hp =>
    let ⟨Q', hT, hn, hb, hm⟩ := h.full st Q s f p st' hI hQ hp
    ⟨Q', hT, hn, fun a s ha => (hb a s ha).imp id NaryBornL.toJ, fun a s ha => (hm a s ha).imp id MonoBornL.toJ⟩
  fast := h.fast

/-- **(NARY-CODE) with the births that the converse takes**, NAMED, NOT PROVED: the hypothesis on the birth is
`NaryBornL` at every gate.  Weaker than `NaryCodeJ` (more is assumed, `NaryCodeJ.toL`); it is the statement that
the backward half can be proved against (`contractBwdG_naryB` takes `NaryOKBL` at every gate). -/
def NaryCodeL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Q b = some s → (∀ gul, NaryBornL st Q b s gul) → BellContractAt lib (SkaModel.needOf pk st) b false s

/-- **(MONO-CODE) with the births that the converse takes**, NAMED, NOT PROVED. -/
def MonoCodeL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
    ∀ b s, Treap.get st.cache.mono b = some s → (∀ gul, MonoBornL st Q b s gul) →
      BellContractAt lib (SkaModel.needOf pk st) b true s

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

/-- `NaryCodeJ` gives `NaryCodeL`. -/
theorem NaryCodeJ.toL {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} (h : NaryCodeJ lib pk) :
    NaryCodeL lib pk :=
  fun st Q hI hQ b s hb hB => h st Q hI hQ b s hb (NaryBornL.toJ hB)

/-- `MonoCodeJ` gives `MonoCodeL`. -/
theorem MonoCodeJ.toL {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} (h : MonoCodeJ lib pk) :
    MonoCodeL lib pk :=
  fun st Q hI hQ b s hb hB => h st Q hI hQ b s hb (MonoBornL.toJ hB)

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

/-- **(NEED-DET) at every gate** of the code table of a state with the joint invariant, at the needs of a joint
ghost table: FIN's `needDet_real` (at every gate since `det_twelve` is) at the clause `ent` of the table. -/
theorem InvJ.needDet {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st)
    {Q : Bell → Option (Straight TM)} (hQ : GhostTabJ st Q) (gul : Noun) :
    NeedDet (gul := gul) (realOf st.long.code) (gneed Q) :=
  needDet_real (h.invK libS) (hQ libS gul).ent

/-- **(NEED-DET-T) at every gate**, the same way (FIN's `needDetT_real`). -/
theorem InvJ.needDetT {st : CSt M TM (JX M Total.Regs) H (CRX M)} (h : InvJ st)
    {Q : Bell → Option (Straight TM)} (hQ : GhostTabJ st Q) (gul : Noun) :
    NeedDetT (gul := gul) (realOf st.long.code) (gneed Q) :=
  needDetT_real (h.invK libS) (hQ libS gul).ent

/-! ## The backward clause of (MONO-CODE) at the joint forms -/

/-- **The backward clause of the contract of an entry by subject born at a state with the joint invariant and a
joint ghost table, at every scry gate**: `contractBwdG_monoB` with every input from the joint forms but two named
ones: `hNm` (a bell with code has a need by subject under the poke; FIN's, from `direAnswersN`) and `htr` (the
clause on the traces at every gate, from RN1's law).  This is the backward half of `MonoCodeL` up to the content
of mean frames (`ContractBwdG`; `ToneRel` at the end is not built). -/
theorem monoBornL_contractBwd {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (hI : InvJ st) (hQ : GhostJ pk st Q)
    (hNm : ∀ b nm, realOf st.long.code b = some nm → ∃ nd, SkaModel.needOf pk st b true = some nd)
    {b : Bell} {nm : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nm)
    (hB : ∀ gul, MonoBornL st Q b s gul)
    (htr : ∀ gul : Noun,
      TraceInMonoL (gul := gul) (SkaModel.needOf pk st) (gneed Q) (realOf st.long.code) nm s)
    {x : Noun} (hx : SkaModel.Fits b.less x) :
    ContractBwdG libT (SkaModel.needOf pk st) x b.fol [x] s :=
  contractBwdG_monoB (need := gneed Q) (code := realOf st.long.code)
    (fun lib' => (hI.invK lib').codeOKS.toCodeOK)
    (fun lib' gul => @RunSpec.Drv.CodeOKS.folOK lib' ⟨⟩ gul _ (hI.invK lib').codeOKS)
    (hI.needDet hQ.tab) (hI.needDetT hQ.tab)
    (fun b nd h => (hQ libS (A 0)).ask b nd h) hNm hcb
    (fun gul => by obtain ⟨nm', hnm', h⟩ := hB gul; rw [hcb] at hnm'; cases hnm'; exact h)
    htr hx

/-- **The same of an entry by arguments, where the nomm of the birth is the nomm of the code table** (`hcb`).
`NaryBornL` is at the INLINED nomm of the bell, so this covers a bell where `+inlined` changes nothing; the
general case needs the clause with (INLINE) in the place of `hcb` (the report, section 16.7; not built). -/
theorem naryOKBL_contractBwd {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (hI : InvJ st) (hQ : GhostJ pk st Q)
    (hNm : ∀ b nm, realOf st.long.code b = some nm → ∃ nd, SkaModel.needOf pk st b true = some nd)
    {b : Bell} {nm : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nm)
    (h : ∀ gul : Noun, NaryOKBL (gul := gul) (gneed Q) (realOf st.long.code) b nm s)
    (htr : ∀ gul : Noun,
      TraceInL (gul := gul) (SkaModel.needOf pk st) (gneed Q) (realOf st.long.code) b nm s)
    {x : Noun} {vals : List Noun} (hx : SkaModel.Fits b.less x) (hs : split s.need x = some vals) :
    ContractBwdG libT (SkaModel.needOf pk st) x b.fol vals s :=
  contractBwdG_naryB (need := gneed Q) (code := realOf st.long.code)
    (fun lib' => (hI.invK lib').codeOKS.toCodeOK)
    (fun lib' gul => @RunSpec.Drv.CodeOKS.folOK lib' ⟨⟩ gul _ (hI.invK lib').codeOKS)
    (hI.needDet hQ.tab) (hI.needDetT hQ.tab)
    (fun b nd h => (hQ libS (A 0)).ask b nd h) hNm hcb h htr hx hs

/-- **The backward clause of an entry by arguments compiled from an INLINED nomm, at the joint forms**:
`contractBwdG_naryI` with `CodeOK`, (NEED-DET), (NEED-DET-T) and the clause on the needs from the joint
invariant and the joint ghost table.  `nmc` is the nomm of the code table, `nm` the nomm of the birth, an
annotation of the formula of the bell at its sock (`hin`, (INLINE)).  Named inputs left: `hNm`, `htr` as for the
entry by subject, and two at the inlined nomm: FIN's (FIN) (`hF`) and the subject's `Fits` at every library
(`hf`). -/
theorem naryOKBL_contractBwdI {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st : StX M H}
    {Q : Bell → Option (Straight TM)} (hI : InvJ st) (hQ : GhostJ pk st Q)
    (hNm : ∀ b nm, realOf st.long.code b = some nm → ∃ nd, SkaModel.needOf pk st b true = some nd)
    {b : Bell} {nm nmc : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nmc)
    (hin : Annot libT (realOf st.long.code) (SkaModel.Fits b.less) b.fol nm)
    (h : ∀ gul : Noun, NaryOKBL (gul := gul) (gneed Q) (realOf st.long.code) b nm s)
    (hF : ∀ gul : Noun, FinAt (gul := gul) (gneed Q) (realOf st.long.code) b nm s)
    (htr : ∀ gul : Noun,
      TraceInL (gul := gul) (SkaModel.needOf pk st) (gneed Q) (realOf st.long.code) b nm s)
    {x : Noun} {vals : List Noun} (hx : SkaModel.Fits b.less x)
    (hf : ∀ gul : Noun, FitsL (gul := gul) (realOf st.long.code) nm x) (hs : split s.need x = some vals) :
    ContractBwdG libT (SkaModel.needOf pk st) x b.fol vals s :=
  contractBwdG_naryI (need := gneed Q) (code := realOf st.long.code)
    (fun lib' => (hI.invK lib').codeOKS.toCodeOK)
    (hI.needDet hQ.tab) (hI.needDetT hQ.tab)
    (fun b nd h => (hQ libS (A 0)).ask b nd h) hNm hcb hin h hF htr hx hf hs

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
#print axioms NaryBornL.toJ
open Formalization.SkaModel.QRet in
#print axioms MonoBornL.toJ
open Formalization.SkaModel.QRet in
#print axioms GhostKeepsL.toJ
open Formalization.SkaModel.QRet in
#print axioms NaryCodeJ.toL
open Formalization.SkaModel.QRet in
#print axioms InvJ.codeOK
open Formalization.SkaModel.QRet in
#print axioms InvJ.folOK
open Formalization.SkaModel.QRet in
#print axioms InvJ.needDet
open Formalization.SkaModel.QRet in
#print axioms InvJ.needDetT
open Formalization.SkaModel.QRet in
#print axioms monoBornL_contractBwd
open Formalization.SkaModel.QRet in
#print axioms naryOKBL_contractBwd
open Formalization.SkaModel.QRet in
#print axioms naryOKBL_contractBwdI

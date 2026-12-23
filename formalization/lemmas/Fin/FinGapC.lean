import lemmas.Fin.FinInvC
import lemmas.Fin.FinDetPoke
import lemmas.Total.GapFields
import lemmas.Total.CodeClosed
import lemmas.Total.GhostRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# From the invariant to `Sound` and to `Gap`: the ghost clause, the needs, the named parts (track FIN, run eighteen, task 6)

`Assembly.Gap lib pk InvC` (`lemmas/Assembly.lean`) asks `contract : Sound lib pk InvC` (`lemmas/Ska/Contract.lean`).
`Sound` is `PokeSteps` (the two pokes keep `InvC`, and THE NEED A `%dire` ANSWERS WITH NEVER CHANGES:
`needOf pk st ≤ needOf pk st'`) and two clauses about the code handed out (`dire_code`, `full_code`).  This file
is the path from the parts the tracks have to these fields.  The definitions take a library `lib`; the three tops
(`pokeStepsG` here; `soundG`, `gapG` in `lemmas/Fin/FinGapTop.lean`, which imports the totality track's proof of
(NEED-KEEPS) and track OPT's `step_entry`, and so cannot be this file: `lemmas/Total/NeedKeeps.lean` and
`lemmas/Opt/OptStepInst.lean` import this one) are at the library of the
section, `libT` (since 2026-12-23: the totality track's `NeedKeeps` reads `InvM libT st`), and the assembly takes
`gapG` at the library of `Gap` by `gapG (libS := lib) ..` under `haveI : LibAt lib := ⟨⟩` (the class has no field).

## 1. The ghost clause (G)

`GhostAt pk st Q`: `Q : Bell → Option (Straight TM)` is a table that no cut of the cache touches.  Its clauses (a),
(c), (r) speak of the state alone and are the structure `GhostTab st Q`; (d) speaks of the poke.
* (a) `sub`: it holds `nary.cache`;
* (c) `ent`: every entry is `TreeEnt` at the needs of `Q` (from it, (NEED-DET) is `needDet_real`);
* (r) `rd`: (SURE-READ) of the entries of `sure.cache` (a clause about the state alone; it rides here because this
  is the clause the totality track keeps over the three pokes);
* (d) `ask`: the need of an entry is the need a `%dire` by arguments answers with at `st`, ALSO where the cache was
  cut and the `%dire` compiles again.  It is what the forward clause of the contract reads at a call by arguments
  of the entry's code: the oracle is asked at `argsFor (needOf pk st) a false s` (`OracleFwdAt.call`), the code
  splits by the need of `Q`.

**(k), the contract of the entries: `GhostCon lib pk st Q`** (2026-12-23, in the place of the old clause (b)).
Until then `GhostTab` had (b) `nary`: every entry is `RunSpec.NaryOK` at the needs of `Q`, at every table read off
the state.  `NaryOK` is not known monotone in the code table, so (b) could not be carried over the scan of a `%full`
poke (the totality track's named `GhostScan`).  Now the table holds what `Sound` asks of an entry, and nothing about
how it was compiled:
* `con`: every entry of `Q` satisfies `BellContractAt lib (needOf pk st) b false s`;
* `conM`: every entry of `mono.cache` satisfies `BellContractAt lib (needOf pk st) b true s`.
The contract (`SlackContract`, `lemmas/Ska/Contract.lean`) names no code table and asks `N ≤ ν st` of the needs it is
used at, so it only grows with the needs (`SlackContract.needs_le`), and an entry keeps it over a `%dire` and a
`%full` poke by (NEED-KEEPS).  `NaryOK` / `MonoOK` are turned into the contract ONCE, at the state where the entry
is made: `NaryBorn st Q b s` (at a table read off the state, `NaryOK` of the inlined nomm at the needs of `Q`),
`MonoBorn st Q b s` (`MonoOK` of the nomm of the bell in the code table at the needs of `Q`), and the two NAMED
statements
* `NaryCode lib pk`: at a state with `InvM` and a ghost table, an entry of the table born at this state satisfies
  the contract at the needs the poke answers with;
* `MonoCode lib pk`: the same of an entry of `mono.cache` born at this state.
ONE state, ONE code table in both.  Owners: this track forward, the backward track backward, over RN1's law (the
map of section 3).  `GhostCon` stands BESIDE `GhostAt` (not a field of it), so the text `GhostAt pk st Q` of the
totality track's files is unchanged: `InvG lib pk st := InvM lib st ∧ ∃ Q, GhostAt pk st Q ∧ GhostCon lib pk st Q`.

THEOREMS:
* `SlackContract.needs_le`: the contract only grows with the needs;
* `needOf_live`: the liveness on the instance, from `InvM`: a `%dire` that answers at `st` answers behind a `%dire`
  or a `%full` poke (the totality track's `dire_code`, `full_code`, `direAnswersN`);
* `ghostAt_emptyN`, `ghostCon_emptyN`: the empty table is a ghost table of the empty state, with (k);
* `ghostAt_step`, `ghostAt_fast`: the clause (d) of the table behind a poke, from (d) before it, `NeedKeeps`, and
  what `GhostKeeps` says of the needs of the new table;
* `ghostCon_step`, `ghostCon_fast`: the clause (k) behind a poke: an old entry keeps its contract by (NEED-KEEPS),
  a new one gets it from `NaryCode` / `MonoCode` at the state behind;
* `pokeStepsG`: `PokeSteps` of the instance at `InvG`, from `GhostKeeps`, `NaryCode`, `MonoCode` and `NeedKeeps`.

NAMED, NOT PROVED HERE:
* `NeedKeeps pk`: the needs a `%dire` answers with only grow over a `%dire` and a `%full` poke, under `InvM libT`
  (the second half of `PokeSteps` verbatim).  It is the totality track's THEOREM `needKeepsI`
  (`lemmas/Total/NeedKeepsI.lean`, which imports this file);
* `GhostKeeps lib pk`: the step of the ghost table over the three pokes, see its text below.  All of it but the
  clause (M) on `mono.cache` is the totality track's THEOREM `ghostKeepsI` (`lemmas/Total/GhostKeepsI.lean`), with
  no hypothesis of its own; (M) is open (owners: the totality track for which entry a poke writes into `mono.cache`
  and the unfolding of its `unaryArmX` to `Drv.compileUnary (tabX ..)`; this track's part is the theorem
  `monoOK_of_unary_tabP`, `lemmas/Fin/FinMonoStart.lean`);
* `NaryCode lib pk`, `MonoCode lib pk`: above.

## 2. `Sound` and `Gap` from the named parts

* `DireCode lib pk Inv`, `FullCode lib pk Inv`: the two code clauses of `Sound`, as statements;
* `sound_of_parts`: `Sound` from `PokeSteps` and the two;
* `needOf_pkOf`, `sound_bridge`: `Sound` crosses a bridge (`StBridge`, `lemmas/Total/GapFields.lean`);
* `OptStep lib A Inv` (the distance (OPT), owner: track OPT): the two clauses at the poke that hands out the cache
  entry itself (`pokeSF A some`) give the two clauses at the poke with `optArm passesH`;
* `direCode_of_con`, `fullCode_of_con`, `soundG`, `gapG` (`lemmas/Fin/FinGapTop.lean`): the two clauses AT THE
  CACHE ENTRY are THEOREMS from the clause (k) of the ghost table; `Sound` of the instance at `InvG` and
  `Assembly.Gap` over a bridge from `GhostKeeps`, `NaryCode`, `MonoCode` and `OptStep`.

## 3. What separates the per-straight laws from `DireCode` at the cache entry (the map; no statement is claimed)

The clause to reach is `SlackContract lib N (slackOf m) b m s` of the entry `s` (`lemmas/Ska/Contract.lean`).  The
laws of the tracks are `FinAt` / `FinMonoAt` (`lemmas/Fin/Fin.lean`, `FinMono.lean`), from `RunSpec.NaryOK` /
`MonoOK` by `finAt_of_nary` / `finMonoAt_of_mono`, and the backward track's `FinBwd` / `FinMonoBwd`.

`FinAt` AS A BLACK BOX DOES NOT GIVE THE FORWARD CLAUSE.  It asks `OracleAt O code need fuel 1`
(`lemmas/Run/OracleAt.lean`), whose clause `args` is about EVERY bell and subject on which the reference by nomm
returns below `fuel`; the oracle of `ContractFwdAt` is right only on the runs of `+mink` below the fuel `n` of
THIS run (`OracleFwdAt`), and a bell that this run never calls can cost the reference by nomm little and `+mink`
more than `n` (a folded part).  `OracleAt` also asks that the oracle not see the content of mean frames (`trace`)
and leave the state as it is (`sameAnswer`), which `OracleFwdAt` does not give.  So the forward clause is to be
CONCLUDED AGAIN, with the oracle asked on the calls of this run, not adapted.  The route, with what exists:

1. (FUEL) `+mink` by formula with the fuel `n` to the reference over ANSWERS capped at `n - 1`: `nommA_fwd_cap`
   (`lemmas/Fin/FinNommCap.lean`), a theorem at `libT`, at every gate.
2. The law over answers: the code against an oracle that agrees with the answers, at a variable gate ((GATE)),
   at traces related by `FrameRel` and tones by `ToneRel` ((FRAMES)), with the state threaded (the oracle
   vocabulary).  NOT STATED: it is the law (RUN) over `nommA` (owner: RN1) and the walk from it to the straight
   (owner: this track, the text of `fin_nary` / `fin_mono`).
3. The oracle of `OracleFwdAt` agrees with the capped answers: the converse of 1 on the callee (owner: the backward
   track).
4. (LIB): every statement above at the library of the pill; by the measure of this run no proof of the audit set
   reads a field of `libT`, so it is the threading alone (owner: the backward track's port, one script).
5. (OPT): `OptStep` below.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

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

/-- The state of the instance. -/
abbrev StX (M : Type → Type → Type) (H : Type) : Type := CSt M TM (JX M Total.Regs) H (CRX M)

/-! ## 1. The ghost clause -/

/-- The contract only grows with the needs: its text asks `N ≤ ν st` of the needs it is used at. -/
theorem SlackContract.needs_le {lib : Lib} {N N' : Needs} (hN : N ≤ N') {k : Nat} {b : Bell} {mono : Bool}
    {c : Straight TM} (h : SlackContract lib N k b mono c) : SlackContract lib N' k b mono c :=
  fun s hs args ha =>
    ⟨fun σ Inv ν O n gul ti tm r hle => (h s hs args ha).1 σ Inv ν O n gul ti tm r
        (fun st hI => Needs.le_trans hN (hle st hI)),
     fun σ Inv ν O gul ti tm hle => (h s hs args ha).2 σ Inv ν O gul ti tm
        (fun st hI => Needs.le_trans hN (hle st hI))⟩


/-- **(G), the clauses about the state alone**: (a), (c), (r) of the header. -/
structure GhostTab (st : StX M H) (Q : Bell → Option (Straight TM)) (gul : Noun := A 0) : Prop where
  /-- (a) the table holds the cache by arguments -/
  sub : ∀ b s, Treap.get st.cache.nary b = some s → Q b = some s
  /-- (c) every entry is an entry of the table of trees, at the needs of the table -/
  ent : ∀ b s, Q b = some s → TreeEnt (realOf st.long.code) (gneed Q) (PureS (realOf st.long.code)) b s.need
  /-- (r) (SURE-READ) of the entries of `sure.cache` -/
  rd : ∀ b sur, Treap.get st.cache.rest.sure b = some sur → SureReadAt (gul := gul) (realOf st.long.code) b sur

/-- **(G): `Q` is a ghost table of the state `st` under the poke `pk`.** -/
structure GhostAt (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H)
    (Q : Bell → Option (Straight TM)) (gul : Noun := A 0) : Prop extends GhostTab (gul := gul) st Q where
  /-- (d) the need of an entry is the need a `%dire` by arguments answers with -/
  ask : ∀ b nd, gneed Q b = some nd → needOf pk st b false = some nd

/-- **An entry by arguments at its birth**: at a table read off the state (an `sccs.cache` and an SCC handed that
give every bell its class, `SccT`; two such tables are one, `tabX0_scc`) the bell has an inlined nomm, and the
entry is `NaryOK` of it at the needs of the ghost table.  The state and the ghost table are those of the moment the
entry was made; nothing is said of the entry at a later state. -/
def NaryBorn (st : StX M H) (Q : Bell → Option (Straight TM)) (b : Bell) (s : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∃ (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit),
    SccT st.long.code (sccX sccFuelX st.long sccs scc) ∧ ∃ nm : Nomm,
      (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).inl b = some nm ∧
      RunSpec.NaryOK (gul := gul) (gneed Q) (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).code b nm s

/-- **An entry by subject at its birth**: it is `MonoOK` of the nomm of its bell in the code table of the state,
at the needs of the ghost table (NOT of `nary.cache`: the poke cuts the cache behind the compile, and the compile
by subject read the needs of the cache before the cut; the ghost table holds them). -/
def MonoBorn (st : StX M H) (Q : Bell → Option (Straight TM)) (b : Bell) (s : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∃ nm : Nomm, realOf st.long.code b = some nm ∧ RunSpec.MonoOK (gul := gul) (gneed Q) (realOf st.long.code) nm s

/-- **(NARY-CODE)**, NAMED, NOT PROVED (owner: this track forward, the backward track backward, over RN1's law):
at a state of the pokes with a ghost table, an entry of the table that is born at this state satisfies the
contract at the needs the poke answers with.  ONE state, ONE code table. -/
def NaryCode (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (gul : Noun := A 0) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvM (gul := gul) lib st → GhostAt (gul := gul) pk st Q →
    ∀ b s, Q b = some s → NaryBorn (gul := gul) st Q b s → BellContractAt lib (needOf pk st) b false s

/-- **(MONO-CODE)**, NAMED, NOT PROVED (owners as (NARY-CODE)): the same of an entry of `mono.cache` born at this
state. -/
def MonoCode (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (gul : Noun := A 0) : Prop :=
  ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvM (gul := gul) lib st → GhostAt (gul := gul) pk st Q →
    ∀ b s, Treap.get st.cache.mono b = some s → MonoBorn (gul := gul) st Q b s → BellContractAt lib (needOf pk st) b true s

/-- **(G), the clause (k): the contract of every entry**, of the table and of `mono.cache`, at the needs the poke
answers with at this state.  The contract names no code table and only grows with the needs
(`SlackContract.needs_le`), so an entry keeps it over a poke by (NEED-KEEPS). -/
structure GhostCon (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H)
    (Q : Bell → Option (Straight TM)) : Prop where
  con : ∀ b s, Q b = some s → BellContractAt lib (needOf pk st) b false s
  conM : ∀ b s, Treap.get st.cache.mono b = some s → BellContractAt lib (needOf pk st) b true s

/-- **The step of the ghost table over the pokes.**  A `%dire` and a `%full` poke lead from a ghost table to a
table with the clauses (a), (c), (r) at the state behind, such that
* every need of the new table is a need of the old one or the need a `%dire` by arguments answers with behind;
* every entry of the new table is an entry of the old one or is BORN at the state behind (`NaryBorn`);
* (M) every entry of `mono.cache` behind is an entry before or is BORN at the state behind (`MonoBorn`, at the
  needs of the new table).
A `%fast` poke leads to the empty table, or to the same table with the same answers.
THEOREM at the instance but for (M): the totality track's `ghostKeepsI` (`lemmas/Total/GhostKeepsI.lean`, its
`GhostKeepsR`: this text without (M), with no hypothesis of its own).  (M) is NAMED, NOT PROVED: it goes into the
same proof (`ghost_poke` has the new table and the needs of the run's cache in it) from the totality track's
unfolding of `unaryArmX` to `Drv.compileUnary (tabX ..)` and of which entry a poke writes into `mono.cache`, and
this track's `monoOK_of_unary_tabP` (`lemmas/Fin/FinMonoStart.lean`). -/
structure GhostKeeps (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (gul : Noun := A 0) : Prop where
  dire : ∀ st Q b m p st', InvM (gul := gul) lib st → GhostAt (gul := gul) pk st Q → pk st (Ovum.dire b m) = some (p, st') →
    ∃ Q', GhostTab (gul := gul) st' Q' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ needOf pk st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ NaryBorn (gul := gul) st' Q' a s) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s → Treap.get st.cache.mono a = some s ∨ MonoBorn (gul := gul) st' Q' a s
  full : ∀ st Q s f p st', InvM (gul := gul) lib st → GhostAt (gul := gul) pk st Q → pk st (Ovum.full s f) = some (p, st') →
    ∃ Q', GhostTab (gul := gul) st' Q' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ needOf pk st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ NaryBorn (gul := gul) st' Q' a s) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s → Treap.get st.cache.mono a = some s ∨ MonoBorn (gul := gul) st' Q' a s
  fast : ∀ st Q r q p st', InvM (gul := gul) lib st → GhostAt (gul := gul) pk st Q → pk st (Ovum.fast r q) = some (p, st') →
    ∃ Q', GhostTab (gul := gul) st' Q' ∧ (Q' = (fun _ => none) ∨ (Q' = Q ∧ needOf pk st' = needOf pk st))

/-- **The liveness on the instance**: a `%dire` that answers at a state with `InvM` answers behind a `%dire` or a
`%full` poke.  (An answered bell has code, the code table only grows, a `%dire` at a bell with code answers.) -/
theorem needOf_live (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs lib sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) {st st' : StX M H} {o : Ovum} {p : Prod TM}
    (hI : InvM (gul := gul) lib st) (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    ∀ b m nd, needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st b m = some nd →
      ∃ nd', needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' b m = some nd' := by
  intro b m nd hn
  obtain ⟨b', c, new, st1, hd, -⟩ := needOf_some hn
  obtain ⟨e, he⟩ := (dire_code (stepArms_I A0 env fold frozen) hI.n hd).2.2
  have hle : CodeLe st.long.code st'.long.code := by
    rcases ho with ⟨b2, m2, rfl⟩ | ⟨s, f, rfl⟩
    · rw [(dire_code (stepArms_I A0 env fold frozen) hI.n hp).1]
      exact CodeLe.refl _
    · exact (full_code _ hI.n hp).1
  have hI' : InvXN lib RGN st' := by
    rcases ho with ⟨b2, m2, rfl⟩ | ⟨s, f, rfl⟩
    · exact (pokeKeepsNI A0 hrf hsoft hW hWN hF _).dire st b2 m2 p st' hI.n hp
    · exact (pokeKeepsNI A0 hrf hsoft hW hWN hF _).full st s f p st' hI.n hp
  obtain ⟨r, hr⟩ := direAnswersN (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft)
    (memberOpt_of hWN hF) hI' ⟨e, hle b e he⟩ m
  obtain ⟨p', st2⟩ := r
  obtain ⟨-, ⟨c', hc'⟩, -⟩ := dire_code (stepArms_I A0 env fold frozen) hI' hr
  subst hc'
  refine ⟨c'.need, ?_⟩
  unfold needOf
  rw [hr]

/-- **The empty table is a ghost table of the empty state.** -/
theorem ghostAt_emptyN (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (lib : Lib) (env : Env Total.Regs)
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (hot : H) :
    GhostAt (gul := gul) (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) (fun _ => none) where
  sub := fun b s h => by simp [emptyN, Treap.get_empty] at h
  ent := fun b s h => by cases h
  rd := fun b sur h => by simp [emptyN, Treap.get_empty] at h
  ask := fun b nd h => by simp [gneed] at h

/-- **The clause (k) at the empty state**: no entry. -/
theorem ghostCon_emptyN (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (lib : Lib) (env : Env Total.Regs)
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (hot : H) :
    GhostCon lib (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) (fun _ => none) where
  con := fun b s h => by cases h
  conM := fun b s h => by simp [emptyN, Treap.get_empty] at h

/-- **(NEED-KEEPS): the needs a `%dire` answers with only grow over a `%dire` and a `%full` poke**, under `InvM` at
the library of the section: the second half of `PokeSteps`.  NAMED, NOT PROVED (owner: the totality track).  The
text of `Total.NeedKeeps` (`lemmas/Total/NeedKeeps.lean`, which imports this file). -/
structure NeedKeeps (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (gul : Noun := A 0) : Prop where
  dire : ∀ st b m p st', InvM (gul := gul) libT st → pk st (Ovum.dire b m) = some (p, st') → needOf pk st ≤ needOf pk st'
  full : ∀ st s f p st', InvM (gul := gul) libT st → pk st (Ovum.full s f) = some (p, st') → needOf pk st ≤ needOf pk st'

/-- **The clause (d) behind a poke that only adds answers**: a table with (a), (c), (r) at the new state, every need
of which is a need of the old ghost table or the need a `%dire` by arguments answers with at the new state, is a
ghost table of the new state. -/
theorem ghostAt_step {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hQ : GhostAt (gul := gul) pk st Q) (hle : needOf pk st ≤ needOf pk st')
    (hT : GhostTab (gul := gul) st' Q')
    (hk : ∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ needOf pk st' a false = some nd) :
    GhostAt (gul := gul) pk st' Q' :=
  { hT with
    ask := fun a nd h => by
      rcases hk a nd h with h1 | h1
      · exact hle a false nd (hQ.ask a nd h1)
      · exact h1 }

/-- **The clause (d) behind a `%fast` poke**: the empty table, or the same table with the same answers. -/
theorem ghostAt_fast {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hQ : GhostAt (gul := gul) pk st Q) (hT : GhostTab (gul := gul) st' Q')
    (hk : Q' = (fun _ => none) ∨ (Q' = Q ∧ needOf pk st' = needOf pk st)) : GhostAt (gul := gul) pk st' Q' :=
  { hT with
    ask := fun a nd h => by
      rcases hk with rfl | ⟨rfl, he⟩
      · simp [gneed] at h
      · rw [he]
        exact hQ.ask a nd h }

/-- **The clause (k) behind a `%dire` or a `%full` poke**: an old entry keeps its contract by (NEED-KEEPS), a new
one gets it from (NARY-CODE) / (MONO-CODE) at the state behind. -/
theorem ghostCon_step {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hC : NaryCode (gul := gul) lib pk) (hCM : MonoCode (gul := gul) lib pk) (hM' : InvM (gul := gul) lib st')
    (hc : GhostCon lib pk st Q) (hle : needOf pk st ≤ needOf pk st') (hQ' : GhostAt (gul := gul) pk st' Q')
    (hb : ∀ b s, Q' b = some s → Q b = some s ∨ NaryBorn (gul := gul) st' Q' b s)
    (hm : ∀ b s, Treap.get st'.cache.mono b = some s → Treap.get st.cache.mono b = some s ∨ MonoBorn (gul := gul) st' Q' b s) :
    GhostCon lib pk st' Q' where
  con := fun b s h => by
    rcases hb b s h with h1 | h1
    · exact SlackContract.needs_le hle (hc.con b s h1)
    · exact hC st' Q' hM' hQ' b s h h1
  conM := fun b s h => by
    rcases hm b s h with h1 | h1
    · exact SlackContract.needs_le hle (hc.conM b s h1)
    · exact hCM st' Q' hM' hQ' b s h h1

/-- **The clause (k) behind a `%fast` poke**: the table is empty or the same with the same answers, and
`mono.cache` is empty or the same with the same answers. -/
theorem ghostCon_fast {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hc : GhostCon lib pk st Q)
    (hk : Q' = (fun _ => none) ∨ (Q' = Q ∧ needOf pk st' = needOf pk st))
    (hm : (∀ b, Treap.get st'.cache.mono b = none) ∨
      (st'.cache.mono = st.cache.mono ∧ needOf pk st' = needOf pk st)) : GhostCon lib pk st' Q' where
  con := fun b s h => by
    rcases hk with rfl | ⟨rfl, he⟩
    · cases h
    · rw [he]
      exact hc.con b s h
  conM := fun b s h => by
    rcases hm with hn | ⟨hs, he⟩
    · rw [hn b] at h
      cases h
    · rw [he]
      rw [hs] at h
      exact hc.conM b s h

/-- **The invariant of the assembly on states**: the proved parts, a ghost table, and the contract of its
entries. -/
def InvG (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H) (gul : Noun := A 0) : Prop :=
  InvM (gul := gul) lib st ∧ ∃ Q, GhostAt (gul := gul) pk st Q ∧ GhostCon lib pk st Q

/-- **`PokeSteps` of the instance at `InvG`**. -/
theorem pokeStepsG (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hG : GhostKeeps (gul := gul) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hC : NaryCode (gul := gul) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hCM : MonoCode (gul := gul) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hN : NeedKeeps (gul := gul) (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    PokeSteps (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (InvG (gul := gul) (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) where
  dire := fun st b m p st' hI hp => by
    obtain ⟨hM, Q, hQ, hc⟩ := hI
    obtain ⟨Q', hQ', hk, hb, hm⟩ := hG.dire st Q b m p st' hM hQ hp
    have hle := hN.dire st b m p st' hM hp
    have hM' := (pokeKeepsM A0 hrf hsoft hW hWN hF _).dire st b m p st' hM hp
    have hA' := ghostAt_step hQ hle hQ' hk
    exact ⟨⟨hM', Q', hA', ghostCon_step hC hCM hM' hc hle hA' hb hm⟩, hle⟩
  full := fun st s f p st' hI hp => by
    obtain ⟨hM, Q, hQ, hc⟩ := hI
    obtain ⟨Q', hQ', hk, hb, hm⟩ := hG.full st Q s f p st' hM hQ hp
    have hle := hN.full st s f p st' hM hp
    have hM' := (pokeKeepsM A0 hrf hsoft hW hWN hF _).full st s f p st' hM hp
    have hA' := ghostAt_step hQ hle hQ' hk
    exact ⟨⟨hM', Q', hA', ghostCon_step hC hCM hM' hc hle hA' hb hm⟩, hle⟩

/-! ## 2. `Sound` and `Gap` from the named parts -/

section Parts
variable {σ : Type}
variable {gul : Noun}

/-- **The clause `dire_code` of `Sound`**, as a statement. -/
def DireCode (lib : Lib) (pk : σ → Ovum → Option (Prod TM × σ)) (Inv : σ → Prop) : Prop :=
  ∀ st b m p st', Inv st → pk st (Ovum.dire b m) = some (p, st') →
    ∃ b' c new, p = Prod.ir b' c new ∧ BellContractAt lib (needOf pk st') b m c

/-- **The clause `full_code` of `Sound`**, as a statement. -/
def FullCode (lib : Lib) (pk : σ → Ovum → Option (Prod TM × σ)) (Inv : σ → Prop) : Prop :=
  ∀ st s f p st', Inv st → pk st (Ovum.full s f) = some (p, st') →
    ∃ b c new, p = Prod.ir b c new ∧ c.nargs = 1 ∧ c.need = NeedOrd.this ∧
      ContractFwd lib (needOf pk st') s f [s] c ∧ ContractBwd lib (needOf pk st') s f [s] c

/-- `Sound` is `PokeSteps` and the two code clauses. -/
theorem sound_of_parts {lib : Lib} {pk : σ → Ovum → Option (Prod TM × σ)} {Inv : σ → Prop}
    (hs : PokeSteps pk Inv) (hd : DireCode lib pk Inv) (hf : FullCode lib pk Inv) : Sound lib pk Inv :=
  ⟨hs, hd, hf⟩

/-- The needs of a poke on cores are the needs of the poke on states, at the state the core reads as. -/
theorem needOf_pkOf (B : StBridge σ) (pk : σ → Ovum → Option (Prod TM × σ)) {cr : Noun} {st : σ}
    (hd : B.dec cr = some st) : needOf (pkOf B pk) cr = needOf pk st := by
  funext b m
  unfold needOf pkOf
  rw [hd]
  simp only [Option.bind_some]
  cases h : pk st (Ovum.dire b m) with
  | none => rfl
  | some r =>
    obtain ⟨p, st'⟩ := r
    cases p <;> rfl

/-- **`Sound` crosses a bridge**: the contract of the poke on states is the contract of the poke on cores. -/
theorem sound_bridge (B : StBridge σ) {lib : Lib} {pk : σ → Ovum → Option (Prod TM × σ)} {Inv : σ → Prop}
    (h : Sound lib pk Inv) : Sound lib (pkOf B pk) (InvOf B Inv) where
  dire := fun cr b m p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkOf_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.dire st b m p st' hI hp1
    refine ⟨⟨st', B.dec_enc cr st st' hd, h1.1⟩, ?_⟩
    rw [needOf_pkOf B pk hd, needOf_pkOf B pk (B.dec_enc cr st st' hd)]
    exact h1.2
  full := fun cr s f p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkOf_some hp
    rw [hd] at hd1
    cases hd1
    have h1 := h.full st s f p st' hI hp1
    refine ⟨⟨st', B.dec_enc cr st st' hd, h1.1⟩, ?_⟩
    rw [needOf_pkOf B pk hd, needOf_pkOf B pk (B.dec_enc cr st st' hd)]
    exact h1.2
  dire_code := fun cr b m p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkOf_some hp
    rw [hd] at hd1
    cases hd1
    obtain ⟨b', c, new, hpe, hc⟩ := h.dire_code st b m p st' hI hp1
    refine ⟨b', c, new, hpe, ?_⟩
    rw [needOf_pkOf B pk (B.dec_enc cr st st' hd)]
    exact hc
  full_code := fun cr s f p cr' hI hp => by
    obtain ⟨st, hd, hI⟩ := hI
    obtain ⟨st1, st', hd1, hp1, rfl⟩ := pkOf_some hp
    rw [hd] at hd1
    cases hd1
    obtain ⟨b, c, new, hpe, h1, h2, h3, h4⟩ := h.full_code st s f p st' hI hp1
    refine ⟨b, c, new, hpe, h1, h2, ?_⟩
    rw [needOf_pkOf B pk (B.dec_enc cr st st' hd)]
    exact ⟨h3, h4⟩

end Parts

/-- **The distance (OPT)** (owner: track OPT), as a statement: where the cache entries that the poke would hand
out with no `+optimize` (`pokeSF A some`) satisfy the two code clauses, what the poke hands out with
`optArm passesH` satisfies them. -/
def OptStep (lib : Lib) (A : Arms M TM (JX M Total.Regs) H (CRX M)) (Inv : StX M H → Prop) : Prop :=
  DireCode lib (pokeSF A some) Inv → FullCode lib (pokeSF A some) Inv →
    DireCode lib (pokeSF A (optArm passesH)) Inv ∧ FullCode lib (pokeSF A (optArm passesH)) Inv

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.needOf_live
#print axioms Formalization.SkaModel.QRet.ghostAt_emptyN
#print axioms Formalization.SkaModel.QRet.ghostAt_step
#print axioms Formalization.SkaModel.QRet.ghostAt_fast
#print axioms Formalization.SkaModel.QRet.SlackContract.needs_le
#print axioms Formalization.SkaModel.QRet.ghostCon_emptyN
#print axioms Formalization.SkaModel.QRet.ghostCon_step
#print axioms Formalization.SkaModel.QRet.ghostCon_fast
#print axioms Formalization.SkaModel.QRet.pokeStepsG
#print axioms Formalization.SkaModel.QRet.needOf_pkOf
#print axioms Formalization.SkaModel.QRet.sound_bridge

import proofs.Sound.Compile.FinCoreInv
import proofs.Sound.Compile.FinDetPoke
import proofs.Top.Assembly
import proofs.Total.DirePoke
import proofs.Total.CodeClosed
import proofs.Total.GhostRun
import proofs.Total.InstanceTypes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The ghost table of a compiler state, and the parts of `Sound`

`Sound lib pk rets tab Inv` (`proofs/Sound/Interpreter/Contract.lean`) is the statement about compiled code that the assembly
(`proofs/Top/Assembly.lean`) asks of a model `pk` of the poke.  It has three parts: `PokeSteps` (the two pokes keep
the invariant, and the needs that a `%dire` answers with and the shapes of the products only grow), and two clauses
which say that the code handed out by a `%dire` and by a `%full` keeps its contract.  The contract of a bell's code is
what the code promises: forward, where the reference returns the code returns the same, and backward the converse.
This file has the vocabulary for the proof of the three parts.  The proof is in `proofs/Sound/Compile/FinSoundJoint.lean`,
at the invariant `InvGL`, which holds at every library and at every scry gate.

## 1. The ghost table

The poke removes some entries of `nary.cache` after a compile, but code that was compiled against them stays.  So the
proof keeps, next to the state, a table `Q : Bell → Option (Straight TM)` of straights by arguments from which nothing
is removed: the ghost table.  `GhostAt pk st Q` says that `Q` is a ghost table of the state `st` under the poke `pk`:

* (a) `sub`: it holds `nary.cache`;
* (c) `ent`: every entry is `TreeEnt` at the needs of `Q` (from this follows that the reference gives equal outcomes
  at two subjects that agree on the need of the entry, `needDet_real`);
* (r) `rd`: `SureReadAt` of the entries of `sure.cache`: a part that the sure need names is read first;
* (d) `ask`: the need of an entry is the need that a `%dire` by arguments answers with at `st`, also where the entry
  was removed and the `%dire` compiles again.  The forward half of the contract uses this at a call by arguments: the
  code splits the subject by the need of `Q`, and the interpreter by the need of the answer.

(a), (c) and (r) speak of the state alone and are the structure `GhostTab st Q`.

`GhostCon lib pk tab st Q`, called the clause (k), says that every entry of `Q` and of `mono.cache` satisfies the contract
at the needs the poke answers with and at the table of shapes `tab st` (at the instance `Total.shapeSt`).  The
contract names no code table and only grows with the two (`SlackContract.needs_le`), so an entry keeps it over a poke.
An entry gets it once, at the state where the entry is
made.  `NaryBorn` and `MonoBorn` say what is known of an entry by arguments and of an entry by subject at that state.

* `needOf_live`: a `%dire` that answers at `st` answers behind a `%dire` or a `%full` poke;
* `ghostAt_emptyN`, `ghostCon_emptyN`: the empty table is a ghost table of the empty state, with (k);
* `ghostAt_step`, `ghostAt_fast`: the clause (d) behind a poke;
* `ghostCon_fast`: the clause (k) behind a `%fast` poke.  Behind a `%dire` and a `%full` it is `ghostCon_stepL`
  (`FinSoundJoint.lean`).

`NeedKeeps pk` is a statement here: the needs that a `%dire` answers with only grow over a `%dire` and a `%full` poke.
It is the theorem `Total.needKeepsI` (`proofs/Total/NeedKeepsI.lean`, which imports this file).

## 2. The parts of `Sound`

* `DireCode lib pk tab Inv`, `FullCode lib pk tab Inv`: the two code clauses of `Sound`, as statements;
* `sound_of_parts`: `Sound` from `PokeSteps` and the two;
* `OptStep lib A tab Inv`: if the two clauses hold at the poke that hands out the cache entry itself (`pokeSF A some`),
  they hold at the poke that first runs `+optimize` on it (`pokeSF A (optArm passesH)`).  `optStepGXL`
  (`FinSoundJoint.lean`) proves it.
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

/-! ## 1. The ghost clause -/

/-- The contract only grows with the needs and with the table of shapes: its text asks `N ≤ ν st` of the needs it is
used at, and `OracleRets` of the shapes. -/
theorem SlackContract.needs_le {lib : Lib} {N N' : Needs} (hN : N ≤ N') {P P' : RetsOf} (hP : P ≤ P')
    {k : Nat} {b : Bell} {mono : Bool}
    {c : Straight TM} (h : SlackContract lib N P k b mono c) : SlackContract lib N' P' k b mono c :=
  fun s hs args ha =>
    ⟨fun σ Inv ν O n gul ti tm r hle hR => (h s hs args ha).1 σ Inv ν O n gul ti tm r
        (fun st hI => Needs.le_trans hN (hle st hI)) (hR.weaken (fun _ hx => hx) hP),
     fun σ Inv ν O gul ti tm hle hR => (h s hs args ha).2 σ Inv ν O gul ti tm
        (fun st hI => Needs.le_trans hN (hle st hI)) (hR.weaken (fun _ hx => hx) hP)⟩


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
entry is `NaryOK` of it at the needs of the ghost table and at the table of shapes `P`.  The state and the ghost table
are those of the moment the entry was made; nothing is said of the entry at a later state. -/
def NaryBorn (st : StX M H) (Q : Bell → Option (Straight TM)) (P : RetsOf) (b : Bell) (s : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∃ (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit),
    SccT st.long.code (sccX sccFuelX st.long sccs scc) ∧ ∃ nm : Nomm,
      (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).inl b = some nm ∧
      RunSpec.NaryOK (gul := gul) (gneed Q) P (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).code b nm s

/-- **An entry by subject at its birth**: it is `MonoOK` of the nomm of its bell in the code table of the state,
at the needs of the ghost table (NOT of `nary.cache`: the poke cuts the cache behind the compile, and the compile
by subject read the needs of the cache before the cut; the ghost table holds them) and at the table of shapes `P`. -/
def MonoBorn (st : StX M H) (Q : Bell → Option (Straight TM)) (P : RetsOf) (b : Bell) (s : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∃ nm : Nomm, realOf st.long.code b = some nm ∧ RunSpec.MonoOK (gul := gul) (gneed Q) P (realOf st.long.code) nm s

/-- **(G), the clause (k): the contract of every entry**, of the table and of `mono.cache`, at the needs the poke
answers with at this state and at the table of shapes `tab` of this state.  The contract names no code table and only
grows with the two (`SlackContract.needs_le`), so an entry keeps it over a poke by (NEED-KEEPS) and by the growth of
`tab` (`direT`, `fullT` of `PokeSteps`). -/
structure GhostCon (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (tab : StX M H → RetsOf)
    (st : StX M H) (Q : Bell → Option (Straight TM)) : Prop where
  con : ∀ b s, Q b = some s → BellContractAt lib (needOf pk st) (tab st) b false s
  conM : ∀ b s, Treap.get st.cache.mono b = some s → BellContractAt lib (needOf pk st) (tab st) b true s

/-- **The liveness on the instance**: a `%dire` that answers at a state with `InvM` answers behind a `%dire` or a
`%full` poke.  (An answered bell has code, the code table only grows, a `%dire` at a bell with code answers.) -/
theorem needOf_live (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : SoftRetX M Total.Regs lib sccFuelX)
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
  have hI' : InvXN lib st' := by
    rcases ho with ⟨b2, m2, rfl⟩ | ⟨s, f, rfl⟩
    · exact (pokeKeepsNI A0 hsoft hW hWN hF _).dire st b2 m2 p st' hI.n hp
    · exact (pokeKeepsNI A0 hsoft hW hWN hF _).full st s f p st' hI.n hp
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
    (fold frozen : Bool) (opt : Straight TM → Option (Straight TM)) (tab : StX M H → RetsOf) (hot : H) :
    GhostCon lib (pokeSF (armsI A0 env fold frozen) opt) tab (emptyN hot) (fun _ => none) where
  con := fun b s h => by cases h
  conM := fun b s h => by simp [emptyN, Treap.get_empty] at h

/-- **(NEED-KEEPS): the needs a `%dire` answers with only grow over a `%dire` and a `%full` poke**, under `InvM` at
the library of the section: the second half of `PokeSteps`.  A statement here.  It is the theorem
`Total.needKeepsI` (`proofs/Total/NeedKeepsI.lean`, which imports this file). -/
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

/-- **The clause (k) behind a `%fast` poke**: the table is empty or the same with the same answers and
shapes, and `mono.cache` is empty or the same with the same answers and shapes. -/
theorem ghostCon_fast {lib : Lib} {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {tab : StX M H → RetsOf}
    {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hc : GhostCon lib pk tab st Q)
    (hk : Q' = (fun _ => none) ∨ (Q' = Q ∧ needOf pk st' = needOf pk st ∧ tab st' = tab st))
    (hm : (∀ b, Treap.get st'.cache.mono b = none) ∨
      (st'.cache.mono = st.cache.mono ∧ needOf pk st' = needOf pk st ∧ tab st' = tab st)) :
    GhostCon lib pk tab st' Q' where
  con := fun b s h => by
    rcases hk with rfl | ⟨rfl, he, ht⟩
    · cases h
    · rw [he, ht]
      exact hc.con b s h
  conM := fun b s h => by
    rcases hm with hn | ⟨hs, he, ht⟩
    · rw [hn b] at h
      cases h
    · rw [he, ht]
      rw [hs] at h
      exact hc.conM b s h

/-! ## 2. `Sound` and `Premises` from the named parts -/

section Parts
variable {σ : Type}
variable {gul : Noun}

/-- **The clause `dire_code` of `Sound`**, as a statement. -/
def DireCode (lib : Lib) (pk : σ → Ovum → Option (Prod TM × σ)) (tab : σ → RetsOf) (Inv : σ → Prop) : Prop :=
  ∀ st b m p st', Inv st → pk st (Ovum.dire b m) = some (p, st') →
    ∃ b' c new, p = Prod.ir b' c new ∧ BellContractAt lib (needOf pk st') (tab st') b m c

/-- **The clause `full_code` of `Sound`**, as a statement. -/
def FullCode (lib : Lib) (pk : σ → Ovum → Option (Prod TM × σ)) (tab : σ → RetsOf) (Inv : σ → Prop) : Prop :=
  ∀ st s f p st', Inv st → pk st (Ovum.full s f) = some (p, st') →
    ∃ b c new, p = Prod.ir b c new ∧ c.nargs = 1 ∧ c.need = NeedOrd.this ∧
      ContractFwd lib (needOf pk st') (tab st') s f [s] c ∧ ContractBwd lib (needOf pk st') (tab st') s f [s] c

/-- `Sound` is `PokeSteps` and the two code clauses. -/
theorem sound_of_parts {lib : Lib} {pk : σ → Ovum → Option (Prod TM × σ)} {rets tab : σ → RetsOf}
    {Inv : σ → Prop} (hs : PokeSteps pk rets tab Inv) (hd : DireCode lib pk tab Inv) (hf : FullCode lib pk tab Inv) :
    Sound lib pk rets tab Inv :=
  ⟨hs, hd, hf⟩

end Parts

/-- **The step from the cache entry to the optimized code**, as a statement: where the cache entries that the poke
would hand out with no `+optimize` (`pokeSF A some`) satisfy the two code clauses, what the poke hands out with
`optArm passesH` satisfies them.  It is proved by `optStepGXL` (`proofs/Sound/Compile/FinSoundJoint.lean`). -/
def OptStep (lib : Lib) (A : Arms M TM (JX M Total.Regs) H (CRX M)) (tab : StX M H → RetsOf) (Inv : StX M H → Prop) :
    Prop :=
  DireCode lib (pokeSF A some) tab Inv → FullCode lib (pokeSF A some) tab Inv →
    DireCode lib (pokeSF A (optArm passesH)) tab Inv ∧ FullCode lib (pokeSF A (optArm passesH)) tab Inv

end QRet
end SkaModel
end Formalization

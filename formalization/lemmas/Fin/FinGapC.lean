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
(`pokeStepsG`, `soundG`, `gapG`) are at the library of the section, `libT` (since 2026-12-23: the totality track's
`NeedKeeps` reads `InvM libT st`), and the assembly takes `gapG` at the library of `Gap` by `gapG (libS := lib) ..`
under `haveI : LibAt lib := ⟨⟩` (the class has no field).

## 1. The ghost clause (G)

`GhostAt pk st Q`: `Q : Bell → Option (Straight TM)` is a table that no cut of the cache touches.  Its clauses (a)
to (c) speak of the state alone and are the structure `GhostTab st Q`; (d) speaks of the poke.
* (a) `sub`: it holds `nary.cache`;
* (b) `nary`: every entry is `RunSpec.NaryOK` at the needs of `Q`, at EVERY table read off the state (every
  `sccs.cache` and SCC handed that give every bell its class, `SccT`) and the inlined nomm of the bell in it;
* (c) `ent`: every entry is `TreeEnt` at the needs of `Q` (from it, (NEED-DET) is `needDet_real`);
* (d) `ask`: the need of an entry is the need a `%dire` by arguments answers with at `st`, ALSO where the cache was
  cut and the `%dire` compiles again.  It is what the forward clause of the contract reads at a call by arguments
  of the entry's code: the oracle is asked at `argsFor (needOf pk st) a false s` (`OracleFwdAt.call`), the code
  splits by the need of `Q`.

(Until 2026-12-22 23:55 the clause (d) was the converse, `ans`, with (e) `mono` "a `%dire` by subject answers with
the need `this`", and the second half of `PokeSteps` was proved from them here (`needOf_le_of_ghost`).  By the
coordinator's ruling both left: the second half of `PokeSteps` is the totality track's `NeedKeeps`, one statement
under `InvM`.)

THEOREMS:
* `needOf_live`: the liveness on the instance, from `InvM`: a `%dire` that answers at `st` answers behind a `%dire`
  or a `%full` poke (the totality track's `dire_code`, `full_code`, `direAnswersN`);
* `ghostAt_emptyN`: the empty table is a ghost table of the empty state;
* `pokeStepsG`: `PokeSteps` of the instance at `InvG`, from `GhostKeeps` and `NeedKeeps`.  The clause (d) of the
  table behind a poke is proved HERE (`ghostAt_step`, `ghostAt_fast`), from (d) before it, `NeedKeeps`, and what
  `GhostKeeps` says of the new entries.

NAMED, NOT PROVED (owner of both: the totality track):
* `NeedKeeps pk`: the needs a `%dire` answers with only grow over a `%dire` and a `%full` poke, under `InvM libT`
  (the second half of `PokeSteps` verbatim; the text of `Total.NeedKeeps`, `lemmas/Total/NeedKeeps.lean`, which
  imports this file);
* `GhostKeeps lib pk` (ruling of the coordinator, 2026-12-23): a `%dire` and a `%full` poke lead from a ghost table
  to a table with (a) to (c) at the state behind (`GhostTab`), every need of which is a need of the old table or
  the need a `%dire` by arguments answers with behind the poke; a `%fast` poke leads to the empty table or to the
  same table with the same answers (the totality track's `fast_needOf`, `lemmas/Total/DireReg.lean`).

## 2. `Sound` and `Gap` from the named parts

* `DireCode lib pk Inv`, `FullCode lib pk Inv`: the two code clauses of `Sound`, as statements;
* `sound_of_parts`: `Sound` from `PokeSteps` and the two;
* `needOf_pkOf`, `sound_bridge`: `Sound` crosses a bridge (`StBridge`, `lemmas/Total/GapFields.lean`);
* `OptStep lib A Inv` (the distance (OPT), owner: track OPT): the two clauses at the poke that hands out the cache
  entry itself (`pokeSF A some`) give the two clauses at the poke with `optArm passesH`;
* `soundG`: `Sound` of the instance at `InvG`, from `GhostKeeps`, `NeedKeeps`, `OptStep` and the two clauses AT THE
  CACHE ENTRY;
* `gapG`: `Assembly.Gap` over a bridge, every field from a named part.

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

/-- **(G), the clauses about the state alone**: (a) to (c) of the header. -/
structure GhostTab (st : StX M H) (Q : Bell → Option (Straight TM)) : Prop where
  /-- (a) the table holds the cache by arguments -/
  sub : ∀ b s, Treap.get st.cache.nary b = some s → Q b = some s
  /-- (b) every entry is `NaryOK` at the needs of the table, at every table read off the state -/
  nary : ∀ b s, Q b = some s → ∀ (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit),
    SccT st.long.code (sccX sccFuelX st.long sccs scc) → ∃ nm : Nomm,
    (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).inl b = some nm ∧
    RunSpec.NaryOK (gneed Q) (tabX sccFuelX st.long st.jets sccs scc st.cache.rest.inl).code b nm s
  /-- (c) every entry is an entry of the table of trees, at the needs of the table -/
  ent : ∀ b s, Q b = some s → TreeEnt (realOf st.long.code) (gneed Q) (PureS (realOf st.long.code)) b s.need

/-- **(G): `Q` is a ghost table of the state `st` under the poke `pk`.**  See the header for (a) to (d). -/
structure GhostAt (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H)
    (Q : Bell → Option (Straight TM)) : Prop extends GhostTab st Q where
  /-- (d) the need of an entry is the need a `%dire` by arguments answers with -/
  ask : ∀ b nd, gneed Q b = some nd → needOf pk st b false = some nd

/-- **The liveness on the instance**: a `%dire` that answers at a state with `InvM` answers behind a `%dire` or a
`%full` poke.  (An answered bell has code, the code table only grows, a `%dire` at a bell with code answers.) -/
theorem needOf_live (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {lib : Lib} {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs lib sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) {st st' : StX M H} {o : Ovum} {p : Prod TM}
    (hI : InvM lib st) (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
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
    GhostAt (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) (fun _ => none) where
  sub := fun b s h => by simp [emptyN, Treap.get_empty] at h
  nary := fun b s h => by cases h
  ent := fun b s h => by cases h
  ask := fun b nd h => by simp [gneed] at h

/-- **The step of the ghost table over the pokes.**  NAMED, NOT PROVED (owner: the totality track; the forms are the
coordinator's ruling of 2026-12-23).  A `%dire` and a `%full` poke lead from a ghost table to a table with the
clauses (a) to (c) at the state behind, and every need of the new table is a need of the old one or the need a
`%dire` by arguments answers with behind the poke.  A `%fast` poke leads to the empty table, or to the same table
with the same answers.  The clause (d) of the new table is NOT asked: it follows here (`ghostAt_step`,
`ghostAt_fast`). -/
structure GhostKeeps (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop where
  dire : ∀ st Q b m p st', InvM lib st → GhostAt pk st Q → pk st (Ovum.dire b m) = some (p, st') →
    ∃ Q', GhostTab st' Q' ∧ ∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ needOf pk st' a false = some nd
  full : ∀ st Q s f p st', InvM lib st → GhostAt pk st Q → pk st (Ovum.full s f) = some (p, st') →
    ∃ Q', GhostTab st' Q' ∧ ∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ needOf pk st' a false = some nd
  fast : ∀ st Q r q p st', InvM lib st → GhostAt pk st Q → pk st (Ovum.fast r q) = some (p, st') →
    ∃ Q', GhostTab st' Q' ∧ (Q' = (fun _ => none) ∨ (Q' = Q ∧ needOf pk st' = needOf pk st))

/-- **(NEED-KEEPS): the needs a `%dire` answers with only grow over a `%dire` and a `%full` poke**, under `InvM` at
the library of the section: the second half of `PokeSteps`.  NAMED, NOT PROVED (owner: the totality track).  The
text of `Total.NeedKeeps` (`lemmas/Total/NeedKeeps.lean`, which imports this file). -/
structure NeedKeeps (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop where
  dire : ∀ st b m p st', InvM libT st → pk st (Ovum.dire b m) = some (p, st') → needOf pk st ≤ needOf pk st'
  full : ∀ st s f p st', InvM libT st → pk st (Ovum.full s f) = some (p, st') → needOf pk st ≤ needOf pk st'

/-- **The clause (d) behind a poke that only adds answers**: a table with (a) to (c) at the new state, every need
of which is a need of the old ghost table or the need a `%dire` by arguments answers with at the new state, is a
ghost table of the new state. -/
theorem ghostAt_step {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hQ : GhostAt pk st Q) (hle : needOf pk st ≤ needOf pk st')
    (hT : GhostTab st' Q')
    (hk : ∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨ needOf pk st' a false = some nd) :
    GhostAt pk st' Q' :=
  { hT with
    ask := fun a nd h => by
      rcases hk a nd h with h1 | h1
      · exact hle a false nd (hQ.ask a nd h1)
      · exact h1 }

/-- **The clause (d) behind a `%fast` poke**: the empty table, or the same table with the same answers. -/
theorem ghostAt_fast {pk : StX M H → Ovum → Option (Prod TM × StX M H)} {st st' : StX M H}
    {Q Q' : Bell → Option (Straight TM)} (hQ : GhostAt pk st Q) (hT : GhostTab st' Q')
    (hk : Q' = (fun _ => none) ∨ (Q' = Q ∧ needOf pk st' = needOf pk st)) : GhostAt pk st' Q' :=
  { hT with
    ask := fun a nd h => by
      rcases hk with rfl | ⟨rfl, he⟩
      · simp [gneed] at h
      · rw [he]
        exact hQ.ask a nd h }

/-- **The invariant of the assembly on states**: the proved parts, and a ghost table. -/
def InvG (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H) : Prop :=
  InvM lib st ∧ ∃ Q, GhostAt pk st Q

/-- **`PokeSteps` of the instance at `InvG`**, from the step of the ghost table and (NEED-KEEPS). -/
theorem pokeStepsG (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hG : GhostKeeps (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hN : NeedKeeps (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :
    PokeSteps (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) where
  dire := fun st b m p st' hI hp => by
    obtain ⟨hM, Q, hQ⟩ := hI
    obtain ⟨Q', hQ', hk⟩ := hG.dire st Q b m p st' hM hQ hp
    have hle := hN.dire st b m p st' hM hp
    exact ⟨⟨(pokeKeepsM A0 hrf hsoft hW hWN hF _).dire st b m p st' hM hp, Q', ghostAt_step hQ hle hQ' hk⟩, hle⟩
  full := fun st s f p st' hI hp => by
    obtain ⟨hM, Q, hQ⟩ := hI
    obtain ⟨Q', hQ', hk⟩ := hG.full st Q s f p st' hM hQ hp
    have hle := hN.full st s f p st' hM hp
    exact ⟨⟨(pokeKeepsM A0 hrf hsoft hW hWN hF _).full st s f p st' hM hp, Q', ghostAt_step hQ hle hQ' hk⟩, hle⟩

/-! ## 2. `Sound` and `Gap` from the named parts -/

section Parts
variable {σ : Type}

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

/-- **`Sound` of the instance at `InvG`**, from the step of the ghost table, (NEED-KEEPS), (OPT), and the two code
clauses at the cache entry. -/
theorem soundG (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Total.Regs libT sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hG : GhostKeeps (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hN : NeedKeeps (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hd : DireCode libT (pokeSF (armsI A0 env fold frozen) some)
      (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hf : FullCode libT (pokeSF (armsI A0 env fold frozen) some)
      (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) :
    Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
      (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))) :=
  sound_of_parts (pokeStepsG A0 hrf hsoft hW hWN hF hG hN) (hO hd hf).1 (hO hd hf).2

/-- **`Assembly.Gap` over a bridge, every field from a named part.**  The parts and their owners:
`hd0`, `hpm`, `hls`, `hlf`, `hmf` (the pill link: the pill's core reads as the empty state, the pill's Nock is the
poke, the library is the pill's); `hhe`, `hrf` (facts of the instance's `env`); `hsoft`, `hW`, `hWN` (RN1); `hF`,
`hG`, `hN` (the totality track); `hO` (track OPT); `hd`, `hf` (the two code clauses at the cache entry: this track
forward, the backward track backward, over RN1's law). -/
theorem gapG (B : StBridge (StX M H)) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    {env : Env Total.Regs} {fold frozen : Bool} {hot : H} (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hls : Assembly.LibSlam libT) (hlf : Assembly.LibFormat libT) (hmf : Assembly.MookFormat libT)
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    (hG : GhostKeeps (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hN : NeedKeeps (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
    (hO : OptStep libT (armsI A0 env fold frozen)
      (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hd : DireCode libT (pokeSF (armsI A0 env fold frozen) some)
      (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))))
    (hf : FullCode libT (pokeSF (armsI A0 env fold frozen) some)
      (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) :
    Assembly.Gap libT (pkOf B (pokeSF (armsI A0 env fold frozen) (optArm passesH)))
      (InvOf B (InvG (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)))) where
  pokeModel := hpm
  contract := sound_bridge B (soundG A0 hrf hsoft hW hWN hF hG hN hO hd hf)
  halting := halting_of B (fun st s f₁ f₂ hI => fullAnswersM A0 hhe hrf hsoft hW st s f₁ f₂ hI.1)
  invStart := invStart_of B hd0 ⟨invM_emptyN libT hot, _, ghostAt_emptyN A0 libT env fold frozen _ hot⟩
  invKept := invKept_of B (fun st r q p st' hI hp => by
    obtain ⟨hM, Q, hQ⟩ := hI
    obtain ⟨Q', hQ', hk⟩ := hG.fast st Q r q p st' hM hQ hp
    exact ⟨fastKeepsM A0 _ hM hp, Q', ghostAt_fast hQ hQ' hk⟩)
  libSlam := hls
  libFormat := hlf
  mookFormat := hmf

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.QRet.needOf_live
#print axioms Formalization.SkaModel.QRet.ghostAt_emptyN
#print axioms Formalization.SkaModel.QRet.ghostAt_step
#print axioms Formalization.SkaModel.QRet.ghostAt_fast
#print axioms Formalization.SkaModel.QRet.pokeStepsG
#print axioms Formalization.SkaModel.QRet.needOf_pkOf
#print axioms Formalization.SkaModel.QRet.sound_bridge
#print axioms Formalization.SkaModel.QRet.soundG
#print axioms Formalization.SkaModel.QRet.gapG

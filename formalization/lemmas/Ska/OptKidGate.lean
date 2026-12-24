import lemmas.Ska.OptAliasStatic

/-!
# `KidGate`: the blocks that read a register defined nowhere, and why `+alias` drops them (track O23)

Track X17 (`checks/Ska/KidGateCheck.lean`, the Bool `kidGate`) found the fact of the generator's code
that makes the walk of `+alias` drop every block that reads a register defined nowhere: such a block
`B` is a `+fork` kid with one predecessor `q`, whose test of `s` has `B` on one side only, and either
DIRECT (`q` lies BEHIND the side `s = v` of a test of `s` that dominates it) or COPY (`s` is a `+sect`
join copy, every value edge into the join passes a register behind its side `v`, and every `~` edge
leaves a block behind the side of ONE guard conditional that `q` is gated against).  Here, as Props
over the block map:

* **`Dom bl L q`**: every path of blocks from `0` to `q` passes `L`;
* **`TestSide all s v L f`**: the end `f` tests `s` (`%brn` / `%brz`) and has `L` on its side `s = v`
  only (`all = false`: only the sides where `+alias` refines, not the second side of a `%brz`);
* **`Behind bl ex q s v`** (the PATH form of X17's `behind`): some `L` dominating `q` has one
  reachable predecessor `X` whose edge is not excluded (`ex`), whose end has `L` on its refining side
  `s = v`;
* **`Src bl ex q s v`** (track O29): `+alias` knows `s = v` at `q`: `Behind`, or a copy `%mov u s`
  at a block dominating `q` that knows `u = v`, or the MEET at a join dominating `q` whose edge
  sources, but those of excluded edges, know `s = v`;
* **`KidDirect`**, **`KidCopy`**, **`ExN`**, **`DeadN`**, **`KidGate n bl`**: every reachable block
  that reads a register that is not defined and not below `n` (`BadAt`) is dominated by a DIRECT or
  COPY kid that reads the edges a lower level does not exclude (track O27: X17's form, the bad block
  itself a kid, does not survive the structural loop, `checks/Ska/KidLoopWitness.lean`; track O29: nor
  does `Behind`, `witHop` needs the copy and `witOpen` the meet, `checks/Ska/KidSrcCheck.lean`; track
  O33: nor does a form over blocks, `witOne` needs the edges a source's own decided test excludes,
  `checks/Ska/KidPassCheck.lean`).  **`ExN`**: the edges out of a block of the level below, or on the
  side a source's `Src` decides against; **`exN_gone`**: each has left `rev.gen` by its target's turn.
* **The mode `one`** (track O36): `KidGate false` is the form above; `KidGate true` (**`KidPass`**) is
  O33's pass form, a meet on ONE kept edge and a COPY guard with ONE knower above the `~` sources
  (`Knows`); `kidGate_mono` gives `KidGate false` from it.

**DIRECT and COPY are proved** (`kidDirect_dropped`, track O23; `kidCopy_dropped`, track O25; every
level, `deadN_dropped`, and `Src` in `Behind`'s place, `kinv_src`, `kinv_meet`, track O29): on a
block map with `DInvS` and `TopoInvR`, for any `pick` that picks a member, the walk of `+alias` reaches
such a kid with an empty `rev.gen` (so it drops it), and so every block the kid dominates
(`kg_dropped_below`, `kid_dropped`).  The walk invariant **`KInv`** carries, for one
`(L, s, v)`: every walked jumping block that `L` dominates and the walk kept knows that `old s` holds
the immediate `v`, its new end tests no register named `old s`, a test of `s` there has been folded to
its side `v`, and its `%hop` passes `old s` where it passed `s`.  The fact at `L` itself is a
hypothesis of the step: DIRECT's `XRef` (the refinement after an undecided `%brn` / `%brz`, R1,
`kg_start_ref`), COPY's parameter rule (`+param-info` keeps an `has-imm` that every argument there has,
R3, `kg_pars_imm`), or the guard's meet (R2, `kg_start_imm`).  A decided test folds (R4, `kg_fin_cut`),
and a block whose predecessors are all dropped is dropped, so a block dropped at its turn drops all
it dominates (`DropI`, `kg_drop_below`).  The renaming `old` is fixed at `s` after the test that reads
it (`kg_read_later`), and no parameter or op of a later jumping block writes the name `old s`
(`awi_par_notDefW`, `awi_dst_notDefW`, the name being in `DefW`).
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The Prop -/

/-- **`L` dominates `q`**: every path of blocks from `0` to `q` passes `L`. -/
def Dom (bl : Map Blob) (L q : Nat) : Prop := ∀ p, BPath bl (q :: p) → L ∈ q :: p

/-- **The path keeps its edges** (track O40): no edge `P → Y` of the path (the later block first) is
excluded by `ex`. -/
def KeptPath (ex : Nat → Nat → Prop) : List Nat → Prop
  | Y :: P :: p => ¬ ex P Y ∧ KeptPath ex (P :: p)
  | _ => True

/-- **`L` dominates `q` over the kept edges** (track O40): every path of blocks from `0` to `q` that
avoids the edges `ex` excludes passes `L` (a block that no such path reaches is dominated by every
block: the walk of `+alias` drops it, `kg_kept_drop`).  `Dom` gives it at every `ex` (`dom_kept`).
`KidAt` and the guard of COPY ask it at the level's excluded edges: after `+remove-useless-branching`
a COPY kid can dominate a bad block only over the kept edges (`witCopyTwin`, track O38). -/
def KeptDom (bl : Map Blob) (ex : Nat → Nat → Prop) (L q : Nat) : Prop :=
  ∀ p, BPath bl (q :: p) → KeptPath ex (q :: p) → L ∈ q :: p

/-- **A reachable edge `P → Y`** (track O40: every clause of `KidAt` reads the excluded edges only at
reachable edges, so the `_mono` lemmas ask the inclusion only there, and finitely many levels meet,
`redge_fin`). -/
def REdge (bl : Map Blob) (P Y : Nat) : Prop :=
  ∃ bP j, Reach bl P ∧ HoonMap.get bl P = some bP ∧ j ∈ getJmps bP.fin ∧ j.there = Y

/-- **`X` is the only reachable predecessor of `L` whose edge into `L` is not excluded** (`ex p L`:
the walk of `+alias` has taken the edge out of `L`'s `rev.gen` by `L`'s turn, `ExGone`; track O33: R1
refines at the one KEPT predecessor, `witOne`).  X17's form is `ex` empty. -/
def OnlyPred (bl : Map Blob) (ex : Nat → Nat → Prop) (L X : Nat) : Prop :=
  ∀ p b j, Reach bl p → HoonMap.get bl p = some b → j ∈ getJmps b.fin → j.there = L → ¬ ex p L → p = X

/-- **The end `f` tests `s` and has `L` on its side `s = v` only** (the other target is another
block).  `all = false` admits only the sides where `+alias` refines (8443-8466): both sides of a
`%brn`, the first side of a `%brz`. -/
def TestSide (all : Bool) (s v L : Nat) : Termin → Prop
  | Termin.brn s' z o => s' = s ∧ ((v = 0 ∧ z.there = L ∧ o.there ≠ L) ∨ (v = 1 ∧ o.there = L ∧ z.there ≠ L))
  | Termin.brz s' z o => s' = s ∧
      ((v = 0 ∧ z.there = L ∧ o.there ≠ L) ∨ (all = true ∧ v = 1 ∧ o.there = L ∧ z.there ≠ L))
  | _ => False

/-- **`q` lies behind the side `s = v`** (X17's `behind`, as a path fact): some `L` that dominates `q`
has one reachable predecessor `X`, whose end has `L` on its refining side `s = v`. -/
def Behind (bl : Map Blob) (ex : Nat → Nat → Prop) (q s v : Nat) : Prop :=
  ∃ L X bX, Dom bl L q ∧ OnlyPred bl ex L X ∧ Reach bl X ∧ HoonMap.get bl X = some bX ∧
    TestSide false s v L bX.fin

/-- An edge into `J` from the reachable block `E`, passing `a` at the parameter position `k` (`~` for
a missing argument too, as X17's `insAt`). -/
def EdgeIn (bl : Map Blob) (J k E : Nat) (a : Option Nat) : Prop :=
  ∃ bE j, Reach bl E ∧ HoonMap.get bl E = some bE ∧ j ∈ getJmps bE.fin ∧ j.there = J ∧ (j.args[k]?).join = a

/-- **`+alias` knows `s = v` at `q`** (track O29; X17's `behind` closed under the structural loop):
`Behind`; or a COPY `%mov u s` in a reachable block `D` that dominates `q`, with `Src D u v` (`+alias`
makes `old s` be `old u`, `OptAliasModel.lean` 176; `+remove-hops` merges a join with one hop
predecessor into it and its parameter becomes such a copy, `witHop`); or the MEET at a join `J ≠ 0`
that dominates `q`: every block with an edge into `J` that is not `dead` knows `s = v`, and one (`E0`)
does (R2: `join-info` keeps an equal `has-imm`; a dead block has no edge kept;
`+remove-empty-middle` makes the test's join take its edges from the kids' tests, `witOpen`).
The MEET MODE `one` (track O36, O33's pass form, `mkOne` in `checks/Ska/KidPassCheck.lean`): `false`
any number of kept edges (`KidGate`'s form), `true` every kept edge into `J` leaves `E0`.
The PARAMETER RULE `pz` (track O48b; R3 as `+param-info` makes it, executed as `knowM`'s `pv` in
`checks/Ska/KidSigCheck.lean`): with `pz`, also `s` the parameter `k` of a join `J ≠ 0` that dominates
`q`, some kept edge into `J` passes a register there, and every kept edge that does leaves a block that
knows it `= v`; an edge passing `~` is skipped (`~` is SSA's undef: it agrees with every fact).  Not
antitone in `ex` (excluding every value edge switches it off): `src_mono` asks that a kept value edge stays
kept (`ParKept`), and the walk gives the rule only when it lists a value edge (`KidAtR`).
The COPY decision `cp` (track O50e; O50d's `witCopyRelay`, `checks/Ska/KidMidRelayCheck.lean`: a test decided by
COPY must exclude its edge, or `+remove-empty-middle` exposes a dead relay's edge): with `cp`, also `s` the
parameter `k` of a join `J ≠ 0` that dominates `q`, every edge into `J` passing `~` there is excluded, SOME edge
into `J` passes a register `u0` there whose source `E0` knows `u0 = v` (kept or not: `+remove-hops` merges the join
into `E0` and the parameter becomes a `%mov`), and every kept edge passing a register leaves a block that knows it
`= v`.  Antitone in `ex` (`src_mono`), so the levels `ExN` take it; the walk lists only value edges into `J`
(the `~` ones are gone), so `+param-info` gives the fact (`kinv_src`). -/
inductive Src (bl : Map Blob) (ex : Nat → Nat → Prop) (one pz cp : Bool) : Nat → Nat → Nat → Prop
  | behind {q s v : Nat} : Behind bl ex q s v → Src bl ex one pz cp q s v
  | mov {q s v D u : Nat} {bD : Blob} : Reach bl D → Dom bl D q → HoonMap.get bl D = some bD →
      Pole.mov u s ∈ bD.body → Src bl ex one pz cp D u v → Src bl ex one pz cp q s v
  | meet {q s v J E0 : Nat} {bE0 : Blob} {j0 : Jmp} : J ≠ 0 → Dom bl J q → Reach bl E0 →
      HoonMap.get bl E0 = some bE0 → j0 ∈ getJmps bE0.fin → j0.there = J → Src bl ex one pz cp E0 s v →
      (∀ E bE j, Reach bl E → HoonMap.get bl E = some bE → j ∈ getJmps bE.fin → j.there = J → ¬ ex E J →
        Src bl ex one pz cp E s v) →
      (one = true → ∀ E bE j, Reach bl E → HoonMap.get bl E = some bE → j ∈ getJmps bE.fin → j.there = J →
        ¬ ex E J → E = E0) → Src bl ex one pz cp q s v
  | param {q s v J k : Nat} {bJ : Blob} : pz = true → J ≠ 0 → Dom bl J q → HoonMap.get bl J = some bJ →
      bJ.par[k]? = some s → (∃ E0 u0, EdgeIn bl J k E0 (some u0) ∧ ¬ ex E0 J) →
      (∀ E u, EdgeIn bl J k E (some u) → ¬ ex E J → Src bl ex one pz cp E u v) → Src bl ex one pz cp q s v
  | copy {q s v J k E0 u0 : Nat} {bJ : Blob} : cp = true → J ≠ 0 → Dom bl J q → HoonMap.get bl J = some bJ →
      bJ.par[k]? = some s → (∀ E, EdgeIn bl J k E none → ex E J) → EdgeIn bl J k E0 (some u0) →
      Src bl ex one pz cp E0 u0 v →
      (∀ E u, EdgeIn bl J k E (some u) → ¬ ex E J → Src bl ex one pz cp E u v) → Src bl ex one pz cp q s v

/-- **DIRECT**: `B` has one reachable predecessor `q`, whose end tests `s` with `B` on its side
`s = 1 - v` only, and `q` knows `s = v` (`Src`, track O29; X17's form: `Behind`). -/
def KidDirect (bl : Map Blob) (ex : Nat → Nat → Prop) (one pz cp : Bool) (B : Nat) : Prop :=
  ∃ q bq s v, Reach bl q ∧ HoonMap.get bl q = some bq ∧ OnlyPred bl ex B q ∧ TestSide true s (1 - v) B bq.fin ∧
    Src bl ex one pz cp q s v

/-- **The blocks `sig` know `c = v`**, in the mode `one` (track O36): `false` every one knows it
(`Src`), `true` ONE block `D` that dominates every one knows it (O33's pass form, `guardG` mode `2` in
`checks/Ska/KidSigCheck.lean`: the corpus's `~` sources lie under one refining side, `+chase` makes
several from one, `witTwoSig` has two behind two different tests). -/
def Knows (bl : Map Blob) (ex : Nat → Nat → Prop) (one pz cp : Bool) (sig : Nat → Prop) (c v : Nat) : Prop :=
  match one with
  | false => ∀ E, sig E → Src bl ex one pz cp E c v
  | true => ∃ D, (∀ E, sig E → Dom bl D E) ∧ Src bl ex one pz cp D c v

/-- **The GUARD at `q`** of the `~` edges `sig` into `J`: `q` lies behind the side `c = w` of a test of
one register `c` at a block `X` that `J` dominates, while the blocks of `sig` know `c = 1 - w`
(`Knows`, in the mode `one`). -/
def Guard (bl : Map Blob) (ex : Nat → Nat → Prop) (one pz cp : Bool) (q J : Nat) (sig : Nat → Prop) : Prop :=
  ∃ L X bX c w, KeptDom bl ex L q ∧ OnlyPred bl ex L X ∧ Reach bl X ∧ Dom bl J X ∧ HoonMap.get bl X = some bX ∧
    TestSide true c w L bX.fin ∧ Knows bl ex one pz cp sig c (1 - w)

/-- **COPY**: as DIRECT at `q`, but `s` is the parameter `k` of a join `J` (not the entry `0`) that
dominates `q`: every edge into `J` that passes a register `u` there leaves a block that knows `u = v`
(`Src`), and the `~` edges, if any, are guarded at `G` (the guard's side dominates `G`: X17's form has
it dominate `q`, so `B` too, `kg_dom_only`; `KidGate` asks it at the bad block, which the kid
dominates, track O27).  (`J ≠ 0`: the entry has no edge in, so the edge clauses would say nothing,
and `+alias` gives its parameters no facts.) -/
def KidCopy (bl : Map Blob) (ex : Nat → Nat → Prop) (one pz cp : Bool) (B G : Nat) : Prop :=
  ∃ q bq s v J bJ k, J ≠ 0 ∧ Reach bl q ∧ HoonMap.get bl q = some bq ∧ OnlyPred bl ex B q ∧
    TestSide true s (1 - v) B bq.fin ∧ Dom bl J q ∧ HoonMap.get bl J = some bJ ∧ bJ.par[k]? = some s ∧
    (∀ E u, EdgeIn bl J k E (some u) → ¬ ex E J → Src bl ex one pz cp E u v) ∧
    ((∀ E, EdgeIn bl J k E none → ex E J) ∨ Guard bl ex one pz cp G J (fun E => EdgeIn bl J k E none ∧ ¬ ex E J))

/-- **ORPHAN** (track O36): `K` is a reachable block, not the entry, and every reachable edge into `K` is
excluded (track O40: reachable, so that a kid dominating a block over no kept path is a real one), so the
walk of `+alias` lists none of them (`ExGone`) and drops `K` at its turn.  `+remove-hops` makes one of a
COPY kid whose join it merges into the join's one predecessor, when that edge leaves a block of the
level below (the copy's clauses were empty; the kid's own predecessor is dead after the merge). -/
def KidOrphan (bl : Map Blob) (ex : Nat → Nat → Prop) (K : Nat) : Prop :=
  K ≠ 0 ∧ Reach bl K ∧ ∀ p b j, Reach bl p → HoonMap.get bl p = some b → j ∈ getJmps b.fin → j.there = K → ex p K

/-- **`G` is dominated by a kid** (DIRECT, COPY guarded at `G`, or ORPHAN), whose `Src` facts may skip the
blocks of level `k` (track O29): level `0` is nothing, level `k + 1` the kids whose `Src` meets skip
the blocks of level `k`.  X17's and O27's forms are level `1` (`Behind`, no meet).  Track O40: the kid
dominates `G` over the edges the level KEEPS (`KeptDom`; `witCopyTwin`, executed over the corpus as
`levelsK` in `checks/Ska/KidKeptCheck.lean`). -/
def KidAt (bl : Map Blob) (ex : Nat → Nat → Prop) (one pz cp : Bool) (G : Nat) : Prop :=
  ∃ K, KeptDom bl ex K G ∧ (KidDirect bl ex one pz cp K ∨ KidCopy bl ex one pz cp K G ∨ KidOrphan bl ex K)

/-- **The COPY guard as an EDGE** (track O50k; O50j's repair, executed as `guardEdge` in
`checks/Ska/KidMidRelayCheck.lean`): the side `d` of a test of `r` at `P` (the edge `P → Y`), when a COPY kid
`K` (as in `KidCopy`: its one kept predecessor `q` tests the parameter `s` of a join `J ≠ 0` that dominates
`q`, and every kept edge passing a register there leaves a block that knows it `= v`) dominates `P` over the
kept edges, `J` dominates `P`, and the kept `~` edges into `J` know `r = 1 - d` (`Knows`, in the mode `one`).
`+alias` drops that edge (`exN_gone`): at `J`'s turn either `K` is folded away, and `P` with it
(`kidCopy_turn`), or the meet of the listed `~` edges gives `r = 1 - d` at `J`, carried to `P`'s test
(`meet_cut`).  `Guard` names ONE side that every kept path to the guarded block passes; with this clause every
guarded side is excluded, so a cut of guarded sides orphans the block (`witJG2`,
`checks/Ska/KidJoinedGuardWitness.lean`).  The check also asks a kept `~` edge into `J`: without one, `K` is a
COPY kid (`KidCopy`'s first case) and `P` is dead at the same level. -/
def GuardEdge (bl : Map Blob) (ex : Nat → Nat → Prop) (one cp : Bool) (P Y : Nat) : Prop :=
  ∃ bP r d K q bq s v J bJ k, Reach bl P ∧ HoonMap.get bl P = some bP ∧ TestSide true r d Y bP.fin ∧
    KeptDom bl ex K P ∧ J ≠ 0 ∧ Reach bl q ∧ HoonMap.get bl q = some bq ∧ OnlyPred bl ex K q ∧
    TestSide true s (1 - v) K bq.fin ∧ Dom bl J q ∧ Dom bl J P ∧ HoonMap.get bl J = some bJ ∧
    bJ.par[k]? = some s ∧ (∀ E u, EdgeIn bl J k E (some u) → ¬ ex E J → Src bl ex one false cp E u v) ∧
    Knows bl ex one false cp (fun E => EdgeIn bl J k E none ∧ ¬ ex E J) r (1 - d)

/-- **The edges excluded at level `k`** (track O33, executed as `exAt` in `checks/Ska/KidPassCheck.lean`):
level `0` none; at level `k + 1` the edges out of a block dominated by a kid that reads the edges of
level `k` (it is dropped, `deadN_dropped`), and the edges on the side `d` of a test of `r` whose
source knows `r = 1 - d` over the edges of level `k` (`+alias` folds that test away from them, R4).
Every one leaves `rev.gen` before its target's turn (`exN_gone`).  `cp` (track O50e): the facts may use COPY
decisions (`Src.copy`), so a test decided by COPY excludes its edge (`witCopyRelay`).  `ge` (track O50k): also
the COPY guard as an edge (`GuardEdge`; `witJG2`: without it `+remove-empty-middle` loses the robust kids). -/
def ExN (bl : Map Blob) (one cp ge : Bool) : Nat → Nat → Nat → Prop
  | 0, _, _ => False
  | k + 1, P, Y => KidAt bl (ExN bl one cp ge k) one false cp P ∨ (∃ bP r d, Reach bl P ∧ HoonMap.get bl P = some bP ∧
      TestSide true r d Y bP.fin ∧ Src bl (ExN bl one cp ge k) one false cp P r (1 - d)) ∨
      (ge = true ∧ GuardEdge bl (ExN bl one cp ge k) one cp P Y)

def DeadN (bl : Map Blob) (one cp ge : Bool) : Nat → Nat → Prop
  | 0, _ => False
  | k + 1, G => KidAt bl (ExN bl one cp ge k) one false cp G

/-- **`B` reads a register that is not defined and not below `n`.** -/
def BadAt (n : Nat) (bl : Map Blob) (B : Nat) : Prop :=
  ∃ b i r, HoonMap.get bl B = some b ∧ ReadAt b i r ∧ r ∉ allDefs bl ∧ ¬ r < n

/-- **`KidGate`** (X17's `kidGate`, weakened by tracks O27 and O29): every reachable block `B` that
reads a register that is not defined and not below `n` is DOMINATED by a DIRECT or a COPY kid `K` (the
guard of COPY at `B`), at some level (`DeadN`).  X17's form is the instance `K = B` at level `1` with
`Behind` (its guard dominates `q`, so `B`, `kg_dom_only`).  The weakenings are what the structural
loop needs (`checks/Ska/KidLoopWitness.lean`): `+remove-useless-branching` turns the test of a kid's
predecessor with equal blobs on both sides into a hop (`witRub`, `witGuard`: the kid that survives
dominates the bad block), `+remove-hops` makes a join parameter a `%mov` (`witHop`: `Src.mov`), and
`+remove-empty-middle` then gives the kid's test a join of the guard's edges and of dead ones
(`witOpen`: `Src.meet`).  It is a fact of the loop's OUTPUT, not one each pass keeps:
`+remove-empty-middle` can skip the empty sides that a meet stands on, and `+alias` then keeps the bad
block (`witMid`, `checks/Ska/KidSrcCheck.lean`), so a raw hypothesis needs X17's form. -/
def KidGate (one cp : Bool) (n : Nat) (bl : Map Blob) : Prop :=
  ∀ B, Reach bl B → BadAt n bl B → ∃ k, DeadN bl one cp false k B

/-- **The excluded edges have left `rev.gen` by their target's turn** (track O33): at the turn of `Y`
in the walk of `+alias`, no `P` with `ex P Y` is listed in `Y`'s `rev.gen`.  `OnlyPred`, the meet of
`Src` and COPY's edges read only the other edges, the ones the walk sees (`exN_gone` for `ExN`). -/
def ExGone (pick : List Nat → Nat) (nargs : Nat) (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat))
    (ex : Nat → Nat → Prop) : Prop :=
  ∀ P Y pre l g, topo = pre ++ Y :: l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → ex P Y →
    P ∉ g.rev Y

/-- **The walk lists a value edge where one is kept** (track O48b, what `Src.param` reads of the walk): at
the turn of a join `J` that lists anything, if an edge into `J` passing a register at `k` is kept, some
listed edge passes one there (`+param-info` then meets the listed registers; it skips the `~` ones). -/
def ParListed (pick : List Nat → Nat) (nargs : Nat) (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat))
    (ex : Nat → Nat → Prop) : Prop :=
  ∀ J k E u, EdgeIn bl J k E (some u) → ¬ ex E J → ∀ preJ l gJ, topo = preJ ++ J :: l →
    aliasWalk pick nargs bl preJ (aliasInit rev) = some gJ → gJ.rev J ≠ [] →
      ∃ p ∈ gJ.rev J, ∃ u', EdgeIn bl J k p (some u')

/-! ## `has-imm` through one block -/

/-- The immediate `+alias` knows of `c` (`none`: no facts at all). -/
abbrev immAt (loc : AInfo) (c : Nat) : Option (Option Noun) := (loc c).map InfoReg.hasImm

theorem kg_jab {m m' : AInfo} {k : Nat} {f : InfoReg → InfoReg} (h : jabA m k f = some m')
    (hf : ∀ i, (f i).hasImm = i.hasImm) (c : Nat) : immAt m' c = immAt m c := by
  unfold jabA at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  by_cases e : c = k
  · subst e; simp [immAt, updA, hx, hf]
  · simp [immAt, updA, e]

theorem kg_jab_other {m m' : AInfo} {k c : Nat} {f : InfoReg → InfoReg} (h : jabA m k f = some m')
    (hc : c ≠ k) : m' c = m c := by
  unfold jabA at h
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact as_upd_other _ _ hc

/-- **An op keeps `has-imm` of every register but its destination** (its `jab`s change other
fields). -/
theorem kg_op_imm {pick : List Nat → Nat} {st st2 : ABody} {op : Pole} {res : Option Pole}
    (h : aliasOp pick st op = some (res, st2)) (c : Nat) (hc : aliasDst op ≠ some c) :
    immAt st2.loc c = immAt st.loc c := by
  have upd : ∀ d y, aliasDst op = some d → immAt (updA st.loc d y) c = immAt st.loc c := fun d y hd => by
    have : c ≠ d := fun e => hc (by rw [hd, e])
    simp [immAt, updA, this]
  cases op
  case imm n d =>
    simp only [aliasOp] at h
    split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
    · rfl
    · exact upd d _ rfl
  case mov s d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
  case inc s d =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (kg_jab hl (fun _ => rfl) c).trans (upd d _ rfl)
  case con h0 t0 d =>
    simp only [aliasOp] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨l1, hl1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l2, hl2, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (kg_jab hl2 (fun _ => rfl) c).trans ((kg_jab hl1 (fun _ => rfl) c).trans (upd d _ rfl))
  case hed s d =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (kg_jab hl (fun _ => rfl) c).trans (upd d _ rfl)
  case tal s d =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (kg_jab hl (fun _ => rfl) c).trans (upd d _ rfl)
  case cel p =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact kg_jab hl (fun _ => rfl) c
  case lob p =>
    simp only [aliasOp] at h
    obtain ⟨ai, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨loc, hl, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact kg_jab hl (fun _ => rfl) c
  case equ l r =>
    simp only [aliasOp] at h
    split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl)
  case spy e p d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case nok u f d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case cal a v d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case caf a v d n =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case cam a v d k =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case csl a s d =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case csf a s d n =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  case csm a s d k =>
    simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact upd d _ rfl
  all_goals (simp only [aliasOp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl)

/-- **A body keeps `has-imm` of every register that none of its ops writes.** -/
theorem kg_body_imm {pick : List Nat → Nat} : ∀ (ops : List Pole) (st : ABody) (out : List Pole) (st' : ABody),
    aliasBody pick ops st = some (out, st') → ∀ c, c ∉ ops.filterMap aliasDst → immAt st'.loc c = immAt st.loc c
  | [], st, out, st', h, c, _ => by
    simp only [aliasBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; rfl
  | op :: l, st, out, st', h, c, hc => by
    simp only [aliasBody] at h
    obtain ⟨⟨res, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out2, st2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have hx1 : aliasDst op ≠ some c := fun e => hc (by simp [e])
    have hx2 : c ∉ l.filterMap aliasDst := fun hm => hc (by
      rw [List.filterMap_cons]; split
      · exact hm
      · exact List.mem_cons_of_mem _ hm)
    rw [kg_body_imm l st1 out2 st2 h2 c hx2, kg_op_imm h1 c hx1]

/-- **The parameter loop writes only the parameters.** -/
theorem kg_pars_other {g : AGen Map} : ∀ (ps : List Nat) (edges : List (Nat × List (Option Nat))) (loc loc' : AInfo),
    aliasPars g ps edges loc = some loc' → ∀ c, c ∉ ps → loc' c = loc c
  | [], _, loc, loc', h, c, _ => by simp only [aliasPars, Option.some.injEq] at h; rw [h]
  | x :: ps, edges, loc, loc', h, c, hc => by
    simp only [aliasPars] at h
    obtain ⟨ins, -, h⟩ := Option.bind_eq_some_iff.mp h
    rw [kg_pars_other ps _ _ loc' h c (fun m => hc (List.mem_cons_of_mem _ m))]
    exact as_upd_other _ _ (fun e => hc (e ▸ List.mem_cons_self))

/-- `List.mapM` in `Option`: every output comes from an input. -/
theorem kg_mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β} {y : β},
    l.mapM f = some ys → y ∈ ys → ∃ x ∈ l, f x = some y
  | [], ys, y, h, hy => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; cases hy
  | a :: l, ys, y, h, hy => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, e⟩ := kg_mapM_mem hbs hy
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- **R3: `param-info` keeps the `has-imm` that every argument there has**, when one is there (an edge
that passes `~` is skipped). -/
theorem kg_param_imm {ins : List (Option InfoReg)} {w : Noun} (hall : ∀ x, some x ∈ ins → x.hasImm = some w)
    (hex : ∃ x, some x ∈ ins) : (paramInfo ins).hasImm = some w := by
  have hall' : ∀ x ∈ ins.filterMap id, x.hasImm = some w := fun x hx =>
    hall x (by simpa using hx)
  have hfold : ∀ (t : List InfoReg) (h : InfoReg), h.hasImm = some w → (∀ x ∈ t, x.hasImm = some w) →
      (t.foldl (fun b a => joinReg a b) h).hasImm = some w := by
    intro t
    induction t with
    | nil => intro h hh _; exact hh
    | cons a t ih =>
      intro h hh ht
      exact ih _ (by simp [joinReg, ht a List.mem_cons_self, hh]) (fun x hx => ht x (List.mem_cons_of_mem _ hx))
  unfold paramInfo
  split
  · rename_i he
    obtain ⟨x, hx⟩ := hex
    have : x ∈ ins.filterMap id := by simpa using hx
    rw [he] at this; cases this
  · rename_i h t he
    rw [he] at hall'
    have hj := hfold t h (hall' h List.mem_cons_self) (fun x hx => hall' x (List.mem_cons_of_mem _ hx))
    split <;> simpa using hj

/-- **R3 at the parameter position `k`**: the parameter loop gives the `k`-th parameter `s` (the
parameters distinct) the `has-imm` `w` that every argument at `k` there has, when one is there. -/
theorem kg_pars_imm {g : AGen Map} {w : Noun} : ∀ (ps : List Nat) (edges : List (Nat × List (Option Nat)))
    (loc loc' : AInfo) (k s : Nat), aliasPars g ps edges loc = some loc' → ps.Nodup → ps[k]? = some s →
    (∀ e ∈ edges, ∀ x, aliasIn g (e.1, e.2.drop k) = some (some x) → x.hasImm = some w) →
    (∃ e ∈ edges, ∃ x, aliasIn g (e.1, e.2.drop k) = some (some x)) → immAt loc' s = some (some w)
  | [], _, _, _, _, _, _, _, hk, _, _ => by simp at hk
  | x :: ps, edges, loc, loc', 0, s, h, hn, hk, hall, hex => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simp only [aliasPars] at h
    obtain ⟨ins, hins, h⟩ := Option.bind_eq_some_iff.mp h
    rw [immAt, kg_pars_other ps _ _ loc' h x (List.nodup_cons.mp hn).1]
    simp only [updA, if_true, Option.map_some, Option.some.injEq]
    apply kg_param_imm
    · intro y hy
      obtain ⟨e, he, hy⟩ := kg_mapM_mem hins hy
      exact hall e he y (by simpa using hy)
    · obtain ⟨e, he, y, hy⟩ := hex
      obtain ⟨y', hy', e'⟩ := ast_mapM_mem hins he
      refine ⟨y, ?_⟩
      have : aliasIn g e = some (some y) := by simpa using hy
      rw [this] at e'; cases e'; exact hy'
  | x :: ps, edges, loc, loc', k + 1, s, h, hn, hk, hall, hex => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [aliasPars] at h
    obtain ⟨ins, -, h⟩ := Option.bind_eq_some_iff.mp h
    refine kg_pars_imm ps _ _ loc' k s h (List.nodup_cons.mp hn).2 hk (fun e he y hy => ?_) ?_
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact hall e0 he0 y (by simpa [List.drop_tail] using hy)
    · obtain ⟨e0, he0, y, hy⟩ := hex
      exact ⟨_, List.mem_map_of_mem he0, y, by simpa [List.drop_tail] using hy⟩

/-- The edges `+alias` lists into `o`: each from a listed predecessor, by a jump of its new end. -/
theorem kg_edges_mem {g : AGen Map} {o : Nat} {ps : List Nat} {edges : List (Nat × List (Option Nat))}
    (h : aliasEdges g o ps = some edges) {e : Nat × List (Option Nat)} (he : e ∈ edges) :
    ∃ p ∈ ps, ∃ pb j, HoonMap.get g.new p = some pb ∧ j ∈ getJmps pb.fin ∧ j.there = o ∧ e = (p, j.args) := by
  unfold aliasEdges at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨l1, hl1, hel⟩ := List.mem_flatten.mp he
  obtain ⟨p, hp, hpl⟩ := kg_mapM_mem hls hl1
  obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.mp hpl
  obtain ⟨j, hj, hje⟩ := List.mem_filterMap.mp hel
  split at hje
  · cases hje; exact ⟨p, hp, pb, j, hpb, hj, by assumption, rfl⟩
  · cases hje

theorem kg_edges_of {g : AGen Map} {o : Nat} {ps : List Nat} {edges : List (Nat × List (Option Nat))}
    (h : aliasEdges g o ps = some edges) {p : Nat} (hp : p ∈ ps) {pb : Blob} {j : Jmp}
    (hpb : HoonMap.get g.new p = some pb) (hj : j ∈ getJmps pb.fin) (he : j.there = o) : (p, j.args) ∈ edges := by
  unfold aliasEdges at h
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨l1, hl1, e1⟩ := ast_mapM_mem hls hp
  rw [hpb] at e1
  simp only [Option.map_some, Option.some.injEq] at e1
  refine List.mem_flatten.mpr ⟨l1, hl1, ?_⟩
  rw [← e1]
  exact List.mem_filterMap.mpr ⟨j, hj, by simp [he]⟩

/-! ## `has-imm` at the start of a block (R1, R2) -/

/-- **R2: the meet keeps an equal `has-imm`.** -/
theorem kg_join_imm {a b : AInfo} {c : Nat} {w : Option Noun} (ha : immAt a c = some w)
    (hb : immAt b c = some w) : immAt (joinInfoA a b) c = some w := by
  unfold immAt at *
  cases hx : a c with
  | none => rw [hx] at ha; cases ha
  | some x =>
    cases hy : b c with
    | none => rw [hy] at hb; cases hb
    | some y =>
      rw [hx] at ha; rw [hy] at hb
      simp only [Option.map_some, Option.some.injEq] at ha hb
      simp only [joinInfoA, hx, hy, Option.map_some, Option.some.injEq, joinRegE]
      split
      · exact ha
      · simp [joinReg, ha, hb]

theorem kg_fold_imm {g : AGen Map} {c : Nat} {w : Option Noun} : ∀ (t : List Nat) (acc res : AInfo),
    immAt acc c = some w → (∀ p ∈ t, ∀ i, g.info p = some i → immAt i c = some w) →
    t.foldlM (fun acc o1 => (g.info o1).map fun i1 => joinInfoA acc i1) acc = some res → immAt res c = some w
  | [], acc, res, ha, _, h => by
    simp only [List.foldlM_nil] at h
    cases h; exact ha
  | p :: t, acc, res, ha, hall, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i1, hi1, rfl⟩ := Option.map_eq_some_iff.mp h1
    exact kg_fold_imm t _ res (kg_join_imm ha (hall p List.mem_cons_self i1 hi1))
      (fun p' hp' => hall p' (List.mem_cons_of_mem _ hp')) h

/-- **The start of a block keeps an equal `has-imm` of `c`** of all its listed predecessors, when the
new end of a single one tests another register (a refinement writes only the tested register). -/
theorem kg_start_imm {g : AGen Map} {o c : Nat} {w : Option Noun} {ps : List Nat} {info : AInfo}
    (h : aliasStart g o ps = some info) (hall : ∀ p ∈ ps, ∀ i, g.info p = some i → immAt i c = some w)
    (hfin : ∀ p ∈ ps, ∀ pb c' z o', HoonMap.get g.new p = some pb →
      (pb.fin = Termin.brn c' z o' ∨ pb.fin = Termin.brz c' z o') → c' ≠ c) :
    immAt info c = some w := by
  cases ps with
  | nil => simp [aliasStart] at h
  | cons p t =>
    simp only [aliasStart] at h
    obtain ⟨i0, hi0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨info0, hf, h⟩ := Option.bind_eq_some_iff.mp h
    have h0 : immAt info0 c = some w := kg_fold_imm t i0 info0 (hall p List.mem_cons_self i0 hi0)
      (fun p' hp' => hall p' (List.mem_cons_of_mem _ hp')) hf
    split at h
    · cases h; exact h0
    · obtain ⟨pb, hpb, h⟩ := Option.bind_eq_some_iff.mp h
      have hne : ∀ c' z o', (pb.fin = Termin.brn c' z o' ∨ pb.fin = Termin.brz c' z o') → c' ≠ c :=
        fun c' z o' e => hfin p List.mem_cons_self pb c' z o' hpb e
      split at h
      · rename_i s z o' hfe
        have hs : c ≠ s := fun e => hne s z o' (Or.inl hfe) e.symm
        split at h
        · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
        · split at h
          · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
          · split at h
            · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
            · cases h
      · rename_i s z o' hfe
        have hs : c ≠ s := fun e => hne s z o' (Or.inr hfe) e.symm
        split at h
        · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
        · split at h
          · obtain ⟨si, -, h⟩ := Option.bind_eq_some_iff.mp h
            split at h
            · rw [← h0]; exact congrArg (Option.map _) (kg_jab_other h hs)
            · cases h; exact h0
          · cases h; exact h0
      · rename_i s z o' hfe
        split at h
        · rw [← h0]; exact kg_jab h (fun _ => rfl) c
        · split at h
          · cases h; exact h0
          · cases h
      · cases h; exact h0


/-! ## The end of a block (R1, R4) -/

theorem kg_jab_set {m m' : AInfo} {k : Nat} {f : InfoReg → InfoReg} (h : jabA m k f = some m') :
    ∃ i, m k = some i ∧ m' k = some (f i) := by
  unfold jabA at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x, hx, by simp [updA]⟩

/-- **A test `aliasFin` leaves knows no immediate of its register.** -/
theorem kg_fin_test {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool} {o : Nat} {fin : Termin}
    {rf : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o fin = some rf) {c' : Nat} {z o' : Jmp}
    (he : rf.1 = Termin.brn c' z o' ∨ rf.1 = Termin.brz c' z o') : immAt loc c' = some none := by
  cases fin with
  | brn s z0 o0 =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp h
      cases hh : ic.hasImm with
      | none =>
        cases hl : ic.isLoob <;> simp [hh, hl] at he <;> (obtain ⟨rfl, -⟩ := he; simp [immAt, hic, hh])
      | some w =>
        rcases w with (_ | _ | n) | ⟨a, b⟩ <;> simp [hh, aliasFold] at he
  | brz s z0 o0 =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp h
      cases hh : ic.hasImm with
      | none =>
        cases hl : ic.isCell <;> simp [hh, hl, aliasFold] at he
        obtain ⟨rfl, -⟩ := he; simp [immAt, hic, hh]
      | some w =>
        by_cases hw : w = Noun.atom 0 <;> simp [hh, hw, aliasFold] at he
  | clq s z0 o0 =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases he with he | he <;> split at he <;> (try split at he) <;> simp [aliasFold] at he
  | eqq l r z0 o0 =>
    simp only [aliasFin] at h
    split at h
    · cases h
    · split at h <;> (simp only [Option.some.injEq] at h; subst h; simp [aliasFold] at he)
  | hop t => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | jmp a w => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | jmf a w n => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | jsp a s => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | jsf a s n => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | don s => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | bom b => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he
  | lti n s z0 o0 => simp only [aliasFin, Option.some.injEq] at h; subst h; simp at he

/-- **R4: a test of `s` whose register holds the immediate `v` is folded to its side `v`**: the new
end jumps nowhere on the side `1 - v`. -/
theorem kg_fin_cut {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool} {o : Nat} {fin : Termin}
    {rf : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o fin = some rf) {s v B : Nat}
    (hT : TestSide true s (1 - v) B fin) (hi : immAt loc (old s) = some (some (Noun.atom v))) :
    ∀ j ∈ getJmps rf.1, j.there ≠ B := by
  obtain ⟨ic, hic, hh⟩ := Option.map_eq_some_iff.mp hi
  cases fin with
  | brn s' z0 o0 =>
    obtain ⟨rfl, hT⟩ := hT
    simp only [aliasFin] at h
    split at h
    · cases h
    · rw [hic] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rw [hh]
      rcases v with _ | _ | v <;> simp [aliasFold, getJmps] at hT ⊢ <;> omega
  | brz s' z0 o0 =>
    obtain ⟨rfl, hT⟩ := hT
    simp only [aliasFin] at h
    split at h
    · cases h
    · rw [hic] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rw [hh]
      rcases v with _ | v <;> simp [aliasFold, getJmps] at hT ⊢ <;> omega
  | _ => exact hT.elim

/-- **A new end passes nothing on any jump (and so did the old one), or it is the old `%hop` with its
arguments renamed by `old`.** -/
theorem kg_fin_hops {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool} {o : Nat} {fin : Termin}
    {rf : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o fin = some rf)
    (hnl : ∀ n s z o', fin ≠ Termin.lti n s z o') :
    ((∀ j ∈ getJmps fin, j.args = []) ∧ ∀ j ∈ getJmps rf.1, j.args = []) ∨
      ∃ t, fin = Termin.hop t ∧ rf.1 = Termin.hop { t with args := t.args.map (Option.map old) } := by
  cases fin with
  | hop t => simp only [aliasFin, Option.some.injEq] at h; subst h; exact Or.inr ⟨t, rfl, rfl⟩
  | lti n s z o' => exact absurd rfl (hnl n s z o')
  | eqq l r z o' =>
    left
    simp only [aliasFin] at h
    split at h
    · cases h
    · rename_i hargs
      simp only [not_or, ne_eq, Decidable.not_not] at hargs
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> simp [hargs]
      · split at h <;> (simp only [Option.some.injEq] at h; subst h)
        · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl <;> simp [hargs]
        · simp only [aliasFold, getJmps, List.mem_singleton] at hj; subst hj; rfl
  | clq s z o' | brn s z o' | brz s z o' =>
    left
    simp only [aliasFin] at h
    split at h
    · cases h
    · rename_i hargs
      simp only [not_or, ne_eq, Decidable.not_not] at hargs
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> simp [hargs]
      · obtain ⟨ic, -, rfl⟩ := Option.map_eq_some_iff.mp h
        repeat' split at hj
        all_goals (simp only [aliasFold, getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at hj)
        all_goals (try (rcases hj with rfl | rfl)) <;> (try subst hj) <;> simp [hargs]
  | jmp | jmf | jsp | jsf | don | bom =>
    left
    simp only [aliasFin, Option.some.injEq] at h; subst h
    exact ⟨fun j hj => by simp [getJmps] at hj, fun j hj => by simp [getJmps] at hj⟩

/-- **R1 after `X`**: when the new end of `X` (from `aliasFin` on an end with `L` on its refining side
`s = v`) still jumps to `L`, the start of `L` from `X` alone gives `old s` the immediate `v`: the
refinement of an undecided test, or the facts of a test folded to `L`. -/
theorem kg_start_ref {g : AGen Map} {X L s v : Nat} {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat}
    {f : Bool} {fin : Termin} {rf : Termin × (Nat → List Nat) × Bool} {pb : Blob} {info : AInfo}
    (hf : aliasFin old loc rev f X fin = some rf) (hT : TestSide false s v L fin)
    (hi : g.info X = some loc) (hn : HoonMap.get g.new X = some pb) (hpf : pb.fin = rf.1)
    (hj : ∃ j ∈ getJmps rf.1, j.there = L) (h : aliasStart g L [X] = some info) :
    immAt info (old s) = some (some (Noun.atom v)) := by
  simp only [aliasStart, hi, hn, List.foldlM_nil, Option.pure_def, Option.bind_some, ne_eq,
    not_true_eq_false, if_false, hpf] at h
  have set0 : ∀ w, jabA loc (old s) (fun i => { i with hasImm := some w }) = some info →
      immAt info (old s) = some (some w) := fun w hj => by
    obtain ⟨i, -, e⟩ := kg_jab_set hj
    simp [immAt, e]
  cases fin with
  | brn s' z0 o0 =>
    obtain ⟨rfl, hT⟩ := hT
    simp only [aliasFin] at hf
    split at hf
    · cases hf
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp hf
      cases hh : ic.hasImm with
      | none =>
        cases hl : ic.isLoob
        · simp only [hh, hl, Bool.false_eq_true, if_false, if_true] at h; try dsimp only at h
          rcases hT with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
          · rw [if_pos ⟨h1, h2⟩] at h; exact set0 _ h
          · rw [if_neg (fun e => h2 e.1), if_pos ⟨h1, h2⟩] at h; exact set0 _ h
        · simp only [hh, hl, Bool.false_eq_true, if_false, if_true] at h; try dsimp only at h
          rcases hT with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
          · rw [if_pos ⟨h1, h2⟩] at h; exact set0 _ h
          · rw [if_neg (fun e => h2 e.1), if_pos ⟨h1, h2⟩, hic] at h
            simp only [Option.bind_some, hl, if_true] at h
            exact set0 _ h
      | some w =>
        rcases w with (_ | _ | n) | ⟨a, b⟩
        · simp only [hh, aliasFold] at h hj; try dsimp only at h hj
          simp [getJmps] at hj
          cases h
          rcases hT with ⟨rfl, -, -⟩ | ⟨rfl, -, h2⟩
          · simp [immAt, hic, hh]
          · exact absurd hj h2
        · simp only [hh, aliasFold] at h hj; try dsimp only at h hj
          simp [getJmps] at hj
          cases h
          rcases hT with ⟨rfl, -, h2⟩ | ⟨rfl, -, -⟩
          · exact absurd hj h2
          · simp [immAt, hic, hh]
        · simp [hh, getJmps] at hj
        · simp [hh, getJmps] at hj
  | brz s' z0 o0 =>
    obtain ⟨rfl, hT⟩ := hT
    have hT' : v = 0 ∧ z0.there = L ∧ o0.there ≠ L := by
      rcases hT with hT | ⟨e, -⟩
      · exact hT
      · cases e
    obtain ⟨rfl, h1, h2⟩ := hT'
    simp only [aliasFin] at hf
    split at hf
    · cases hf
    · obtain ⟨ic, hic, rfl⟩ := Option.map_eq_some_iff.mp hf
      cases hh : ic.hasImm with
      | none =>
        cases hl : ic.isCell
        · simp only [hh, hl, Bool.false_eq_true, if_false, if_true] at h; try dsimp only at h
          rw [if_pos ⟨h1, h2⟩] at h; exact set0 _ h
        · simp [hh, hl, aliasFold, getJmps] at hj
          exact absurd hj h2
      | some w =>
        by_cases hw : w = Noun.atom 0
        · subst hw
          simp only [hh, aliasFold] at h; try dsimp only at h
          simp at h
          cases h
          simp [immAt, hic, hh]
        · simp [hh, hw, aliasFold, getJmps] at hj
          exact absurd hj h2
  | _ => exact hT.elim

/-! ## The shape of one step -/

theorem kg_block_drop {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {g g' : AGen Map} {o : Nat}
    (h : aliasBlock pick nargs bl g o = some g') (h0 : g.rev o = []) (ho : o ≠ 0) :
    g'.info = g.info ∧ g'.new = g.new ∧ g'.old = g.old := by
  unfold aliasBlock at h
  dsimp only at h
  rw [if_pos ⟨h0, ho⟩] at h
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, rfl⟩

/-- **A kept step**, all its parts. -/
theorem kg_block {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {g g' : AGen Map} {o : Nat}
    (h : aliasBlock pick nargs bl g o = some g') (hk : ¬ (g.rev o = [] ∧ o ≠ 0)) :
    ∃ info imms b edges loc0 rb rf,
      (if g.rev o = [] then some (entryInfo nargs) else aliasStart g o (g.rev o)) = some info ∧
      HoonMap.get bl o = some b ∧ aliasEdges g o (g.rev o) = some edges ∧ aliasPars g b.par edges info = some loc0 ∧
      aliasBody pick b.body { old := g.old, loc := loc0, imml := imms } = some rb ∧
      aliasFin rb.2.old rb.2.loc g.rev g.folded o b.fin = some rf ∧
      g'.old = rb.2.old ∧ g'.info o = some rb.2.loc ∧
      HoonMap.get g'.new o = some { par := b.par, body := rb.1, fin := rf.1 } := by
  unfold aliasBlock at h
  dsimp only at h
  rw [if_neg hk] at h
  obtain ⟨info, hinfo, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨imms, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨edges, hed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨loc0, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rb, hrb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rf, hrf, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨info, imms, b, edges, loc0, rb, rf, hinfo, hb, hed, hl, hrb, hrf, rfl, by simp [updA],
    by simp [HoonMap.get_put]⟩

theorem kg_start_one {g g' : AGen Map} {X L : Nat} (h1 : g'.info X = g.info X)
    (h2 : HoonMap.get g'.new X = HoonMap.get g.new X) : aliasStart g' L [X] = aliasStart g L [X] := by
  simp only [aliasStart, h1, h2, List.foldlM_nil]

/-! ## Paths -/

theorem kg_side_jmp {all : Bool} {s v L : Nat} {f : Termin} (h : TestSide all s v L f) :
    (∃ j ∈ getJmps f, j.there = L) ∧ s ∈ finRegs f := by
  cases f with
  | brn s' z o =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, by simp [finRegs]⟩
    rcases h with ⟨-, e, -⟩ | ⟨-, e, -⟩
    · exact ⟨z, by simp [getJmps], e⟩
    · exact ⟨o, by simp [getJmps], e⟩
  | brz s' z o =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, by simp [finRegs]⟩
    rcases h with ⟨-, e, -⟩ | ⟨-, -, e, -⟩
    · exact ⟨z, by simp [getJmps], e⟩
    · exact ⟨o, by simp [getJmps], e⟩
  | _ => exact h.elim

/-- A block that `L` dominates, other than `L`, has its predecessors dominated by `L`. -/
theorem kg_dom_pred {bl : Map Blob} {L o p : Nat} {b : Blob} {j : Jmp} (hL : Dom bl L o) (hne : L ≠ o)
    (hb : HoonMap.get bl p = some b) (hj : j ∈ getJmps b.fin) (he : j.there = o) : Dom bl L p := by
  intro π hπ
  have h := hL (p :: π) (he ▸ BPath.step hπ hb hj)
  rcases List.mem_cons.mp h with e | h
  · exact absurd e hne
  · exact h

/-- **A dominator of the one predecessor dominates the block** (X17's guard at `q` is one at `B`). -/
theorem kg_dom_only {bl : Map Blob} {L q B : Nat} (hL : Dom bl L q) (hOnly : OnlyPred bl (fun _ _ => False) B q)
    (hB0 : B ≠ 0) :
    Dom bl L B := by
  intro p hp
  cases hp with
  | start => exact absurd rfl hB0
  | step hp' hb hj =>
    have e := hOnly _ _ _ (ssk_bpath_reach hp' _ List.mem_cons_self) hb hj rfl id
    subst e
    exact List.mem_cons_of_mem _ (hL _ hp')

/-! ## Domination over the kept edges (track O40) -/

theorem keptPath_cons {ex : Nat → Nat → Prop} {Y P : Nat} {p : List Nat} :
    KeptPath ex (Y :: P :: p) ↔ ¬ ex P Y ∧ KeptPath ex (P :: p) := Iff.rfl

theorem keptPath_tail {ex : Nat → Nat → Prop} : ∀ {Y : Nat} {l : List Nat}, KeptPath ex (Y :: l) → KeptPath ex l
  | _, [], _ => trivial
  | _, _ :: _, h => (keptPath_cons.mp h).2

/-- More excluded edges (at reachable edges), fewer kept paths of blocks. -/
theorem keptPath_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y) :
    ∀ {l : List Nat}, BPath bl l → KeptPath ex' l → KeptPath ex l
  | _, BPath.start, _ => trivial
  | _, @BPath.step _ _ _ p o b j hp hb hj, h => keptPath_cons.mpr
      ⟨fun hx => (keptPath_cons.mp h).1 (hex _ _ ⟨b, j, ssk_bpath_reach hp _ List.mem_cons_self, hb, hj, rfl⟩ hx),
       keptPath_mono hex hp (keptPath_cons.mp h).2⟩

/-- A path of blocks keeps the edges `ex` if each of its edges that `ex1` keeps `ex` keeps. -/
theorem keptPath_of_edges {bl : Map Blob} {ex ex1 : Nat → Nat → Prop} :
    ∀ {l : List Nat}, BPath bl l → KeptPath ex1 l →
      (∀ P bP j, P ∈ l → Reach bl P → HoonMap.get bl P = some bP → j ∈ getJmps bP.fin → ¬ ex1 P j.there →
        ¬ ex P j.there) → KeptPath ex l
  | _, BPath.start, _, _ => trivial
  | _, @BPath.step _ _ _ p o b j hp hb hj, hk, h => keptPath_cons.mpr
      ⟨h o b j (List.mem_cons_of_mem _ List.mem_cons_self) (ssk_bpath_reach hp _ List.mem_cons_self) hb hj
        (keptPath_cons.mp hk).1,
       keptPath_of_edges hp (keptPath_cons.mp hk).2 fun P bP j' hP => h P bP j' (List.mem_cons_of_mem _ hP)⟩

/-- A block on a kept path, but its last, has a kept edge out. -/
theorem keptPath_out {ex : Nat → Nat → Prop} : ∀ {o y : Nat} {l : List Nat}, KeptPath ex (o :: l) → y ∈ l →
    ∃ Z, ¬ ex y Z
  | _, _, [], _, h => absurd h List.not_mem_nil
  | o, y, P :: l, hk, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨o, (keptPath_cons.mp hk).1⟩
    · exact keptPath_out (keptPath_cons.mp hk).2 h

theorem dom_kept {bl : Map Blob} {ex : Nat → Nat → Prop} {L q : Nat} (h : Dom bl L q) : KeptDom bl ex L q :=
  fun p hp _ => h p hp

theorem keptDom_refl {bl : Map Blob} {ex : Nat → Nat → Prop} {q : Nat} : KeptDom bl ex q q :=
  fun _ _ _ => List.mem_cons_self

theorem keptDom_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y)
    {L q : Nat} (h : KeptDom bl ex L q) : KeptDom bl ex' L q :=
  fun p hp hk => h p hp (keptPath_mono hex hp hk)

/-- **Kept domination is transitive** (a kept path through `D` passes `L`). -/
theorem keptDom_trans {bl : Map Blob} {ex : Nat → Nat → Prop} {L D E : Nat} (h1 : KeptDom bl ex L D)
    (h2 : KeptDom bl ex D E) : KeptDom bl ex L E := by
  have key : ∀ {q : List Nat}, BPath bl q → KeptPath ex q → D ∈ q → L ∈ q := by
    intro q hq
    induction hq with
    | start => intro _ h; have e := List.mem_singleton.mp h; subst e; exact h1 [] BPath.start trivial
    | @step p o b j hp hb hj ih =>
      intro hk h
      rcases List.mem_cons.mp h with e | h
      · subst e; exact h1 _ (BPath.step hp hb hj) hk
      · exact List.mem_cons_of_mem _ (ih (keptPath_cons.mp hk).2 h)
  exact fun p hp hk => key hp hk (h2 p hp hk)

/-- **A kept dominator of a block, but the block, dominates its predecessors over kept edges**
(`kg_dom_pred` over the kept edges). -/
theorem keptDom_pred {bl : Map Blob} {ex : Nat → Nat → Prop} {L o p : Nat} {b : Blob} {j : Jmp}
    (hL : KeptDom bl ex L o) (hne : L ≠ o) (hb : HoonMap.get bl p = some b) (hj : j ∈ getJmps b.fin)
    (he : j.there = o) (hx : ¬ ex p o) : KeptDom bl ex L p := by
  intro π hπ hk
  have h := hL (p :: π) (he ▸ BPath.step hπ hb hj) (keptPath_cons.mpr ⟨hx, hk⟩)
  rcases List.mem_cons.mp h with e | h
  · exact absurd e hne
  · exact h

/-- A walked reachable block dominated by `L` has `L` walked. -/
theorem kg_dom_pre {bl : Map Blob} {pre l : List Nat} (ht : TopoOK bl (pre ++ l)) {L p : Nat} (hp : p ∈ pre)
    (hR : Reach bl p) (hL : Dom bl L p) : L ∈ pre := by
  obtain ⟨π, hπ⟩ := awi_reach_bpath hR
  rcases List.mem_cons.mp (hL π hπ) with rfl | h
  · exact hp
  · exact awi_path_pre ht hπ hp L h

/-- A reachable predecessor of a walked block is walked. -/
theorem kg_pred_pre {bl : Map Blob} {pre l : List Nat} (ht : TopoOK bl (pre ++ l)) {L X : Nat} {bX : Blob}
    {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin) (he : j.there = L)
    (hL : L ∈ pre) : X ∈ pre := by
  obtain ⟨π, hπ⟩ := awi_reach_bpath hR
  exact awi_path_pre ht (he ▸ BPath.step hπ hb hj) hL X List.mem_cons_self

/-- The block after a non-empty walked part is not `0`. -/
theorem kg_ne_zero {bl : Map Blob} {pre l : List Nat} {o p : Nat} (ht : TopoOK bl (pre ++ o :: l)) (hp : p ∈ pre) :
    o ≠ 0 := by
  rintro rfl
  obtain ⟨hnd, h0, -⟩ := ht
  cases pre with
  | nil => cases hp
  | cons a t =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
    subst h0
    exact (List.nodup_cons.mp hnd).1 (List.mem_append_right _ List.mem_cons_self)

theorem kg_single {l : List Nat} {X : Nat} (h0 : l ≠ []) (hn : l.Nodup) (h : ∀ p ∈ l, p = X) : l = [X] := by
  cases l with
  | nil => exact absurd rfl h0
  | cons a t =>
    have ha := h a List.mem_cons_self
    subst ha
    cases t with
    | nil => rfl
    | cons b t' =>
      have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hb
      exact absurd List.mem_cons_self (List.nodup_cons.mp hn).1

/-! ## The register `s` read by `X`'s end -/

/-- **`s`, read by the end of the walked jumping block `X`**, has no definition or a definition that
counts in a walked jumping block (`DefFirst`: in `X` or on a path to it). -/
theorem kg_read_site {bl : Map Blob} (hS : AliasSSAB bl) {pre l : List Nat} (ht : TopoOK bl (pre ++ l))
    {X : Nat} {bX : Blob} {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin)
    (hX : X ∈ pre) {s : Nat} (hs : s ∈ finRegs bX.fin) :
    s ∉ allDefs bl ∨ ∃ st, LiveDef bl s st ∧ st.1 ∈ pre ∧ ∃ b j, HoonMap.get bl st.1 = some b ∧ j ∈ getJmps b.fin := by
  by_cases hd : s ∈ allDefs bl
  · right
    obtain ⟨π, hπ⟩ := awi_reach_bpath hR
    rcases hS.2 X π bX hπ hb bX.body.length s (Or.inr ⟨rfl, hs⟩) hd with hd | hd | ⟨o', ho', b2, hb2, hd⟩
    · exact ⟨(X, none), awi_par_live hR hb hd, hX, bX, j, hb, hj⟩
    · rw [List.take_length] at hd
      obtain ⟨i, op, hi, he⟩ := bdef_idx hd
      exact ⟨(X, some i), awi_jump_live hR hb hj hi he, hX, bX, j, hb, hj⟩
    · have hR' := ssk_bpath_reach hπ o' (List.mem_cons_of_mem _ ho')
      have ho'pre := awi_path_pre ht hπ hX o' ho'
      obtain ⟨b3, j3, hb3, hj3⟩ := bdef_jumps hπ rfl o' ho'
      rw [hb2] at hb3; cases hb3
      rcases List.mem_append.mp hd with hd | hd
      · exact ⟨(o', none), awi_par_live hR' hb2 hd, ho'pre, b2, j3, hb2, hj3⟩
      · obtain ⟨i, op, hi, he⟩ := bdef_idx hd
        exact ⟨(o', some i), awi_jump_live hR' hb2 hj3 hi he, ho'pre, b2, j3, hb2, hj3⟩
  · exact Or.inl hd

/-- **No reachable block walked after `X` writes `s`** (`DefOnceB`; a dead fill would need every read
of `s` in its block). -/
theorem kg_read_later {bl : Map Blob} (hS : AliasSSAB bl) {pre l : List Nat} (ht : TopoOK bl (pre ++ l))
    {X : Nat} {bX : Blob} {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin)
    (hX : X ∈ pre) {s : Nat} (hs : s ∈ finRegs bX.fin) :
    ∀ o ∈ l, Reach bl o → ∀ b', HoonMap.get bl o = some b' → s ∉ b'.body.filterMap aliasDst := by
  intro o ho hRo b' hb' hm
  have hdisj : ∀ a ∈ pre, a ≠ o := fun a ha e => (List.nodup_append.mp ht.1).2.2 a ha o ho e
  obtain ⟨k, op, hk, he⟩ := bdef_idx hm
  have hlive : LiveDef bl s (o, some k) := ⟨hRo, ⟨b', op, hb', hk, he⟩, fun i hi hdf => by
    obtain ⟨-, -, -, -, -, hrd⟩ := hdf
    exact hdisj X hX (hrd X bX bX.body.length hR hb (Or.inr ⟨rfl, hs⟩)).1⟩
  rcases kg_read_site hS ht hR hb hj hX hs with hd | ⟨st, hst, hsp, -⟩
  · exact hd (bdef_allDefs hb' (List.mem_append_right _ hm))
  · have e := hS.1 s _ _ hlive hst
    rw [← e] at hsp
    exact hdisj o hsp rfl

/-- **A copy `%mov u s` at op `i` of a reachable jumping block `D`** (track O29): no later op of `D`
writes `u` or `s` (`DefOnceB`; `u` is read at `i`, so `DefFirst` puts its definition before). -/
theorem kg_mov_later {bl : Map Blob} (hS : AliasSSAB bl) {pre l : List Nat} {D i u s : Nat} {bD : Blob} {jD : Jmp}
    (ht : TopoOK bl (pre ++ D :: l)) (hR : Reach bl D) (hb : HoonMap.get bl D = some bD)
    (hj : jD ∈ getJmps bD.fin) (hi : bD.body[i]? = some (Pole.mov u s)) :
    u ∉ (bD.body.drop (i + 1)).filterMap aliasDst ∧ s ∉ (bD.body.drop (i + 1)).filterMap aliasDst := by
  have later : ∀ x, x ∈ (bD.body.drop (i + 1)).filterMap aliasDst → ∃ k, i < k ∧ LiveDef bl x (D, some k) :=
    fun x hx => by
      obtain ⟨k, op, hk, he⟩ := bdef_idx hx
      rw [List.getElem?_drop] at hk
      exact ⟨i + 1 + k, by omega, awi_jump_live hR hb hj hk he⟩
  have hsD : LiveDef bl s (D, some i) := awi_jump_live hR hb hj hi rfl
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨k, hik, hlk⟩ := later u hx
    have hdef : u ∈ allDefs bl := bdef_allDefs hb (List.mem_append_right _ (by
      obtain ⟨k', op, hk', he⟩ := bdef_idx hx
      rw [List.getElem?_drop] at hk'
      exact List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hk', he⟩))
    obtain ⟨π, hπ⟩ := awi_reach_bpath hR
    have hrd : u ∈ ((bD.body.drop i).head?.map aliasReads).getD [] := by
      rw [List.head?_drop, hi]
      by_cases e : u = s
      · subst e; simp [aliasReads, aliasDst, poleRegs]
      · simp [aliasReads, aliasDst, poleRegs, List.erase_cons, beq_eq_false_iff_ne.mpr e]
    rcases hS.2 D π bD hπ hb i u (Or.inl hrd) hdef with hd | hd | ⟨o', ho', b2, hb2, hd⟩
    · have := hS.1 u _ _ hlk (awi_par_live hR hb hd); simp at this
    · obtain ⟨k', op, hk', he⟩ := bdef_idx hd
      have hlt : k' < i := by
        have := (List.getElem?_eq_some_iff.mp hk').1; simp at this; omega
      rw [List.getElem?_take, if_pos hlt] at hk'
      have := hS.1 u _ _ hlk (awi_jump_live hR hb hj hk' he); simp at this; omega
    · have hlt := (awi_bpath_idx ht hπ rfl).2 o' ho'
      have hR' := ssk_bpath_reach hπ o' (List.mem_cons_of_mem _ ho')
      obtain ⟨b3, j3, hb3, hj3⟩ := bdef_jumps hπ rfl o' ho'
      rw [hb2] at hb3; cases hb3
      have hst : ∃ st, LiveDef bl u st ∧ st.1 = o' := by
        rcases List.mem_append.mp hd with hd | hd
        · exact ⟨_, awi_par_live hR' hb2 hd, rfl⟩
        · obtain ⟨k'', op, hk'', he⟩ := bdef_idx hd
          exact ⟨_, awi_jump_live hR' hb2 hj3 hk'' he, rfl⟩
      obtain ⟨st, hst, e⟩ := hst
      have := hS.1 u _ _ hlk hst
      subst e
      rw [← this] at hlt
      exact Nat.lt_irrefl _ hlt
  · obtain ⟨k, hik, hlk⟩ := later s hx
    have := hS.1 s _ _ hlk hsD; simp at this; omega

/-- **`s` is in `DoneW`** once `X` is walked. -/
theorem kg_doneW {bl : Map Blob} (hS : AliasSSAB bl) {pre l : List Nat} (ht : TopoOK bl (pre ++ l))
    {X : Nat} {bX : Blob} {j : Jmp} (hR : Reach bl X) (hb : HoonMap.get bl X = some bX) (hj : j ∈ getJmps bX.fin)
    (hX : X ∈ pre) {s : Nat} (hs : s ∈ finRegs bX.fin) : DoneW bl pre s := by
  refine ⟨?_, Or.inr ⟨X, bX, bX.body.length, hR, hb, Or.inr ⟨rfl, hs⟩⟩, fun o' i hdf => ?_⟩
  · rcases kg_read_site hS ht hR hb hj hX hs with hd | ⟨st, hst, hsp, hjs⟩
    · exact Or.inl hd
    · exact Or.inr ⟨st, hst, hsp, Or.inr hjs⟩
  · obtain ⟨b2, hb2, ⟨u, hu⟩, -, -, hrd⟩ := hdf
    have e := (hrd X bX bX.body.length hR hb (Or.inr ⟨rfl, hs⟩)).1
    subst e
    rw [hb] at hb2; cases hb2
    rw [hu] at hj; simp [getJmps] at hj


/-! ## Facts of the walk -/

theorem kg_side_le {all : Bool} {s v L : Nat} {f : Termin} (h : TestSide all s v L f) : v ≤ 1 := by
  cases f with
  | brn s' z o => obtain ⟨-, h⟩ := h; rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  | brz s' z o => obtain ⟨-, h⟩ := h; rcases h with ⟨rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  | _ => exact h.elim

/-- `L` dominating the next block is that block or walked. -/
theorem kg_dom_self {bl : Map Blob} {pre l : List Nat} {L o : Nat} (ht : TopoOK bl (pre ++ o :: l))
    (hRo : Reach bl o) (hL : Dom bl L o) : L = o ∨ L ∈ pre := by
  obtain ⟨π, hπ⟩ := awi_reach_bpath hRo
  rcases List.mem_cons.mp (hL π hπ) with h' | h'
  · exact Or.inl h'
  · have ht' : TopoOK bl ((pre ++ [o]) ++ l) := by simpa using ht
    have := awi_path_pre ht' hπ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) L h'
    rcases List.mem_append.mp this with h'' | h''
    · exact Or.inr h''
    · exact Or.inl (List.mem_singleton.mp h'')

/-- **The parameters and the body of a reachable jumping block outside `pre` keep `has-imm` of a name
in `DefW`.** -/
theorem kg_pb_imm {pick : List Nat → Nat} {bl : Map Blob} (hS : AliasSSAB bl) {pre : List Nat} {o n : Nat}
    {b : Blob} {j : Jmp} {g : AGen Map} {edges : List (Nat × List (Option Nat))} {info loc0 : AInfo}
    {imms : AImms} {rb : List Pole × ABody} (hRo : Reach bl o) (hb : HoonMap.get bl o = some b)
    (hj : j ∈ getJmps b.fin) (hopre : o ∉ pre) (hdw : DefW bl pre n) (hl : aliasPars g b.par edges info = some loc0)
    (hrb : aliasBody pick b.body { old := g.old, loc := loc0, imml := imms } = some rb) :
    immAt rb.2.loc n = immAt info n := by
  have hpar : n ∉ b.par := fun hm => awi_par_notDefW hS.1 hRo hb hm hopre hdw
  have hdst : n ∉ b.body.filterMap aliasDst := fun hm => by
    obtain ⟨k, op, hk, he⟩ := bdef_idx hm
    refine (awi_dst_notDefW hS.1 hRo hb hk he (fun hdf => ?_) hopre).1 hdw
    obtain ⟨b2, hb2, ⟨u, hu⟩, -⟩ := hdf
    rw [hb] at hb2; cases hb2
    rw [hu] at hj; simp [getJmps] at hj
  have h0 : immAt loc0 n = immAt info n := by unfold immAt; rw [kg_pars_other b.par edges info loc0 hl _ hpar]
  rw [kg_body_imm b.body _ rb.1 rb.2 (by rw [hrb]) _ hdst]
  exact h0

/-- `s`, a parameter of the reachable `J` read by the end of the reachable `q`, is the destination of no
op of a reachable block (`DefOnceB`; a dead fill would need every read of `s` in its block). -/
theorem kg_par_nodst {bl : Map Blob} (hS : AliasSSAB bl) {J q s : Nat} {bJ bq : Blob} (hRJ : Reach bl J)
    (hbJ : HoonMap.get bl J = some bJ) (hs : s ∈ bJ.par) (hRq : Reach bl q) (hbq : HoonMap.get bl q = some bq)
    {iq : Nat} {jq : Jmp} (hsq : ReadAt bq iq s) (hjq : jq ∈ getJmps bq.fin) :
    ∀ o b, Reach bl o → HoonMap.get bl o = some b → s ∉ b.body.filterMap aliasDst := by
  intro o b hRo hb hm
  obtain ⟨i, op, hi, he⟩ := bdef_idx hm
  have hlive : LiveDef bl s (o, some i) := ⟨hRo, ⟨b, op, hb, hi, he⟩, fun i' hi' hdf => by
    cases hi'
    obtain ⟨b0, hb0, ⟨u0, hu0⟩, -, -, hrd⟩ := hdf
    obtain ⟨e, -⟩ := hrd q bq iq hRq hbq hsq
    rw [← e, hbq] at hb0
    cases hb0
    rw [hu0] at hjq
    simp [getJmps] at hjq⟩
  have := hS.1 s _ _ hlive (awi_par_live hRJ hbJ hs)
  simp at this

/-- Where a block is walked is unique. -/
theorem kg_pre_eq {pre pre' l l' : List Nat} {o : Nat} (hn : (pre ++ o :: l).Nodup)
    (h : pre ++ o :: l = pre' ++ o :: l') : pre = pre' := by
  have n1 : o ∉ pre := fun h' => (List.nodup_append.mp hn).2.2 o h' o List.mem_cons_self rfl
  have n2 : o ∉ pre' := fun h' => (List.nodup_append.mp (h ▸ hn)).2.2 o h' o List.mem_cons_self rfl
  have e := idxOf_pre (l := l) n1
  rw [h, idxOf_pre n2] at e
  exact (List.append_inj h e.symm).1

/-- A walk keeps the new block and the facts of a block it does not walk. -/
theorem kg_walk_frame {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {x : Nat} :
    ∀ (m : List Nat) (g g' : AGen Map), aliasWalk pick nargs bl m g = some g' → x ∉ m →
      g'.info x = g.info x ∧ HoonMap.get g'.new x = HoonMap.get g.new x
  | [], g, g', h, _ => by simp only [aliasWalk, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | o :: m, g, g', h, hx => by
    simp only [aliasWalk] at h
    obtain ⟨g1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e1, e2⟩ := kg_walk_frame m g1 g' h (fun hm => hx (List.mem_cons_of_mem _ hm))
    obtain ⟨f1, -, f3⟩ := (awk_block h1).2 x (fun e => hx (e ▸ List.mem_cons_self))
    exact ⟨e1.trans f1, e2.trans f3⟩

/-- `SInv` at a point of the walk from its start. -/
theorem kg_sinv {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {pre l : List Nat} {g : AGen Map} (hto : topo = pre ++ l)
    (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) : SInv bl (pre ++ l) pre g := by
  subst hto
  have := sst_walk_part hpick hD pre [] l _ g (by simpa using hT.1.1) (by simpa using sst_init (Map := Map) hT) hw
  simpa using this

/-- **An invariant of the walk from its start**: true at the start and kept by every step (which may
read the walk so far and `SInv`), it holds at every point of the walk. -/
theorem kg_walk {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) (I : List Nat → AGen Map → Prop) (h0 : I [] (aliasInit rev))
    (hs : ∀ pre o l g g', topo = pre ++ o :: l → aliasWalk pick nargs bl pre (aliasInit rev) = some g →
      SInv bl (pre ++ o :: l) pre g → I pre g → aliasBlock pick nargs bl g o = some g' → I (pre ++ [o]) g') :
    ∀ pre l g, topo = pre ++ l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → I pre g := by
  have aux : ∀ (m pre r : List Nat) (g g' : AGen Map), topo = pre ++ m ++ r →
      aliasWalk pick nargs bl pre (aliasInit rev) = some g → I pre g →
      aliasWalk pick nargs bl m g = some g' → I (pre ++ m) g' := by
    intro m
    induction m with
    | nil =>
      intro pre r g g' _ _ hI hw
      simp only [aliasWalk, Option.some.injEq] at hw; subst hw; simpa using hI
    | cons o m ih =>
      intro pre r g g' hto h1 hI hw
      simp only [aliasWalk] at hw
      obtain ⟨g1, h2, hw⟩ := Option.bind_eq_some_iff.mp hw
      have hto' : topo = pre ++ o :: (m ++ r) := by simp [hto]
      have hI1 := hs pre o (m ++ r) g g1 hto' h1 (kg_sinv hpick hD hT hto' h1) hI h2
      have h1' : aliasWalk pick nargs bl (pre ++ [o]) (aliasInit rev) = some g1 := by
        rw [awa_walk_append, h1, Option.bind_some]; simp only [aliasWalk, h2, Option.bind_some]
      have := ih (pre ++ [o]) r g1 g' (by simp [hto]) h1' hI1 hw
      simpa using this
  intro pre l g hto hw
  simpa using aux pre [] l _ g (by simpa using hto) rfl h0 hw

/-! ## The carry below `L` -/

/-- **The walk invariant for one `(L, s, v)`** at the point `pre` with state `g`: a block with facts or
a new block was walked and kept (and is reachable); a new end passes nothing (nor did the old one), or
is the old `%hop` with its arguments renamed; once `L` is walked, `old s` is defined in `pre`; and every
walked jumping block `L` dominates that the walk kept knows the immediate `v` at `old s`, its new end
tests no register named `old s`, jumps to no side `1 - v` of a test of `s`, and passes `old s` where
its old `%hop` passed `s`.  The fact at `L` itself is a hypothesis of the step (`kinv_step`): the
refinement after `L`'s one predecessor (DIRECT, `XRef`), the parameter rule at a join (COPY), or the
meet of the predecessors (the guard). -/
structure KInv (bl : Map Blob) (L s v : Nat) (pre : List Nat) (g : AGen Map) : Prop where
  kept : ∀ t, ((g.info t).isSome ∨ (HoonMap.get g.new t).isSome) →
    t ∈ pre ∧ Reach bl t ∧ (g.info t).isSome ∧ (HoonMap.get g.new t).isSome
  hops : ∀ p pb, HoonMap.get g.new p = some pb → ∃ b, HoonMap.get bl p = some b ∧
    (((∀ j ∈ getJmps b.fin, j.args = []) ∧ ∀ j ∈ getJmps pb.fin, j.args = []) ∨
      ∃ t f, b.fin = Termin.hop t ∧ pb.fin = Termin.hop { t with args := t.args.map (Option.map f) })
  dw : L ∈ pre → DefW bl pre (g.old s)
  below : ∀ p i b j, p ∈ pre → Dom bl L p → g.info p = some i → HoonMap.get bl p = some b →
    j ∈ getJmps b.fin → immAt i (g.old s) = some (some (Noun.atom v)) ∧
      ∀ pb, HoonMap.get g.new p = some pb →
        (∀ c z o, (pb.fin = Termin.brn c z o ∨ pb.fin = Termin.brz c z o) → c ≠ g.old s) ∧
        (∀ B, TestSide true s (1 - v) B b.fin → ∀ j' ∈ getJmps pb.fin, j'.there ≠ B) ∧
        ∀ t t' (k : Nat), b.fin = Termin.hop t → pb.fin = Termin.hop t' → t.args[k]? = some (some s) →
          t'.args[k]? = some (some (g.old s))

theorem kinv_init {bl : Map Blob} {L s v : Nat} (rev : Map (List Nat)) :
    KInv bl L s v [] (aliasInit (Map := Map) rev) where
  kept := fun t h => by simp [aliasInit, HoonMap.get_empty] at h
  hops := fun p pb h => by simp [aliasInit, HoonMap.get_empty] at h
  dw := fun h => absurd h List.not_mem_nil
  below := fun _ _ _ _ h => absurd h List.not_mem_nil

/-- **One block of the walk keeps `KInv`**, given that no block after `L` writes `s` (`hstab`) and the
source at `L` (`hsrc`: at `L`'s turn, `old s` becomes defined in the walked part, and if `L` was kept
and jumps, its facts at the end hold the immediate `v` at `old s`). -/
theorem kinv_step {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br)
    {L s v : Nat} {pre l : List Nat} {o : Nat} {g g' : AGen Map}
    (ht : TopoOK bl (pre ++ o :: l)) (hI : SInv bl (pre ++ o :: l) pre g) (hK : KInv bl L s v pre g)
    (h : aliasBlock pick nargs bl g o = some g')
    (hstab : L ∈ pre → Reach bl o → ∀ b, HoonMap.get bl o = some b → s ∉ b.body.filterMap aliasDst)
    (hsrc : o = L → DefW bl (pre ++ [o]) (g'.old s) ∧ ∀ i b j, g'.info o = some i → HoonMap.get bl o = some b →
      j ∈ getJmps b.fin → immAt i (g'.old s) = some (some (Noun.atom v))) :
    KInv bl L s v (pre ++ [o]) g' := by
  have hS : AliasSSAB bl := hD.2.1
  have hopre : o ∉ pre := fun h' => (List.nodup_append.mp ht.1).2.2 o h' o List.mem_cons_self rfl
  have hstable : L ∈ pre → g'.old s = g.old s := fun hL =>
    awi_frame_step ht hI.rev h (fun hRo b hb => hstab hL hRo b hb)
  have mem1 : ∀ {x}, x ∈ pre → x ∈ pre ++ [o] := fun hx => List.mem_append_left _ hx
  have memo : ∀ {x}, x ∈ pre ++ [o] → x ≠ o → x ∈ pre := fun hx hne => by
    rcases List.mem_append.mp hx with h' | h'
    · exact h'
    · exact absurd (List.mem_singleton.mp h') hne
  have hdw : L ∈ pre ++ [o] → DefW bl (pre ++ [o]) (g'.old s) := fun hL => by
    by_cases e : o = L
    · exact (hsrc e).1
    · have hLp := memo hL (Ne.symm e)
      rw [hstable hLp]
      exact (hK.dw hLp).mono fun x hx => mem1 hx
  obtain ⟨-, hfr⟩ := awk_block h
  by_cases hdrop : g.rev o = [] ∧ o ≠ 0
  · obtain ⟨hi, hn, hol⟩ := kg_block_drop h hdrop.1 hdrop.2
    refine ⟨fun t ht0 => ?_, fun p pb hpb => ?_, hdw, fun p i b j hp hL hip hb hj => ?_⟩
    · rw [hi, hn] at ht0 ⊢
      obtain ⟨a, b, c, d⟩ := hK.kept t ht0
      exact ⟨mem1 a, b, c, d⟩
    · rw [hn] at hpb; exact hK.hops p pb hpb
    · rw [hi] at hip
      have hp' := (hK.kept p (Or.inl (by rw [hip]; rfl))).1
      rw [hol, hn]
      exact hK.below p i b j hp' hL hip hb hj
  · obtain ⟨info, imms, b, edges, loc0, rb, rf, hinfo, hb, -, hl, hrb, hrf, hold, hio, hno⟩ := kg_block h hdrop
    have hRo : Reach bl o := by
      rcases (arev_step ht hI.rev h).2 with ⟨h0, ho, -⟩ | ⟨hR, -⟩
      · exact absurd ⟨h0, ho⟩ hdrop
      · exact hR
    refine ⟨fun t ht0 => ?_, fun p pb hpb => ?_, hdw, fun p i b' j hp hL hip hb' hj => ?_⟩
    · by_cases e : t = o
      · rw [e]
        exact ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), hRo, by rw [hio]; rfl, by rw [hno]; rfl⟩
      · obtain ⟨e1, -, e3⟩ := hfr t e
        rw [e1, e3] at ht0 ⊢
        obtain ⟨a, b, c, d⟩ := hK.kept t ht0
        exact ⟨mem1 a, b, c, d⟩
    · by_cases e : p = o
      · rw [e, hno] at hpb; cases hpb
        refine ⟨b, by rw [e]; exact hb, ?_⟩
        rcases kg_fin_hops hrf (hD.2.2 o b hb) with h2 | ⟨t, h1, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨t, rb.2.old, h1, h2⟩
      · rw [(hfr p e).2.2] at hpb; exact hK.hops p pb hpb
    · by_cases e : p = o
      · rw [e] at hip hb' hL ⊢
        rw [hio] at hip; cases hip
        rw [hb] at hb'; cases hb'
        have hloc : immAt rb.2.loc (rb.2.old s) = some (some (Noun.atom v)) := by
          rcases kg_dom_self ht hRo hL with eL | hLp
          · have := (hsrc eL.symm).2 rb.2.loc b j hio hb hj
            rwa [hold] at this
          · have hLne : L ≠ o := fun e => hopre (e ▸ hLp)
            have hst : rb.2.old s = g.old s := by rw [← hold]; exact hstable hLp
            have hne : g.rev o ≠ [] := fun h0 => hdrop ⟨h0, kg_ne_zero ht hLp⟩
            rw [if_neg hne] at hinfo
            have hps : ∀ p ∈ g.rev o, p ∈ pre ∧ Reach bl p ∧
                ∃ bp jp, HoonMap.get bl p = some bp ∧ jp ∈ getJmps bp.fin ∧ jp.there = o := fun p hp => by
              obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hI.rev.sound o p hp
              have hpp := awr_pre ht hpT hbp hjp hep
              exact ⟨hpp, hI.rev.reach o p hp hpp, bp, jp, hbp, hjp, hep⟩
            have hstart : immAt info (g.old s) = some (some (Noun.atom v)) := by
              refine kg_start_imm hinfo (fun p hp i hip => ?_) (fun p hp pb c' z o' hpb hf => ?_)
              · obtain ⟨hpp, hRp, bp, jp, hbp, hjp, hep⟩ := hps p hp
                exact (hK.below p i bp jp hpp (kg_dom_pred hL hLne hbp hjp hep) hip hbp hjp).1
              · obtain ⟨hpp, hRp, bp, jp, hbp, hjp, hep⟩ := hps p hp
                obtain ⟨-, -, hip, -⟩ := hK.kept p (Or.inr (by rw [hpb]; rfl))
                obtain ⟨i, hip⟩ := Option.isSome_iff_exists.mp hip
                exact ((hK.below p i bp jp hpp (kg_dom_pred hL hLne hbp hjp hep) hip hbp hjp).2 pb hpb).1 c' z o' hf
            rw [hst, kg_pb_imm hS hRo hb hj hopre (hK.dw hLp) hl hrb]
            exact hstart
        refine ⟨by rw [hold]; exact hloc, fun pb hpb => ?_⟩
        rw [hno] at hpb; cases hpb
        refine ⟨fun c' z o' hf e => ?_, fun B hT j' hj' => kg_fin_cut hrf hT hloc j' hj',
          fun t t' k ht1 ht2 hk => ?_⟩
        · have h1 := kg_fin_test hrf hf
          rw [e, hold, hloc] at h1
          simp at h1
        · rw [ht1] at hrf
          simp only [aliasFin, Option.some.injEq] at hrf
          subst hrf
          have ht2' : t' = { t with args := t.args.map (Option.map rb.2.old) } := by
            simp only [Termin.hop.injEq] at ht2; exact ht2.symm
          subst ht2'
          simp [List.getElem?_map, hk, hold]
      · obtain ⟨e1, -, e3⟩ := hfr p e
        have hp' : p ∈ pre := memo hp e
        rw [e1] at hip
        have hRp := (hK.kept p (Or.inl (by rw [hip]; rfl))).2.1
        rw [hstable (kg_dom_pre ht hp' hRp hL), e3]
        exact hK.below p i b' j hp' hL hip hb' hj

/-! ## DIRECT: the source after `L`'s one predecessor -/

/-- **DIRECT's source** (R1): while `X` still jumps to `L`, the start of `L` from `X` alone gives `old s`
the immediate `v`. -/
def XRef (L X s v : Nat) (pre : List Nat) (g : AGen Map) : Prop :=
  ∀ iX pbX, X ∈ pre → g.info X = some iX → HoonMap.get g.new X = some pbX →
    (∃ j ∈ getJmps pbX.fin, j.there = L) → ∀ info, aliasStart g L [X] = some info →
      immAt info (g.old s) = some (some (Noun.atom v))

theorem xref_step {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br)
    {L X s v : Nat} {bX : Blob} (hRX : Reach bl X) (hbX : HoonMap.get bl X = some bX)
    (hside : TestSide false s v L bX.fin) {pre l : List Nat} {o : Nat} {g g' : AGen Map}
    (ht : TopoOK bl (pre ++ o :: l)) (hI : SInv bl (pre ++ o :: l) pre g) (hK : KInv bl L s v pre g)
    (hX : XRef L X s v pre g) (h : aliasBlock pick nargs bl g o = some g') : XRef L X s v (pre ++ [o]) g' := by
  have hS : AliasSSAB bl := hD.2.1
  obtain ⟨⟨jL, hjL, heL⟩, hsX⟩ := kg_side_jmp hside
  have hstable : X ∈ pre → g'.old s = g.old s := fun hX =>
    awi_frame_step ht hI.rev h (fun hRo b hb => kg_read_later hS ht hRX hbX hjL hX hsX o List.mem_cons_self hRo b hb)
  intro iX pbX hXm hiX hnX hj info' hinfo'
  by_cases hdrop : g.rev o = [] ∧ o ≠ 0
  · obtain ⟨hi, hn, hol⟩ := kg_block_drop h hdrop.1 hdrop.2
    rw [hi] at hiX; rw [hn] at hnX
    have hX' := (hK.kept X (Or.inl (by rw [hiX]; rfl))).1
    rw [hol]
    exact hX iX pbX hX' hiX hnX hj info'
      (by rw [← kg_start_one (g := g) (g' := g') (by rw [hi]) (by rw [hn])]; exact hinfo')
  · obtain ⟨info, imms, b, edges, loc0, rb, rf, hinfo, hb, -, hl, hrb, hrf, hold, hio, hno⟩ := kg_block h hdrop
    obtain ⟨-, hfr⟩ := awk_block h
    by_cases e : X = o
    · rw [e] at hiX hnX hinfo'
      have hbo : HoonMap.get bl o = some bX := e ▸ hbX
      rw [hb] at hbo; cases hbo
      rw [hio] at hiX; cases hiX
      rw [hno] at hnX; cases hnX
      rw [hold]
      exact kg_start_ref hrf hside hio hno rfl hj hinfo'
    · obtain ⟨e1, -, e3⟩ := hfr X e
      have hX' : X ∈ pre := by
        rcases List.mem_append.mp hXm with h' | h'
        · exact h'
        · exact absurd (List.mem_singleton.mp h') e
      rw [e1] at hiX; rw [e3] at hnX
      rw [hstable hX']
      exact hX iX pbX hX' hiX hnX hj info' (by rw [← kg_start_one (g := g) (g' := g') e1 e3]; exact hinfo')

/-- **DIRECT's source at `L`**: with `XRef`, the step at `L` gives what `kinv_step` asks. -/
theorem kinv_src_ref {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {Br : Map Blob → Prop}
    (hD : DInvS bl Br) {ex : Nat → Nat → Prop} {L X s v : Nat} {bX : Blob} (hLX : OnlyPred bl ex L X)
    (hRX : Reach bl X)
    (hbX : HoonMap.get bl X = some bX) (hside : TestSide false s v L bX.fin) {pre l : List Nat} {g g' : AGen Map}
    (ht : TopoOK bl (pre ++ L :: l)) (hI : SInv bl (pre ++ L :: l) pre g) (hK : KInv bl L s v pre g)
    (hX : XRef L X s v pre g) (hnex : ∀ p ∈ g.rev L, ¬ ex p L) (h : aliasBlock pick nargs bl g L = some g') :
    DefW bl (pre ++ [L]) (g'.old s) ∧ ∀ i b j, g'.info L = some i → HoonMap.get bl L = some b →
      j ∈ getJmps b.fin → immAt i (g'.old s) = some (some (Noun.atom v)) := by
  have hS : AliasSSAB bl := hD.2.1
  have hopre : L ∉ pre := fun h' => (List.nodup_append.mp ht.1).2.2 L h' L List.mem_cons_self rfl
  obtain ⟨⟨jL, hjL, heL⟩, hsX⟩ := kg_side_jmp hside
  have hXp : X ∈ pre := awr_pre ht (ht.2.2.2.1 X hRX) hbX hjL heL
  have hst : g'.old s = g.old s :=
    awi_frame_step ht hI.rev h (fun hRo b hb => kg_read_later hS ht hRX hbX hjL hXp hsX L List.mem_cons_self hRo b hb)
  have hdw : DefW bl pre (g.old s) := hI.glob s (kg_doneW hS ht hRX hbX hjL hXp hsX)
  refine ⟨by rw [hst]; exact hdw.mono fun x hx => List.mem_append_left _ hx, fun i b j hi hb hj => ?_⟩
  by_cases hdrop : g.rev L = [] ∧ L ≠ 0
  · rw [(kg_block_drop h hdrop.1 hdrop.2).1] at hi
    exact absurd (hK.kept L (Or.inl (by rw [hi]; rfl))).1 hopre
  · obtain ⟨info, imms, b', edges, loc0, rb, rf, hinfo, hb', -, hl, hrb, hrf, hold, hio, hno⟩ := kg_block h hdrop
    rw [hb] at hb'; cases hb'
    rw [hio] at hi; cases hi
    have hRo : Reach bl L := by
      rcases (arev_step ht hI.rev h).2 with ⟨h0, ho, -⟩ | ⟨hR, -⟩
      · exact absurd ⟨h0, ho⟩ hdrop
      · exact hR
    have hne : g.rev L ≠ [] := fun h0 => hdrop ⟨h0, kg_ne_zero ht hXp⟩
    rw [if_neg hne] at hinfo
    have hrX : g.rev L = [X] := kg_single hne (hI.rev.nodup L) (fun p hp => by
      obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hI.rev.sound L p hp
      have hpp := awr_pre ht hpT hbp hjp hep
      exact hLX p bp jp (hI.rev.reach L p hp hpp) hbp hjp hep (hnex p hp))
    rw [hrX] at hinfo
    obtain ⟨pbX, jx, hnX, hjx, hex⟩ := hI.live L X (by rw [hrX]; exact List.mem_singleton.mpr rfl) hXp
    obtain ⟨-, -, hiX, -⟩ := hK.kept X (Or.inr (by rw [hnX]; rfl))
    obtain ⟨iX, hiX⟩ := Option.isSome_iff_exists.mp hiX
    rw [hst, kg_pb_imm hS hRo hb hj hopre hdw hl hrb]
    exact hX iX pbX hXp hiX hnX ⟨jx, hjx, hex⟩ info hinfo

/-! ## Below a dropped block -/

/-- **Below a dropped block**: while `L` has no new block, no walked reachable block it dominates has
one (a walked dropped block is listed nowhere, `SInv.live`). -/
def DropI (bl : Map Blob) (L : Nat) (pre : List Nat) (g : AGen Map) : Prop :=
  HoonMap.get g.new L = none → ∀ p ∈ pre, Reach bl p → Dom bl L p → HoonMap.get g.new p = none

theorem drop_step {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {L : Nat} {pre l : List Nat} {o : Nat}
    {g g' : AGen Map} (ht : TopoOK bl (pre ++ o :: l)) (hI : SInv bl (pre ++ o :: l) pre g) (hK : DropI bl L pre g)
    (h : aliasBlock pick nargs bl g o = some g') : DropI bl L (pre ++ [o]) g' := by
  intro hL p hp hRp hd
  have hopre : o ∉ pre := fun h' => (List.nodup_append.mp ht.1).2.2 o h' o List.mem_cons_self rfl
  obtain ⟨-, hfr⟩ := awk_block h
  by_cases eL : L = o
  · subst eL
    rcases List.mem_append.mp hp with hp | hp
    · exact absurd (kg_dom_pre ht hp hRp hd) hopre
    · rw [List.mem_singleton.mp hp]; exact hL
  · have hL0 : HoonMap.get g.new L = none := by rw [← (hfr L eL).2.2]; exact hL
    by_cases ep : p = o
    · subst ep
      have hLp : L ∈ pre := (kg_dom_self ht hRp hd).resolve_left eL
      have hr : g.rev p = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
        obtain ⟨hqT, bq, jq, hbq, hjq, heq⟩ := hI.rev.sound p q hq
        have hqp := awr_pre ht hqT hbq hjq heq
        obtain ⟨pb, j, hpb, -, -⟩ := hI.live p q hq hqp
        rw [hK hL0 q hqp (hI.rev.reach p q hq hqp) (kg_dom_pred hd eL hbq hjq heq)] at hpb
        cases hpb
      rw [(kg_block_drop h hr (kg_ne_zero ht hLp)).2.1]
      cases hn : HoonMap.get g.new p with
      | none => rfl
      | some _ => exact absurd (hI.news p (by rw [hn]; rfl)) hopre
    · rcases List.mem_append.mp hp with hp' | hp'
      · rw [(hfr p ep).2.2]; exact hK hL0 p hp' hRp hd
      · exact absurd (List.mem_singleton.mp hp') ep

/-- **A block dropped at its turn drops every block it dominates.** -/
theorem kg_drop_below {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {L : Nat} {preL rest : List Nat} {gL : AGen Map} (htoL : topo = preL ++ L :: rest)
    (hwL : aliasWalk pick nargs bl preL (aliasInit rev) = some gL) (hr : gL.rev L = []) (hL0 : L ≠ 0)
    {pre l : List Nat} {g : AGen Map} (hto : topo = pre ++ l) (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g)
    {p : Nat} (hp : p ∈ pre) (hRp : Reach bl p) (hd : Dom bl L p) : HoonMap.get g.new p = none := by
  have ht : TopoOK bl (pre ++ l) := hto ▸ hT.1.1
  have hLp : L ∈ pre := kg_dom_pre ht hp hRp hd
  obtain ⟨a, mid, hpre⟩ := List.append_of_mem hLp
  have h1 : a ++ L :: (mid ++ l) = preL ++ L :: rest := by rw [← htoL, hto, hpre]; simp
  have e : a = preL := kg_pre_eq (by rw [h1, ← htoL]; exact hT.1.1.1) h1
  subst e
  have hnd : (a ++ L :: (mid ++ l)).Nodup := by rw [h1, ← htoL]; exact hT.1.1.1
  have hmid : L ∉ mid := fun hm => ((List.nodup_append.mp hnd).2.1 |> List.nodup_cons.mp).1
    (List.mem_append_left _ hm)
  have hopre : L ∉ a := fun h' => (List.nodup_append.mp hnd).2.2 L h' L List.mem_cons_self rfl
  have hw1 := hw
  rw [hpre, awa_walk_append, hwL, Option.bind_some] at hw1
  simp only [aliasWalk] at hw1
  obtain ⟨gL', hs, hw1⟩ := Option.bind_eq_some_iff.mp hw1
  have hIL := kg_sinv hpick hD hT htoL hwL
  have hdrop : HoonMap.get gL'.new L = none := by
    rw [(kg_block_drop hs hr hL0).2.1]
    cases hn : HoonMap.get gL.new L with
    | none => rfl
    | some _ => exact absurd (hIL.news L (by rw [hn]; rfl)) hopre
  have hgL : HoonMap.get g.new L = none := by rw [(kg_walk_frame mid gL' g hw1 hmid).2]; exact hdrop
  exact kg_walk hpick hD hT (DropI bl L) (fun _ p hp => absurd hp List.not_mem_nil)
    (fun pre o l g g' hto _ hI hK h => drop_step (hto ▸ hT.1.1) hI hK h) pre l g hto hw hgL p hp hRp hd

/-- **The kid is dropped** when its one predecessor `q` has no new end that jumps to it. -/
theorem kg_kid_cut {bl : Map Blob} {pre l : List Nat} {B q : Nat} {g : AGen Map} (ht : TopoOK bl (pre ++ B :: l))
    (hI : SInv bl (pre ++ B :: l) pre g) {ex : Nat → Nat → Prop} (hOnly : OnlyPred bl ex B q)
    (hnex : ∀ p ∈ g.rev B, ¬ ex p B) (hcut : ∀ pb, HoonMap.get g.new q = some pb → ∀ j ∈ getJmps pb.fin, j.there ≠ B) : g.rev B = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
  obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hI.rev.sound B p hp
  have hpp := awr_pre ht hpT hbp hjp hep
  have e := hOnly p bp jp (hI.rev.reach B p hp hpp) hbp hjp hep (hnex p hp)
  subst e
  obtain ⟨pb, j, hpb, hj, he⟩ := hI.live B p hp hpp
  exact hcut pb hpb j hj he

/-- **`D` is dropped at its turn** of the walk of `+alias` (`KeptBy` fails there). -/
def DroppedAt (pick : List Nat → Nat) (nargs : Nat) (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat))
    (D : Nat) : Prop :=
  ∃ pre l g, topo = pre ++ D :: l ∧ aliasWalk pick nargs bl pre (aliasInit rev) = some g ∧ g.rev D = [] ∧ D ≠ 0

/-- **The turn of a block on a path to `G`** (track O40, `kg_turn` at any path): the walk that reaches the
turn of `G` passes it. -/
theorem kg_turn_mem {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {topo : List Nat}
    {rev : Map (List Nat)} (ht : TopoOK bl topo) {G D : Nat} {pre l : List Nat} {g : AGen Map}
    (hto : topo = pre ++ G :: l) (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) {π : List Nat}
    (hπ : BPath bl (G :: π)) (hD : D ∈ G :: π) :
    ∃ preD restD gD, topo = preD ++ D :: restD ∧ aliasWalk pick nargs bl preD (aliasInit rev) = some gD := by
  have hD' : D = G ∨ D ∈ pre := by
    rcases List.mem_cons.mp hD with h' | h'
    · exact Or.inl h'
    · have ht' : TopoOK bl ((pre ++ [G]) ++ l) := by simpa using (hto ▸ ht)
      have := awi_path_pre ht' hπ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) D h'
      rcases List.mem_append.mp this with h'' | h''
      · exact Or.inr h''
      · exact Or.inl (List.mem_singleton.mp h'')
  rcases hD' with e | hD
  · subst e; exact ⟨pre, l, g, hto, hw⟩
  · obtain ⟨a, mid, hpre⟩ := List.append_of_mem hD
    have hw1 := hw
    rw [hpre, awa_walk_append] at hw1
    obtain ⟨gD, hwD, -⟩ := Option.bind_eq_some_iff.mp hw1
    exact ⟨a, mid ++ G :: l, gD, by rw [hto, hpre]; simp, hwD⟩

/-- **The turn of a dominator**: the walk that reaches the turn of `G` passes the turn of every block
that dominates `G`. -/
theorem kg_turn {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)}
    (ht : TopoOK bl topo) {G D : Nat} {pre l : List Nat} {g : AGen Map} (hto : topo = pre ++ G :: l)
    (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) (hRG : Reach bl G) (hd : Dom bl D G) :
    ∃ preD restD gD, topo = preD ++ D :: restD ∧ aliasWalk pick nargs bl preD (aliasInit rev) = some gD := by
  obtain ⟨π, hπ⟩ := awi_reach_bpath hRG
  exact kg_turn_mem ht hto hw hπ (hd π hπ)

/-- **Below the blocks `S` over the kept edges** (track O40): if every block of `S` is dropped at its turn,
and every path of blocks from `0` to `G` that keeps its edges passes a block of `S`, then `G` is dropped
at its turn.  Induction on the walk: a listed predecessor `p` of `G` is listed over a kept edge
(`ExGone`), so the kept paths to `p` pass `S` too, and `p` has no new block (`kg_drop_below`).  A block
that no kept path reaches is the case `S` empty. -/
theorem kg_kept_drop {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop} (hex : ExGone pick nargs bl topo rev ex)
    {S : Nat → Prop}
    (hS : ∀ D preD lD gD, S D → topo = preD ++ D :: lD →
      aliasWalk pick nargs bl preD (aliasInit rev) = some gD → gD.rev D = [] ∧ D ≠ 0) :
    ∀ (n G : Nat) (pre l : List Nat) (g : AGen Map), pre.length = n → topo = pre ++ G :: l →
      aliasWalk pick nargs bl pre (aliasInit rev) = some g →
      (∀ p, BPath bl (G :: p) → KeptPath ex (G :: p) → ∃ D ∈ G :: p, S D) → g.rev G = [] ∧ G ≠ 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro G pre l g hn hto hw hcov
  by_cases hSG : S G
  · exact hS G pre l g hSG hto hw
  have hG0 : G ≠ 0 := by
    rintro rfl
    obtain ⟨D, hD, hSD⟩ := hcov [] BPath.start trivial
    rw [List.mem_singleton.mp hD] at hSD
    exact hSG hSD
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_, hG0⟩
  have ht : TopoOK bl (pre ++ G :: l) := hto ▸ hT.1.1
  have hI := kg_sinv hpick hD hT hto hw
  obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hI.rev.sound G p hp
  have hpp := awr_pre ht hpT hbp hjp hep
  have hRp := hI.rev.reach G p hp hpp
  have hnx : ¬ ex p G := fun hx => hex p G pre l g hto hw hx hp
  obtain ⟨pb, -, hpb, -, -⟩ := hI.live G p hp hpp
  obtain ⟨a, mid, hpre⟩ := List.append_of_mem hpp
  have hw1 := hw
  rw [hpre, awa_walk_append] at hw1
  obtain ⟨gp, hwp, -⟩ := Option.bind_eq_some_iff.mp hw1
  have htop : topo = a ++ p :: (mid ++ G :: l) := by rw [hto, hpre]; simp
  have hlt : a.length < n := by rw [← hn, hpre]; simp
  obtain ⟨hr, h0⟩ := ih a.length hlt p a _ gp rfl htop hwp fun π hπ hk => by
    obtain ⟨D, hD, hSD⟩ := hcov (p :: π) (hep ▸ BPath.step hπ hbp hjp) (keptPath_cons.mpr ⟨hnx, hk⟩)
    rcases List.mem_cons.mp hD with e | hD
    · exact absurd (e ▸ hSD) hSG
    · exact ⟨D, hD, hSD⟩
  rw [kg_drop_below hpick hD hT htop hwp hr h0 hto hw hpp hRp (fun π _ => List.mem_cons_self)] at hpb
  cases hpb

/-- **Below a block dropped at its turn**: every reachable block it dominates over the kept edges is
dropped at its own (`kg_kept_drop` at `S = {D}`; the turn of `D` is unique). -/
theorem kg_dropped_below {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop} (hex : ExGone pick nargs bl topo rev ex) {D : Nat}
    (hDr : DroppedAt pick nargs bl topo rev D)
    {G : Nat} {pre l : List Nat} {g : AGen Map} (hto : topo = pre ++ G :: l)
    (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) (hd : KeptDom bl ex D G) :
    g.rev G = [] ∧ G ≠ 0 := by
  obtain ⟨preD, restD, gD, htoD, hwD, hr, hD0⟩ := hDr
  refine kg_kept_drop hpick hD hT hex (S := (· = D)) (fun D' pre' l' g' e hto' hw' => ?_) _ G pre l g rfl hto hw
    fun p hp hk => ⟨D, hd p hp hk, rfl⟩
  subst e
  have e1 : pre' = preD := kg_pre_eq (by rw [← hto']; exact hT.1.1.1) (hto'.symm.trans htoD)
  subst e1
  obtain rfl := Option.some.inj (hw'.symm.trans hwD)
  exact ⟨hr, hD0⟩

/-! ## `Src` along the walk -/

/-- **The meet at a join** (R2, `join-info`): `J ≠ 0` has the reachable predecessor `E0`, dominated by
`L0` after which no block writes `c`, with `KInv` for `(L0, c, w)`; and at `J`'s turn every listed
predecessor of `J` is dominated by some `Lp` with `KInv` for `(Lp, c, w)`.  Then no block after `J`
writes `c`, and `KInv` holds for `(J, c, w)` along the walk (COPY's guard, track O25; `Src.meet`). -/
theorem kinv_meet {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {J c w E0 L0 : Nat} {bE0 : Blob} {j0 : Jmp} (hJ0 : J ≠ 0)
    (hRE0 : Reach bl E0) (hbE0 : HoonMap.get bl E0 = some bE0) (hj0 : j0 ∈ getJmps bE0.fin) (he0 : j0.there = J)
    (hd0 : Dom bl L0 E0)
    (hst0 : ∀ pre o l, topo = pre ++ o :: l → L0 ∈ pre → Reach bl o → ∀ b, HoonMap.get bl o = some b →
      c ∉ b.body.filterMap aliasDst)
    (hK0 : ∀ pre l g, topo = pre ++ l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → KInv bl L0 c w pre g)
    (hall : ∀ preJ l gJ, topo = preJ ++ J :: l → aliasWalk pick nargs bl preJ (aliasInit rev) = some gJ →
      ∀ p ∈ gJ.rev J, ∃ Lp, Dom bl Lp p ∧
        ∀ pre l g, topo = pre ++ l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → KInv bl Lp c w pre g) :
    (∀ pre o l, topo = pre ++ o :: l → J ∈ pre → Reach bl o → ∀ b, HoonMap.get bl o = some b →
      c ∉ b.body.filterMap aliasDst) ∧
    ∀ pre l g, topo = pre ++ l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → KInv bl J c w pre g := by
  have hS : AliasSSAB bl := hD.2.1
  have hRJ : Reach bl J := he0 ▸ Reach.jump hRE0 hbE0 hj0
  have hstabJ : ∀ pre o l, topo = pre ++ o :: l → J ∈ pre → Reach bl o → ∀ b, HoonMap.get bl o = some b →
      c ∉ b.body.filterMap aliasDst := fun pre' o l' hto' hJ hRo b hb => by
    have ht' : TopoOK bl (pre' ++ o :: l') := hto' ▸ hT.1.1
    exact hst0 pre' o l' hto' (kg_dom_pre ht' (kg_pred_pre ht' hRE0 hbE0 hj0 he0 hJ) hRE0 hd0) hRo b hb
  refine ⟨hstabJ, kg_walk hpick hD hT (KInv bl J c w) (kinv_init rev)
    (fun pre' o l' g1 g1' hto' hw' hS1 hK1 h => ?_)⟩
  have ht' : TopoOK bl (pre' ++ o :: l') := hto' ▸ hT.1.1
  refine kinv_step hD ht' hS1 hK1 h (hstabJ pre' o l' hto') (fun e => ?_)
  subst o
  have hJopre : J ∉ pre' := fun h' => (List.nodup_append.mp ht'.1).2.2 J h' J List.mem_cons_self rfl
  have hE0 : E0 ∈ pre' := awr_pre ht' (ht'.2.2.2.1 E0 hRE0) hbE0 hj0 he0
  have hL0 : L0 ∈ pre' := kg_dom_pre ht' hE0 hRE0 hd0
  have hdw : DefW bl pre' (g1.old c) := (hK0 pre' _ g1 hto' hw').dw hL0
  have hst : g1'.old c = g1.old c :=
    awi_frame_step ht' hS1.rev h (fun hRo b hb => hst0 pre' J _ hto' hL0 hRo b hb)
  refine ⟨by rw [hst]; exact hdw.mono fun x hx => List.mem_append_left _ hx, fun i b' j hi hb' hj => ?_⟩
  by_cases hdrop : g1.rev J = [] ∧ J ≠ 0
  · rw [(kg_block_drop h hdrop.1 hdrop.2).1] at hi
    exact absurd (hK1.kept J (Or.inl (by rw [hi]; rfl))).1 hJopre
  obtain ⟨info, imms, b, edges, loc0, rb, rf, hinfo, hb, -, hl, hrb, -, -, hio, -⟩ := kg_block h hdrop
  rw [hb] at hb'; cases hb'
  rw [if_neg (fun h0 => hdrop ⟨h0, hJ0⟩)] at hinfo
  rw [hio] at hi; cases hi
  rw [hst, kg_pb_imm hS hRJ hb hj hJopre hdw hl hrb]
  have hlisted : ∀ p ∈ g1.rev J, p ∈ pre' ∧ ∃ bp jp, HoonMap.get bl p = some bp ∧ jp ∈ getJmps bp.fin := fun p hp => by
    obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hS1.rev.sound J p hp
    exact ⟨awr_pre ht' hpT hbp hjp hep, bp, jp, hbp, hjp⟩
  refine kg_start_imm hinfo (fun p hp i hip => ?_) (fun p hp pb c' z o' hpb hf => ?_)
  · obtain ⟨hpp, bp, jp, hbp, hjp⟩ := hlisted p hp
    obtain ⟨Lp, hdp, hKp⟩ := hall pre' l' g1 hto' hw' p hp
    exact ((hKp pre' _ g1 hto' hw').below p i bp jp hpp hdp hip hbp hjp).1
  · obtain ⟨hpp, bp, jp, hbp, hjp⟩ := hlisted p hp
    obtain ⟨Lp, hdp, hKp⟩ := hall pre' l' g1 hto' hw' p hp
    have hKpJ := hKp pre' _ g1 hto' hw'
    obtain ⟨-, -, hip, -⟩ := hKpJ.kept p (Or.inr (by rw [hpb]; rfl))
    obtain ⟨i, hip⟩ := Option.isSome_iff_exists.mp hip
    exact ((hKpJ.below p i bp jp hpp hdp hip hbp hjp).2 pb hpb).1 c' z o' hf

/-- **The parameter rule at a join** (R3, `+param-info`; track O48b, `Src.param`; COPY's case (a)):
`s` is the parameter `k` of the reachable join `J ≠ 0` and no block writes it; at `J`'s turn, if anything
is listed, some listed edge passes a register at `k`, and every listed edge that passes a register `u`
there leaves a block dominated by some `Lp` with `KInv` for `(Lp, u, v)`.  Then `KInv` holds for
`(J, s, v)` along the walk. -/
theorem kinv_param {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {J k s v : Nat} {bJ : Blob} (hJ0 : J ≠ 0) (hRJ : Reach bl J)
    (hbJ : HoonMap.get bl J = some bJ) (hk : bJ.par[k]? = some s)
    (hnodst : ∀ o b, Reach bl o → HoonMap.get bl o = some b → s ∉ b.body.filterMap aliasDst)
    (hlist : ∀ preJ l gJ, topo = preJ ++ J :: l → aliasWalk pick nargs bl preJ (aliasInit rev) = some gJ →
      gJ.rev J ≠ [] → ∃ p ∈ gJ.rev J, ∃ u, EdgeIn bl J k p (some u))
    (hall : ∀ preJ l gJ, topo = preJ ++ J :: l → aliasWalk pick nargs bl preJ (aliasInit rev) = some gJ →
      ∀ p ∈ gJ.rev J, ∀ u, EdgeIn bl J k p (some u) → ∃ Lp, Dom bl Lp p ∧
        ∀ pre l g, topo = pre ++ l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → KInv bl Lp u v pre g) :
    ∀ pre l g, topo = pre ++ l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → KInv bl J s v pre g := by
  have hsJ : s ∈ bJ.par := List.mem_of_getElem? hk
  refine kg_walk hpick hD hT (KInv bl J s v) (kinv_init rev) (fun pre' o l' g1 g1' hto' hw' hS1 hK1 h => ?_)
  have ht' : TopoOK bl (pre' ++ o :: l') := hto' ▸ hT.1.1
  refine kinv_step hD ht' hS1 hK1 h (fun _ hRo b hb => hnodst o b hRo hb) (fun e => ?_)
  subst o
  have hIJ' := sst_step hpick hD ht' hS1 h
  have hos : g1'.old s = s := Classical.byContradiction fun hne => by
    obtain ⟨o', -, hRo', b', hb', hm⟩ := hIJ'.oldw s hne
    exact hnodst o' b' hRo' hb' hm
  refine ⟨by rw [hos]; exact Or.inr ⟨(J, none), awi_par_live hRJ hbJ hsJ,
    List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩, fun i b' j hi hb' hj => ?_⟩
  have hJopre : J ∉ pre' := fun h' => (List.nodup_append.mp ht'.1).2.2 J h' J List.mem_cons_self rfl
  by_cases hdrop : g1.rev J = [] ∧ J ≠ 0
  · rw [(kg_block_drop h hdrop.1 hdrop.2).1] at hi
    exact absurd (hK1.kept J (Or.inl (by rw [hi]; rfl))).1 hJopre
  have hrJ : g1.rev J ≠ [] := fun h0 => hdrop ⟨h0, hJ0⟩
  obtain ⟨info, imms, b, edges, loc0, rb, rf, hinfo, hb, hed, hl, hrb, hrf, hold, hio, hno⟩ := kg_block h hdrop
  rw [hbJ] at hb; cases hb
  have hlisted : ∀ p ∈ g1.rev J, p ∈ pre' ∧ Reach bl p ∧
      ∃ bp jp, HoonMap.get bl p = some bp ∧ jp ∈ getJmps bp.fin ∧ jp.there = J := fun p hp => by
    obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hS1.rev.sound J p hp
    have hpp := awr_pre ht' hpT hbp hjp hep
    exact ⟨hpp, hS1.rev.reach J p hp hpp, bp, jp, hbp, hjp, hep⟩
  have hvalp : ∀ p ∈ g1.rev J, ∀ pb j' u', HoonMap.get g1.new p = some pb → j' ∈ getJmps pb.fin →
      j'.there = J → j'.args[k]? = some (some u') →
      ∃ x, aliasIn g1 (p, j'.args.drop k) = some (some x) ∧ x.hasImm = some (Noun.atom v) := by
    intro p hp pb j' u' hpb hj' he' hk'
    obtain ⟨hpp, hRp, -⟩ := hlisted p hp
    obtain ⟨bp, hbp, hh⟩ := hK1.hops p pb hpb
    obtain ⟨-, -, hip, -⟩ := hK1.kept p (Or.inr (by rw [hpb]; rfl))
    obtain ⟨ip, hip⟩ := Option.isSome_iff_exists.mp hip
    rcases hh with ⟨-, h2⟩ | ⟨t, f, ht1, ht2⟩
    · rw [h2 j' hj'] at hk'; simp at hk'
    · rw [ht2] at hj'
      simp only [getJmps, List.mem_singleton] at hj'
      subst j'
      have hk2 := hk'
      simp only [List.getElem?_map] at hk2
      obtain ⟨a, ha, hau⟩ := Option.map_eq_some_iff.mp hk2
      obtain ⟨u, rfl, hfu⟩ := Option.map_eq_some_iff.mp hau
      have htj : t ∈ getJmps bp.fin := by rw [ht1]; simp [getJmps]
      have hE : EdgeIn bl J k p (some u) := ⟨bp, t, hRp, hbp, htj, he', by rw [ha]; rfl⟩
      obtain ⟨Lp, hdp, hKp⟩ := hall pre' l' g1 hto' hw' p hp u hE
      have hb1 := (hKp pre' _ g1 hto' hw').below p ip bp t hpp hdp hip hbp htj
      have h3 := (hb1.2 pb hpb).2.2 t _ k ht1 ht2 ha
      rw [hk'] at h3
      simp only [Option.some.injEq] at h3
      subst h3
      obtain ⟨x, hx, hxv⟩ := Option.map_eq_some_iff.mp hb1.1
      refine ⟨x, ?_, hxv⟩
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk'
      rw [List.drop_eq_getElem_cons hlt, hget]
      simp [aliasIn, hip, hx]
  have hall' : ∀ e ∈ edges, ∀ x, aliasIn g1 (e.1, e.2.drop k) = some (some x) →
      x.hasImm = some (Noun.atom v) := by
    intro e he x hx
    obtain ⟨p, hp, pb, j', hpb, hj', he', rfl⟩ := kg_edges_mem hed he
    have hk' : ∃ u', j'.args[k]? = some (some u') := by
      cases hd : j'.args.drop k with
      | nil => rw [hd] at hx; simp [aliasIn] at hx
      | cons a rest =>
        have h0 := congrArg (fun l => l[0]?) hd
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
        rw [hd] at hx
        cases a with
        | none => simp [aliasIn] at hx
        | some u' => exact ⟨u', h0⟩
    obtain ⟨u', hk'⟩ := hk'
    obtain ⟨x', hx', hxv⟩ := hvalp p hp pb j' u' hpb hj' he' hk'
    rw [hx] at hx'; cases hx'; exact hxv
  have hex : ∃ e ∈ edges, ∃ x, aliasIn g1 (e.1, e.2.drop k) = some (some x) := by
    obtain ⟨p, hp, u, bE, j0, -, hbE, hj0, he0, hj0k⟩ := hlist pre' l' g1 hto' hw' hrJ
    obtain ⟨hpp, -, -⟩ := hlisted p hp
    obtain ⟨pb, j', hpb, hj', he'⟩ := hS1.live J p hp hpp
    obtain ⟨bp, hbp, hh⟩ := hK1.hops p pb hpb
    rw [hbE] at hbp; cases hbp
    rcases hh with ⟨h1, -⟩ | ⟨t, f, ht1, ht2⟩
    · rw [h1 j0 hj0] at hj0k; simp at hj0k
    · rw [ht1] at hj0; simp only [getJmps, List.mem_singleton] at hj0
      subst j0
      have hj'' := hj'
      rw [ht2] at hj''; simp only [getJmps, List.mem_singleton] at hj''
      have ha : t.args[k]? = some (some u) := by
        revert hj0k; rcases t.args[k]? with _ | _ | a <;> simp
      obtain ⟨x, hx, -⟩ := hvalp p hp pb j' (f u) hpb hj' he' (by rw [hj'']; simp [List.getElem?_map, ha])
      exact ⟨_, kg_edges_of hed hp hpb hj' he', x, hx⟩
  rw [hio] at hi; cases hi
  rw [hos, kg_body_imm bJ.body _ rb.1 rb.2 (by rw [hrb]) _ (hnodst J bJ hRJ hbJ)]
  exact kg_pars_imm bJ.par edges info loc0 k s hl (hD.1.1.1.1 J bJ hbJ) hk hall' hex

/-- **`Src`, along the whole walk** (track O29; `Behind` before): for a reachable jumping `E` that knows
`u = v`, `u` read at some reachable jumping block, and the blocks of `dead` dropped at their turn:
some `L` dominating `E`, after which no block writes `u`, with `KInv` for `(L, u, v)` at every point
of the walk.  `Behind`: `L` the side (R1, `xref_step`); `%mov u' u` at `D`: `L = D` (the copy makes
`old u` be `old u'`, which `KInv` of `u'` gives the immediate `v` at `D`); the meet: `L = J`
(`kinv_meet`; a listed predecessor of `J` is kept, so not dead). -/
theorem kinv_src {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop}
    (hex : ExGone pick nargs bl topo rev ex)
    {pz : Bool} (hpl : pz = true → ParListed pick nargs bl topo rev ex)
    {one : Bool} {E u v : Nat} (hB : Src bl ex one pz cp E u v) (hRE : Reach bl E)
    (hjE : ∃ bE j, HoonMap.get bl E = some bE ∧ j ∈ getJmps bE.fin)
    (hrd : ∃ o b i j, Reach bl o ∧ HoonMap.get bl o = some b ∧ ReadAt b i u ∧ j ∈ getJmps b.fin) :
    ∃ L, Dom bl L E ∧
      (∀ pre o l, topo = pre ++ o :: l → L ∈ pre → Reach bl o → ∀ b, HoonMap.get bl o = some b →
        u ∉ b.body.filterMap aliasDst) ∧
      ∀ pre l g, topo = pre ++ l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → KInv bl L u v pre g := by
  have hS : AliasSSAB bl := hD.2.1
  induction hB with
  | @behind E u v hB =>
    obtain ⟨L, X, bX, hdom, hLX, hRX, hbX, hside⟩ := hB
    obtain ⟨⟨jL, hjL, heL⟩, hsX⟩ := kg_side_jmp hside
    have hstab : ∀ pre o l, topo = pre ++ o :: l → L ∈ pre → Reach bl o → ∀ b, HoonMap.get bl o = some b →
        u ∉ b.body.filterMap aliasDst := fun pre o l hto hL hRo b hb => by
      have ht : TopoOK bl (pre ++ o :: l) := hto ▸ hT.1.1
      exact kg_read_later hS ht hRX hbX hjL (kg_pred_pre ht hRX hbX hjL heL hL) hsX o List.mem_cons_self hRo b hb
    refine ⟨L, hdom, hstab, fun pre l g hto hw => (kg_walk hpick hD hT
      (fun pre g => KInv bl L u v pre g ∧ XRef L X u v pre g)
      ⟨kinv_init rev, fun _ _ h => absurd h List.not_mem_nil⟩ ?_ pre l g hto hw).1⟩
    intro pre o l g g' hto hw hI hKX h
    have ht : TopoOK bl (pre ++ o :: l) := hto ▸ hT.1.1
    refine ⟨kinv_step hD ht hI hKX.1 h (hstab pre o l hto) (fun e => ?_),
      xref_step hD hRX hbX hside ht hI hKX.1 hKX.2 h⟩
    subst o
    exact kinv_src_ref hD hLX hRX hbX hside ht hI hKX.1 hKX.2 (fun p hp hx => hex p L pre l g hto hw hx hp) h
  | @mov E s v D u bD hRD hDq hbD hmov hsD ih =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmov
    have hjD : ∃ jD, jD ∈ getJmps bD.fin := by
      by_cases e : D = E
      · subst e; obtain ⟨bE, j, hbE, hj⟩ := hjE; rw [hbD] at hbE; cases hbE; exact ⟨j, hj⟩
      · obtain ⟨π, hπ⟩ := awi_reach_bpath hRE
        rcases List.mem_cons.mp (hDq π hπ) with h | h
        · exact absurd h e
        · obtain ⟨b', j, hb', hj⟩ := bdef_jumps hπ rfl D h
          rw [hbD] at hb'; cases hb'; exact ⟨j, hj⟩
    obtain ⟨jD, hjD⟩ := hjD
    have hrdu : ReadAt bD i u := Or.inl (by
      rw [List.head?_drop, hi]
      by_cases e : u = s
      · subst e; simp [aliasReads, aliasDst, poleRegs]
      · simp [aliasReads, aliasDst, poleRegs, List.erase_cons, beq_eq_false_iff_ne.mpr e])
    obtain ⟨Lu, hdu, -, hKu⟩ := ih hRD ⟨bD, jD, hbD, hjD⟩ ⟨D, bD, i, jD, hRD, hbD, hrdu, hjD⟩
    have hnoDF : ∀ o k, ¬ DeadFill bl s o k := fun o k hdf => by
      obtain ⟨o', b', i', j', hRo', hb', hr', hj'⟩ := hrd
      obtain ⟨b, hb, ⟨w, hw⟩, -, -, hall⟩ := hdf
      obtain ⟨e, -⟩ := hall o' b' i' hRo' hb' hr'
      subst e; rw [hb] at hb'; cases hb'; rw [hw] at hj'; simp [getJmps] at hj'
    have hsD : LiveDef bl s (D, some i) := awi_jump_live hRD hbD hjD hi rfl
    have hstab : ∀ pre o l, topo = pre ++ o :: l → D ∈ pre → Reach bl o → ∀ b, HoonMap.get bl o = some b →
        s ∉ b.body.filterMap aliasDst := fun pre o l hto hDp hRo b hb hm => by
      obtain ⟨k, op, hk, he⟩ := bdef_idx hm
      have e := hS.1 s (o, some k) (D, some i) ⟨hRo, ⟨b, op, hb, hk, he⟩, fun k' _ => hnoDF o k'⟩ hsD
      simp only [Prod.mk.injEq] at e
      have hnd : (pre ++ o :: l).Nodup := hto ▸ hT.1.1.1
      exact (List.nodup_append.mp hnd).2.2 D hDp o List.mem_cons_self e.1.symm
    refine ⟨D, hDq, hstab, kg_walk hpick hD hT (KInv bl D s v) (kinv_init rev)
      (fun pre o l g g' hto hw hI hK h => ?_)⟩
    have ht : TopoOK bl (pre ++ o :: l) := hto ▸ hT.1.1
    refine kinv_step hD ht hI hK h (hstab pre o l hto) (fun e => ?_)
    subst o
    have hw' : aliasWalk pick nargs bl (pre ++ [D]) (aliasInit rev) = some g' := by
      rw [awa_walk_append, hw]; simp [aliasWalk, h]
    have hKu' := hKu (pre ++ [D]) l g' (by rw [hto]; simp) hw'
    have hD1 : D ∈ pre ++ [D] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hdw : DefW bl (pre ++ [D]) (g'.old s) := (sst_step hpick hD ht hI h).glob s
      ⟨Or.inr ⟨(D, some i), hsD, hD1, Or.inr ⟨bD, jD, hbD, hjD⟩⟩, Or.inl hnoDF,
        fun o' k hdf => absurd hdf (hnoDF o' k)⟩
    refine ⟨hdw, fun iD b j hiD hb hj => ?_⟩
    have hopre : D ∉ pre := fun h' => (List.nodup_append.mp ht.1).2.2 D h' D List.mem_cons_self rfl
    by_cases hdrop : g.rev D = [] ∧ D ≠ 0
    · rw [(kg_block_drop h hdrop.1 hdrop.2).1] at hiD
      exact absurd (hK.kept D (Or.inl (by rw [hiD]; rfl))).1 hopre
    obtain ⟨info, imms, b', edges, loc0, rb, rf, -, hb', -, -, hrb, -, hold, -, -⟩ := kg_block h hdrop
    rw [hbD] at hb'; cases hb'
    -- the copy: after `D`'s body, `old s` is `old u`
    have hcopy : rb.2.old s = rb.2.old u := by
      obtain ⟨hu, hs⟩ := kg_mov_later hS ht hRD hbD hjD hi
      have hlt : i < bD.body.length := (List.getElem?_eq_some_iff.mp hi).1
      have hsplit : bD.body = bD.body.take i ++ Pole.mov u s :: bD.body.drop (i + 1) := by
        have h1 := List.take_append_drop i bD.body
        rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.mp hi).2] at h1
        exact h1.symm
      have hbody := hrb
      rw [hsplit, aliasBody_append] at hbody
      obtain ⟨r1, -, hbody⟩ := Option.bind_eq_some_iff.mp hbody
      obtain ⟨r2, h2, he⟩ := Option.map_eq_some_iff.mp hbody
      rw [← he]
      simp only [aliasBody, aliasOp, Option.bind_some] at h2
      obtain ⟨r3, h3, he3⟩ := Option.map_eq_some_iff.mp h2
      rw [← he3]
      dsimp only
      rw [awk_body_old _ _ _ _ h3 s hs, awk_body_old _ _ _ _ h3 u hu]
      by_cases e : u = s
      · rw [e]
      · dsimp only; rw [as_upd_self, as_upd_other _ _ e]
    rw [hold, hcopy, ← hold]
    exact (hKu'.below D iD b j hD1 hdu hiD hb hj).1
  | @meet E s v J E0 bE0 j0 hJ0 hJq hRE0 hbE0 hj0 he0 hs0 hall _ ih0 ih =>
    obtain ⟨L0, hd0, hst0, hK0⟩ := ih0 hRE0 ⟨bE0, j0, hbE0, hj0⟩ hrd
    refine ⟨J, hJq, kinv_meet hpick hD hT hJ0 hRE0 hbE0 hj0 he0 hd0 hst0 hK0 (fun preJ l gJ htoJ hwJ p hp => ?_)⟩
    have htJ : TopoOK bl (preJ ++ J :: l) := htoJ ▸ hT.1.1
    have hIJ := kg_sinv hpick hD hT htoJ hwJ
    obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hIJ.rev.sound J p hp
    have hpp := awr_pre htJ hpT hbp hjp hep
    have hRp := hIJ.rev.reach J p hp hpp
    obtain ⟨pb, -, hpb, -, -⟩ := hIJ.live J p hp hpp
    have hnd : ¬ ex p J := fun hx => hex p J preJ l gJ htoJ hwJ hx hp
    obtain ⟨Lp, hdp, -, hKp⟩ := ih p bp jp hRp hbp hjp hep hnd hRp ⟨bp, jp, hbp, hjp⟩ hrd
    exact ⟨Lp, hdp, hKp⟩
  | @param E s v J k bJ hpz hJ0 hJq hbJ hk hE0 _ ih =>
    obtain ⟨o, bo, io, jo, hRo, hbo, hro, hjo⟩ := hrd
    have hRJ : Reach bl J := by
      obtain ⟨π, hπ⟩ := awi_reach_bpath hRE
      exact ssk_bpath_reach hπ J (hJq π hπ)
    have hnodst := kg_par_nodst hS hRJ hbJ (List.mem_of_getElem? hk) hRo hbo hro hjo
    refine ⟨J, hJq, fun _ o' _ _ _ hRo' b hb => hnodst o' b hRo' hb,
      kinv_param hpick hD hT hJ0 hRJ hbJ hk hnodst (fun preJ l gJ htoJ hwJ hne => ?_)
        (fun preJ l gJ htoJ hwJ p hp u hE => ?_)⟩
    · obtain ⟨E0, u0, hE0, hn0⟩ := hE0
      exact hpl hpz J k E0 u0 hE0 hn0 preJ l gJ htoJ hwJ hne
    · have hnd : ¬ ex p J := fun hx => hex p J preJ l gJ htoJ hwJ hx hp
      obtain ⟨bE, t, hRp, hbE, ht, het, hta⟩ := hE
      have hfu : u ∈ finRegs bE.fin :=
        jmp_finRegs ht (List.mem_of_getElem? (Option.join_eq_some_iff.mp hta))
      obtain ⟨Lp, hdp, -, hKp⟩ := ih p u ⟨bE, t, hRp, hbE, ht, het, hta⟩ hnd hRp ⟨bE, t, hbE, ht⟩
        ⟨p, bE, bE.body.length, t, hRp, hbE, Or.inr ⟨rfl, hfu⟩, ht⟩
      exact ⟨Lp, hdp, hKp⟩
  | @copy E s v J k E0 u0 bJ hcp hJ0 hJq hbJ hk hsig _ _ _ _ ih =>
    -- the parameter rule at `J` (`kinv_param`): its `~` edges are excluded, so the walk lists value edges only
    obtain ⟨o, bo, io, jo, hRo, hbo, hro, hjo⟩ := hrd
    have hRJ : Reach bl J := by
      obtain ⟨π, hπ⟩ := awi_reach_bpath hRE
      exact ssk_bpath_reach hπ J (hJq π hπ)
    have hnodst := kg_par_nodst hS hRJ hbJ (List.mem_of_getElem? hk) hRo hbo hro hjo
    refine ⟨J, hJq, fun _ o' _ _ _ hRo' b hb => hnodst o' b hRo' hb,
      kinv_param hpick hD hT hJ0 hRJ hbJ hk hnodst (fun preJ l gJ htoJ hwJ hne => ?_)
        (fun preJ l gJ htoJ hwJ p hp u hE => ?_)⟩
    · obtain ⟨p, hp⟩ : ∃ p, p ∈ gJ.rev J := by
        cases h : gJ.rev J with
        | nil => exact absurd h hne
        | cons a _ => exact ⟨a, List.mem_cons_self⟩
      have htJ : TopoOK bl (preJ ++ J :: l) := htoJ ▸ hT.1.1
      have hIJ := kg_sinv hpick hD hT htoJ hwJ
      obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hIJ.rev.sound J p hp
      have hRp := hIJ.rev.reach J p hp (awr_pre htJ hpT hbp hjp hep)
      refine ⟨p, hp, ?_⟩
      cases ha : (jp.args[k]?).join with
      | none => exact absurd hp (hex p J preJ l gJ htoJ hwJ (hsig p ⟨bp, jp, hRp, hbp, hjp, hep, ha⟩))
      | some u => exact ⟨u, bp, jp, hRp, hbp, hjp, hep, ha⟩
    · have hnd : ¬ ex p J := fun hx => hex p J preJ l gJ htoJ hwJ hx hp
      obtain ⟨bE, t, hRp, hbE, ht, het, hta⟩ := hE
      have hfu : u ∈ finRegs bE.fin :=
        jmp_finRegs ht (List.mem_of_getElem? (Option.join_eq_some_iff.mp hta))
      obtain ⟨Lp, hdp, -, hKp⟩ := ih p u ⟨bE, t, hRp, hbE, ht, het, hta⟩ hnd hRp ⟨bE, t, hbE, ht⟩
        ⟨p, bE, bE.body.length, t, hRp, hbE, Or.inr ⟨rfl, hfu⟩, ht⟩
      exact ⟨Lp, hdp, hKp⟩

/-! ## DIRECT and COPY kids are dropped -/

/-- **DIRECT: the walk of `+alias` drops a DIRECT kid**: on a block map with `DInvS` and `TopoInvR`,
for a `pick` that picks a member, the walk reaches a DIRECT kid `B` with an empty `rev.gen`, and
`B ≠ 0`, so `aliasBlock` drops it (`KeptBy` fails at `B`). -/
theorem kidDirect_dropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop}
    (hex : ExGone pick nargs bl topo rev ex)
    {pz : Bool} (hpl : pz = true → ParListed pick nargs bl topo rev ex)
    {one : Bool} {B : Nat} (hK : KidDirect bl ex one pz cp B) {pre l : List Nat} {g : AGen Map}
    (hto : topo = pre ++ B :: l) (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) :
    g.rev B = [] ∧ B ≠ 0 := by
  obtain ⟨q, bq, s, v, hRq, hbq, hOnly, hcut, hB⟩ := hK
  have ht : TopoOK bl (pre ++ B :: l) := hto ▸ hT.1.1
  have hI := kg_sinv hpick hD hT hto hw
  obtain ⟨⟨jq, hjq, heq⟩, hsq⟩ := kg_side_jmp hcut
  obtain ⟨L, hdom, -, hKw⟩ := kinv_src hpick hD hT hex hpl hB hRq ⟨bq, jq, hbq, hjq⟩
    ⟨q, bq, bq.body.length, jq, hRq, hbq, Or.inr ⟨rfl, hsq⟩, hjq⟩
  have hKI := hKw pre (B :: l) g hto hw
  have hq : q ∈ pre := awr_pre ht (ht.2.2.2.1 q hRq) hbq hjq heq
  refine ⟨kg_kid_cut ht hI hOnly (fun p hp hx => hex p B pre l g hto hw hx hp) fun pb hpb => ?_, kg_ne_zero ht hq⟩
  obtain ⟨-, -, hiq, -⟩ := hKI.kept q (Or.inr (by rw [hpb]; rfl))
  obtain ⟨i, hiq⟩ := Option.isSome_iff_exists.mp hiq
  exact ((hKI.below q i bq jq hq hdom hiq hbq hjq).2 pb hpb).2.1 B hcut

/-- **COPY at its join's turn** (the core of `kidCopy_dropped`, track O50k): at `J`'s turn either the kid `B`
is dropped at every turn of it, or some edge into `J` is listed and every listed one is a kept `~` edge.
(1) `J` dropped: so is `q`, which `J` dominates; (a) a listed edge into `J` passes a register at the parameter
position `k`: every such register holds the immediate `v` at its source (DIRECT's carry), so `+param-info`
gives `s` the immediate `v` (R3), carried from `J` to `q`, whose test is folded away from `B` (R4); (b) the
rest. -/
theorem kidCopy_turn {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop}
    (hex : ExGone pick nargs bl topo rev ex)
    {pz : Bool} (hpl : pz = true → ParListed pick nargs bl topo rev ex)
    {B q s v J k : Nat} {bq bJ : Blob} (hJ0 : J ≠ 0) (hRq : Reach bl q) (hbq : HoonMap.get bl q = some bq)
    (hOnly : OnlyPred bl ex B q) (hcut : TestSide true s (1 - v) B bq.fin) (hdomJ : Dom bl J q)
    (hbJ : HoonMap.get bl J = some bJ) (hk : bJ.par[k]? = some s)
    (hval : ∀ E u, EdgeIn bl J k E (some u) → ¬ ex E J → Src bl ex false pz cp E u v)
    {preJ restJ : List Nat} {gJ : AGen Map} (htoJ : topo = preJ ++ J :: restJ)
    (hwJ : aliasWalk pick nargs bl preJ (aliasInit rev) = some gJ) :
    (∀ pre l g, topo = pre ++ B :: l → aliasWalk pick nargs bl pre (aliasInit rev) = some g →
      g.rev B = [] ∧ B ≠ 0) ∨
    (gJ.rev J ≠ [] ∧ ∀ p ∈ gJ.rev J, EdgeIn bl J k p none ∧ ¬ ex p J) := by
  have hS : AliasSSAB bl := hD.2.1
  have hnd : topo.Nodup := hT.1.1.1
  obtain ⟨⟨jq, hjq, heq⟩, hsq⟩ := kg_side_jmp hcut
  have hRJ : Reach bl J := by
    obtain ⟨π, hπ⟩ := awi_reach_bpath hRq
    exact ssk_bpath_reach hπ J (hdomJ π hπ)
  have hsJ : s ∈ bJ.par := List.mem_of_getElem? hk
  have hnodst := kg_par_nodst hS hRJ hbJ hsJ hRq hbq (Or.inr ⟨rfl, hsq⟩) hjq
  have htJ : TopoOK bl (preJ ++ J :: restJ) := htoJ ▸ hT.1.1
  have hIJ := kg_sinv hpick hD hT htoJ hwJ
  have hatJ : ∀ {pre' o l'} {g1 : AGen Map}, topo = pre' ++ o :: l' → o = J →
      aliasWalk pick nargs bl pre' (aliasInit rev) = some g1 → pre' = preJ ∧ g1 = gJ := by
    intro pre' o l' g1 hto' e hw'
    subst o
    have e1 := kg_pre_eq (htoJ ▸ hnd) (htoJ.symm.trans hto')
    subst pre'
    rw [hwJ] at hw'
    exact ⟨rfl, (Option.some.inj hw').symm⟩
  -- `B` is dropped at a turn where `q`'s new end does not jump to it
  have hcutB : (∀ pre l g, topo = pre ++ B :: l → aliasWalk pick nargs bl pre (aliasInit rev) = some g →
      q ∈ pre → ∀ pb, HoonMap.get g.new q = some pb → ∀ j ∈ getJmps pb.fin, j.there ≠ B) →
      ∀ pre l g, topo = pre ++ B :: l → aliasWalk pick nargs bl pre (aliasInit rev) = some g →
        g.rev B = [] ∧ B ≠ 0 := by
    intro hc pre l g hto hw
    have ht : TopoOK bl (pre ++ B :: l) := hto ▸ hT.1.1
    have hI := kg_sinv hpick hD hT hto hw
    have hq : q ∈ pre := awr_pre ht (ht.2.2.2.1 q hRq) hbq hjq heq
    exact ⟨kg_kid_cut ht hI hOnly (fun p hp hx => hex p B pre l g hto hw hx hp) (hc pre l g hto hw hq),
      kg_ne_zero ht hq⟩
  -- (1) `J` dropped
  by_cases hrJ : gJ.rev J = []
  · refine Or.inl (hcutB fun pre l g hto hw hq pb hpb => ?_)
    rw [kg_drop_below hpick hD hT htoJ hwJ hrJ hJ0 hto hw hq hRq hdomJ] at hpb
    cases hpb
  by_cases hA : ∃ p ∈ gJ.rev J, ∃ u, EdgeIn bl J k p (some u)
  · -- (a) the parameter rule (`kinv_param`)
    have hKs := kinv_param hpick hD hT hJ0 hRJ hbJ hk hnodst
      (fun preJ' l' gJ' htoJ' hwJ' _ => by
        obtain ⟨rfl, rfl⟩ := hatJ htoJ' rfl hwJ'
        exact hA)
      (fun preJ' l' gJ' htoJ' hwJ' p hp u hE => by
        have hnd : ¬ ex p J := fun hx => hex p J preJ' l' gJ' htoJ' hwJ' hx hp
        obtain ⟨bE, t, hRp, hbE, ht, het, hta⟩ := hE
        have hfu : u ∈ finRegs bE.fin :=
          jmp_finRegs ht (List.mem_of_getElem? (Option.join_eq_some_iff.mp hta))
        obtain ⟨Lp, hdp, -, hKp⟩ := kinv_src hpick hD hT hex hpl (hval p u ⟨bE, t, hRp, hbE, ht, het, hta⟩ hnd)
          hRp ⟨bE, t, hbE, ht⟩ ⟨p, bE, bE.body.length, t, hRp, hbE, Or.inr ⟨rfl, hfu⟩, ht⟩
        exact ⟨Lp, hdp, hKp⟩)
    refine Or.inl (hcutB fun pre l g hto hw hq pb hpb j hj he => ?_)
    have hKq := hKs pre (B :: l) g hto hw
    obtain ⟨-, -, hiq, -⟩ := hKq.kept q (Or.inr (by rw [hpb]; rfl))
    obtain ⟨i, hiq⟩ := Option.isSome_iff_exists.mp hiq
    exact ((hKq.below q i bq jq hq hdomJ hiq hbq hjq).2 pb hpb).2.1 B hcut j hj he
  · -- (b) every listed edge is a kept `~` edge
    refine Or.inr ⟨hrJ, fun p hp => ⟨?_, fun hx => hex p J preJ _ gJ htoJ hwJ hx hp⟩⟩
    obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hIJ.rev.sound J p hp
    have hpp := awr_pre htJ hpT hbp hjp hep
    refine ⟨bp, jp, hIJ.rev.reach J p hp hpp, hbp, hjp, hep, ?_⟩
    cases e : (jp.args[k]?).join with
    | none => rfl
    | some u => exact absurd ⟨p, hp, u, bp, jp, hIJ.rev.reach J p hp hpp, hbp, hjp, hep, e⟩ hA

/-- **The meet of the listed edges at a join, carried to a test** (case (b) of `kidCopy_dropped`, track
O50k): at `J`'s turn some edge into `J` is listed and every listed one leaves a block that knows
`c = 1 - w`.  Then `J` knows it along the walk (the meet, R2, `kinv_meet`), and the new end of a block `X`
that `J` dominates never jumps to the side `c = w` of its test (R4). -/
theorem meet_cut {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop}
    (hex : ExGone pick nargs bl topo rev ex)
    {pz : Bool} (hpl : pz = true → ParListed pick nargs bl topo rev ex)
    {J : Nat} (hJ0 : J ≠ 0) {preJ restJ : List Nat} {gJ : AGen Map} (htoJ : topo = preJ ++ J :: restJ)
    (hwJ : aliasWalk pick nargs bl preJ (aliasInit rev) = some gJ) (hrJ : gJ.rev J ≠ [])
    {X L c w : Nat} {bX : Blob} (hRX : Reach bl X) (hdJX : Dom bl J X) (hbX : HoonMap.get bl X = some bX)
    (hTg : TestSide true c w L bX.fin)
    (hkn : ∀ p ∈ gJ.rev J, Src bl ex false pz cp p c (1 - w)) :
    ∀ pre l g, topo = pre ++ l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → X ∈ pre →
      ∀ pb, HoonMap.get g.new X = some pb → ∀ j ∈ getJmps pb.fin, j.there ≠ L := by
  have hnd : topo.Nodup := hT.1.1.1
  have htJ : TopoOK bl (preJ ++ J :: restJ) := htoJ ▸ hT.1.1
  have hIJ := kg_sinv hpick hD hT htoJ hwJ
  have hlisted : ∀ p ∈ gJ.rev J, Reach bl p ∧
      ∃ bp jp, HoonMap.get bl p = some bp ∧ jp ∈ getJmps bp.fin ∧ jp.there = J := fun p hp => by
    obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hIJ.rev.sound J p hp
    have hpp := awr_pre htJ hpT hbp hjp hep
    exact ⟨hIJ.rev.reach J p hp hpp, bp, jp, hbp, hjp, hep⟩
  have hw1 : w ≤ 1 := kg_side_le hTg
  obtain ⟨⟨jX, hjX, -⟩, hcX⟩ := kg_side_jmp hTg
  have hrdc : ∃ o b i j, Reach bl o ∧ HoonMap.get bl o = some b ∧ ReadAt b i c ∧ j ∈ getJmps b.fin :=
    ⟨X, bX, bX.body.length, jX, hRX, hbX, Or.inr ⟨rfl, hcX⟩, hjX⟩
  have hsrcp : ∀ p ∈ gJ.rev J, ∃ Lp, Dom bl Lp p ∧ (∀ pre o l, topo = pre ++ o :: l → Lp ∈ pre → Reach bl o →
      ∀ b, HoonMap.get bl o = some b → c ∉ b.body.filterMap aliasDst) ∧
      ∀ pre l g, topo = pre ++ l → aliasWalk pick nargs bl pre (aliasInit rev) = some g →
        KInv bl Lp c (1 - w) pre g := fun p hp => by
    obtain ⟨hRp, bp, jp, hbp, hjp, -⟩ := hlisted p hp
    exact kinv_src hpick hD hT hex hpl (hkn p hp) hRp ⟨bp, jp, hbp, hjp⟩ hrdc
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hrJ
  obtain ⟨L0, hd0, hst0, hK0⟩ := hsrcp p0 hp0
  obtain ⟨hRp0, bp0, jp0, hbp0, hjp0, hep0⟩ := hlisted p0 hp0
  have hKc := (kinv_meet hpick hD hT hJ0 hRp0 hbp0 hjp0 hep0 hd0 hst0 hK0
    (fun pre' l' g1 hto' hw' p hp => by
      have e1 := kg_pre_eq (htoJ ▸ hnd) (htoJ.symm.trans hto')
      subst pre'
      rw [hwJ] at hw'
      cases hw'
      obtain ⟨Lp, hdp, -, hKp⟩ := hsrcp p hp
      exact ⟨Lp, hdp, hKp⟩)).2
  intro pre l g hto hw hXpre pb hpb j hj he
  have hKL := hKc pre l g hto hw
  obtain ⟨-, -, hip, -⟩ := hKL.kept X (Or.inr (by rw [hpb]; rfl))
  obtain ⟨i, hip⟩ := Option.isSome_iff_exists.mp hip
  have hT' : TestSide true c (1 - (1 - w)) L bX.fin := by
    rwa [show 1 - (1 - w) = w by omega]
  exact ((hKL.below X i bX jX hXpre hdJX hip hbX hjX).2 pb hpb).2.1 L hT' j hj he

/-- **COPY: the walk of `+alias` drops a block `G` that a COPY kid `B` (guarded at `G`) dominates**
(at `G`'s turn, `G`'s `rev.gen` is empty, and `G ≠ 0`; `G = B` is the kid itself).  At the join `J`'s
turn (`kidCopy_turn`): (1) `J` dropped, or (a) a listed edge into `J` passes a register at the parameter
position `k`: the kid `B` is dropped at its turn; (b) no listed edge passes one: every listed edge is a `~`
edge, behind the side `c = 1 - w` of the guard, so the meet at `J` gives `old c` the immediate `1 - w` (R2),
carried to the guard's test at `X`, which is folded away from its side `L` (R4, `meet_cut`); `L` is then
dropped.  `L` dominates `G` over the kept edges, and so does `B` in `KidAt` (`kid_dropped`, track O40: the
turn of `B` is given, the bad block `G` only names the guard). -/
theorem kidCopy_dropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop}
    (hex : ExGone pick nargs bl topo rev ex)
    {pz : Bool} (hpl : pz = true → ParListed pick nargs bl topo rev ex)
    {B G : Nat} (hK : KidCopy bl ex false pz cp B G)
    {pre l : List Nat} {g : AGen Map} (hto : topo = pre ++ B :: l)
    (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) :
    (g.rev B = [] ∧ B ≠ 0) ∨ ∃ D, KeptDom bl ex D G ∧ ∀ preD lD gD, topo = preD ++ D :: lD →
      aliasWalk pick nargs bl preD (aliasInit rev) = some gD → gD.rev D = [] ∧ D ≠ 0 := by
  obtain ⟨q, bq, s, v, J, bJ, k, hJ0, hRq, hbq, hOnly, hcut, hdomJ, hbJ, hk, hval, hsig⟩ := hK
  have ht : TopoOK bl (pre ++ B :: l) := hto ▸ hT.1.1
  obtain ⟨⟨jq, hjq, heq⟩, -⟩ := kg_side_jmp hcut
  have hq : q ∈ pre := awr_pre ht (ht.2.2.2.1 q hRq) hbq hjq heq
  have hJpre : J ∈ pre := kg_dom_pre ht hq hRq hdomJ
  obtain ⟨preJ, midJ, hpreJ⟩ := List.append_of_mem hJpre
  have htoJ : topo = preJ ++ J :: (midJ ++ B :: l) := by rw [hto, hpreJ]; simp
  have hw1 := hw
  rw [hpreJ, awa_walk_append] at hw1
  obtain ⟨gJ, hwJ, -⟩ := Option.bind_eq_some_iff.mp hw1
  rcases kidCopy_turn hpick hD hT hex hpl hJ0 hRq hbq hOnly hcut hdomJ hbJ hk hval htoJ hwJ with hB | ⟨hrJ, hsigp⟩
  · exact Or.inl (hB pre l g hto hw)
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hrJ
  obtain ⟨Lg, Xg, bXg, c, w, hdLg, hLX, hRX, hdJX, hbX, hTg, hgE⟩ :=
    hsig.resolve_left fun h => (hsigp p0 hp0).2 (h p0 (hsigp p0 hp0).1)
  have hcutX := meet_cut hpick hD hT hex hpl hJ0 htoJ hwJ hrJ hRX hdJX hbX hTg fun p hp => hgE p (hsigp p hp)
  -- the guard's side `Lg` is dropped at its turn
  refine Or.inr ⟨Lg, hdLg, fun preL restL gL htoL hwL => ?_⟩
  have htL : TopoOK bl (preL ++ Lg :: restL) := htoL ▸ hT.1.1
  have hIL := kg_sinv hpick hD hT htoL hwL
  obtain ⟨⟨jX, hjX, heX⟩, -⟩ := kg_side_jmp hTg
  have hXpre : Xg ∈ preL := awr_pre htL (htL.2.2.2.1 Xg hRX) hbX hjX heX
  have hrL : gL.rev Lg = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hIL.rev.sound Lg p hp
    have hpp := awr_pre htL hpT hbp hjp hep
    have e := hLX p bp jp (hIL.rev.reach Lg p hp hpp) hbp hjp hep (fun hx => hex p Lg preL restL gL htoL hwL hx hp)
    subst e
    obtain ⟨pb, j, hpb, hj, he⟩ := hIL.live Lg p hp hpp
    exact hcutX preL _ gL htoL hwL hpp pb hpb j hj he
  exact ⟨hrL, kg_ne_zero htL hXpre⟩

/-- **Below a block dropped at every turn of it** (track O50k; the frame of `kid_dropped`): if `K` is dropped at
every turn of it, a block `G` that `K` dominates over the kept edges is dropped at its turn
(`kg_kept_drop`: every kept path to `G` passes `K`). -/
theorem kg_keptDom_dropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop} (hex : ExGone pick nargs bl topo rev ex) {K G : Nat}
    (hK : ∀ pre l g, topo = pre ++ K :: l → aliasWalk pick nargs bl pre (aliasInit rev) = some g →
      g.rev K = [] ∧ K ≠ 0)
    (hd : KeptDom bl ex K G) {pre l : List Nat} {g : AGen Map} (hto : topo = pre ++ G :: l)
    (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) : g.rev G = [] ∧ G ≠ 0 :=
  kg_kept_drop hpick hD hT hex (S := (· = K)) (fun D' preD lD gD e h1 h2 => by subst e; exact hK preD lD gD h1 h2)
    _ G pre l g rfl hto hw fun p hp hk => ⟨K, hd p hp hk, rfl⟩

/-- **A block dominated by a kid is dropped** (the conclusion `KidGate` gives at a bad block `G`): at
`G`'s turn its `rev.gen` is empty and `G ≠ 0`.  DIRECT: the kid is dropped at its turn
(`kidDirect_dropped`), then `kg_dropped_below`; COPY: `kidCopy_dropped`. -/
theorem kid_dropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {ex : Nat → Nat → Prop}
    (hex : ExGone pick nargs bl topo rev ex)
    {pz : Bool} (hpl : pz = true → ParListed pick nargs bl topo rev ex)
    {K G : Nat} (hK : KidDirect bl ex false pz cp K ∨ KidCopy bl ex false pz cp K G ∨ KidOrphan bl ex K)
    (hd : KeptDom bl ex K G) {pre l : List Nat} {g : AGen Map} (hto : topo = pre ++ G :: l)
    (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) : g.rev G = [] ∧ G ≠ 0 := by
  -- no kept path reaches `G`: it is dropped below nothing (`kg_kept_drop`)
  by_cases hk : ∃ π, BPath bl (G :: π) ∧ KeptPath ex (G :: π)
  rotate_left
  · exact kg_kept_drop hpick hD hT hex (S := fun _ => False) (fun _ _ _ _ h => h.elim) _ G pre l g rfl hto hw
      fun π hπ hk' => (hk ⟨π, hπ, hk'⟩).elim
  -- else the kid lies on a kept path to `G`, so its turn comes first
  obtain ⟨π, hπ, hk⟩ := hk
  obtain ⟨preK, lK, gK, htoK, hwK⟩ := kg_turn_mem hT.1.1 hto hw hπ (hd π hπ hk)
  rcases hK with hK | hK | ⟨hK0, -, hKe⟩
  · obtain ⟨hr, h0⟩ := kidDirect_dropped hpick hD hT hex hpl hK htoK hwK
    exact kg_dropped_below hpick hD hT hex ⟨preK, lK, gK, htoK, hwK, hr, h0⟩ hto hw hd
  · rcases kidCopy_dropped hpick hD hT hex hpl hK htoK hwK with ⟨hr, h0⟩ | ⟨D, hdD, hDd⟩
    · exact kg_dropped_below hpick hD hT hex ⟨preK, lK, gK, htoK, hwK, hr, h0⟩ hto hw hd
    · exact kg_kept_drop hpick hD hT hex (S := (· = D)) (fun D' preD lD gD e h1 h2 => by
        subst e; exact hDd preD lD gD h1 h2) _ G pre l g rfl hto hw fun p hp hk => ⟨D, hdD p hp hk, rfl⟩
  · have hI := kg_sinv hpick hD hT htoK hwK
    have htK : TopoOK bl (preK ++ K :: lK) := htoK ▸ hT.1.1
    refine kg_dropped_below hpick hD hT hex
      ⟨preK, lK, gK, htoK, hwK, List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_, hK0⟩ hto hw hd
    obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hI.rev.sound K p hp
    have hpp := awr_pre htK hpT hbp hjp hep
    exact hex p K preK lK gK htoK hwK (hKe p bp jp (hI.rev.reach K p hp hpp) hbp hjp hep) hp

/-- **A block dropped at its turn is listed in no later `rev.gen`** (a listed block has a new block,
`SInv.live`; below a dropped block none has, `kg_drop_below`). -/
theorem kg_drop_gone {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) {P : Nat}
    (hdrop : Reach bl P → ∀ pre l g, topo = pre ++ P :: l →
      aliasWalk pick nargs bl pre (aliasInit rev) = some g → g.rev P = [] ∧ P ≠ 0)
    {Y : Nat} {pre l : List Nat} {g : AGen Map} (hto : topo = pre ++ Y :: l)
    (hw : aliasWalk pick nargs bl pre (aliasInit rev) = some g) : P ∉ g.rev Y := by
  intro hp
  have ht : TopoOK bl (pre ++ Y :: l) := hto ▸ hT.1.1
  have hI := kg_sinv hpick hD hT hto hw
  obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hI.rev.sound Y P hp
  have hpp := awr_pre ht hpT hbp hjp hep
  have hRp := hI.rev.reach Y P hp hpp
  obtain ⟨pb, -, hpb, -, -⟩ := hI.live Y P hp hpp
  obtain ⟨a, mid, hpre⟩ := List.append_of_mem hpp
  have hw1 := hw
  rw [hpre, awa_walk_append] at hw1
  obtain ⟨gp, hwp, -⟩ := Option.bind_eq_some_iff.mp hw1
  have htop : topo = a ++ P :: (mid ++ Y :: l) := by rw [hto, hpre]; simp
  obtain ⟨hr, h0⟩ := hdrop hRp a _ gp htop hwp
  rw [kg_drop_below hpick hD hT htop hwp hr h0 hto hw hpp hRp (fun π _ => List.mem_cons_self)] at hpb
  cases hpb

/-- **The edges of level `k` leave `rev.gen`, and the blocks of level `k` are dropped** (track O33):
induction on the level.  A kid of level `k + 1` reads the edges of level `k`, which are gone
(`kid_dropped`), so the blocks it dominates are dropped, and their edges leave `rev.gen`
(`kg_drop_gone`); an edge on the side `d` of a test of `r` whose source knows `r = 1 - d` over the
edges of level `k` (`kinv_src`) is not a jump of the source's new end (`KInv`'s folded test, R4), and
a listed source has one (`SInv.live`). -/
theorem exN_gone {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) (k : Nat) :
    ExGone pick nargs bl topo rev (ExN bl false cp ge k) ∧
    ∀ G, DeadN bl false cp ge k G → Reach bl G → ∀ pre l g, topo = pre ++ G :: l →
      aliasWalk pick nargs bl pre (aliasInit rev) = some g → g.rev G = [] ∧ G ≠ 0 := by
  induction k with
  | zero => exact ⟨fun _ _ _ _ _ _ _ h => h.elim, fun _ h => h.elim⟩
  | succ k ih =>
    have hdrop : ∀ G, DeadN bl false cp ge (k + 1) G → Reach bl G → ∀ pre l g, topo = pre ++ G :: l →
        aliasWalk pick nargs bl pre (aliasInit rev) = some g → g.rev G = [] ∧ G ≠ 0 := by
      intro G h hRG pre l g hto hw
      obtain ⟨K, hd, hK⟩ := h
      exact kid_dropped hpick hD hT ih.1 (fun h => absurd h Bool.false_ne_true) hK hd hto hw
    refine ⟨fun P Y pre l g hto hw hx hp => ?_, hdrop⟩
    have ht : TopoOK bl (pre ++ Y :: l) := hto ▸ hT.1.1
    have hI := kg_sinv hpick hD hT hto hw
    obtain ⟨hpT, bp, jp, hbp, hjp, hep⟩ := hI.rev.sound Y P hp
    have hpp := awr_pre ht hpT hbp hjp hep
    rcases hx with hK | ⟨bP, r, d, hRP, hbP, hside, hsrc⟩ | ⟨-, bP, r, d, K, q, bq, s, v, J, bJ, kk, hRP, hbP, hside, hdK,
      hJ0, hRq, hbq, hO, hcut, hdJ, hdJP, hbJ, hk, hval, hkn⟩
    · exact kg_drop_gone hpick hD hT (fun hR => hdrop P hK hR) hto hw hp
    rotate_left
    · -- the COPY guard as an edge (track O50k): at `J`'s turn, the kid `K` is dropped (so is `P`, which it
      -- dominates over the kept edges), or the meet of the listed `~` edges folds `P`'s test away from `Y`
      have hJpre : J ∈ pre := kg_dom_pre ht hpp hRP hdJP
      obtain ⟨preJ, midJ, hpreJ⟩ := List.append_of_mem hJpre
      have htoJ : topo = preJ ++ J :: (midJ ++ Y :: l) := by rw [hto, hpreJ]; simp
      have hw1 := hw
      rw [hpreJ, awa_walk_append] at hw1
      obtain ⟨gJ, hwJ, -⟩ := Option.bind_eq_some_iff.mp hw1
      rcases kidCopy_turn hpick hD hT ih.1 (fun h => absurd h Bool.false_ne_true) hJ0 hRq hbq hO hcut hdJ hbJ hk hval
        htoJ hwJ with hB | ⟨hrJ, hsigp⟩
      · exact kg_drop_gone hpick hD hT (fun _ pre' l' g' hto' hw' => kg_keptDom_dropped hpick hD hT ih.1 hB hdK hto' hw')
          hto hw hp
      · obtain ⟨pb, j, hpb, hj, he⟩ := hI.live Y P hp hpp
        exact meet_cut hpick hD hT ih.1 (fun h => absurd h Bool.false_ne_true) hJ0 htoJ hwJ hrJ hRP hdJP hbP hside
          (fun p hp => hkn p (hsigp p hp)) pre (Y :: l) g hto hw hpp pb hpb j hj he
    · obtain ⟨⟨jY, hjY, heY⟩, hrP⟩ := kg_side_jmp hside
      have hd1 : d ≤ 1 := kg_side_le hside
      obtain ⟨L, hdom, -, hKw⟩ := kinv_src hpick hD hT ih.1 (fun h => absurd h Bool.false_ne_true) hsrc hRP ⟨bP, jY, hbP, hjY⟩
        ⟨P, bP, bP.body.length, jY, hRP, hbP, Or.inr ⟨rfl, hrP⟩, hjY⟩
      have hKI := hKw pre (Y :: l) g hto hw
      obtain ⟨pb, j, hpb, hj, he⟩ := hI.live Y P hp hpp
      obtain ⟨-, -, hiP, -⟩ := hKI.kept P (Or.inr (by rw [hpb]; rfl))
      obtain ⟨i, hiP⟩ := Option.isSome_iff_exists.mp hiP
      have hside' : TestSide true r (1 - (1 - d)) Y bP.fin := by rwa [show 1 - (1 - d) = d by omega]
      exact ((hKI.below P i bP jY hpp hdom hiP hbP hjY).2 pb hpb).2.1 Y hside' j hj he

/-- **A block of level `k` is dropped** (track O29, `DeadN`; track O33: the kids read the edges of the
level below, `exN_gone`): at its turn its `rev.gen` is empty and it is not `0`. -/
theorem deadN_dropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {nargs : Nat}
    {bl : Map Blob} {Br : Map Blob → Prop} (hD : DInvS bl Br) {topo : List Nat} {rev : Map (List Nat)}
    (hT : TopoInvR bl topo rev) (k : Nat) :
    ∀ G, DeadN bl false cp ge k G → Reach bl G → ∀ pre l g, topo = pre ++ G :: l →
      aliasWalk pick nargs bl pre (aliasInit rev) = some g → g.rev G = [] ∧ G ≠ 0 :=
  (exN_gone hpick hD hT k).2

/-! ## One knower for all `~` sources (track O33's pass form) -/

/-- **Domination is transitive** (on paths: a path through `D` passes `L`). -/
theorem kg_dom_trans {bl : Map Blob} {L D E : Nat} (h1 : Dom bl L D) (h2 : Dom bl D E) : Dom bl L E := by
  have key : ∀ {q : List Nat}, BPath bl q → D ∈ q → L ∈ q := by
    intro q hq
    induction hq with
    | start => intro h; have e := List.mem_singleton.mp h; subst e; exact h1 [] BPath.start
    | @step p o b j hp hb hj ih =>
      intro h
      rcases List.mem_cons.mp h with e | h
      · subst e; exact h1 _ (BPath.step hp hb hj)
      · exact List.mem_cons_of_mem _ (ih h)
  exact fun p hp => key hp (h2 p hp)

/-- **`Src` passes down domination**: what `+alias` knows at `D` it knows at every block `D` dominates. -/
theorem src_dom {bl : Map Blob} {ex : Nat → Nat → Prop} {one pz : Bool} {D E s v : Nat} (h : Src bl ex one pz cp D s v)
    (hd : Dom bl D E) : Src bl ex one pz cp E s v := by
  cases h with
  | behind hB =>
    obtain ⟨L, X, bX, hdom, hrest⟩ := hB
    exact Src.behind ⟨L, X, bX, kg_dom_trans hdom hd, hrest⟩
  | mov hR hDq hbD hm hs => exact Src.mov hR (kg_dom_trans hDq hd) hbD hm hs
  | meet hJ0 hJq hRE0 hbE0 hj0 he0 hs0 hall h1 =>
    exact Src.meet hJ0 (kg_dom_trans hJq hd) hRE0 hbE0 hj0 he0 hs0 hall h1
  | param hp hJ0 hJq hbJ hk hE0 hall => exact Src.param hp hJ0 (kg_dom_trans hJq hd) hbJ hk hE0 hall
  | copy hc hJ0 hJq hbJ hk hsig hE0 hs0 hall => exact Src.copy hc hJ0 (kg_dom_trans hJq hd) hbJ hk hsig hE0 hs0 hall

/-- **ONE knower gives `Knows`, in every mode** (`src_dom` for mode `false`). -/
theorem knows_of_knower {bl : Map Blob} {ex : Nat → Nat → Prop} {one pz : Bool} {sig : Nat → Prop} {c v D : Nat}
    (hD : ∀ E, sig E → Dom bl D E) (hs : Src bl ex one pz cp D c v) : Knows bl ex one pz cp sig c v := by
  cases one with
  | false => exact fun E hE => src_dom hs (hD E hE)
  | true => exact ⟨D, hD, hs⟩

/-- **The guard from ONE knower** (track O33's pass form, `guardG` mode `2` in
`checks/Ska/KidSigCheck.lean`): if one block `D` that dominates every `~` source knows `c = 1 - w`, the
guard's last clause holds, in every mode (`knows_of_knower`). -/
theorem guard_of_knower {bl : Map Blob} {ex : Nat → Nat → Prop} {one pz : Bool} {q J L X : Nat} {bX : Blob}
    {c w D : Nat} {sig : Nat → Prop} (hL : KeptDom bl ex L q) (hLX : OnlyPred bl ex L X) (hRX : Reach bl X)
    (hJX : Dom bl J X) (hbX : HoonMap.get bl X = some bX) (hT : TestSide true c w L bX.fin)
    (hD : ∀ E, sig E → Dom bl D E) (hs : Src bl ex one pz cp D c (1 - w)) : Guard bl ex one pz cp q J sig :=
  ⟨L, X, bX, c, w, hL, hLX, hRX, hJX, hbX, hT, knows_of_knower hD hs⟩

/-! ## The pass form gives `KidGate` (track O36)

Every clause is antitone in the excluded edges `ex` (more edges excluded, less to show) and in the mode
(`true`, the pass form, asks more: one kept edge at a meet, one knower at a guard).  So the pass form
`KidGate true` gives `KidGate false`, the form the walk side reads (`kidGate_mono`). -/

theorem edgeIn_redge {bl : Map Blob} {J k E : Nat} {a : Option Nat} (h : EdgeIn bl J k E a) : REdge bl E J := by
  obtain ⟨bE, j, hR, hb, hj, he, -⟩ := h
  exact ⟨bE, j, hR, hb, hj, he⟩

theorem onlyPred_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y) {L X : Nat}
    (h : OnlyPred bl ex L X) : OnlyPred bl ex' L X :=
  fun p b j hR hb hj he hn => h p b j hR hb hj he fun h' => hn (hex _ _ ⟨b, j, hR, hb, hj, he⟩ h')

theorem behind_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y) {q s v : Nat}
    (h : Behind bl ex q s v) : Behind bl ex' q s v := by
  obtain ⟨L, X, bX, hd, hO, hr⟩ := h
  exact ⟨L, X, bX, hd, onlyPred_mono hex hO, hr⟩

/-- **A kept value edge leaves one kept** (track O48b): at every join parameter where `ex` keeps an edge
passing a register, `ex'` keeps one too (what `Src.param` needs to pass from `ex` to `ex'`). -/
def ParKept (bl : Map Blob) (ex ex' : Nat → Nat → Prop) : Prop :=
  ∀ J k E u, EdgeIn bl J k E (some u) → ¬ ex E J → ∃ E' u', EdgeIn bl J k E' (some u') ∧ ¬ ex' E' J

/-- **`Src` is antitone** in the excluded edges and in the meet mode; with the parameter rule (`pz`), as
long as a kept value edge leaves one kept (`ParKept`). -/
theorem src_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} {one one' pz pz' : Bool} (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y)
    (hm : one' = true → one = true) (hp : pz = true → pz' = true ∧ ParKept bl ex ex') (hc : cp = true → cp' = true)
    {q s v : Nat} (h : Src bl ex one pz cp q s v) : Src bl ex' one' pz' cp' q s v := by
  induction h with
  | behind hB => exact Src.behind (behind_mono hex hB)
  | mov hR hDq hbD hmv _ ih => exact Src.mov hR hDq hbD hmv ih
  | meet hJ0 hJq hRE0 hbE0 hj0 he0 _ _ h1 ih0 ih =>
    exact Src.meet hJ0 hJq hRE0 hbE0 hj0 he0 ih0
      (fun E bE j hR hb hj he hn => ih E bE j hR hb hj he fun h' => hn (hex _ _ ⟨bE, j, hR, hb, hj, he⟩ h'))
      (fun ho E bE j hR hb hj he hn => h1 (hm ho) E bE j hR hb hj he fun h' =>
        hn (hex _ _ ⟨bE, j, hR, hb, hj, he⟩ h'))
  | param hpz hJ0 hJq hbJ hk hE0 _ ih =>
    obtain ⟨hpz', hpk⟩ := hp hpz
    obtain ⟨E0, u0, hE0, hn0⟩ := hE0
    exact Src.param hpz' hJ0 hJq hbJ hk (hpk _ _ E0 u0 hE0 hn0)
      (fun E u hE hn => ih E u hE fun h' => hn (hex _ _ (edgeIn_redge hE) h'))
  | copy hcp hJ0 hJq hbJ hk hsig hE0 _ _ ih0 ih =>
    exact Src.copy (hc hcp) hJ0 hJq hbJ hk (fun E hE => hex _ _ (edgeIn_redge hE) (hsig E hE)) hE0 ih0
      (fun E u hE hn => ih E u hE fun h' => hn (hex _ _ (edgeIn_redge hE) h'))

theorem knows_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} {one one' pz pz' : Bool} (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y)
    (hm : one' = true → one = true) (hp : pz = true → pz' = true ∧ ParKept bl ex ex') (hc : cp = true → cp' = true)
    {sig sig' : Nat → Prop} (hsig : ∀ E, sig' E → sig E) {c v : Nat}
    (h : Knows bl ex one pz cp sig c v) : Knows bl ex' one' pz' cp' sig' c v := by
  cases one with
  | false =>
    cases one' with
    | false => exact fun E hE => src_mono hex hm hp hc (h E (hsig E hE))
    | true => exact absurd (hm rfl) Bool.false_ne_true
  | true =>
    obtain ⟨D, hD, hs⟩ := h
    exact knows_of_knower (fun E hE => hD E (hsig E hE)) (src_mono hex hm hp hc hs)

theorem guard_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} {one one' pz pz' : Bool} (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y)
    (hm : one' = true → one = true) (hp : pz = true → pz' = true ∧ ParKept bl ex ex') (hc : cp = true → cp' = true)
    {q J : Nat} {sig sig' : Nat → Prop}
    (hsig : ∀ E, sig' E → sig E) (h : Guard bl ex one pz cp q J sig) : Guard bl ex' one' pz' cp' q J sig' := by
  obtain ⟨L, X, bX, c, w, hL, hO, hR, hJ, hb, hT, hk⟩ := h
  exact ⟨L, X, bX, c, w, keptDom_mono hex hL, onlyPred_mono hex hO, hR, hJ, hb, hT, knows_mono hex hm hp hc hsig hk⟩

/-- **A kid stays a kid** with more edges excluded and in a weaker mode (with the parameter rule, as long
as a kept value edge leaves one kept, `ParKept`). -/
theorem kidAt_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} {one one' pz pz' : Bool} (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y)
    (hm : one' = true → one = true) (hp : pz = true → pz' = true ∧ ParKept bl ex ex') (hc : cp = true → cp' = true)
    {G : Nat} (h : KidAt bl ex one pz cp G) : KidAt bl ex' one' pz' cp' G := by
  obtain ⟨K, hd, hK | hK | ⟨hK0, hRK, hKe⟩⟩ := h
  · obtain ⟨q, bq, s, v, hR, hb, hO, hT, hs⟩ := hK
    exact ⟨K, keptDom_mono hex hd, Or.inl ⟨q, bq, s, v, hR, hb, onlyPred_mono hex hO, hT, src_mono hex hm hp hc hs⟩⟩
  rotate_left
  · exact ⟨K, keptDom_mono hex hd,
      Or.inr (Or.inr ⟨hK0, hRK, fun p b j hR hb hj he => hex _ _ ⟨b, j, hR, hb, hj, he⟩ (hKe p b j hR hb hj he)⟩)⟩
  · obtain ⟨q, bq, s, v, J, bJ, k, hJ0, hR, hb, hO, hT, hdJ, hbJ, hk, hval, hsig⟩ := hK
    refine ⟨K, keptDom_mono hex hd, Or.inr (Or.inl ⟨q, bq, s, v, J, bJ, k, hJ0, hR, hb, onlyPred_mono hex hO, hT, hdJ, hbJ, hk,
      fun E u hE hn => src_mono hex hm hp hc (hval E u hE fun h' => hn (hex _ _ (edgeIn_redge hE) h')), ?_⟩)⟩
    rcases hsig with h0 | hg
    · exact Or.inl fun E hE => hex _ _ (edgeIn_redge hE) (h0 E hE)
    · exact Or.inr (guard_mono hex hm hp hc (fun E hE => ⟨hE.1, fun h' => hE.2 (hex _ _ (edgeIn_redge hE.1) h')⟩) hg)

/-- **The COPY guard as an edge stays one** with more edges excluded and in a weaker mode. -/
theorem guardEdge_mono {bl : Map Blob} {ex ex' : Nat → Nat → Prop} {one one' cp cp' : Bool}
    (hex : ∀ P Y, REdge bl P Y → ex P Y → ex' P Y) (hm : one' = true → one = true) (hc : cp = true → cp' = true)
    {P Y : Nat} (h : GuardEdge bl ex one cp P Y) : GuardEdge bl ex' one' cp' P Y := by
  obtain ⟨bP, r, d, K, q, bq, s, v, J, bJ, k, hRP, hbP, hT, hdK, hJ0, hRq, hbq, hO, hcut, hdJ, hdJP, hbJ, hk, hval,
    hkn⟩ := h
  have hp : false = true → false = true ∧ ParKept bl ex ex' := fun h => absurd h Bool.false_ne_true
  exact ⟨bP, r, d, K, q, bq, s, v, J, bJ, k, hRP, hbP, hT, keptDom_mono hex hdK, hJ0, hRq, hbq, onlyPred_mono hex hO,
    hcut, hdJ, hdJP, hbJ, hk,
    fun E u hE hn => src_mono hex hm hp hc (hval E u hE fun h' => hn (hex _ _ (edgeIn_redge hE) h')),
    knows_mono hex hm hp hc (fun E hE => ⟨hE.1, fun h' => hE.2 (hex _ _ (edgeIn_redge hE.1) h')⟩) hkn⟩

/-- **The levels of the pass form are levels of `KidGate`'s** (the excluded edges grow; track O50k: and with
the COPY guard as an edge). -/
theorem exN_mono {bl : Map Blob} {one one' cp cp' ge ge' : Bool} (hm : one' = true → one = true)
    (hc : cp = true → cp' = true) (hg : ge = true → ge' = true) :
    ∀ k P Y, ExN bl one cp ge k P Y → ExN bl one' cp' ge' k P Y
  | 0, _, _, h => h.elim
  | k + 1, P, Y, h => by
    rcases h with h | ⟨bP, r, d, hR, hb, hT, hs⟩ | ⟨hge, hG⟩
    · exact Or.inl (kidAt_mono (fun P Y _ => exN_mono hm hc hg k P Y) hm (fun h => absurd h Bool.false_ne_true) hc h)
    · exact Or.inr (Or.inl ⟨bP, r, d, hR, hb, hT,
        src_mono (fun P Y _ => exN_mono hm hc hg k P Y) hm (fun h => absurd h Bool.false_ne_true) hc hs⟩)
    · exact Or.inr (Or.inr ⟨hg hge, guardEdge_mono (fun P Y _ => exN_mono hm hc hg k P Y) hm hc hG⟩)

theorem deadN_mono {bl : Map Blob} {one one' cp cp' ge ge' : Bool} (hm : one' = true → one = true)
    (hc : cp = true → cp' = true) (hg : ge = true → ge' = true) : ∀ k G, DeadN bl one cp ge k G → DeadN bl one' cp' ge' k G
  | 0, _, h => h.elim
  | k + 1, _, h => kidAt_mono (fun P Y _ => exN_mono hm hc hg k P Y) hm (fun h => absurd h Bool.false_ne_true) hc h

/-- **`KidGate` is antitone in the mode** (and grows with the COPY decision). -/
theorem kidGate_mono {one one' cp cp' : Bool} (hm : one' = true → one = true) (hc : cp = true → cp' = true)
    {n : Nat} {bl : Map Blob} (h : KidGate one cp n bl) : KidGate one' cp' n bl :=
  fun B hR hB => (h B hR hB).imp fun k => deadN_mono hm hc id k B

/-- **Finitely many reachable edges** (track O40): a property that grows with `k` and holds of every
reachable edge at some `k` holds of all of them at one `k` (the edges leave the keys, along finitely many
jumps). -/
theorem redge_fin {bl : Map Blob} {φ : Nat → Nat → Nat → Prop}
    (hφ : ∀ k k' P Y, k ≤ k' → φ k P Y → φ k' P Y) (h : ∀ P Y, REdge bl P Y → ∃ k, φ k P Y) :
    ∃ K, ∀ P Y, REdge bl P Y → φ K P Y := by
  have hout : ∀ P, ∃ K, ∀ Y, REdge bl P Y → φ K P Y := by
    intro P
    by_cases hR : Reach bl P
    · cases hb : HoonMap.get bl P with
      | none => exact ⟨0, fun Y ⟨bP, j, _, hb', _⟩ => by rw [hb] at hb'; cases hb'⟩
      | some bP =>
        have hj : ∀ js : List Jmp, (∀ j ∈ js, j ∈ getJmps bP.fin) → ∃ K, ∀ j ∈ js, φ K P j.there := by
          intro js
          induction js with
          | nil => exact fun _ => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
          | cons j js ihj =>
            intro hjs
            obtain ⟨K1, h1⟩ := ihj fun j' h' => hjs j' (List.mem_cons_of_mem _ h')
            obtain ⟨k, hk⟩ := h P j.there ⟨bP, j, hR, hb, hjs j List.mem_cons_self, rfl⟩
            refine ⟨max K1 k, fun j' h' => ?_⟩
            rcases List.mem_cons.mp h' with rfl | h'
            · exact hφ _ _ _ _ (Nat.le_max_right _ _) hk
            · exact hφ _ _ _ _ (Nat.le_max_left _ _) (h1 j' h')
        obtain ⟨K, hK⟩ := hj (getJmps bP.fin) fun _ h => h
        exact ⟨K, fun Y ⟨bP', j, _, hb', hj', he⟩ => by
          rw [hb] at hb'; cases hb'; exact he ▸ hK j hj'⟩
    · exact ⟨0, fun Y ⟨_, _, hR', _⟩ => absurd hR' hR⟩
  have key : ∀ l : List Nat, ∃ K, ∀ P ∈ l, ∀ Y, REdge bl P Y → φ K P Y := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
    | cons P l ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨K', hK'⟩ := hout P
      refine ⟨max K K', fun P' hP' Y hE => ?_⟩
      rcases List.mem_cons.mp hP' with rfl | hP'
      · exact hφ _ _ _ _ (Nat.le_max_right _ _) (hK' Y hE)
      · exact hφ _ _ _ _ (Nat.le_max_left _ _) (hK P' hP' Y hE)
  obtain ⟨K, hK⟩ := key (MapKeys.keys bl)
  refine ⟨K, fun P Y hE => hK P ?_ Y hE⟩
  obtain ⟨bP, -, -, hb, -⟩ := hE
  exact (MapKeys.mem_keys bl P).mpr (by rw [hb]; rfl)

/-- **O33's pass form** (track O36; `levelsG mkOne 2` in `checks/Ska/KidSigCheck.lean`, EXECUTED after
every pass on all 1,076 raw straights): every bad block is dominated by a DIRECT or COPY kid of some level
`k`, level `k` reads only the edges level `k - 1` keeps, a meet stands on ONE kept edge, and a COPY
join's kept `~` sources lie under ONE block that knows the guard's value.  It is `KidGate` in the mode
`true`. -/
abbrev KidPass (n : Nat) (bl : Map Blob) : Prop := KidGate true false n bl

/-- **The pass form gives `KidGate`** (one meet is a meet, one knower knows for all, `kidGate_mono`). -/
theorem kidGate_of_pass {n : Nat} {bl : Map Blob} (h : KidPass n bl) : KidGate false false n bl :=
  kidGate_mono (fun _ => rfl) id h

#check @kidDirect_dropped
#check @kidCopy_dropped
#check @kid_dropped
#check @deadN_dropped
#check @exN_gone
#check @GuardEdge
#check @guardEdge_mono
#check @kidCopy_turn
#check @meet_cut
#check @kg_keptDom_dropped
#check @kg_dom_trans
#check @src_dom
#check @guard_of_knower
#check @kg_drop_gone
#check @ExGone
#check @ExN
#check @KidAt
#check @kinv_src
#check @kinv_meet
#check @kg_mov_later
#check @Src
#check @DeadN
#check @kg_dropped_below
#check @kg_turn
#check @kg_dom_only
#check @DroppedAt
#check @KidGate
#check @KInv
#check @kinv_step
#check @kg_walk
#check @Knows
#check @KidOrphan
#check @knows_of_knower
#check @Src.copy
#check @src_mono
#check @knows_mono
#check @guard_mono
#check @kidAt_mono
#check @exN_mono
#check @deadN_mono
#check @kidGate_mono
#check @KidPass
#check @kidGate_of_pass
#check @KeptPath
#check @KeptDom
#check @keptPath_of_edges
#check @keptPath_out
#check @keptDom_trans
#check @keptDom_pred
#check @kg_turn_mem
#check @kg_kept_drop
#check @kg_dropped_below
#check @kidCopy_dropped
#check @kid_dropped
#check @REdge
#check @redge_fin

end Opt
end SkaModel
end Formalization

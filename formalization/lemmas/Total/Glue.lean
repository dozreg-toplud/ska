import lemmas.Ska.PokeLeavesF
import lemmas.Ska.PokeHalt
import lemmas.Ska.KruskalBT
import lemmas.Ska.Contract

/-!
# The glue of `FullAnswers`, on the poke model `pokeS` (track TOT, run fourteen, task 5)

`FullAnswers poke InvC` (`lemmas/Ska/Contract.lean`) is the field `halting` of the top statement: every `%full` poke
returns.  The poke model is `pokeS A` of `lemmas/Ska/PokeModel.lean` (builds on this head): `+poke` over the arms
`A : Arms` (`skaPoke`, `jetRoot`, `sccOf`, `compileUnary`, `optimize`, ...).

`fullAnswers_of_parts` reduces `FullAnswers (pokeS A) InvC` to TWO statements about the arms after the scan:

* `SccAnswers A InvC`: `+scc-of` returns at the root bell;
* `UnaryAnswers A InvC`: `+compile-unary` returns at the root bell when `mono.cache` has no entry for it.

The scan itself is discharged by the theorems of the old layer that build on this head, when the arm `A.skaPoke` is
the model `anaArm` at the fuels `anaFuel`, `bakeFuel`:

* `+ska-callgraph` and `+prune-callgraph` return: `cgHalts_of_rg` with `Ana.kruskalBT`, then `anaHalts_of_cgHalts`
  and `anaEndsN_of_halts`.  It takes `env.he = heSock`, `FastOK env RG` (the abstract `+register-fast` returns and
  keeps `RG`), and of the state `ScanInv`: `InvB`, a memo with no callees, registrations in `RG`;
* the worklist of `+bake-graph` ends: `bakeEnds_of_drops (bakeDrops_of_ok pokeBakeOK)`, no hypothesis;
* its final pass returns: `finalEnds_always`.

`+optimize` is a TOTAL function in the type of `Arms` (`optimize : Straight Map → Straight Map`): the model `pokeS`
ASSUMES that `+optimize` returns.  The proofs that the fuelled model `optimizeF` returns (`optimizeF_totalN`,
`optimize_total_finishLUX`) do not build on this head.

The jetted root (`A.jetRoot` gives a straight) needs no compile: that branch returns at once.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM

variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] {J H CR R : Type}

/-- **What the scan takes of the state**: the invariant of the scan, a memo with no callees, registrations in
`RG`. -/
structure ScanInv (lib : Lib) (regOf : J → R) (RG : R → Prop) (st : CSt M Map J H CR) : Prop where
  invB : InvB lib st.long
  memo : MemoNoCallees st.long.memo
  rg : RG (regOf st.jets)

/-- **`+scc-of` returns at the root bell** of a `%full` poke whose root is not a jetted arm with a hot driver, on
the code table the scan leaves. -/
def SccAnswers (A : Arms M Map J H CR) (InvC : CSt M Map J H CR → Prop) : Prop :=
  ∀ st s f r, InvC st → A.skaPoke s f st.long st.jets st.hot = some r → A.jetRoot r.2.2.1 st.hot r.1 = none →
    ∃ q, A.sccOf r.1 r.2.1 st.cache.sccs = some q

/-- **`+compile-unary` returns at the root bell** of such a poke, with the SCC that `+scc-of` gave, when
`mono.cache` has no entry for the root. -/
def UnaryAnswers (A : Arms M Map J H CR) (InvC : CSt M Map J H CR → Prop) : Prop :=
  ∀ st s f r q, InvC st → A.skaPoke s f st.long st.jets st.hot = some r → A.jetRoot r.2.2.1 st.hot r.1 = none →
    A.sccOf r.1 r.2.1 st.cache.sccs = some q → Treap.get st.cache.mono r.1 = none →
    ∃ u, A.compileUnary r.1 q.1 r.2.1 r.2.2.1 st.hot { st.cache with sccs := q.2 } = some u

omit [HoonMap Map] in
/-- The compile step by subject returns when `+scc-of` returns and, on a miss of `mono.cache`, `+compile-unary`
returns (`+optimize` is total in the model). -/
theorem compileStep_mono_some (A : Arms M Map J H CR) (st : CSt M Map J H CR) (b : Bell)
    (q : M Bell Unit × M Bell (M Bell Unit)) (hq : A.sccOf b st.long st.cache.sccs = some q)
    (hu : Treap.get st.cache.mono b = none →
      ∃ u, A.compileUnary b q.1 st.long st.jets st.hot { st.cache with sccs := q.2 } = some u) :
    ∃ p, compileStep A st b true = some p := by
  cases hm : Treap.get st.cache.mono b with
  | some s0 => simp [compileStep, compiledMono, hq, hm]
  | none =>
    obtain ⟨u, hu'⟩ := hu hm
    simp [compileStep, compiledMono, hq, hm, hu']

omit [HoonMap Map] in
/-- **`FullAnswers` from its parts.**  Every `%full` poke returns on the model `pokeS A` whose scan arm is
`anaArm`, from states where `InvC` holds, when `InvC` gives `ScanInv`, `+scc-of` returns at the root
(`SccAnswers`) and `+compile-unary` returns at the root (`UnaryAnswers`).  The scan returns by the theorems of the
old layer (`cgHalts_of_rg`, `kruskalBT`, `bakeDrops_of_ok`, `pokeBakeOK`, `finalEnds_always`). -/
theorem fullAnswers_of_parts (A : Arms M Map J H CR) {lib : Lib} {env : Env R}
    {jet : H → J → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {regOf : J → R}
    {jetsOf : J → R → J} {newOf : R → Noun} {RG : R → Prop} {InvC : CSt M Map J H CR → Prop}
    (hA : A.skaPoke = anaArm env jet fold frozen (anaFuel env regOf) bakeFuel regOf jetsOf newOf)
    (hhe : env.he = Compiler.heSock) (hfast : FastOK env RG)
    (hinv : ∀ st, InvC st → ScanInv lib regOf RG st)
    (hs : SccAnswers A InvC) (hu : UnaryAnswers A InvC) :
    FullAnswers (pokeS A) InvC := by
  intro st s f1 f2 hI
  obtain ⟨hB, hM, hR⟩ := hinv st hI
  have hN : AnaEndsN (M := M) lib env (anaFuel env regOf) regOf (fun j => RG (regOf j)) :=
    anaEndsN_of_halts (M := M) (anaHalts_of_cgHalts (M := M)
      (cgHalts_of_rg (M := M) (lib := lib) Ana.kruskalBT env hhe hfast regOf))
  obtain ⟨⟨pr, dats, memo', rd, reg'⟩, h1⟩ := hN s (C f1 f2) st.long st.jets hB hM hR
  have hb : BakeEnds (M := M) lib env jet fold frozen (anaFuel env regOf) bakeFuel regOf :=
    bakeEnds_of_drops (bakeDrops_of_ok pokeBakeOK)
  obtain ⟨stb, h2⟩ := hb s (C f1 f2) st.long st.jets st.hot pr dats memo' rd reg' hB h1
  obtain ⟨out, h3⟩ := finalEnds_always lib env jet fold frozen (anaFuel env regOf) regOf s (C f1 f2) st.long st.jets
    st.hot pr dats memo' rd reg' hB h1 _ stb h2
  have hk : ∃ r, A.skaPoke s (C f1 f2) st.long st.jets st.hot = some r := by
    rw [hA]
    simp only [anaEnv] at h2 h3
    simp only [anaArm, skaPokeB, h1, Option.bind_some, bakeGraph, h2, h3, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨r, hk⟩ := hk
  simp only [pokeS, hk, Option.bind_some]
  split
  · exact ⟨_, rfl⟩
  · rename_i hj
    obtain ⟨q, hq⟩ := hs st s (C f1 f2) r hI hk hj
    obtain ⟨p, hp⟩ := compileStep_mono_some A ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M Map J H CR) r.1 q hq
      (fun hm => hu st s (C f1 f2) r q hI hk hj hq hm)
    exact ⟨_, by rw [hp]; rfl⟩

end Formalization.SkaModel.Total

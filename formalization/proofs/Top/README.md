# `proofs/Top`: the final theorem, and the map of the whole proof

Files: `Full.lean` (the final theorem `ska_full` and the two theorems under it), `FromPokeModel.lean` (the
model of the poke that the proof uses, and seven of the eight premises of the assembly), `Assembly.lean` (the
assembly: from the eight premises to the statement). All paths below are relative to `formalization/`.


This document follows the final theorem from its one line down to the statement in `core/`. It names, for
every fact that the line uses, the directory that proves it. A reader who wants only the map can read
sections 1, 3 and 7.

## 1. What is proved

The statement is `Formalization.Ska.Full` of `core/Statement.lean`:

    def Full : Prop :=
      Loads ∧ CueCorrect ∧ NockEquivalence ∧ MockEquivalence ∧ Halts

All five parts speak about Nock only. They name the pill as one number (`pill` of `core/Pill.lean`), the
Nock relation `Nock s f p` of `core/Nock.lean`, and the function `cue` of `core/Cue.lean`. No model of the
compiler occurs in them. The parts read as follows.

1. `Loads` says that the pill builds exactly one core. `FromPill core` holds when the pill cues to
   `[%steel log]` and the lifecycle formula `[2 [0 3] 0 2]` on `log` returns `core`.
2. `CueCorrect` says that the arm `+cue` of the hoon.hoon inside that core computes the same function as
   the `cue` that the statement used to read the pill.
3. `NockEquivalence` says that `+eval-top` agrees with Nock. If `Nock s f p` holds, then `(eval-top [s f]
   gul)` returns `[%0 p]` with any scry gate. If `+eval-top` with the scry gate `~` returns `[%0 p]`, then
   `Nock s f p` holds.

       def NockEquivalence : Prop :=
         ∀ core₀ core s f p gul,
           FromPill core₀ → Reach core₀ core →
           (Nock s f p → ∃ core', Top core s f gul (C (A 0) p) core') ∧
           ((∃ core', Top core s f (A 0) (C (A 0) p) core') → Nock s f p)

4. `MockEquivalence` says that `+eval-top` followed by `+eval-mook` returns a toon exactly when `+mock` of
   the pill's hoon.hoon returns that toon, crash traces included.
5. `Halts` says that a `%full` poke with any subject and any formula that is a cell returns.

The last three parts hold at every core that `Reach core₀ core` admits. `Reach` starts at the core of the
pill and takes three kinds of steps: a poke with an ovum `[%full s f]` or `[%fast reset p]`, a call of
`+eval-top`, and a call of `+eval-top` followed by `+eval-mook`. So the theorem covers the compiler in
every state that it can reach by compiling and running code, not only in its first state. A `%jets` poke
is not a step of `Reach`, and the comment in `core/Statement.lean` says why.

## 2. What the proof rests on

The final theorem has no hypothesis:

    theorem ska_full : Ska.Full

Lean reports that it depends on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`
and on nothing else. The trusted text is the directory `core/`, which holds definitions and no proofs.

Nothing outside `core/` has to be believed. The Lean model of the compiler, the dump of the compiler's
analysis of itself, the Python scripts that write Lean files, and the runtime that produced the dump can
all be wrong without making the theorem false, because Lean checks every statement that is built from
them. Section 4 shows this for the model, and the document of `proofs/Link` shows it for the dump.

## 3. The plan

The proof puts a Lean model between the pill and Nock. A model function is a Lean function written by hand
after the Hoon of one arm. For example `meetSure : NeedOrd → NeedOrd → NeedOrd` is the model function of
`+meet-sure`. The model of the whole compiler is the function `pillPoke`, which takes a state of the
compiler and an ovum and returns a product and a new state, or nothing where the Hoon crashes.

With the model in the middle the proof has four parts, and each has a directory.

1. `proofs/Link` proves that the Nock of the pill computes the model. Its main result is the link of
   `+poke`: on a core that holds a state `s`, the Nock of `+poke` returns the nouns of what `pillPoke s`
   returns. It proves the same for the arms of the interpreter and for `+mock` and `+cue`.
2. `proofs/Sound` proves that the code is right whenever there is code: if `pillPoke` returns code for a
   formula, then that code, run by the model of the interpreter, returns what Nock computes on the formula,
   and it returns only when Nock does. It does not prove that `pillPoke` returns, which is item 3.
3. `proofs/Total` proves that there is code: `pillPoke` returns on every `%full` ovum whose formula is a
   cell.
4. `proofs/Top` puts the three together. `Assembly.lean` derives the five parts of `Full` from eight
   premises about a model of the poke, and the other two files supply the premises.

Three more directories serve these four. `proofs/Model` holds the definitions of the model.
`proofs/Nock` holds the definitions of `core/` in forms that a proof can compute with. `proofs/generated`
holds the files that scripts write (the pill as named nouns, and the link theorems of single arms) and the
scripts themselves.

## 4. The final theorem, read from its one line

`Full.lean` holds three theorems, and the last one is the final theorem:

    theorem ska_full : Ska.Full :=
      full_of_pokeLink
        (pokeLinkAtRings_of_callee_links skaPokeLink compiledMonoLinkAtRings compiledNaryLinkAtRings
          optimizeLink fastBranchLink)

Its full name is `Formalization.ska_full`. The two theorems above it in the file, `full_of_pokeModel` and
`full_of_pokeLink`, are in the namespace `Formalization.Top`, and every link that the line names is in the
namespace `Formalization.Link`.

It reads from the inside out. Five links of the arms that `+poke` calls give the link of `+poke`
(4.1, 4.2). The link of `+poke` gives `Full` (4.3 to 4.5).

### 4.1 The five links

A link is a theorem of this form: the Nock of an arm of the pill, run on the nouns of typed arguments,
returns the noun of what the arm's model function returns. A statement of a link has a name that ends in
`Link`, and the theorem that proves it has the same name with a small first letter. For example the
statement `SkaPokeLink` (`proofs/Link/Poke/GateLink.lean`) is

    def _root_.Formalization.Link.SkaPokeLink : Prop :=
      ∀ (s : SX) (pend : Noun), JugOK pend → OkX s → InvP s → ∀ (sub f₁ f₂ : Noun) q,
        AP.skaPoke sub (C f₁ f₂) s.long s.jets s.hot = some q →
        nock (C skaFol (C (C (C (C (A 0) sub) (C f₁ f₂)) (C (longNoun s.long s.jets pend) (A 0))) ana)) skaFol =
          some (C (C q.1.toNoun q.2.2.2) (longNoun q.2.1 q.2.2.1
            (jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs q.2.2.2))))))

The prefix `_root_.Formalization.Link.` on the first line puts the name `SkaPokeLink` into the namespace
`Formalization.Link`, where all link statements of the final theorem are, although the file itself works in
the namespace `Formalization.Link.Gate`. The statement reads: take a state `s` of the model that has the invariant `InvP`. Suppose the model function of
`+ska-poke` (`AP.skaPoke`) returns `q` on the subject `sub` and the formula `[f₁ f₂]`. Then the gate of
`+ska-poke` in the pill, whose battery is the formula `skaFol`, run on the sample `[[&+sub fol] long-ska ~]`
in which `long-ska` is the noun of the state, returns the noun of `q`. The function `longNoun` is an
encoder, which is a Lean function that turns a typed value into its noun.

The five links are the five things that the Hoon of `+poke` calls.

| theorem | arm | file of the theorem | what it is proved from |
|---|---|---|---|
| `skaPokeLink` | `+ska-poke`, called on a `%full` | `proofs/Link/Analysis/SkaPokeLinkProved.lean` | the link of the analysis half (`+ska-callgraph`, `+prune-callgraph`), the link of `+register-fast`, and the link of the baking half `skaPokeBakingLink` (`+bake-graph`, `+tarjan`, the loop over `+eval-finalized`, `+ska-cole-update`) |
| `compiledMonoLinkAtRings` | `+compiled-mono` | `proofs/Link/Mono/CompiledLinksProved.lean` | the link of the trap of `+compile-unary` (`proofs/Link/Mono/Cut.lean`), which rests on the link of the gate of `+run` with `mono` set, and `compiledMonoLink_of_trap` (`proofs/Link/Compile/CompiledLinks.lean`) |
| `compiledNaryLinkAtRings` | `+compiled-nary` | the same file | the link of the body of `+compile-scc-in`, by an induction over the members of a strongly connected class of bells (`proofs/Link/Compile/CompiledLinks.lean`), which rests on the link of the gate of `+run` with `mono` not set |
| `optimizeLink` | `+optimize` | `proofs/Link/Poke/OptNock.lean`, with `OptimizeLink.lean` | the links of the five passes `+alias`, `+remove-dead-code`, `+remove-empty-middle`, `+trim-trace-hints`, `+switch-chains` (`proofs/Link/Optimizer`) |
| `fastBranchLink` | the `%fast` branch of `+poke` | `proofs/Link/Poke/FastBranchLink.lean` | the roll over `+register-fast`, `+uni-ju`, `+dif-ju`, `+ska-cole-restore` |

The two links of the gate of `+run` are the largest generated theorems of the tree. They are
`«s6/comp/$/run».link` and `«s6/comp/$/run@mono».link` of the table `RunTrap` under `proofs/generated/Link/`, and
`proofs/Link/Mono/RunParts.lean` and `MonoRun.lean` restate them in the form that the two compile links
need. The document of `proofs/Link` explains what a table is and how such a theorem is made.

The suffix `AtRings` marks a link that is asked only at states in which every value of `call.cole` is the
noun of a ring. A link of `+compiled-mono` at every state would be false: where `call.cole` holds a noun
that is no ring, the Nock copies that noun into the call op and the model writes the ring it reads from
it. Every state that the compiler reaches has rings there (4.3), so the weaker statement is enough.

### 4.2 From the five links to the link of `+poke`

`pokeLinkAtRings_of_callee_links` (`proofs/Link/State/PokeLinkAtRings.lean`) takes the five links and
concludes

    def _root_.Formalization.Link.PokeLinkAtRings : Prop :=
      ∀ (lib : Lib) (s : SX) (pend ovo : Noun) (hpend : JugOK pend) (hok : OkX s) (hI : InvP s) (hR : RingInv s),
        ∀ r, pokeArm s pend ovo = some r → ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C Gen.Entry.formula0 (C ovo (coreNoun corB2 corB6 corLib s pend))) Gen.Entry.formula0 =
            some (Tone.zero (C r.1.toNoun (coreNoun corB2 corB6 corLib r.2.1 r.2.2)))

It reads: `Gen.Entry.formula0` is the battery of the gate of `+poke` in the pill, and
`coreNoun corB2 corB6 corLib s pend` is the compiler's core with the state `s` in it. Where the model of
the poke (`pokeArm`, which is `pillPoke` after the model of `+validate-ovum`) returns `r` on the noun `ovo`,
`+mink` on that gate returns `[%0 [product core']]`, in which `core'` holds the new state. `minkR` is the
Lean function for `+mink` (`proofs/Sound/Interpreter/MinkExec.lean`), and a link stated with it holds
under any scry gate `gul` and any trace `tr`.

The link scripts do not handle the gate of `+poke`, so its Nock is walked by hand in
`proofs/Link/Poke/GateNock.lean`, in the order of the Hoon: `+validate-ovum`, the switch on the tag of the
ovum, then the `%full` branch (`+ska-poke`, the test of the jetted root, `+scc-of`, `+compiled-mono`,
`+optimize`), the `%dire` branch (`+scc-of`, `+compiled-mono` or `+compiled-nary`, `+optimize`) and the
`%fast` branch. Each callee enters this walk as a hypothesis, and `pokeLinkAtRings_of_callee_links` puts
the five links in. The links of the smaller callees (`+validate-ovum`, `+scc-of`, `get:by`) are put in one
step earlier, in `proofs/Link/Poke/GateLink.lean`.

### 4.3 From the link of `+poke` to a model of the poke on cores

`full_of_pokeLink` (`Full.lean`) has this statement and this proof:

    theorem full_of_pokeLink (hL : PokeLinkAtRings) : Ska.Full :=
      full_of_pokeModel
        ⟨CoreInvariant, HasCode, coreInvariant_start,
          direG_PR Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput returnedCallsReached,
          hpm_of_links_coreR hL
            (domP Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput pokeCrashes)⟩

The link of 4.2 speaks about a state `s` of the model. The statement in `core/` speaks about cores, which
are nouns. Three notions connect the two, and each is a Lean definition.

**The bridge.** A bridge is a reading of the compiler's core as a state of the model, with the way back.
Its type is (`proofs/Link/State/FrBridge.lean`)

    structure FrBridge (St : Type) (ok : St → Prop) where
      dec : Noun → Option St
      enc : Noun → Ovum → Prod TM → St → Noun
      dec_ok : ∀ cr st, dec cr = some st → ok st
      dec_enc : ∀ cr ov p st st', dec cr = some st → ok st' → dec (enc cr ov p st') = some st'

`dec` reads a state from a core. `enc cr ov p st'` is the core that a poke of the core `cr` with the ovum
`ov` leaves when the model returns the product `p` and the state `st'`. The way back takes the old core,
the ovum and the product because the pill's state has two slots that the model's state does not have
(`pend.jets` and `back.cole`), and the poke computes them from those three. The one bridge that the proof
uses is `bridge` of `proofs/Link/State/Bridge.lean`. With it, the model of the poke on cores is

    def pkFr (B : FrBridge St ok) (poke : St → Ovum → Option (Prod TM × St)) :
        Noun → Ovum → Option (Prod TM × Noun) :=
      fun cr ov => (B.dec cr).bind fun st => (poke st ov).map fun r => (r.1, B.enc cr ov r.1 r.2)

and the name `modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen` in the statements below is
`pkFr bridge pillPoke`. The four constants after `bridge` fix the model at what the pill does. For example
`pillFold` is `true` because the Hoon has `=/  fold=?  !@(off:bake-mode & |)` and `off:bake-mode` does not
exist.

**The core invariant.** The core invariant is the property of the compiler's core that every poke keeps
(`proofs/Link/State/ColeRingPoke.lean`):

    def CoreInvariant : Noun → Prop := InvFr bridge (fun st => (InvP st ∧ CacheBells st) ∧ RingInv st)

    def InvFr (B : FrBridge St ok) (Inv : St → Prop) : Noun → Prop :=
      fun cr => ∃ st, B.dec cr = some st ∧ Inv st

So a core has the invariant when the bridge reads it as a state with three properties. `InvP` is the
invariant under which `proofs/Sound` and `proofs/Total` prove their results. `CacheBells` says that every
bell that a cached straight calls is reached in the call graph from the bell of that straight. `RingInv`
says that every value of `call.cole` is a ring, which is what the links with `AtRings` ask for.
`coreInvariant_start` proves the invariant of the core that the pill builds, whose state is empty.

**Issued ova.** An issued ovum is one that the statement lets reach `+poke`
(`proofs/Nock/Hot.lean`, with `Outer` from `core/Statement.lean`):

    def Outer (ovo : Noun) : Prop :=
      (∃ s f, ovo = T3 full s f) ∨ (∃ reset p, ovo = T3 fast reset p)

    def Issued (ovo : Noun) : Prop :=
      Outer ovo ∨ ∃ b m, ovo = T3 dire b m

`%full` and `%fast` come from outside, as steps of `Reach`. `%full` and `%dire` come from the interpreter
while it runs code. A `%jets` ovum is not issued, and the model returns nothing on it.

With these three, the premise that `full_of_pokeModel` asks for is (`Assembly.lean`)

    def PokeModel : Prop :=
      ∃ (K : Noun → Prop) (P : Noun → Bell → Prop),
        K cor ∧ DireG pk K P ∧ ∀ cr, CorIn cr → K cr → PokeAt pk cr

    def PokeAt (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (cr : Noun) : Prop :=
      (∀ ov, Ska.Outer ov.toNoun → pokeN cr ov.toNoun = (pk cr ov).map fun r => C r.1.toNoun r.2) ∧
        ∀ b m r, pk cr (Ovum.dire b m) = some r → pokeN cr (Ovum.dire b m).toNoun = some (C r.1.toNoun r.2)

Here `cor` is the compiler's core inside the core of the pill, `pokeN cr ovo` is the Nock of `(poke ovo)` on
the core `cr`, and `CorIn cr` says that `cr` still holds the pill's code. `PokeAt` has two halves. On
`%full` and `%fast` the Nock and the model are equal as options, so where the model returns nothing the
Nock crashes. On `%dire` the link is one-way: where the model returns, the Nock returns the same, and
nothing is said where the model does not return.

The one-way half is enough because the interpreter sends a `%dire` only for a bell that some call op of
compiled code names, and the model does return there. The structure `DireG pk K P`
(`proofs/Link/Interpreter/DireG.lean`) states this as three laws about a predicate `P cr b`, "the bell `b`
is good at the core `cr`": a `%dire` poke at a good bell returns, the bells that returned code calls are
good, and good bells stay good. It also says that every issued poke keeps `K`.

The proof of `full_of_pokeLink` fills the five places of `PokeModel` in this order.

1. `K` is `CoreInvariant`.
2. `P` is `HasCode`: the bell has an entry in the code table of the state.
3. `K cor` is `coreInvariant_start`.
4. The laws `DireG` are `direG_PR`. Its three arguments are theorems of `proofs/Total`:
   `walkGivesOptimizerInput` and `walkGivesOptimizerInputMono` say that the code which `+run` emits has the
   input invariant of `+optimize`, and `returnedCallsReached` says that every bell called by returned code
   is reached in the call graph, which is how such a bell is known to have code.
5. `PokeAt` at every core with the invariant is `hpm_of_links_coreR hL …`. It applies the link of `+poke`
   where the model returns. Where the model returns nothing on a `%full` or a `%fast`, it uses
   `pokeCrashes` (`proofs/Link/State/FastCrash.lean`), which proves that the Nock of `+poke` crashes
   there too.

### 4.4 From a model of the poke to the eight premises

`full_of_pokeModel` (`Full.lean`) has this statement and this proof:

    theorem full_of_pokeModel (hpm : Assembly.PokeModel (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen)) :
        Ska.Full :=
      Assembly.full_of_premises
        (premises_of_pokeModel bridge pillArms pillSoftSpot bridge_hd0 hpm
          Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput)
        Assembly.cueLink

The theorem `premises_of_pokeModel` (`FromPokeModel.lean`) builds the record `Assembly.Premises`, and
`Assembly.full_of_premises` is the assembly. `bridge_hd0` says that the bridge reads the core that the pill
builds as the empty state. The record has eight fields, and `hpm` is the first. Section 5 lists all eight with the theorem
that proves each. The seven others are facts about the model alone, and no Nock of the pill's compiler
occurs in them, which is why `proofs/Sound` and `proofs/Total` could prove them without the pill.

The facts of `proofs/Sound` and `proofs/Total` are stated about states of the model. The premises are
stated about cores. The theorems `sound_fr`, `halting_fr`, `invKept_fr` and `invStart_fr` of
`proofs/Link/State/FrBridge.lean` carry each fact across the bridge.

### 4.5 The assembly

`Assembly.full_of_premises` is the last step:

    theorem full_of_premises (g : Premises lib pk InvC) (hq : CueLink) : Ska.Full :=
      ⟨loads cueRoot, cueCorrect_of cueRoot hq, meek_of g, mockEquivalence_of g, halts_of g⟩

It is stated for any library `lib`, any model `pk` of the poke on cores and any invariant `InvC`, and
`full_of_pokeModel` applies it at the three of the pill. Section 6 says how each of the five parts comes
out.

## 5. The eight premises

    structure Premises (lib : Lib) (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun))
        (InvC : Noun → Prop) : Prop where
      pokeModel : PokeModel pk
      contract : Contract lib pk InvC
      halting : Halting pk InvC
      invStart : InvStart InvC
      invKept : InvKept pk InvC
      libSlam : LibSlam lib
      libFormat : LibFormat lib
      mookFormat : MookFormat lib

`lib` is a record of four functions of hoon.hoon that the model of the interpreter takes as given: the
slam of a gate, `(soft tank)`, and two formatting functions of `+mook`. The one used is `libP`
(`proofs/Link/Library/LibPill.lean`), in which each function is defined as the Nock of the pill's own arm.

| field | what it says | proved by | directory |
|---|---|---|---|
| `pokeModel` | the Nock of the pill's `+poke` computes the model `pk`, at every core with an invariant that the pokes keep (4.3) | `full_of_pokeLink` from the five links | `proofs/Link` |
| `contract` | from a state with the invariant, whenever the model returns on a `%dire` or `%full` poke, its answer is code that satisfies the contract of its bell, and the new state has the invariant. The contract says that the code, run by the model of the interpreter, returns what Nock returns, and returns only then | `soundOptC` (`proofs/Sound/MainTheorem.lean`) | `proofs/Sound` |
| `halting` | from a state with the invariant, the model returns on every `%full` whose formula is a cell | `fullAnswersJ` (`proofs/Sound/Converse/BwdInvJ.lean`), from the termination proofs | `proofs/Total` |
| `invStart` | the invariant holds of the core that the pill builds | `invGL_emptyN`, `invQM_emptyN`, with `bridge_hd0` (the pill's core reads as the empty state) | `proofs/Sound`, `proofs/Link/State` |
| `invKept` | a `%fast` poke keeps the invariant | `fastKeepsGL`, `fastKeepsQM` | `proofs/Sound` |
| `libSlam` | the slam of `lib` is the slam of Nock | `libSlam_libP`, by definition of `libP` | `proofs/Link/Library` |
| `libFormat` | the formatting functions of `lib` are what the pill's `+mook` computes | `libFormat_libP` | `proofs/Link/Library` |
| `mookFormat` | the cord that `+eval-mook` prints for skipped frames is the one of `lib` | `mookFormat_libP` | `proofs/Link/Library` |

Beside the record, the assembly uses three facts about the pill itself. All three are theorems.

1. `cueRoot : cue pill = some root` says that the pill cues to the noun `root` of
   `proofs/generated/Pill`. The files under `proofs/generated/Pill/Cue/` prove it piece by piece, and the
   script `pill2cue.py` writes them.
2. `cueLink` (`proofs/Link/Hoon/CueLink.lean`) is the link of `+cue` of the pill's hoon.hoon to `cue` of
   `core/Cue.lean`.
3. `ovumMold` (`proofs/Link/Interpreter/OvumMold.lean`) says that the mold `ovum` of the pill accepts a
   `%full` only with a cell after the tag and a `%fast` only with a flag. With it `+poke` crashes on every
   noun that is no ovum, so every poke of `Reach` that returns is a poke that the model can follow.

## 6. Inside the assembly

`Assembly.lean` works in four steps.

1. The core of the pill. `fromPill_eq` shows that every `core₀` with `FromPill core₀` is the noun `core` of
   `proofs/generated/Pill`. It uses `cueRoot`, and it uses `life_eval`, in which Lean's kernel evaluates the
   lifecycle formula on the log of the pill (`core_evalFuel`). This is `Loads`. `CueCorrect` follows from
   it and `cueLink`.
2. The shape of a core. The core of the pill is `[ob [interp.battery cr]]`: an outer battery `ob`, then
   the core of the interpreter, then the compiler's core `cr`. The outer `+poke` at axis 23 calls the
   inner `+poke` of `cr` and puts the core that it returns back in. `poke_iff` proves this from the
   pill's Nock, so `Poke` of the statement becomes `pokeN` on `cr`.
3. Every reached core is followed by the model. `reach_model` shows by induction on `Reach` that every
   core that the pill's core can become is `[ob [interp.battery cr]]` with a `cr` that the model reaches
   from `cor` and that has the invariant `K` of `pokeModel`. At a poke step it uses `PokeAt` and the law
   that issued pokes keep `K`. At a step of `+eval-top` or `+eval-mook` it uses the links of the
   interpreter's arms, `top_iff`, `mook_iff` and `run_iff` of `proofs/Link/Interpreter/Connect.lean`,
   which say that `Top` and `Run` of the statement hold exactly when the model of the interpreter
   (`EvalTop`, `RunI`) says so.
4. The three statements at a reached core. On the model's side they are theorems of
   `proofs/Sound/Interpreter/Statements.lean`, each from `contract`, `halting`, `invStart` and `invKept`:
   `meek_reach` and `meek_conv_reach` are the two directions of `NockEquivalence`, `weak_reach` and
   `converse_reach` the two directions of `MockEquivalence`. The assembly moves each to the pill through
   `top_iff`, `run_iff` and `mock_iff`. For example `meek_of` takes `Nock s f p`, gets from `meek_reach`
   that the model of `+eval-top` returns `[%0 p]`, and gets from `top_iff` that the Nock of the pill's
   `+eval-top` returns it. `Halts` is `halts_of`: the model returns by `halting`, and the Nock returns the
   same by the equality half of `PokeAt`.

## 7. Where to look

| to read about | open |
|---|---|
| the statement | `core/Statement.lean` |
| the final theorem and its one line | `proofs/Top/Full.lean` |
| the eight premises and how the five parts follow | `proofs/Top/Assembly.lean` |
| the model of the poke, its constants, and how seven premises come from it | `proofs/Top/FromPokeModel.lean` |
| the link of `+poke` and its five callees | `proofs/Link/State/PokeLinkAtRings.lean`, `proofs/Link/Poke/` |
| how a link of one arm is stated and proved | the document of `proofs/Link` |
| the model of the compiler and of the interpreter | `proofs/Model`, and its document |
| why compiled code agrees with Nock | `proofs/Sound`, and its document |
| why the compiler always returns | `proofs/Total`, and its document |
| the pill as Lean nouns, the link theorems of single arms, the scripts | `proofs/generated`, and the documents beside the tools |

## 8. What was checked and what was not

1. Every line of every indented quote of this document was searched for, exactly as it is written, in
   the Lean files of `core/` and `proofs/`. All 68 lines were found, so the quotes are the text of the
   sources.
2. Every path named in this document exists, and every name in backquotes was looked up in the tree.
3. The sentence of section 1 about the axioms repeats what `#print axioms Formalization.ska_full` at
   the end of `Full.lean` prints in a build.
4. Not checked in this pass: the accounts of how each directory proves its part (the last column of the
   table of section 4.1, and sections 5 and 6) were written from the statements and from the heads of
   the files. They were not compared with the proofs again. The documents of the directories say for
   themselves what was read there.

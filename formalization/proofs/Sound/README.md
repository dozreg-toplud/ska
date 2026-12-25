# Sound: what the compiler answers a poke with computes what Nock computes

Directory: `proofs/Sound/` with six subdirectories and the file `MainTheorem.lean`, 688 Lean files. All
paths below are relative to `formalization/`. The Hoon is `desk/lib/nock-compilation.hoon` as it stands
in the same tree as this document (10,600 lines), and "line N" means a line of that file. The line
numbers were moved by a script when the file last changed.

This document is a proof sketch of the directory as a whole. The summary is enough for a first reading.
The numbered sections are a reference, one for each subdirectory. `proofs/Sound/Run` has a sketch of its
own (`proofs/Sound/Run/README.md`).

## Summary

**What is proved.** The interpreter at the end of the Hoon file ("Formal definition of the
interpreter", `+eval-top` and below) asks the compiler for code by pokes: `[%full sub fol]` for a
subject and a formula, `[%dire b mono]` for the bell of a call op. This directory proves that the code
in every such answer does what `+mink` does on the formula. The statement is about the answers that
exist, so it starts from a poke that returned. That a `%full` poke on a formula that is a cell returns is
proved in `proofs/Total`. The statement has two directions. Forward:
where `+mink` returns a tone on the formula, the code returns a tone that stands for it. Backward: where
the code returns a tone, `+mink` returns a tone that it stands for. "Stands for" is equality for a
product and for a blocked scry. For a crash it compares the traces frame by frame and lets a `%mean`
frame differ as a noun when both sides render to the same tank.

**The main theorem** (`proofs/Sound/MainTheorem.lean`):

    theorem soundOptC (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
        {fold frozen : Bool} (hrf : env.registerFast = registerFastN)
        (hW : WalkPre) (hWN : WalkPreN) :
        Sound libT (pokeSF (armsI A0 env fold frozen) (optArm passesH))
          (fun st => InvGL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st ∧
            StaticX st)

In words: `pokeSF (armsI ..) (optArm passesH)` is the model function of `+poke`, the Lean function written
after the Hoon of the arm, with `+optimize` as its last step. `Sound lib poke Inv` (section 2.6) says
three things of a poke from a state where `Inv` holds: the state after the poke has `Inv` again, the code
that answers a `%dire` satisfies the contract of its bell, and the code that answers a `%full` satisfies
the contract on that subject and formula. `InvGL .. ∧ StaticX` is the invariant of the compiler's state
that the proof carries from poke to poke (sections 6.6 and 8.3). The two premises `hW` and `hWN` are the
facts about the shape of the code of `+run`. They are theorems of `proofs/Sound/Run` and `proofs/Total`
(`walkPre_of_rest`, `walkPreN_of_rest`), so at the final theorem nothing is left of them. `hrf` says
which model of `+register-fast` the poke uses, and the final theorem takes the poke at that model.

**How the directory is cut.** The route from Nock to the answer of a poke has five steps, and each
subdirectory proves one.

| step | from | to | subdirectory |
|---|---|---|---|
| 1 | `+mink` on the formula of a bell | the nomm in `code.long-ska`, run by the reference run | `Analysis` |
| 2 | the nomm | the blocks that `+run` emits, as open code | `Run` |
| 3 | the open code | the straight in `nary.cache` or `mono.cache`, forward | `Compile` |
| 3' | the same, backward | | `Converse` |
| 4 | the straight in the cache | the straight after `+optimize` | `Optimizer` |
| 5 | the contract of every answer | the interpreter agrees with `+mink` and `+mock` | `Interpreter` |

**Where to start reading.** `proofs/Sound/Interpreter/Contract.lean` is the statement that everything
else serves, and section 2 below reads it. Then `Interpreter/Theorems.lean` and `Statements.lean` (about
700 lines together) show what the contract is used for. After that the sketch of `Sound/Run`.

## 1. Words used in every section

Each word is a Lean definition. Words that the sketch of `Sound/Run` explains (open code, reference
run, request, form) are not repeated here.

1. **Fuel.** Lean accepts only functions that it can see terminate. A function that runs Nock therefore
   counts its steps down from a given number and returns `none` at zero. `minkF lib gul n t s f`
   (`proofs/Model/Ska/Mink.lean`) is `+mink` on `[s f]` with the scry gate `gul`, from the trace `t`,
   with `n` levels of recursion. `Mink lib gul t s f r` says that some fuel gives the tone `r`.
2. **The library `lib`.** A record of the four things that the models take from `hoon.hoon` without
   modelling them (`Lib`, `proofs/Model/Ska/Mink.lean`): the slam of a gate, `(soft tank)`,
   `+rend:mook`, and the text of the skipped-frames message. The theorems hold for every such record.
   `libT` is the name of the record that a file fixes for all its theorems, and the assembly takes them
   at the record read off the pill (`libP`, `proofs/Top/FromPokeModel.lean`).
3. **The oracle.** The executor of compiled code does not compile. It takes a pair of functions `O`:
   `O.call st b mono vals trace gul` answers a call op (`%cal`, `%csl`, `%jmp` and the others) of the
   bell `b`, and `O.nok st u f gul` answers a `%nok` on `[u f]`. Both return a tone and a new state `st`
   of the compiler. For example the tail call `[%jmp g ~[0]]` asks `O.call st g false [x] ..` where
   register 0 holds `x`.
4. **The executor.** `execEntry lib O st c vals trace gul` (`Interpreter/Interp.lean`) is `+eval-blob`
   on block 0 of the straight `c`, with the values `vals` in the registers `0`, `1` and so on.
5. **The needs.** `N : Bell → Bool → Option NeedOrd` gives the need of the code by arguments (`false`)
   and by subject (`true`) of a bell. `needOf poke st` is the needs that the poke answers with at the
   state `st`: the need of the straight in the answer to `[%dire b mono]`.
6. **`Fits sock x`** (`proofs/Model/Ska/Contract.lean`): the noun `x` has the data of the sock where its
   cape is set. `split need x` takes `x` apart by a need and returns the list of the parts in the order
   of the registers, or `none` when `x` lacks a part. For example the need
   `[[%none ~] [%this 0v5] [%none ~]]` splits `[1 2 3]` into the one value 2.

## 2. The contract (`Interpreter/Contract.lean`)

### 2.1 Frames and tones that stand for each other

`FrameRel lib N fi fm` says that the frame `fi` of a trace of compiled code stands for the frame `fm`
of a trace of `+mink`. It has four cases.

1. `same`: a frame of a dynamic hint or of a failed scry is the same noun on both sides.
2. `meac`: compiled code pushed a constant (`%hcp`, tag `%meac`) where `+mink` pushed `[%mean trap]`. The
   constant is what `+mack` gives on the trap.
3. `meaf`: compiled code pushed the bell of the trap's arm with its argument values (`%hmp`, tag
   `%meaf`). The values are the split of a trap that `+mack` cannot tell from the trap of `+mink`.
4. `mear`: both sides pushed `[%mean ..]`, and the trap of the code was rebuilt by `+soft-cons` (the case
   `%mean` of `+soft-emit`, line 5647). The two traps give the same under `+mack`.

`ToneRel lib N ti tm` is equality for `[%0 p]` and `[%1 p]`, and for `[%2 ..]` it is `FrameRel` frame by
frame. This is the exact form of "up to the content of mean frames" in the sketch of `Sound/Run`: there
the frames are only kept in step, here the two contents are tied to each other through `+mack`.

### 2.2 The forward half

    def ContractFwdAt (lib : Lib) (N : Needs) (k : Nat) (s f : Noun) (args : List Noun) (c : Straight Map) :
        Prop :=
      ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (n : Nat) (gul : Noun)
        (ti tm : Trace) (r : Tone),
        (∀ st, Inv st → N ≤ ν st) → OracleSteps Inv ν O → OracleFwdAt lib Inv ν O n k →
        minkF lib gul n tm s f = some r →
        ∀ st, Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
        ∃ ton st', execEntry lib O st c args ti gul = some (ton, st') ∧ ToneRel lib (ν st') ton r

Read aloud: the code `c`, entered with the values `args`, was compiled against the needs `N`. Take any
oracle that answers every call as `+mink` does when `+mink` runs that call with less than `n` fuel
(`OracleFwdAt .. n k`). If `+mink` returns `r` on `[s f]` with `n` fuel, then the code returns a tone
that stands for `r`.

The bound by fuel is what makes the statement usable for recursion. The interpreter is itself the
oracle, and it is right about a call because the callee's code satisfies this same statement at a
smaller fuel (section 3).

### 2.3 The slack `k`

`OracleFwdAt lib Inv ν O n k` asks the oracle to be right on calls by arguments below `n` fuel, and on
calls by subject and indirect calls below `n + k`. The slack `k` is 0 for code by subject and 1 for code
by arguments (`slackOf`).

The reason for the 1 is `+coerce-soft`. A straight by arguments whose need was pessimized tries to take
the subject apart, and on a subject that fails a try it conses the subject back and calls its own bell
by subject. No Nock step lies between the entry and that call, so `+mink` runs the callee with the fuel
of the whole run, not with less. The oracle must therefore be right one step further for calls by
subject.

A formula under `%bare` needs no slack of its own. The scan turns `[11 %bare q]` into the indirect call
of `q`, the formula under the hint (`fol-loop`: `fol-loop(fol [%2 [%0 1] 1 q.fol], bare-call &)`), and
`+mink` runs `q` one fuel below the hinted formula. So the code asks the oracle below the fuel of the
run, as every other indirect call does, and `+eval-top` has no case for `%bare`. For example, take the
bell `[less [11 %bare [4 0 1]]]` entered by subject on `5`. `+mink` returns `6` with the fuel 3 (the
hint at 3, `[4 0 1]` at 2, `[0 1]` at 1), and the code asks the oracle for `[4 0 1]` on `5`, a call
that `+mink` runs with the fuel 2.

### 2.4 The backward half

    def ContractBwd (lib : Lib) (N : Needs) (s f : Noun) (args : List Noun) (c : Straight Map) :
        Prop :=
      ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ) (gul : Noun) (ti tm : Trace),
        (∀ st, Inv st → N ≤ ν st) → OracleSteps Inv ν O → OracleBwd lib Inv ν O →
        ∀ st ton st', Inv st → Forall2 (FrameRel lib (ν st)) ti tm →
        execEntry lib O st c args ti gul = some (ton, st') →
        ∃ r, Mink lib gul tm s f r ∧ ToneRel lib (ν st') ton r

Read aloud: take any oracle whose every answer is an answer of `+mink` (`OracleBwd`). If the code
returns `ton`, then `+mink` returns on `[s f]`, with a tone that `ton` stands for. There is no fuel
here. The induction for this half is on the depth of calls of the interpreter (section 3).

### 2.5 The contract of a bell

    def SlackContract (lib : Lib) (N : Needs) (k : Nat) (b : Bell) (mono : Bool) (c : Straight Map) :
        Prop :=
      ∀ s, Fits b.less s → ∀ args, (if mono then some [s] else split c.need s) = some args →
        ContractFwdAt lib N k s b.fol args c ∧ ContractBwd lib N s b.fol args c

`BellContractAt lib N b mono c` is `SlackContract` at the slack of section 2.3. Read aloud: on every
subject that fits the sock of the bell, the code entered with the whole subject (by subject) or with the
split of the subject by its own need (by arguments) satisfies both halves for the bell's formula.

### 2.6 `Sound`

    structure Sound (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (InvC : σ → Prop) :
        Prop extends PokeSteps poke InvC where
      dire_code : ∀ st b m p st', InvC st → poke st (Ovum.dire b m) = some (p, st') →
        ∃ b' c new, p = Prod.ir b' c new ∧ BellContractAt lib (needOf poke st') b m c
      full_code : ∀ st s f p st', InvC st → poke st (Ovum.full s f) = some (p, st') →
        ∃ b c new, p = Prod.ir b c new ∧ c.nargs = 1 ∧ c.need = NeedOrd.this ∧
          ContractFwd lib (needOf poke st') s f [s] c ∧ ContractBwd lib (needOf poke st') s f [s] c

`PokeSteps` says that a `%dire` and a `%full` poke keep `InvC` and that the needs only grow:
`needOf poke st ≤ needOf poke st'`. That is the comment of line 10174 as a statement ("what is compiled
holds"). It matters because a straight in the cache was compiled against the needs of its callees, and a
later poke must not answer a `%dire` for one of those callees with another need.

`FullAnswers poke InvC` is the one statement about termination that this directory reads: a `%full`
poke on a formula that is a cell returns. It is proved in `proofs/Total`.

## 3. `Interpreter`: from the contract to `+eval-top` (14 files)

`interp lib poke k` (`Interp.lean`) is the interpreter as an oracle with `k` levels of calls. At level
0 it answers nothing. At level `k + 1` it answers a call op by a `%dire` poke and a run of the answer
under the oracle of level `k` (`callBody`), and a `%nok` by `+eval-top` under the oracle of level `k`
(`topBody`). `EvalTop lib poke st s f gul ton st'` says that some level returns `ton`.

The two theorems that close the recursion (`Theorems.lean`):

    theorem interp_fwd_at (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {InvC : σ → Prop}
        (hS : Sound lib poke InvC) (hF : FullAnswers poke InvC) :
        ∀ L, OracleFwdAt lib InvC (needOf poke) (interp lib poke L) (L / 2) (L % 2)

    theorem interp_bwd (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {InvC : σ → Prop}
        (hS : Sound lib poke InvC) :
        ∀ k, OracleBwd lib InvC (needOf poke) (interp lib poke k)

Read aloud: given `Sound`, the interpreter with `L` levels is an oracle of the kind the forward half
asks for, right below `L / 2` fuel. And the interpreter at every level is an oracle of the kind the
backward half asks for. Both are inductions on the level. The step of the first one is: a call at fuel
`j` is answered by a poke, the code of the answer satisfies the forward half, and that half needs an
oracle right below `j`, which the level below is. Two levels go for one unit of fuel because of the
slack of section 2.3. The step for a `%nok` has two cases. An atom formula crashes on both sides. Any
other formula is answered by a `%full` poke, which returns by `FullAnswers`, and the code of the answer
satisfies the forward half.

From these two, `Statements.lean` proves the model forms of the four clauses of `Ska.Full`:

    theorem meek .. (hS : Sound lib poke InvC) (hF : FullAnswers poke InvC) {st : σ} {s f p gul : Noun}
        (hI : InvC st) (h : Eval s f p) :
        ∃ st', EvalTop lib poke st s f gul (Tone.zero p) st'

    theorem meek_conv .. (hS : Sound lib poke InvC) {st st' : σ} {s f p : Noun}
        (hI : InvC st) (h : EvalTop lib poke st s f (A 0) (Tone.zero p) st') : Eval s f p

`meek` reads: if Nock computes `p` from `s` and `f` (`Eval`, the relation of `core/`), `+eval-top`
returns `[%0 p]` from every state with the invariant. `meek_conv` is the other direction at the scry
gate `~`. `weak` and `converse` are the same pair for `+mock` against `+eval-top` followed by
`+eval-mook`, and they also follow the render of each frame (`evalRend_fwd`, `evalRend_bwd`). The four
theorems `meek_reach`, `meek_conv_reach`, `weak_reach`, `converse_reach` state them at every state that
the compiler reaches by pokes from a start state with the invariant (`ReachI`, `reach_inv`). The
assembly (`proofs/Top`) takes these four and moves them from the models to the pill.

Other files: `Steps.lean` (the executor changes the state only through the oracle), `InterpMono.lean`
(more levels answer the same), `MinkExec.lean`, `MinkFuel.lean`, `MinkTrace.lean`, `MinkCrash.lean`
(facts about `+mink` with its fuel and its trace), `ToneSame.lean` (two tones of `+mink` that render
alike), `Types.lean` (the types of the IR with their noun layouts).

## 4. `Analysis`: the nomm stands for the formula (101 files)

### 4.1 The statement

`Annot lib code P f n` (`proofs/Model/Ska/NommSem.lean`) says that the nomm `n` is a right annotation of
the formula `f` on the set `P` of subjects. It is an inductive predicate with one case for each shape
that `fol-loop` produces, and each case states the side condition that the analysis must have checked.
For example the case of a direct call `[%2 p q ~ bl key a]` asks that on every subject of `P` the product
of the subject formula fits `bl`'s sock and the product of the formula formula is `bl`'s formula. It asks
one thing more, about the sock `a` that `+know` writes into the info of the call: the product of the
subject formula fits `a` in the strict reading, `FitsStrict`. The strict reading takes every cell of the
cape as a claim, also `[| |]`. For example the atom `7` fits the sock `[[| |] 0 0]` under `Fits`, and it
does not under `FitsStrict`. The soft test of the call reads `a` in this way (`+cell-sound`). The
case of an inlined call asks that the dropped formula formula returns the inlined formula on every
subject of `P`.

`CodeOK lib code` (`Analysis/NommSem.lean`) is the invariant of `code.long-ska`:

    def CodeOK (lib : Lib) (code : Bell → Option Nomm) : Prop :=
      ∀ bl nb, code bl = some nb → Annot lib code (Fits bl.less) bl.fol nb

Read aloud: the nomm of every bell of the table is a right annotation of the bell's formula on the
subjects that fit the bell's sock.

The theorem that the rest of `Sound` uses (`Analysis/NommAgree.lean`):

    theorem nomm_agree (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code)
        {P : Noun → Prop} {f : Noun} {nm : Nomm} (hA : Annot lib code P f nm) {x : Noun} (hP : P x)
        (t : Trace) (r : Tone) :
        Mink lib gul t x f r ↔ ∃ m, nommF lib gul code m t x nm = some r

Read aloud: under `CodeOK`, on a subject of `P`, `+mink` returns `r` on the formula exactly when the
reference run of the nomm returns `r`. The tones are equal here, mean frames included, because the
reference run pushes the trap as `+mink` does.

### 4.2 Where `CodeOK` of the real table is proved

The directory models `+ska-poke` arm by arm (`Analysis.lean`, `PokeAna.lean`, `PokeBake.lean`) and
proves that one `+ska-poke` keeps an invariant of `long-ska`. The invariant is the structure `InvB`
(`PokeBake.lean`), and `CodeOK` of the code table is one of its fields (`codeOK`). Two theorems end the
proof:

1. `skaPoke_sound` (`PokeConv.lean`) is about the analysis before baking. For every datum that the poke
   made, on every subject that fits the bell, `+mink` returns `r` on the bell's formula exactly when the
   reference run of the datum's nomm returns `r`.
2. `skaPokeB_sound` (`PokeBake.lean`) adds `+bake-graph` and the new entries of the code table. It says
   that a `+ska-poke` whose root sock is well formed, normal and not `%void` keeps `InvB`, and that the
   root bell that it returns has an entry in the table.

Both are stated for a poke that returns. That the poke returns is section 4.3.

The parts under these two theorems, by file:

1. `fol-loop` is sound given a table of callees: `FolLoop.lean`, `FolLoopSound.lean`,
   `FolLoopRel.lean`, `FolLoopProd.lean`.
2. The fixed point over the call graph: when `+analyze` has converged, the table is right relative to
   its own call sites (`CallGraph.lean`, `Converge.lean`, `ConvInv.lean`, `ConvArms.lean`,
   `ConvPass.lean`, `ConvAna.lean`, `PokeConv.lean`).
3. Baking: `+know` evaluates a nomm on socks under a bake and is sound (`Know.lean`, and `knowGo_sound`
   of `KnowSound.lean`). It also writes the sock that it has of a callee's subject into the info of each
   direct call, and that sock holds in the strict reading on every subject that fits the bake strictly
   (`Strict.lean`, `StrictFacts.lean`). The loop of `+bake-graph` keeps its invariant (`Bake.lean`,
   `bakeLoop_inv` and `bakeLoop_sound` of `BakeGraph.lean`, `BakeImp.lean`).
4. The meaning of the sock and cape operations (`Sock.lean`, `SockFacts.lean`, `CapeFacts.lean`,
   `SockNorm.lean`, `Pi.lean`, `Prov.lean`, `ProvFacts.lean`).
5. `+tarjan` and `+scc-of` (`Tarjan*.lean`, with `tarjanM_spec` of `TarjanSound.lean`).

`proofs/Sound/Compile` adds one fact to `CodeOK` that the analysis side does not state (the files
`FinAnnotS.lean` and `FinQRet*.lean`). `AnnotS` is `Annot` with one more clause at a direct call
`[%2 p q ~ bl key a]` whose formula part `q` passes `+safe-fol-fol`: the formula part returns on every
subject of the call, under every scry gate. This is what lets the code of a direct call not run `q`, and
what lets `+inlined` drop it. In Lean `AnnotS` is `AnnotWith (RetS lib)`: `AnnotWith R`
(`Analysis/AnnotWith.lean`) is `Annot` with a fact `R` at every direct call, and `RetS` is the fact just
described. `CodeOKS` is `CodeOK` with `AnnotS`. The invariant `InvK`
(`FinQRetInv.lean`) is `InvB` with `CodeOKS`, the empty state has it (`invK_empty`), and one `+ska-poke`
keeps it (`invK_skaPokeB`). The pokes carry it as a part of their invariant (`invK_scanArmX` of
`FinQRetTab.lean`, `pokeKeepsM` of `FinInvC.lean`, section 6.6).

One condition there would surprise the author of the Hoon: `invK_skaPokeB` holds only for
`+safe-fol-fol` with the case `[%0 @]  !=(0 p.nomm)`. Without that case a formula part that the bake
folds into the crash `[%0 0]` could be dropped. The header of `FinQRetInv.lean` gives the formula
`[2 [[1 1] [0 3]] [1 g]]` with `g = [2 [0 1] 6 [0 2] [1 0 3] 0 0]`, on which the compiled code of the
earlier Hoon returns 7 where `+mink` crashes.

### 4.3 The analysis ends

About a third of the directory proves that `+ska-poke` returns: the files `Pass*.lean` (the pass loop of
`+analyze` ends, with a measure on the stack and the graph), `FolHalts.lean`, `RunNest.lean`,
`HeBound.lean`, `HeTurn.lean`, `KruskalBT.lean` (Kruskal's tree theorem for binary trees, used to bound
the identities that can appear), `BakeHalt.lean`, `BakeHaltNorm.lean`, `BakeTotal.lean`,
`BakeFinal.lean`, `AnaEnds.lean`, `PokeHalt.lean`. Their results are read by `proofs/Total`
(`ScanArmRet.lean` and `Glue.lean` there). The file `AnaEnds.lean` states the argument in prose at its
head, loop by loop. For example the loop of `resolve` ends because each `%he` turn replaces the subject
sock by `+msg-sock` of it, and the size of the cape plus the number of its `&` leaves goes down
(`msgSock_he_lt`, `HeTurn.lean`).

## 5. `Run`: the code of `+run` (271 files)

See `proofs/Sound/Run/README.md`. What the rest of this directory takes from it:

1. `cls_lawRUNSP_doneA` and `all_lawRUN_H_doneA`: the open code that `+run` returns for the body of a
   function, started with its need met for a subject, gives the tone of the reference run of the nomm,
   up to the content of mean frames. These are the general versions, in which the calls of the
   reference run are answered by a given table of answers (section 7.7 of the Run sketch). Both
   directions of the contract use them: the forward one at the answers of `+mink` with a cap on its fuel
   (section 6.5), the backward one at the totalized answers of section 7.2 and at the answers of the
   reference run itself.
2. `cls_lawRUNSP_done` and `all_lawRUN_H_done`, the same at the reference run as it is. Only the backward
   direction uses them, for the step after it has shown that the reference run returns.
3. `soft_done_rec`: `+soft-done` does not change that.
4. The facts about the shape of the code, for `Optimizer` and for `proofs/Total`.

## 6. `Compile`: from `+run` to the straight in the cache, forward (135 files)

### 6.1 The statement about one straight

`+run` is the first step of `member` in `+compile-scc-in`. After it come `+collapse-shape`,
`+bake-need`, `+coerce-lazy`, `+soft-done`, the `%imm` ops that load the baked registers,
`+coerce-soft` when the shape was pessimized, and `+to-straight` with `+chase`. And the code table is
run by another function than the open code: by `execEntry`, the executor of the contract. So the law of
`+run` has to be carried through these arms to a statement about `execEntry`. That statement is called
(FIN) in the files. The form that both directions of the contract use is the one over answers
(`proofs/Sound/Converse/BwdFinA.lean`):

    def FinAtA (ans : CallAns) (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
        (gul : Noun := A 0) : Prop :=
      ∀ (subj : Noun) (vals : List Noun), SkaModel.Fits b.less subj → split str.need subj = some vals →
        IsFall env.need b str subj vals ∨
        ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (fuel : Nat),
          traceG trace → OracleAtA O ans gul code env fuel 0 → Fits (gul := gul) code nm subj →
          (nommA libT gul ans fuel trace subj nm).isSome = true →
          blur ((execEntry libT O st str vals trace gul).map (·.1)) = blur (nommA libT gul ans fuel trace subj nm)

Read aloud: `str` is the straight of the bell `b`, compiled from the nomm `nm`, and `ans` is a table of
answers for the calls of the reference run (`nommA` is the reference run that takes the outcome of
every call from `ans`). On a subject that fits the bell and splits by the need of the straight, one of
two things holds. Either the straight *falls* (`IsFall`, `Fin.lean`): the need of the bell in the table
is the need of the straight, and on this subject the straight does nothing but cons a subject back and
call the bell by subject, which is the cold path of `+coerce-soft`. Or, for every oracle that answers
as `ans` does below the fuel (`OracleAtA`), the straight entered on the split gives the tone of the
reference run over `ans`, up to the content of mean frames. The premise `traceG trace` restricts the
law to the traces of the instance of "up to the content of mean frames" that is in use (section 3.7 of
the Run sketch). At the plain instance it is no restriction.

`FinMonoAtA` in the same file is the same for the code by subject of `+compile-unary`, with no fall and
no split. The two theorems are `finAtA_of_member` and `finMonoAtA`. Their premises are `CodeOK`, `EnvOK`
and `SureRead` of the environment of the compile, `Cls` of the nomm, and the equation that says that the
model function of `member` (`memberDone`) or of `+compile-unary` (`unaryDone`) returned this straight.

`FinAt`, `FinMonoAt` (`Fin.lean`, `FinMono.lean`) and `FinAtW` (`FinInlineW.lean`) are the same
statements at the reference run as it is (`nommF` in place of `nommA`). Only the backward direction
uses them (section 7.2).

### 6.2 The laws of the arms between `+run` and the straight

Each arm has a law of the kind "the code after the arm, run in this way, does what the code before the
arm does, run in that way". `Fin.lean` states `BakeLaw`, `SoftLaw` and `StraightLaw`, and `FinOpen.lean`
states the law of `+coerce-lazy` (`CoerceLaw1`). The record `MemberSteps` (`FinCompose.lean`) holds the
intermediate results of one run of `member`, one field for each arm in the order of the Hoon: `run`,
`col`, `bake`, `coerce`, `done`, `imm`, `fin`. The theorem that joins the laws along this record is
`law_tail1` (`proofs/Sound/Converse/BwdFinA.lean`). Its proof uses four facts in turn: `BakeLaw` moves
the baked registers, `CoerceLaw1` crosses `+coerce-lazy` and `+soft-done`, `run_closed` says that open
code with no request left runs as the executor of blocks runs it, and the law of `+run`
(`runS_done_enterA`) gives the reference run. The theorem above it, `law_of_leaves1`, adds
`straight_law` for `+to-straight` and `bake_law` for the premise `BakeLaw`. The theorems
`law_of_sim`, `law_of_pre`, `law_of_walk`, `law_of_s1`, `law_of_cls` above it pay the premises of these
laws one after another from the facts about the shape of the code, and each has a second form
(`.._pes`) for a pessimized shape, where the fall of section 6.1 appears.

| arm | law | files |
|---|---|---|
| `+coerce-lazy` | the open code under the requests of the need, as the code after it from registers that hold the parts by `ned-final` | `FinCoSim.lean`, `FinCoWalk.lean`, `FinCoBlock.lean`, `FinCoSoft.lean`, `FinGate.lean`, `FinSure.lean`, `FinPre.lean`, `FinKeep.lean`, `FinTries.lean` |
| `+bake-need` and the `%imm` loads | a baked register holds the data of the sock | `FinBake.lean`, `FinOk4.lean` |
| `+coerce-soft` | the pessimized straight on a subject that passes the tries, and the fall on one that does not | `FinSoftW.lean`, `FinSoft.lean`, `FinFallRead.lean` |
| `+to-straight`, `+chase` | the straight as one renaming of the registers of the blocks | `FinStraight.lean`, `FinFold.lean`, `FinInput.lean`, `FinRen.lean`, `FinHop.lean` |

`FinExec.lean` and `run_closed` of `FinCompose.lean` tie the two executors: the run of open code of
`Sound/Run` with no request left is the run of the blocks by `execEntry`.

### 6.3 What the case `%2` reads is right: `EnvOK`

The law of `+run` assumes `EnvOK` (section 5.1 of the Run sketch): `+callee-need`, `+callee-sure`, the
flag `pure`, `+sound` and the soft test of a direct call (`+cell-sound` on the sock that `+know` wrote
into the info of the call) mean what `+run` takes them to mean. These are proved here for the
environment that `+compile-scc-in` hands to a compile. `envOK_envOf` (`FinEnvSure.lean`) builds the
eight fields of `EnvOK` from the fact about `pure`, the fact about the sure needs (`SureRead`), and
facts that are read off the tables (no need and no sure need of the table has a `%lax`, and no bell
with a need has the sock `%void`). `st_env` (`FinEnvRead.lean`) gives these inputs at a state of
the compiler with the invariant.

1. `pure`: a callee with the flag set gives a product where it returns on a subject that fits its bell.
   It neither crashes nor blocks (`FinEnvPure.lean`, `FinPureStatic.lean`, `FinPureFuel.lean`, and for
   the tables of the pokes `FinQRetPure.lean`).
2. `sure`: the sure need that `+run-shape` computes is right. A subject that is an atom where the
   callee's sure need has a cell crashes the callee (`FinShapeLaw.lean`, `FinShapeSem.lean`,
   `FinShapeRun.lean`, `FinEnvRead.lean`).
3. The need that a compile read for a callee is the need in the final table. This is not immediate
   inside a recursive SCC, because the sweeps of `+compile-scc-in` compute needs with `+run-shape` and
   the final pass emits code with `+run`. The files `FinShape*.lean` prove that where the final compile
   returns, the sweep compile returns too and its `laze` is the shape of the lazy need of the final
   compile (the theorem is called (SHAPE-SIM), `simAt` of `FinShapeSim.lean`, by a walk of `+run-shape`
   and `+run` side by side in `FinShapeWalk.lean`). From it the final pass finds the needs of the last
   sweep (`FinShapeFix.lean`, `FinShapeTab.lean`).

One more fact of this kind is not a field of `EnvOK`: the constant of `+mean-konst` is the product of
the trap's arm (`FinMeanKonst.lean`). It travels in the record of an entry (the conjunct `KonstL` of
`NaryOKBL` and `MonoOKBL`, `proofs/Sound/Converse/BwdLiftTop.lean`) and pays the premise `MeanFrames`
of the law of `+run`.

### 6.4 The reference run does not see what `+soft-cons` changes

On the cold path `+soft-cons` rebuilds the subject of the callee from the arguments and from the data
of the bell's sock. The rebuilt subject is not the original one: the parts that the callee's need does
not have are filled from the sock (`Reb nd sock x y` of `proofs/Sound/Run/OracleAt.lean` says that `y`
is `x` rebuilt for the need `nd`). So the proof needs this fact, called (NEED-DET): on a subject that
fits a bell and on the subject rebuilt from it for the need of the bell, `+mink` on the bell's formula
ends at the same fuel, and the two tones render alike (`ToneSame`: equal, except that the trap of a
`%mean` frame may differ as a noun when `+mack` gives the same on both).

It holds on real code because the need of a bell covers every part of the subject that the bell's code
reads, and the rest is known from the sock. The end theorems are `needDetMJ` and `bellMJ` of
`FinNeedDetMJ.lean`, with no premise. `bellMJ` is the form for two subjects: two subjects that fit a
bell and agree at its need give tones of `+mink` that render alike, at the same fuel and at every scry
gate. The proof (`FinDet*.lean`) has three parts. `FinDetLaw.lean` and `FinDetTree.lean` take a *tree*
of one run of `+run-shape`, which records what the run asked of the subject at each node of the nomm,
and prove that two subjects which agree at the `laze` of the tree give the same outcome of the
reference run. `FinDetWalk.lean` proves that every run of `+run-shape` that returns has such a tree
(`runShape_walk`). `FinDetCover.lean`, `FinDetTab.lean` and `FinDetDrv.lean` prove that two subjects
which agree at the need of the straight agree at that `laze`, for every entry that
`+compile-scc-in` makes. `FinDetMink.lean` then moves the statement from the reference run of the nomm
to `+mink` on the formula.

### 6.5 From the law of one straight to the forward half of the contract

The law of section 6.1 is about one straight under an oracle that answers as a table of answers does.
The forward half of the contract (section 2.2) is about the same straight under any oracle that is
right below a fuel `n`, and it starts from a run of `+mink` with `n` fuel. The four files `Fwd*.lean`
close this distance without assuming anything about the callees' code. The steps for an entry by
subject (`contractFwdT_mono`, `FwdContract.lean`) are these.

1. **The answers.** Let `+mink` return `r` on `[s f]` with the fuel `c + 1`. The table of answers
   `CallAns.capM code gul c` (`FinNommAns.lean`) answers a direct call where `+mink` ends within `c` on
   the callee's formula, and an indirect call by `+mink` with at most `c` fuel. The reference run over
   these answers returns the same `r` (`nommA_fwd_capM`, `FwdOracle.lean`): every call of the nomm is of
   a formula that `+mink` runs with at most `c` fuel, also at `[11 %bare q]`, whose nomm calls `q`
   (section 2.3). This step uses `Annot` of the nomm and is the place of `nomm_agree` in the forward
   direction.
2. **One oracle that answers as this table does.** `minkO need c` (`FinOracleM.lean`) is an oracle that
   keeps no state and answers every call by `+mink` with the fuel `c`. A call by subject on `[x]` is
   `+mink` on `x` and the bell's formula. A call by arguments `vals` is `+mink` on some subject that
   fits the bell and that the need of the bell splits into `vals`. Which subject is taken does not
   matter by (NEED-DET) in the form `bellMJ` of section 6.4, and this is why the forward direction
   needs that fact too. `srcO` (`FwdSim.lean`) is `minkO` cut to the calls that the reference knows and
   to the traces that stand for a trace of `+mink`. `srcO_atA` (`FwdOracle.lean`) proves that `srcO`
   answers as `capM` does (`OracleAtA`).
3. **The law.** `finMonoAtA` at these answers and this oracle says that the straight under `srcO`
   returns a tone that is the reference run's, up to the content of mean frames. The instance of "up to"
   here is the finer one (`blurStandH`), which keeps the two contents of a mean frame tied through
   `+mack`.
4. **From `srcO` to the oracle of the contract.** `fwd_sim` (`FwdSim.lean`) is a simulation: wherever
   `srcO` answers a call, the oracle `O` of the contract answers it too, with a tone that stands for the
   answer of `srcO`, because `O` is right below `n` and `c < n` (`follows_minkO`). So the run under `O`
   follows the run under `srcO` step by step (`follows_run`), and it ends with a tone that stands for
   `r` (`fwd_tail`).

For an entry by arguments (`contractFwdT_nary`) the law `finAtA_of_member` first decides by the subject
alone. Where the straight falls, its run is the call of its own bell by subject on a rebuilt subject,
the oracle of the contract answers that call at the slack 1 of section 2.3, and (NEED-DET) moves the
answer back to the original subject (`contractFwd_of_fall`, `FinFallRead.lean`). Elsewhere the four
steps above apply. `naryCodeFwdL` and `monoCodeFwdL` (`FwdCode.lean`) state the result for every entry
of the cache at the state where it was made.

### 6.6 The invariant of the state and the theorem `soundGXL`

The invariant that the pokes keep is `InvGL lib pk st` (`FinGapJ.lean`):

    def InvGL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) (st : StX M H) : Prop :=
      InvJ st ∧ ReadStTJ st ∧ ∃ Q, GhostJ pk st Q ∧ GhostCon lib pk st Q

1. `InvJ st`: the facts about the state that each directory carries, taken at every library and every
   scry gate (`proofs/Sound/Converse/BwdInvJ.lean`, from `InvM` of `FinInvC.lean`). `InvM` has three
   fields. `ps` is the invariant of the analysis with `CodeOKS` (`InvK`, section 4.2) together with the
   fact that the flags are right (`InvPS`). `n` holds the invariants of `proofs/Total` about the scan
   and the caches. `w` says that the sure needs are normal and that `nary.cache` holds whole SCCs.
2. `ReadStTJ st`: the fact about the entries of `sure.cache` that section 6.3 calls `SureRead`, in the
   form that does not assume termination (section 7.4).
3. `Q` is a table of straights by arguments that is not part of the state. The comments call it the
   *ghost table*. It holds every entry of `nary.cache` (the field `sub` of `GhostTab`, `FinGapC.lean`)
   and may hold more. The reason it exists is the model. The Hoon compiles a callee when a caller asks
   for its need (`+callee-need`, line 4660). The model function of a poke compiles a whole plan of SCCs,
   callees first, and then cuts from `nary.cache` what the Hoon would not have compiled (`wanted` and
   `pruneC` of `proofs/Total/Demand.lean`). A straight was compiled against the needs that the cache
   held before the cut. So the facts about an entry at the moment it is made are stated against the
   needs of `Q`, which no cut touches (`NaryBorn`, `MonoBorn`, `FinGapC.lean`), and the proof never has
   to show that the cut removed nothing that a kept straight read. The field `ask` of `GhostAt` ties
   `Q` back to the pokes: the need of an entry of `Q` is the need that a `%dire` by arguments answers
   with at this state, also where the entry was cut and the `%dire` compiles the bell again.
4. `GhostCon lib pk st Q`: every entry of `Q` and every entry of `mono.cache` satisfies
   `BellContractAt` at the needs of the state. This is the heart of the invariant: the cache holds
   only code that satisfies the contract.

`soundGXL` (`FinGapJ.lean`) proves `Sound` at this invariant and one more state predicate `X`. Its
premises are two about a new entry, one about `+optimize` (`OptStep`), and the fact that the pokes keep
`X`. A poke answers with an entry that was in the cache, whose contract the invariant
holds, or with an entry made by this poke. For a new entry the two premises `NaryCodeL` and `MonoCodeL`
say that an entry satisfies the contract at the state where it is made. Their forward halves are the
content of sections 6.1 to 6.5 and are proved in `FwdCode.lean` of this directory (`naryCodeFwdL`,
`monoCodeFwdL`, with `FwdSim.lean`, `FwdOracle.lean`, `FwdContract.lean`). The statements of all four
halves are in `proofs/Sound/Converse/BwdToneCode.lean`, with the backward theorems (section 7.3). The
contract of an old entry survives the poke because the contract names no code table and the needs only
grow. The step of the ghost table over a poke (every entry of the new table is an entry of the old one
or is made at the state behind the poke, and a `%fast` poke leaves the table as it is or empties it)
is `ghostKeepsLT` of `proofs/Sound/Converse/BwdGhostL.lean`, from `proofs/Total/GhostKeepsI.lean`.

## 7. `Converse`: the code returned, so `+mink` returns (48 files)

### 7.1 Why it is a separate proof

The law of `+run` has the premise "the reference run ends". The backward half of the contract starts
from the other side: the code returned, and nothing is known about the reference run. A second induction
over `+run` of the size of `Sound/Run` was avoided by the following argument.

### 7.2 The argument

The backward half for one entry is `contractBwdT_nary` (`BwdToneNary.lean`) and `contractBwdT_mono`
(`BwdToneContract.lean`). Both proofs have the same three steps.

**Step 1: from the oracle of the contract to an oracle without a state.** The oracle `O` of the contract
carries the state of the compiler, and `OracleBwd` says something about its answers only at the calls
that the reference knows (`LegitCall`, `BwdEsc.lean`: a bell with a nomm, called by subject on a subject
that fits it, or by arguments on the split of a subject that fits it). The *oracle of the converse*
`escH code need e` keeps no state. At a call that the reference knows it answers what the reference run
of the callee answers, and at any other call it answers the fixed tone `e`, called the *escape*. The
run of the straight under `O` is simulated by its run under `escH` (`contract_simES`,
`execEntry_simES`): the second run returns too, and its tone is one that the first tone stands for, or
it is the escape. The proof runs the simulation at two escapes, the blocks `[%1 0]` and `[%1 1]`. An
outcome that is the same at both is not an escape.

**Step 2: under such an oracle, the code returned, so the reference run returns.** `escH` is an *exact*
oracle (`escH_exact`): it is right at every fuel, and every answer of it is an answer of the reference.
For exact oracles the statement is `FinBwdXL` and `FinMonoBwdXL`, and its proof is the argument by two
totalizations (`ret_of_totL` and `ret_of_fakesL` of `BwdLift.lean`, read by `bwd_tail1L` of
`BwdLiftTop.lean`). The law of `+run` is proved in `Sound/Run` in a general version, in which the calls
of the reference run are answered by given answers (section 7.7 of the Run sketch). Take the real
reference run and make it total in two ways. In the first, every call on which the reference does not
return is answered by a fake crash, and a scry call that does not return is answered by `[~ ~]`, on
which `+mink` crashes with a `%hunk` frame. In the second, the call is answered by a fake block and the
scry by `~`, on which `+mink` blocks. The scry call is made total by changing the
library (`totL k lib`, `BwdLib.lean`), because the reference run reads the scry gate only through the
library's slam. Both sets of answers satisfy what the general law asks of answers (`AskOK` of
`BwdAbs.lean`, by `askOK_tot`), provided the facts of the analysis hold in a form that does not assume
termination (section 7.4). The totalized reference run always returns (`nommO_tot_retL`).

Now suppose the code returns the outcome `a` under the exact oracle. The totalized oracle answers every
call that the exact oracle answers, with the same answer, and the total library answers every scry
call that the given library answers. A run that returns keeps its outcome when the oracle and the
library answer more (`Run_mono` of `BwdAbs.lean`, `runFrom_mono` of `BwdMono.lean`, `runFrom_lib` of
`BwdLib.lean`). So the code returns the same `a` under both totalized oracles. The forward law, applied
twice, says that `a` is, up to the content of mean frames, the outcome of both totalized reference
runs. If the true reference run did not return, the first of those would be a crash and the second a
block (`nommO_badL`, `BwdLib.lean`), and `a` cannot be both. So the true reference run returns. The
files call this argument route (B).

**Step 3: the tone.** Now the reference run returns at some fuel, so the forward laws apply to the run
under `escH`: the plain one (`FinAtW`, `FinMonoAt`, section 6.1) and the one at the finer instance
(`FinAtS`, `FinMonoAtS`, proved from `finAtA_of_member` and `finMonoAtA` at the answers of the reference
run, `finAtS_of_naryL` of `BwdToneNary.lean` and `BwdToneFin.lean`). A third input, `TraceInL` and
`TraceInMonoL` (`BwdTraceIn.lean`, `BwdLawInF.lean`, `BwdLawInB.lean`), says that the run asks its calls
at traces that stand for a trace of `+mink`, which is where `OracleBwd` speaks. Together with
`nomm_agree` they give a tone of `+mink` that the tone of the code stands for (`ToneRel`).

### 7.3 The four theorems about a cache entry

`BwdToneCode.lean` states the two halves for an entry by arguments and by subject. The backward ones
are proved in the same file, the forward ones in `proofs/Sound/Compile/FwdCode.lean`. The statement of one of them:

    def NaryCodeBwdL (lib : Lib) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
      ∀ (st : StX M H) (Q : Bell → Option (Straight TM)), InvJ st → GhostJ pk st Q →
        ∀ b s, Q b = some s → (∀ gul, NaryBornL st Q b s gul) →
          ∀ x, SkaModel.Fits b.less x → ∀ args, split s.need x = some args →
            ContractBwd lib (SkaModel.needOf pk st) x b.fol args s

Read aloud: at a state with the invariant and a table `Q`, let `s` be the entry of the bell `b` and let
it be made at this state (`NaryBornL`: it is what the model function of `member` returns for the inlined
nomm of `b`, at the needs of `Q`). Then on every subject that fits the bell and splits by the need of
`s`, the entry satisfies the backward half of the contract.

`naryCodeBwdL`, `monoCodeBwdL`, `naryCodeFwdL`, `monoCodeFwdL` are the four theorems. Their premises
are the facts about the shape of the code of `+run` only (`WalkPre`, `WalkPreN`) and facts that follow
from them. `soundOptC`, the main theorem of the summary, is `soundOpt` of `proofs/Sound/Optimizer`
taken at these four.

### 7.4 What else is here

1. The facts of the analysis in the form that does not assume termination. For example (PURE-T): a
   callee with the flag `pure` RETURNS on a subject that fits its bell, where the forward proof only
   needed "does not crash if it returns". Files `BwdPure.lean`, `BwdSure.lean`, `BwdHint.lean`,
   `BwdEnvRead.lean`, `BwdEnvTab.lean`, `BwdShapeLaw.lean`, `BwdShapeRun.lean`.
2. From "up to the content of mean frames" to `ToneRel`. The laws compare traces with the content of
   mean frames ignored. The contract wants the two contents tied by `+mack`. The files
   `BwdBlurTone.lean`, `BwdStandRel.lean`, `BwdMackNode.lean`, `BwdTone*.lean` redo the comparison
   with the finer relation, and (NEED-DET) of section 6.4 gives the case `mear`.
3. Every library and every scry gate. The contract quantifies over the scry gate, and the two fakes of
   section 7.2 are built as libraries whose scry call is total (`BwdLib.lean`, `BwdLift*.lean`). So the
   facts about the state are needed at every library and gate, which is why the invariant is `InvJ`
   and why the table `Q` is one table for all of them (`BwdGhostJ.lean`, `BwdGhostL.lean`,
   `BwdGhostRun.lean`).
4. `fullAnswersJ` (`BwdInvJ.lean`): a `%full` poke returns from every state with `InvJ`. It is
   `fullAnswersM` of `proofs/Sound/Compile/FinInvC.lean`, which is `fullAnswersI` of
   `proofs/Total/DirePoke.lean`, restated at this invariant.

## 8. `Optimizer`: `+optimize` keeps the code (118 files)

### 8.1 The statement

    def Keeps (c c' : Straight Map) : Prop :=
      c'.need = c.need ∧ c'.nargs = c.nargs ∧
      (HoonMap.get c'.blocks 0).map Blob.par = (HoonMap.get c.blocks 0).map Blob.par ∧
      ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (gul : Noun) (st : σ) (vals : List Noun) (t : Trace),
        EntryOK lib O c gul st vals t →
          execEntry lib O st c' vals t gul = execEntry lib O st c vals t gul ∧ EntryOK lib O c' gul st vals t

Read aloud (`Optimizer/Opt.lean`): the straight `c'` has the need, the argument count and the
parameters of block 0 of `c`, and on every entry with `EntryOK` the two straights return exactly the
same: the same tone, the same trace content, the same state. There is no "up to" here, so both halves
of the contract pass from `c` to `c'` at once (`slackContract_keeps`, `OptStep.lean`).

`EntryOK lib O c gul st vals t` is the condition under which the passes are right. It has three parts,
each about every path of the run from the entry:

1. `ReadsOK`: every read of a register finds a value.
2. `ArgsOK`: every register that a pending jump moves is there. `+remove-empty-middle` needs it: the
   code before moves the arguments of a bypassed hop and would crash on a missing one where the code
   after goes on.
3. `LocalOK`: no op that `+remove-dead-code` may drop crashes. A `%hed` or `%tal` finds a cell. On the
   code of `+comp` this holds because the `%cel` op stands in front.

### 8.2 The passes

`Opt.lean` says for each pass what it does, what it assumes and what it must keep. Each pass has a
model file, a proof that it keeps the code by a simulation, and proofs that it keeps the invariants
that the later passes assume.

| pass | files |
|---|---|
| `+remove-useless-branching` | `OptBranch.lean` |
| `+remove-hops` | `OptHops.lean`, `OptHopsSim.lean`, `OptHopsPass.lean`, `OptHopsBlocks.lean` |
| `+remove-empty-middle` | `OptMiddle.lean`, `OptMiddleSim.lean`, `OptMiddleWalk.lean`, `OptMiddleAgr.lean` |
| `+remove-dead-code` | `OptDead.lean`, `OptDeadSim.lean` |
| `+alias` | `OptAlias.lean` (the plan of the proof), `OptAliasModel.lean`, `OptAliasSound.lean` (the transfer function), `OptAliasFwd.lean`, `OptAliasBack.lean` (the simulation), and about thirty more `OptAlias*.lean` |
| `+trim-trace-hints` | `OptTrim.lean`, `OptTrimSim.lean`, `OptTrimWalk.lean`, `OptTrimGuard.lean`, `OptTrimCheck.lean` |
| `+switch-chains` | `OptSwitch.lean` and the other `OptSwitch*.lean` |
| `+bb-topo`, `+rev-cfg` | `OptTopo.lean`, `OptTopoOK.lean`, `OptDriverTopo.lean` |
| the loop of `+optimize-once` and `+optimize` | `OptDriver.lean`, `OptDriverFields.lean`, `OptArm.lean`, `GuardDriver.lean` |

The input invariant of the passes is single assignment as the compiler has it (`OptAliasSSA.lean`,
`OptAliasPlain.lean`), no jump that passes a parameter of a block below its target (`OptDownPar.lean`),
and a `topo` and `rev` that are right (`OptTopoOK.lean`, `OptAliasRev.lean`). `proofs/Total` proves that
every straight of the two caches has it (`Total.OptOK`), from the facts about the shape of the code of
`+run`.

### 8.3 Two facts that are not about one pass

1. **The bracket of the trace hints.** `+trim-trace-hints` is right when the trace hints of its input
   are bracketed: on every path the pushes and pops of a key match. The proof does not show that every
   straight of the cache is bracketed. The theorem is about the check in the Hoon instead:
   `+trim-trace-hints` (line 9363) checks the bracket of its input and returns its input when the check
   fails. With that check the pass keeps the code on every input with a good `topo` and `rev`
   (`trimGuard_keeps`, `GuardDriver.lean`: where the check passes the simulation applies, and where it
   fails the output is the input). So `keepsCache` (`GuardDriver.lean`) is a theorem with no premise
   about the hints:

        theorem keepsCache {pk : StX M H → Ovum → Option (Prod TM × StX M H)} : KeepsCache (M := M) (H := H) pk

   where `KeepsCache pk` says that at every state with `InvGL` and `StaticX`, what `+optimize` returns
   on an entry of either cache `Keeps` the entry.
2. **`EntryOK` of the code of `+comp`.** It is proved from static facts about a straight, with no run:
   single assignment, reads behind writes, a *poison certificate* (a register that holds poison on
   some path is not read there) and a *cell annotation* (each `%hed` or `%tal` stands behind a `%cel`
   of its register, or in a block entered only by the yes edge of a `%clq` of it). The files are
   `Entry.lean`, `EntryPath.lean`, `EntryPathD.lean`, `EntryStatic.lean`. The state predicate
   `StaticX` (`GapStatic.lean`) says that every straight of the two caches has the certificate and the
   annotation, and the pokes keep it. The certificate and the annotation are carried from the code of
   `+run` through `+coerce-lazy`, `+soft-done`, `+coerce-soft` and `+to-straight` by the files
   `Cel*.lean`, `Flat*.lean`, `PesFlatProof.lean`, `StraightCarry.lean`, `MonoQ.lean`, `NaryQ.lean`,
   `UnaryP.lean`.

### 8.4 The theorem

`soundOpt` (`GapOpt.lean`) is `soundGXL` of section 6.6 with its premise about `+optimize` proved: from
`keepsCache` and from `EntryOK` of every cache entry (`cacheOpt_static`), the contract of the cache
entry passes to the code that the poke hands out (`optStepGXL`).

`BellsPasses.lean` and `BellsPure.lean` prove a side fact: `+optimize` does not add a bell to the call
ops of a straight.

## 9. How the six join

    Nock (core/)                                                   Eval s f p
      |  +mink is sound and complete for Nock                      proofs/Nock
    +mink on the formula                                           Mink lib gul t s f r
      |  nomm_agree, under CodeOK                                  Analysis
    reference run of the nomm                                      nommF .. = some r
      |  cls_lawRUNSP_doneA, soft_done_rec                         Run
    open code of +run under requests
      |  laws of +coerce-lazy .. +to-straight (finAtA_of_member),  Compile (forward), Converse (backward)
      |  then the oracle of the contract (fwd_sim, contract_simES)
    straight in the cache under execEntry                          BellContractAt .. s
      |  Keeps                                                     Optimizer
    straight in the answer of the poke                             Sound (soundOptC)
      |  interp_fwd_at, interp_bwd                                 Interpreter
    +eval-top, +eval-mook                                          meek_reach, meek_conv_reach,
                                                                   weak_reach, converse_reach

The diagram is the order of the argument, not the order of the imports. `Converse` is not at the end
of the imports: six files of `Compile` and one of `Optimizer` import files of it (the joint invariant
`InvJ` and the statements of the four halves are there), and the four forward files `Fwd*.lean` of
`Compile` import five of its files.

The assembly (`proofs/Top/FromPokeModel.lean`) takes `soundOptC` for the field `contract` of its record
of premises, `fullAnswersJ` for the field `halting`, and the facts that the empty state has the
invariant and that a `%fast` poke keeps it (`invGL_emptyN`, `fastKeepsGL` of `Compile/FinGapJ.lean`,
`invQM_emptyN`, `fastKeepsQM` of `Optimizer/MonoQ.lean`).

## 10. A reading order

1. `Interpreter/Contract.lean` whole.
2. `Interpreter/Interp.lean` from `callBody` to the end, then `Theorems.lean` (`interp_fwd_at`,
   `interp_bwd`) and `Statements.lean` from "The statements".
3. `proofs/Model/Ska/NommSem.lean` (`Annot`) and the statement of `nomm_agree`.
4. The sketch of `Sound/Run`.
5. `Compile/Fin.lean` (statements only), the head of `FinOpen.lean`, then `Converse/BwdFinA.lean`, which
   is short and shows how the laws of the arms are joined. Then the heads of `Compile/FwdOracle.lean`,
   `FwdSim.lean` and `FwdContract.lean` for section 6.5, and `FinGapJ.lean`.
6. `Converse/BwdLift.lean` for the argument by two totalizations (about 150 lines), then the proof of
   `contractBwdT_mono` in `Converse/BwdToneContract.lean` for the three steps of section 7.2, then
   `Converse/BwdToneCode.lean` and `Compile/FwdCode.lean`.
7. `Optimizer/Opt.lean` whole, one pass with its simulation (`OptDead.lean`, `OptDeadSim.lean`), then
   `GapStatic.lean` and `GapOpt.lean`.
8. `MainTheorem.lean`, which is twenty lines: `soundOptC` from `soundOpt` and the two forward theorems.

## 11. What was checked and what was not

A second pass compared every quoted statement with its source and opened the proofs behind the accounts
of how a theorem is proved. It also checked every name against the list of declarations that the proof
of the final theorem reaches. Names that the final theorem does not use were taken out of this sketch.
After that, the declarations that the final theorem does not use were deleted from the Lean files, and
a third pass looked up every path and every name in backquotes of this sketch in the tree that was
left. Every file named here exists and is imported, directly or through other files, by
`proofs/Top/Full.lean`, and the file counts in the section titles are counts of that tree.

What the second pass read:

1. Section 2: `Contract.lean` whole. Section 3: the proof of `interp_fwd_at`, and the statements of the
   others.
2. Section 4: the statements of `nomm_agree`, `skaPoke_sound`, `skaPokeB_sound`, `invK_skaPokeB`, the
   definitions `InvB`, `InvK`, `AnnotS`, and the head of `AnaEnds.lean`. The five parts of section 4.2
   and the list of section 4.3 are still by file title, with the end theorems named where one was found.
   No proof of `Analysis` was read through.
3. Section 6: `BwdFinA.lean` whole (the join of the laws), the definitions `minkO`, `CallAns.capM`, `IsFall`,
   `Reb`, the statements and heads of the four files `Fwd*.lean`, the proof of `envOK_envOf`, the heads
   of the files `FinDet*.lean`. The proofs of `fwd_sim`, `srcO_atA` and of the three parts of (NEED-DET)
   were not read.
4. Section 6.6, item 3: the account of the ghost table comes from the definitions `GhostTab`, `GhostAt`,
   `NaryBorn`, `MonoBorn` and their comments, and from the head of `proofs/Total/Demand.lean`. By the
   definition of `askedScc` there, a bell counts as asked exactly when the compile does not return
   without its straight, so a kept straight should have read no need that was cut. No theorem states
   this, and the proof does not need it. The proof of `ghostKeepsLT` was not read.
5. Section 7.2: the proofs of `ret_of_totL`, `bwd_tail1L`, `contractBwdT_naryI`, and the first forty
   lines of the proofs of `contractBwdT_nary` and `contractBwdT_mono`, which show steps 1 and 2 and the
   use of the forward laws. The end of step 3 (how `TraceInL` and `FinAtS` are combined into `ToneRel`)
   is described from the statements, not from the proof.
6. Section 8: the statements of `Keeps`, `keepsCache`, `KeepsCache`, `trimGuard_keeps` with its proof.
   The simulations of the passes and the carrying of the certificate were not opened. The file table
   lists files by their titles.
7. The third pass was a search by name. It did not read the sections again, so a sentence that
   describes how a file is laid out may describe a part of the file that was deleted since.
8. Some comments in the Lean files still carry the history of the work (names of sessions, dates), and
   a comment may describe an earlier state of a file. Where a comment and this sketch differ on what a
   theorem says, the Lean statement decides.

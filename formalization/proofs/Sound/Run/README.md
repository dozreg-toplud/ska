# Sound/Run: the code that `+run` emits computes what the nomm computes

Directory: `proofs/Sound/Run/` (271 Lean files, about 160,000 lines, the largest directory of the
proof). All paths below are relative to `formalization/`. The Hoon is `desk/lib/nock-compilation.hoon`
as it stands in the same tree as this document (10,600 lines), and "line N" means a line of that file.
The line numbers were moved by a script when the file last changed.

This document is a proof sketch. It says what is proved here, where the premises come from, and in which
order to read the files. It does not describe every file. The summary below is enough for a first
reading, and the numbered sections are a reference.

## Summary

**What is proved.** The code that `+run` emits for a nomm computes what the nomm computes. `+run` returns
a `next`, and the blocks it emitted read the registers of `laz.nex` without writing them. So the theorem
is stated for a run in which those registers are given the parts of a subject. It says that this run,
started at `then.nex`, gives the tone that the nomm gives on that subject: the same product, the same
blocked path, or a crash trace with the same frames, where two `%mean` frames count as the same whatever
they hold.

**The main theorem**, for `mono` `|` (`RunClose.lean`, quoted in full with its premises in section 5.1):

    theorem cls_lawRUNSP_done .. (nm : Nomm) ..
        (h : runModel false env snd nm CGoalL.done region s0 = some (nex, s1)) ..
        (hO : OracleAt (gul := gul) w.O code env.need fuel 0)
        (hF : Fits (gul := gul) code nm subj)
        (hs : (nommF libT gul code fuel w.trace subj nm).isSome = true) :
        ∃ f', (eqRUNS (gul := gul) w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holds

In words: `runModel` is the Lean function written after `$` of `+run`, and `h` says that it returned
`nex` and the state `s1` for the body `nm` of a function. `nommF` runs a nomm the way `+mink` runs a
formula, and `hs` says that this run ends on the subject `subj`. `hF` says that the subject fits what the
analysis recorded in the nomm. `hO` says that the calls the code makes are answered as the callees'
nomms answer. The conclusion `eqRUNS .. .blur.holds` is the equation of the paragraph above.

**Which form the rest of the proof uses.** The theorem quoted is the easiest form to read, and it is one
line from a more general theorem, `cls_lawRUNSP_doneA` in the same file. The general form differs in two
places. The right side is not the reference run `nommF` but `nommA ans`, the same run with every call
answered by a given table of answers `ans`. And "the same up to the content of mean frames" is replaced
by a comparison that is a parameter (section 7.7). The contract of a bell's code is proved from the
general form in both directions (`finAtA_of_member` and `finMonoAtA` of
`proofs/Sound/Converse/BwdFinA.lean`). The form quoted above is used too, but only inside the backward
direction (through `fin_of_cls` and `finAtW_of_naryI` of `proofs/Sound/Compile`). So a reader who wants
the statement that the final theorem rests on should read `cls_lawRUNSP_doneA`, and a reader who wants to
understand what is proved loses nothing by reading the form above.

**What else is here.** The same theorem for `mono` `&` (`all_lawRUN_H_done`, general form
`all_lawRUN_H_doneA`). The theorem that `+soft-done` does not change what the code computes
(`soft_done_rec`). And the facts about the shape of the emitted code that `+optimize` relies on, such as
that every register is written at one place.

**How it is proved.** By induction that follows the recursion of `$` case by case. (In Lean the induction
is on the derivation of a predicate `Cls`, which has one constructor for each case of `$`, section 7.5.)
Each arm that `+run` calls (`+kerf`, `+copy`, `+sect`, `+split`, `+into`, `+mede` and the others) has
its own equation of the same kind, proved once, and each case of `$` joins the equations of the arms it
calls.

**Where to start reading.** Sections 3 and 4 below for the words, then `Run.lean`, `LawRun.lean` and
`RunSeven.lean` (the case `[%7 p q]`, which is two lines of Hoon and a short proof). Section 11 gives the
full order.

## 1. What `+run` does, in the words this proof uses

`+run` of the door `+comp` (line 3977) takes a nomm and a goal, adds blocks to `blocks.gen`, and returns a
`next`. The `next` says where the emitted code starts (`then.nex`) and what it wants of the subject
(`laz.nex`, a `need-lazy`).

The registers that `laz.nex` names are read by the emitted blocks, and no block writes them yet. The
caller of `+run` writes them later: an outer case of `+run` does it for a part of a larger nomm, and
`+kerf` or `+coerce-lazy` does it for the body of a function. This proof calls blocks in that condition
*open code*. So a theorem about `+run` cannot say "run the code and compare", because open code cannot be
run until somebody says what the registers of the need hold. The whole directory is built around one way
to say it, which section 3 explains.

## 2. What is proved here

1. **The law of `+run`.** For every nomm, the code that `+run` emits, started at `then.nex` with the
   registers of `laz.nex` holding the parts of a subject, gives the same result as the nomm run on that
   subject. "The same" allows one difference, in the content of `%mean` frames of a crash trace (section
   3.7). There is one theorem for `mono` `|` and one for `mono` `&` (section 5).
2. **The law of `+soft-done`.** `+run` at `mono` `|` leaves the soft calls recorded in `soft.gen`, and
   `+soft-done` writes their blocks afterwards. The code after `+soft-done` runs as the code before it
   (section 7.6).
3. **Facts about the shape of the emitted code** that need no run: every register is written at one
   place, a register is read only behind its write, a jump passes as many arguments as its target has
   parameters, and so on. They are the input invariant of `+optimize` (section 8).
4. **Four small facts that every arm under `+run` keeps**, each proved by one mechanical pass over the
   model (section 9).

The directories that use these results are `proofs/Sound/Compile` (it goes from the return of `+run` to
the straight in the code table, and so to the contract of a bell's code), `proofs/Sound/Converse` (the
other direction of the contract), `proofs/Total` and `proofs/Sound/Optimizer` (they read the facts of
item 3).

## 3. The words of the statements

Each word below is a Lean definition. The file is `Run.lean` of this directory unless another is named.

### 3.1 The model function of `+run`

`runModel mono env snd nm goal region` (`LawRun.lean`) is the Lean function written after `$` of
`+run`. Its arguments `mono`, `nm`, `goal`, `region` are those of the Hoon gate. It is a state
function: it takes a state `s0` and returns `some (nex, s1)`, or `none` where the Hoon crashes.

The state `GenSf` is `gen` of the door: the counters `re-gen`, `bo-gen`, `id-gen`, the maps `blocks`,
`tags`, `cond`, and the two maps of the soft calls, `soft` and `sofp`.

`env : CallEnv` (`proofs/Model/Ska/CompCall.lean`) holds what the case `%2` reads of the sample of
`+comp`, as functions of the callee: `env.need b` is `(callee-need b)`, `env.sure b` is `(callee-sure b)`,
`env.pure b` is `pure` of the callee's code entry, `env.ring b` is its ring in `call.cole`, `env.konst b`
is `(mean-konst b)`. It has two more fields: `env.cod b` is the flag `pure` again, as `+hinted` reads it
from `code.long-ska` (`none` for a bell without code), and `env.sof` is the test `sof` of the case `%2`,
which decides whether a direct call is soft: its first argument is the sock `a` of the info of the call,
what `+know` knew of the callee's subject at the call site (`+cell-sound`). `snd` is the model of `+sound`,
which the deferred `%mean` and `+past-if` still read.

For `mono` `|` the model function is `runLCS2`, for `mono` `&` it is `runLCHR`. Both are in
`proofs/Model/Ska/`, and `proofs/Link` proves that the pill's Nock of `+run` computes them.

### 3.2 The code table and the reference run of a nomm

`code : Bell → Option Nomm` is `code.long-ska` with only the nomm of each entry kept.

`nommF lib gul code fuel trace subj nm` (`proofs/Model/Ska/NommSem.lean`) runs a nomm the way `+mink`
runs a formula. It returns a tone: `[%0 product]`, `[%1 path]` for a blocked scry, or `[%2 trace]`. A
direct call `[%2 p q ~ b key a]` runs `p` and `q` and then the nomm of `b` from the table. An indirect call
runs `+mink` on the formula it computed. A `[%mean p b q ..]` runs `p`, pushes `[%mean trap]` on the
trace, and runs `q`. This function is what the documents call the *reference run* of a nomm.

*Fuel* is the first number argument. Lean accepts only functions that it can see terminate, so a function
that runs Nock counts its steps down from a given number and returns `none` when the number reaches zero.
"`nommF .. fuel ..` returns `some r`" therefore means "the run ends within `fuel` steps with the tone
`r`". For example `nommF lib gul code 0 t s nm` is `none` for every nomm.

### 3.3 The oracle

Compiled code contains call ops (`%cal`, `%csl`, `%jmp` and the others) and `%nok`. When the interpreter
meets one, it compiles and runs the callee. The statements here do not model that. They take an *oracle*
`O`, a pair of functions that answer a call op and a `%nok`, and they hold for every oracle that answers
as the reference run of the callee does. For example `O.call st b false vals trace gul` is the answer to
"call the bell `b` with the argument values `vals`", and `O.call st b true [x] ..` is the answer to "call
`b` in the version that takes the whole subject `x`".

The premise is `OracleAt O code need n k` (`OracleAt.lean`). It says that `O` gives the tone of `nommF`
for every call that the reference run finishes with less than `n` fuel (with less than `n + k` for a call
by subject). It has five clauses: `args` (a call with argument values), `subj` (a call with the whole
subject), `soft` (a call with a subject that `+soft-cons` rebuilt after a failed try), `nok` (an
indirect call, compared with `+mink`), and `trace` (the oracle does not look at the content of mean
frames). The bound by fuel is there because the contract of a bell's code (`ContractFwdAt`,
`proofs/Sound/Interpreter/Contract.lean`) is itself stated for every oracle that is right below a fuel.

The general form of the laws (section 7.7) takes `OracleAtA O ans ..` in the place of `OracleAt`: the
oracle answers as the table of answers `ans` does, and `ans` has a few properties of its own (its
answers grow with the fuel, a product of an answer is a product of the reference, and so on).

### 3.4 Requests

A *request* (`Req`) is the sentence "on entry to block `o`, the registers of the need `sur` receive the
parts of the noun `v`". It is a record with these three fields and a fourth, the form (section 3.8).

`about v o laz f` is the list of requests of one `need-lazy` about one noun: the sure part at the block
`o`, and each entry at its own block `o.ent`.

For example, let `laz` be the need whose sure part is `[[%none ~] [%this 0v5] [%none ~]]` and which has
no entry. Then `about [1 2 3] 0w7 laz f` is the one request "on entry to block `0w7`, register `0v5`
receives 2". For a noun that lacks the part, such as the atom 4, the request cannot be honoured.

### 3.5 Running open code: `Run`

`Run w s t rq` is the outcome of the blocks of the state `s`, started at the jump `t`, under the list of
requests `rq`. It runs the blocks as `+eval-blob` of the interpreter does, with one addition: on entry to
a block, the requests at that block are honoured first. A request that cannot be honoured is a crash with
the trace at that point. That is what the real code will do there, because the real code will fetch the
part with a `%hed` or `%tal` behind a `%cel`.

An *outcome* is an `Option Tone`: a tone, or `none` when the run is stuck. A run is stuck when it reads a
register that holds nothing, jumps to a label that has no block, or asks the oracle a call that the
oracle does not answer. The laws exclude it: their premise says that the reference run ends, and their
conclusion is an equation with that tone, so the run of the code is not stuck.

When the state still has soft calls recorded (section 3.6), `Run` first writes their blocks with the
model function of `+soft-done` and then runs. So `Run` always runs closed blocks, and it is also stuck
when `+soft-done` has no value on the state. It reads every proxy register as its `def` in `cond.gen`
(`unpM`).

`w : World` holds what a run needs besides the code: the oracle and its state, the registers that already
hold values (`store`), the trace the run starts with, and `frames`, the requests of needs that belong to
code outside the part under study.

`RunNex w s nex v f` is short for `Run w s then.nex (about v there.then.nex laz.nex f)`: start at
`then.nex` with the need `laz.nex` met for the noun `v`.

### 3.6 Running code with soft calls open: `RunS`

A soft call is the `$soft-call` of line 3096: a direct call whose callee takes parts of its subject that
the call site does not know to be there. The test is `+cell-sound` on the sock `a` of the call's info,
what `+know` knew of the callee's subject: the call is soft when the callee's need wants the two halves
of a part and `a` does not show a cell there (and a part of the need could miss, or a hint runs in the
call's two parts). For example a callee that takes `+2` and `+3` of its subject is called softly where
`a` is `[| 0]`, an unknown noun, and strictly where `a` is `[[| |] 0 0]`, a cell of two unknown nouns.
`+run` only records a soft call in `soft.gen`, and `+soft-emit` writes its blocks later, from
`+soft-done`.

`RunS` (`RunSoft.lean`) runs the state as it is, with the calls still recorded. At the block of a
recorded call it does in two steps what the blocks of `+soft-emit` will do. On entry to the block it
takes the nouns apart, with a crash for a part that the callee reads first thing and a try for any other
part. After the body of the block, when a try has failed, it calls the callee in its subject version on
the rebuilt subject.

With no soft call recorded and no soft label, `RunS` and `Run` give the same outcome (`RunS_free`,
`RunTop.lean`).

### 3.7 "Up to the content of mean frames"

`blur` (`blurFrame`, `Run.lean`) replaces three kinds of frame of a crash trace by `[%mean 0]`: the
frame `[%mean trap]` that `+mink` pushes, the frame `[%meaf bell args]` that the interpreter pushes for
a `%hmp`, and the frame `[%meac n]` that it pushes for a `%hcp`. It leaves everything else of an
outcome as it is. A statement `blur a = blur b` says that `a` and `b` are the same product, or the same
blocked path, or crash traces with the same frames in the same order, where two frames of those three
kinds count as the same whatever they hold.

The reason is line 4389 and below. Where `+mink` pushes the trap itself, the compiled code pushes a
constant (`%hcp`), or the bell of the trap's arm with its arguments (`%hmp`), or a trap that `+soft-cons`
rebuilt. The frames differ as nouns and render to the same tank.

That they render alike is not proved in this directory and is not lost either. The laws are stated for
any comparison of a certain class (`BlurAt`, section 7.7), and `blur` as described here is the coarsest
member of the class. The laws take, as a premise, three facts about the frames that the code pushes at
a `%mean` (`MeanFrames`, `OracleAt.lean`: one for the constant, one for the `%hmp` frame, one for a
rebuilt trap). For `blur` the three facts are trivial. For the comparison that the contract needs they
say that the frames render alike, and `proofs/Sound/Converse` proves them (`meanFrames_standH`,
`BwdToneFin.lean`).

### 3.8 Forms

A need may hold a part `[%lax g r h t]` (line 2917): the noun comes whole in `r` with `g` 0, or in parts
with `g` 1, and the maker of the noun chooses. A *form* (`Form`) records the choice for each flag
register. A law therefore reads "for every form on one side there is a form on the other side". A reader
who is not interested in `%lax` can read every `f` and `f'` below as "all whole".

## 4. The law (RUN)

A *law* is an equation between two outcomes, stated for one arm. The law of `$` of `+run` is called
(RUN). Its equation, for code with soft calls open, is `eqRUNS` (`RunSoft.lean`):

    def eqRUNS (w : World σ) (code : Bell → Option Nomm) (fuel : Nat) (s0 s1 : GenSf TM) (nm : Nomm)
        (goal : CGoalL LS) (nex : NextL LS) (subj : Noun) (f f' : Form) (rs : List Rider) (gul : Noun := A 0) : Eqn :=
      RunNexS (gul := gul) w s1 nex subj f (riders nex.th.there rs) ≐
      match nommF libT gul code fuel w.trace subj nm with
      | some (Tone.zero v) => KS (gul := gul) w s0 goal v f' rs
      | r => r

Here `s0` is the state before the call of `$`, and `s1` and `nex` are what the call returned. `a ≐ b` is
the pair of the two sides.

1. The left side runs the new code: from `then.nex`, in the state `s1`, with the need `laz.nex` met for
   the subject `subj`.
2. The right side runs the reference on `subj`. If it crashes or blocks, that tone is the right side. If
   it returns a product `v`, the right side is `KS w s0 goal v`, which is "what the goal does with `v`",
   run in the OLD state `s0`. For `%done` it is `[%0 v]`. For `[%pick z o]` it is a run from `z` when
   `v` is 0, from `o` when `v` is 1, and a crash otherwise. For `[%next laz then]` it is a run from
   `then.goal` with the need `laz.goal` met for `v`.

So the law says: compiling `nm` in front of a goal gives code that first computes `nm` and then goes on
as the goal says, and where `nm` crashes the code crashes with the same trace.

**Example: `[%0 6]` toward `[%next [[%this 0v5] ~] ~ 0w7]`.** By lines 4017 to 4022 `+run` emits nothing
and returns `then.nex = 0w7` and the need `(from 6 laz)`, whose sure part is
`[[%none ~] [%this 0v5] [%none ~]]`. So `s1 = s0`. The left side is "enter `0w7` after `0v5` received
`+6` of the subject, or crash if the subject has no axis 6". On the right the reference returns
`[%0 +6.subj]` or `[%2 trace]`, and in the first case the goal runs from `0w7` with `0v5` holding that
noun. The two sides are the same run.

**Riders.** `rs` is a list of *riders*. A rider is the need of some OTHER noun that the surrounding code
carries across this call of `$`. For example in `[p q]` the code of `q` is compiled first, and its need
of the subject is carried across the code of `p` by `+copy`. On the left the riders are honoured at
`then.nex`, on the right at the target of the goal. This is what lets the laws of two calls be joined.

## 5. The main theorems

### 5.1 `mono` `|`: `cls_lawRUNSP_done` (`RunClose.lean`)

    theorem cls_lawRUNSP_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
        (code : Bell → Option Nomm) (nm : Nomm)
        (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
        (hcl : Cls (gul := gul) env snd code false sf nm)
        (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
        (h : runModel false env snd nm CGoalL.done region s0 = some (nex, s1))
        (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
        (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
        (hw : w.okS s0 [] = true)
        (hO : OracleAt (gul := gul) w.O code env.need fuel 0)
        (hF : Fits (gul := gul) code nm subj)
        (hs : (nommF libT gul code fuel w.trace subj nm).isSome = true) :
        ∃ f', (eqRUNS (gul := gul) w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holds

Read aloud: let `+run` with `mono` `|`, toward `%done`, compile the body `nm` of a
function from the state `s0` and return `nex` and `s1` (`h`). Take any subject that the annotation of
`nm` allows (`hF`), any oracle that is right below `fuel` (`hO`), and suppose the reference run of `nm`
on the subject ends within `fuel` (`hs`). Then the code of `s1`, run from `then.nex` with soft calls
open and with `laz.nex` met for the subject, gives the tone of the reference run, up to the content of
mean frames.

The premise `hs` makes this a one-directional statement: it says nothing of a subject on which the
reference run does not end. The other direction ("the code returned, so the reference run ends with the
same tone") is proved in `proofs/Sound/Converse`. It is not proved by a second induction over `$`. It is
derived from the general form of this same theorem, `cls_lawRUNSP_doneA`, taken at answers that are read
off the code's own run (section 7.7).

The other premises, one line each. Where a premise excludes something, the line says why real code is
not excluded. Section 6 says who proves them.

1. `CodeOK code`: every nomm of the table stands for its bell's formula on the subjects that fit the
   bell's sock (`Annot`, the invariant of the analysis).
2. `EnvOK env snd code`: eight facts about what the case `%2` reads. For example `pure`: a callee with
   `pure` set neither crashes nor blocks on a subject that fits its bell (when its reference run ends,
   it ends with a product). And `sof`: a direct call that the test `sof` leaves strict either has
   `+cell-sound` say yes of the sock `a` of its info and the callee's need, or has no part of the need
   that could miss and no hint in its two parts. In the first case the callee's subject has the parts of
   the need, because it fits `a` in the strict reading, where a cell of the sock asks for a cell
   (`Fits.directStrict` and `cellSound_parts`, `RunDirect.lean`); the fit is a premise of the
   annotation of the call (`Annot.direct`). `sound` is the same statement for `+sound`, which only the
   deferred `%mean` and `+past-if` read now: where `+sound` says yes of a formula and a need, every
   product of the formula has the parts of the need. The other five are `sure`, `nolax`, `sofThis`,
   `surNoLax` and `bell`, and the docstring of `EnvOK` (`RunDirect.lean`) says what each states. (The
   Hoon line numbers in that docstring are from an older text of the Hoon.)
3. `SureRead env code`: the meaning of `+callee-sure`. A subject that is an atom at a node that the
   callee reads first thing crashes the callee at once.
4. `Cls .. nm`: every case of `$` that the recursion of `$` over `nm` goes through is a proved case.
   Section 7.5 says when it holds. It excludes a direct call whose callee has no need in `env` (unless
   the call has a memo key that is a cell). Real code has none, because the callee of a direct call is a
   bell of the code table and `+callee-need` (line 4660) answers for every such bell: from the jet, from
   `map-local` or `top` inside the SCC, and from `nary.cache.gen` outside it, compiling the callee first
   when it is not there.
5. `StOK s0`, `StatPre s0 ..`, `w.okS s0 []`: the start state and the world are well formed. Every label
   is below `bo-gen`, every register below `re-gen`, and the registers that the world already holds are
   old ones. For the body of a function `s0` is the bunt of `line-short`, where all of it is trivial
   (`stOK_gen0` and `okS_enter`, `proofs/Sound/Compile/FinCompose.lean`).
6. `Fits code nm subj` (`LawRun.lean`): the annotation of `nm` holds on the subject (there is a set of
   subjects `P` and a formula `f` with `Annot code P f nm`, and the subject is in `P`), so every direct
   call of `nm` meets a subject that fits its bell. It also has (FOL), `FolAt`: at a direct call, a
   formula part that the code does not run, because `+safe-fol-fol` let the compiler skip it (line
   4185), returns a product whenever its reference run ends. Both hold for every subject that fits the
   bell's sock. The first is the invariant of the analysis and the second is what `+safe-fol-fol` checks
   (`CodeOKS.folOK`, `proofs/Sound/Compile/FinInline.lean`).

### 5.2 `mono` `&`: `all_lawRUN_H_done` (`RunClose.lean`)

    theorem all_lawRUN_H_done (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
        (code : Bell → Option Nomm) (nm : Nomm)
        (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
        (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
        (h : runModel true env snd nm CGoalL.done region s0 = some (nex, s1))
        (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (hsf : softFree s1 = true)
        (w : World σ) (subj : Noun) (fuel : Nat) (f : Form)
        (hw : w.ok s0 [] = true)
        (hO : OracleAt (gul := gul) w.O code env.need fuel 0)
        (hF : Fits (gul := gul) code nm subj)
        (hs : (nommF libT gul code fuel w.trace subj nm).isSome = true) :
        ∃ f', (eqRUN (gul := gul) w code fuel s0 s1 nm CGoalL.done nex subj f f' []).blur.holdsIn w s1

It is the same sentence for `mono` `&`, with `Run` in the place of `RunS` (`eqRUN` is `eqRUNS` with
`Run` and `K`). At `mono` `&` `+run` records no soft call, and a `%mean` without a constant is compiled
as a plain hint (line 4396). So the theorem needs neither `SureRead` nor `Cls`: it holds for every nomm.
It has one premise of its own, `hsf`: no soft call is recorded in the state `s1` that `+run` returned.
That is a theorem for the compile by subject (`fin_mono_open`, `proofs/Sound/Compile/FinMono.lean`,
gives it together with the run).

### 5.3 `+soft-done`: `soft_done_rec` (`RunSoftRecord.lean`)

    theorem soft_done_rec {need : Bell → Option NeedOrd} (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req)
        (hok : StOK s) (hpre : RecPre s t (rq ++ w.frames)) (hH : DoneOK need w s t rq)
        (hCl : Closes w s rq = true) (hB : OracleTrace w.O) :
        ∀ r, RunS (gul := gul) w s t rq = some r → ∃ r', Run (gul := gul) w s t rq = some r' ∧ blur (some r) = blur (some r')

Read aloud: if `+soft-done` returns on the state `s` (`hCl`), then whatever the code with the calls
still recorded gives (`RunS`), the code with their blocks written gives too (`Run`), up to the content
of mean frames. `Run` on a state with recorded calls is defined as "write the blocks with the model
function of `+soft-done`, then run". `DoneOK` says that a list of facts about one recorded call
(`CallOK`, `RunSoftDone.lean`) holds at every state that the fold of `+soft-done` passes through, when
some calls are already written and the others are still recorded. `hB` says that the oracle does not
look at the content of mean frames. `hpre` (`RecPre`) says that the requests name registers and labels
of the state. The directory `proofs/Sound/Compile` uses the theorem at the state behind `+coerce-lazy`,
with no request, which is where the Hoon calls `+soft-done` (line 3682, `FinOpen.lean`).

## 6. Where the premises come from

The premises about the table and the environment are not proved again at every use. The contract of a
cache entry is proved for an entry "at its birth": an entry of which it is known that it is what the
model function of the compile returns for its nomm in SOME environment `env`, and that this environment
has `EnvOK`, `SureRead` and `Cls` (`NaryOKBL` and `MonoOKBL`, `proofs/Sound/Converse/BwdLiftTop.lean`,
`NaryBornL` and `MonoBornL`, `BwdGhostJ.lean`). The proof of the contract opens that record and passes
its parts to the law. That every entry of the cache has such a birth is part of the invariant that the
pokes keep (README of `proofs/Sound`).

| premise | what it is | proved in |
|---|---|---|
| `runModel .. = some (nex, s1)` | the model function returned | it is the hypothesis. `proofs/Link` ties the model function to the pill, `proofs/Total` proves it returns |
| `CodeOK` | the invariant of `code.long-ska` | `proofs/Sound/Analysis`, read through the invariant of the state (`codeOKS.toCodeOK`) |
| `EnvOK`, `SureRead` | what `+callee-need`, `+callee-sure`, `pure`, `+sound` and the test `sof` of a direct call promise | `proofs/Sound/Compile` (`envOK_envOf`, `sureRead_envOf` of `FinEnvSure.lean`, used by `st_env` of `FinEnvRead.lean`), from the invariant of the cache `nary`, `sure` and of `map-local` |
| `Cls` | the nomm has the side conditions of section 7.5 | `proofs/Sound/Compile` (`clsSide_of_called` of `FinClsSide.lean`), then `Cls.of_side` here |
| `OracleAt` or `OracleAtA` | the calls are answered as the reference answers them, below the fuel | it stays a premise up to the contract of an entry. There it is proved of ONE oracle, the one that answers every call by running `+mink` with a capped fuel (`minkO`, `proofs/Sound/Compile/FinOracleM.lean`; `srcO_atA`, `proofs/Sound/Compile/FwdOracle.lean`). The README of `proofs/Sound` says how the contract passes from that oracle to the interpreter's own calls |
| `Fits code nm subj` | the annotation holds on the subject | for a compile by subject, `fits_of_table` (`proofs/Sound/Compile/FinProg.lean`): from `CodeOK`, from (FOL) of the table (`FolOK`) and from "the subject fits the bell's sock". A compile by arguments compiles the nomm with the small callees inlined (`+inlined`, line 3409), and `Fits` of that nomm is `naryBornL_inputs` (`proofs/Sound/Converse/BwdInlFits.lean`) |
| `StOK`, `StatPre`, `w.okS` | well-formed start | `stOK_gen0` and `okS_enter` (`proofs/Sound/Compile/FinCompose.lean`); `StatPre` at the goal `%done` with an empty region is three statements about an empty list |

Nothing in this directory is assumed and left open. Every premise in the table is a theorem somewhere
above, and the final theorem `ska_full` has no hypothesis.

## 7. How the proof of (RUN) goes

### 7.1 What the induction carries

The proof is an induction on the nomm, and it follows the recursion of `$` case by case. The statement
that it carries for a nomm is `LawA` (`RunSixLaw.lean`), a pair.

1. `flat`, for the goals without a need (`%done`, `%pick`): a call of `$` returns a state with the facts
   `Post` and the equation of section 4 (`RunLawGA`, `RunLaw.lean`).
2. `next`, for a goal `[%next laz then]`: the same with `PostN` (`RunLawNGA`, `RunNext.lean`).

`Post` and `PostN` are records of what one call of `$` leaves behind, beyond the equation. The equation
alone is too weak to be used twice in a row, so each call also reports, for example:

1. `frame`: an old block that holds no entry of the goal's need is unchanged. (Toward a goal without a
   need, every block below the old `bo-gen` is unchanged.) Without it, the law of the first call says
   nothing after the second call has run.
2. `once`: the registers of the need returned are written by no block.
3. `ok`: the new state is well formed again (`StOK`).
4. `bo_le`, `re_le`: the counters only grow.

`Post` has forty such fields and `PostN` forty-five. Many were added for the facts of section 8 and are
read only there. Each has a short name in capitals in the comments, such as (FRAME) or (ONCE), and the docstring of
the field says what it states.

The law also carries a *class of needs*: a property `G` that is assumed of the goal's need and concluded
of the need returned, so that the conclusion of one call is the premise of the next. At `mono` `|` the
class is `Ents (PieceE env.need)` (`RunNext.lean`). It says of each entry of the need that stands at a
soft label that it agrees with the record of its soft call. A *soft label* is the `$soft-part` of line
3123: the name of an entry of a lazy need that is a need of a part of the subject of a soft call.

### 7.2 Tools for running open code

These files prove the facts about `Run` that every case uses. Read their heads when a case refers to
them.

1. `RunBase.lean`, `RunReq.lean`, `RunEquiv.lean`: `Run` block by block, what a list of requests does to
   the registers, and that the order of requests does not matter.
2. `RunHop.lean`: the law of one emitted block. It holds `StOK`.
3. `RunPrep.lean`, `RunFlow.lean`, `RunHold.lean`: ops put in front of a block against a request at that
   block. Example: `+kern` puts `%cel`, `%hed`, `%tal` in front of block `o` to take a register apart.
   The run of the new block from a register that holds `v` is the run of the old block under the
   request "the need receives the parts of `v`".
4. `RunSim.lean`, `RunSimSet.lean`, `RunStepSet.lean`: the same code on two sets of registers that agree
   where the code reads.
5. `RunBlurTrace.lean`, `RunSoftBlur.lean`: neither the reference run nor `RunS` reads the content of a
   mean frame.

### 7.3 The laws of the arms that `+run` calls

Each arm that `+run` calls has its own law, an equation of the same kind. Each law is a theorem in the
file named below, and its statement is written out in the theorem. (`LawsSix.lean` holds five small
definitions that these statements read: `fitsLay`, `hasPartsOrd`, `loOf`, `lawLaxOrd` and `lawLayOf`.)

| arm | law in words | file |
|---|---|---|
| `+kerf`, `+kern` | from `out` with the noun in `pro`, as from the target with the need met for the noun | `RunKern.lean`, `RunKernSoft.lean` |
| `+copy`, `+copy-lazy`, `+copy-need-make-ops` | the one merged need at the new block, as the two needs of the same noun at the old target | `RunCopyLaw.lean`, `RunMerge.lean`, `RunCopyNeed.lean` |
| `+fork-sure`, `+sect` | from the start of a branch with the need of the fork, as from the end of that branch with its own need | `RunJoin.lean`, `RunSix.lean` |
| `+lerf`, `+meet`, `+meet-lax`, `+lay-of`, `+lax-ord` | the laws of the `%lax` join of a `%6` | `RunLerf.lean`, `RunMeet.lean`, `RunMeetLax.lean`, `RunLaxOrd.lean` |
| `+split` | the need of a cell at a block, as the needs of its head and tail | `RunSplit.lean`, `RunSplitSoft.lean` |
| `+into` | the need of an edited noun, as the needs of the noun and of the new part | `RunInto.lean`, `RunIntoSoft.lean` |
| `+mede` | a need met with a constant | `RunMede.lean`, `RunMedeWalk.lean`, `RunMedeSoft.lean` |
| `+collapse-lazy-atom`, `+forl` | a need of a loobean or an atom as one register | `RunCollapse.lean`, `RunCollapseLaw.lean`, `RunForl.lean` |
| `+past`, `+past-if`, `+lazy-bound` | the need bounded at a hint or at the other operand | `RunPast.lean`, `RunHintCore.lean` |
| `+sure-require-look` | a look added to a need | `RunLook.lean` |

A file whose name ends in `Soft` is the same law for a need that has entries at soft labels.

### 7.4 The cases of `$`

| case of `$` (Hoon lines) | files |
|---|---|
| `[p q]` (3982 to 4015) | `RunCons.lean`, `RunConsN.lean`, `RunConsLaw.lean` |
| `[%0 ax]` (4017) | `RunZero.lean` |
| `[%1 k]` (4024) | `RunOne.lean`, `RunMedeNext.lean`, `RunMedeLaw.lean` |
| `[%2 p q ~]`, indirect (4043) | `RunNok.lean`, `RunTwo.lean` |
| `[%2 p q ~ b key a]`, `mono` `\|`, not soft | `RunCall.lean`, `RunCallN.lean`, `RunDirect.lean` (the dropped call of a pure callee too) |
| the same, soft | `RunBorn.lean`, `RunBornCut.lean`, `RunBornTail.lean` |
| the same, `mono` `&` | `RunMono.lean`, `RunMonoCall.lean` |
| `[%3 p]`, `[%4 p]`, `[%5 p q]` | `RunLoob.lean`, `RunInc.lean`, `RunOpsNext.lean` |
| `[%6 p q r]` | `RunSix.lean` (goals without a need), `RunSixNext.lean`, `RunSixSoft.lean`, `RunSixLaw.lean` |
| `[%7 p q]` | `RunSeven.lean` |
| `[%10 [a v] q]` | `RunTenN.lean`, `RunTenLaw.lean` |
| `[%11 ..]` | `RunHint.lean`, `RunHintStat.lean`, `RunHintDyn.lean`, `RunHintDrop.lean` |
| `[%mean ..]` | `RunMeanMono.lean`, `RunMeanKonst.lean`, `RunMeanDefer.lean`, `RunMeanSoft.lean`, `RunBornMean.lean` |
| `[%12 p q]` | `RunSpy.lean` |

The induction of section 7.5 cites one theorem for each case, and these are the theorems to look for in
the files above: `law_zero` (`RunZero.lean`), `law_one` (`RunSixLaw.lean`, for the class of needs
without soft labels) and `law_oneP` (`RunMedeLaw.lean`), `law_two_none` (`RunTwo.lean`),
`law_two_direct`, `law_two_cam`, `law_two_csm` (`RunCallN.lean`, a direct call that is not soft: no memo
key, an atom key, a cell key), `law_two_soft`, `law_two_cam_soft` (`RunBornTail.lean`), `law_three`,
`law_four`, `law_five` (`RunOpsNext.lean`), `law_sixS` (`RunSixSoft.lean`), `law_seven`
(`RunSeven.lean`), `law_cons` (`RunConsLaw.lean`), `law_ten` (`RunTenLaw.lean`), `law_hintPlain`,
`law_hintSafe` (`RunHint.lean`), `law_hintStat`, `law_hintDyn`, `law_hintDrop` (the three files of
those names), `law_meanKonst` (`RunMeanKonst.lean`), `law_meanDefer_sound` (`RunMeanDefer.lean`),
`law_meanDefer_soft`
(`RunMeanSoft.lean`), `law_twelve` (`RunSpy.lean`). The theorems for `mono` `&` have the same names
with `_H` at the end, and two cases exist only there: `law_two_mono_H` (`RunMonoCall.lean`) and
`law_meanMono_H` (`RunMeanMono.lean`).

Every path of `[%2 p q info]` ends the same way (compile the formula part, `+past`, compile the subject
part, `+copy`), and the cons shares that ending. It is proved once in `RunPair.lean` and its neighbours.

**How one case goes: `[%7 p q]`.** The Hoon is two lines (4337, 4338): compile `q` toward the goal, then
compile `p` toward what that returned. The proof applies the law of `q` and then the law of `p`. The law
of `p` says that the new code computes `p` on the subject and then does `K` with the product, which is
"run from `then.nex-q` with the need of `q` met for the product". The law of `q` says that this run
computes `q` on that product and then does what the goal says. The reference run of `[%7 p q]` is the
same two steps. The frame of `p`'s call is what keeps the law of `q` true after the blocks of `p` were
added.

The case passes nothing else down: the soft test of a direct call inside `q` reads the sock `a` of the
call's own info (`+cell-sound`), not the formula `p` that made the subject, so the laws carry no premise
about where the subject came from.

### 7.5 Every nomm: `RunClose.lean`

`Cls env snd code mono sf nm` is an inductive predicate with one constructor for each proved case of
`$`. For example `ClsG.six` says that `[%6 p q r]` is in the class when `p`, `q` and `r` are. The
theorems `closesE` (`mono` `|`) and `closes_HA` (`mono` `&`) are the induction, on the derivation of
`Cls`: every nomm of the class has `LawA`. Each step of the induction is one line that cites the law of
the case. `closesE` is stated for any class of needs that has a few closure properties, and `closesPA`
is `closesE` at the class `Ents (PieceE env.need)` of section 7.1.

At `mono` `&` every nomm is in the class (`Cls.all_H`). At `mono` `|` a nomm is in the class when it has
`ClsSide` (`Cls.of_side`), which asks two things that the analysis guarantees of real code:

1. the callee of every direct call without a cell memo key has a need (`env.need b` is not `none`),
2. the arm of every `%mean` without a constant has a need `n`, and when `+sound` does not say that the
   trap formula makes the parts of `n` (`snd p n` is false, so the `%mean` becomes a soft call of kind
   `%mean`), its bell has a normal sock that is not `%void`.

`cls_lawRUNSP_doneA` and `all_lawRUN_H_doneA` are `closesPA` and `closes_HA` taken at the goal `%done`
with no rider (for the first, through `law_lawRUNS`, which turns the record `LawA` into the statement of
section 5), and `cls_lawRUNSP_done` and `all_lawRUN_H_done` of section 5 are those two at the answers
of the reference.

### 7.6 Soft calls

1. `RunSoft.lean` defines `RunS` (section 3.6) and states the laws of section 7.3 again for it.
2. The birth of a soft call (`+soft-new`, `+soft-bond`): `RunBorn.lean`, `RunBornCut.lean`,
   `RunBornMean.lean`.
3. The arms that move an entry at a soft label from one need to another (`+soft-from`, `+soft-split`,
   `+soft-into`, `+soft-ask`, `+soft-cut`): `RunSoftGate.lean`, `RunSoftInto.lean`, `RunSoftSplit.lean`,
   `RunSoftCut.lean`, `RunSoftRun.lean`.
4. Facts about each recorded request against the need of its callee, which `+soft-emit` needs later:
   `RunEntDef.lean`, `RunEntStep.lean`, `RunBondPos.lean` and the files `RunShape*.lean`.
5. `+soft-emit`, one call at a time, by the kind of the call and by whether a part is tried:
   `RunSoftEmitNoTry.lean`, `RunSoftEmitFree0.lean`, `RunSoftEmitFree1.lean`, `RunSoftEmitMean.lean`,
   with `RunSoftEmitCut.lean` for `+soft-cut`, `RunSoftEmitCons.lean` for `+soft-cons`, `RunSoftTry.lean`
   for `+soft-try`.
6. The fold of `+soft-done` over all recorded calls: `RunSoftHyb.lean` (the invariant that one
   `+soft-emit` keeps while other calls are still recorded), `RunSoftDone.lean`, `RunSoftRecord.lean`
   (`soft_done_rec`, section 5.3).

### 7.7 The answers as a parameter

Most theorems here exist in two versions, and the name of the general one ends in `A`. For example
`cls_lawRUNSP_doneA` is general and `cls_lawRUNSP_done` is its instance. The general version replaces
the reference run `nommF` by `nommA ans`, the same text with the calls answered by a given table of
answers `ans` (`proofs/Model/Ska/NommA.lean`). At the answers of the reference `nommA` is `nommF`
(`nommA_ref`, `NommAFacts.lean`), and `RunRef.lean` derives the plain versions.

The general version was made for `proofs/Sound/Converse`. That direction starts from "the compiled code
returned" and has to produce a run of the reference, so it cannot assume that the reference run of a
callee ends. It uses the law at answers taken from the code's own run.

The forward direction of the contract uses the general version as well, at the answers `CallAns.capM code gul c`
(`proofs/Sound/Compile/FinNommAns.lean`): a call is answered as `+mink` answers it within the fuel `c`.
The reason is the oracle. The forward clause of the contract is proved first under one fixed oracle,
which answers every call by `+mink` with the fuel capped at `c` (`minkO`), and the law over answers is
what holds under such an oracle (`srcO_atA`). So a reader of the final theorem cannot ignore `ans`. A
reader who only wants to understand the induction over `$` can: read every `nommA .. ans ..` as the
reference run.

The parameters `blT`, `blO`, `blG` with the class `BlurAt` (`Run.lean`) are a second generality: they
say how much of a frame the comparison may look at. `blT` is what a law may read of a frame of the
trace that an op runs at, `blO` is what the law says of a frame of a crash trace, and `blG` is the set
of traces at which the oracle is asked to be right. The instance `blurCoarse` is the `blur` of section
3.7: both functions replace the content of a mean frame by 0, and every trace is in the set. A file
that does not declare the parameters reads `blur` at this instance. The contract is proved at another
instance, `blurStandH lib N` (`proofs/Sound/Converse/BwdStandRel.lean`), in both directions. There a
mean frame is read as the set of frames of `+mink` that it stands for under the relation `FrameRel` of
the contract, so that an equation of the law gives the relation `ToneRel` of the contract directly.

## 8. The facts about the shape of the code

### 8.1 The statement

`+optimize` is proved correct for straights that satisfy an input invariant (single assignment and the
like, `proofs/Sound/Optimizer`). The part of that invariant which is a fact about `+run` alone is the
record `PreOptN nex s` for `mono` `|` (`proofs/Total/PreOptN.lean`) and `PreOpt nex s` for `mono` `&`
(`proofs/Total/PreOpt.lean`), about the pair that `+run` returns. Their fields say, for example:

1. `par`: the parameters of a block are distinct.
2. `arity`: a jump passes as many arguments as its target has parameters.
3. `proxy`: a proxy register (a key of `cond.gen`) is only read, never written.
4. `cel`: a `%hed` or `%tal` of a register stands behind a `%cel` of it in the same block, with no write
   of the register between. `PreOpt`, for `mono` `&`, allows a second case for the blocks of
   `+mono-try-call`, where the guard is the yes edge of a `%clq` and not a `%cel`.
5. `view`: single assignment along paths. It is stated on the *view* of `(nex, s)`.

The view (`preView`, `preViewN`) is the open code made runnable in the simplest way: every proxy is read
as its `def` in `cond.gen`, a block 0 is added that loads the registers of the sure need and hops to
`then.nex`, and the registers of each entry are loaded in front of the entry's block. For example, if
`+run` returned the need `[%this 0v5]` and `then.nex = 0w7`, block 0 of the view is "load `0v5`, hop to
`0w7`". `GInv` on the view then says the usual four things: a register is written at one place, it is
read only behind its write on every path from block 0, no jump passes a register that is a parameter at
or below its target, and every register read has a write.

The two statements that the rest of the proof uses are in `proofs/Total` (file
`WalkGivesOptimizerInput.lean`):

    def WalkGivesOptimizerInput : Prop :=
      ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
        EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
        SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
        runModel false env (sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
        PreOptNRest nex s1

    theorem walkGivesOptimizerInput : WalkGivesOptimizerInput

`PreOptN` has eighteen fields. `PreOptNRest` holds two of them, `view` and `psrc`, which were the last
to be proved, and `walkPreN_of_rest` in the same file gives the whole `PreOptN` from them and from the
theorems of this directory named in 8.3, which give the other sixteen. The statement for `mono` `&` is
`WalkGivesOptimizerInputMono`, with the one field `view` (`PreOpt` has eleven fields).

The proof of `walkGivesOptimizerInput` is short: it builds `Cls` of the nomm from the premises
(`clsSide_of_called`, `Cls.of_side`), takes from `proofs/Total` that `+run` returns with the invariant
`TermOK` kept (`runBody_ret_inst`), and applies `run_viewN_static` (`RunViewTop.lean`), the end of the
view pass of section 8.3.

Read aloud: when `+run` with `mono` `|` compiles a function body from the bunt of `line-short` and
returns, the code it leaves has the listed properties. The premises in front (`EnvStat`, `SofOK`,
`Hinted`, `Called`, `Axis10`) say only that the sample of `+comp` is well formed, for example that every
callee of `nm` has a need. None of them is about a run.

### 8.2 How they are proved: the same induction, read at the empty code table

These facts do not get an induction of their own. They are fields of `Post` and `PostN` (section 7.1),
proved case by case together with the equation. Then one observation turns the law into a fact with no
premise about runs: the fields of `Post` and `PostN` speak of the state only, and the code table enters
`closesPA` only through `CodeOK`, `EnvOK` and `SureRead`. At the EMPTY code table almost all of those
premises are true for trivial reasons. `CodeOK`, `SureRead` and the fields `pure` and `sure` of `EnvOK`
each say "for every entry of the table". Five fields of `EnvOK` do not name the table at all, and they
are collected as `EnvStat`, the first premise of the statement in 8.1. One field is left, `sound`: where
`+sound` says yes, the products have the parts of the need, now with direct calls that have no code.
It is a theorem for the model of `+sound` (`Drv.sndOf_sound_empty`, `proofs/Sound/Compile`). The class
`Cls` does not read the table either (`ClsG.code_irrel`). So `closesPA` at the empty table
(`closesPA_empty`, `RunEmptyTable.lean`) gives `Post` for every nomm of the class. Its equation is then
about a table with no code and is thrown away. What is left is the facts about the emitted blocks.

### 8.3 The passes

A group of files that adds one field to `PostN` and proves it at every case is called a *pass* in the
comments. The passes, with the field they serve:

| pass | fact | files |
|---|---|---|
| shape of the blocks | `par`, `two`, `arity`, `some` | `RunBlkShape.lean` |
| cell guard | `cel` | `RunBlkCel*.lean`, `RunMonoC.lean`, `RunMonoCel.lean` |
| single assignment of the emitted ops | `once` | `RunOnceB.lean`, `RunOnceOps.lean`, `RunOnceSplit.lean`, `RunOnceMede.lean` |
| the view | `view`, `psrc` | `RunVwDef.lean` (definitions), `RunVwKit*.lean`, then one file for each arm or case: `RunVwCopy.lean`, `RunVwSplit.lean`, `RunVwMeet.lean`, `RunVwLerf.lean`, `RunVwSix.lean`, `RunVwBorn.lean`, `RunVwTry.lean`, `RunVwHint.lean`, `RunVwLeaf.lean`. The files `RunFrontV*.lean` do the same for the ops that the arms put in front of blocks |
| which registers a recorded soft call owns | `fam`, `names` | `RunFamDef.lean` and `RunFam*.lean`, `RunNames*.lean` |
| the blocks of a recorded call have one way in | `chain`, `edges`, `born` | `RunChain.lean`, `RunChainBorn.lean`, `RunEpiPath.lean`, `RunEpiBorn.lean` |

The end of each pass reads the field off the law at the empty table and brings it to the form of
`PreOptN`: `run_shapePreOptN_static`, `run_preOptRead2_static`, `run_rsrc_static`, `run_args_static`,
`run_proxy_static`, `run_cel_static` (`RunPreOptRead2.lean`), `run_preOptRead_static`
(`RunPreOptRead.lean`), and `run_viewN_static`, `run_view_static_H` (`RunViewTop.lean`, from
`RunViewOf*.lean`).

The last two passes of the table also serve `+soft-emit`. `RunSoftRet.lean`, `RunSoftRest.lean` and
`RunSoftLeaves.lean` collect what `+run` toward `%done` leaves for each recorded call
(`s1All_static`, `RunS1Static.lean`). `proofs/Sound/Compile` reads it (`s1All_env`,
`FinSoftStatic.lean`) on the way to "`+soft-emit` returns" and to `DoneOK` of section 5.3.

## 9. Four facts that every arm keeps

Each of these is "if the property holds of the state before a call of `+run`, it holds after". Each is
proved with one lemma for every model function under `+run`, by a tactic that walks the text of the
definition and uses the lemmas of the functions it calls. There is no reasoning specific to a case.

| theorem | fact | read by |
|---|---|---|
| `walkBells` (`BellsWalk.lean`, both modes) | for any set `P` of bells: if the callee of every direct call and the bell of every `%mean` of the nomm is in `P`, and every bell named in the blocks and in the recorded soft calls before the call is in `P`, then every bell named in the blocks and in the recorded soft calls after it is in `P` | `BellsFinish.lean` here (`memberRes_bells`, `unaryDone_bells`), and through it `proofs/Sound/Optimizer` (`BellsPasses.lean`) and `proofs/Total` (`StrClosed.lean`): a straight calls only bells that have code |
| `walkNoSub` (`NoSubWalk.lean`) | at `mono` `\|` `+run` writes no `%csl`, `%csf`, `%jsp`, `%jsf` and no `%csm` with an atom key | the passes of section 8.3 (`RunBlkCel.lean`, `RunPreOptRead2.lean`) |
| `runLCS2_drop` (`DropWalk.lean`) | `+run` does not change `mode.gen` | `RunKeepsDrop.lean` here, and through it `proofs/Link` |
| `runLCS2_softQ` (`SoftRingWalk.lean`) | every recorded soft call that is no deferred `%mean` holds the ring of its own bell in `call.cole` | `proofs/Link` |

`BellsFinish.lean` continues `walkBells` through `+kerf`, `+coerce-lazy`, `+soft-done`, `+coerce-soft`
and `+to-straight`, up to the straight.

## 10. One older file: `ExecPath.lean`

`ExecPath.lean` was written before the model of `+run` existed. It gives the interpreter of compiled
code a small-step form (`run_iff_path`: a run returns `r` exactly when a path of single steps reaches an
end that returns `r`). The route of section 7 does not go through it. Its readers are four files of
`proofs/Sound/Optimizer` (`Opt.lean`, `OptAliasFin.lean`, `OptTrimSim.lean`, `PassFrame.lean`) and two of
`proofs/Total` (`SoftFold.lean`, `OptCarry/CompFrame.lean`).

## 11. A reading order

1. `Run.lean`: requests, `Run`, the world. Then `LawRun.lean`: `Fits`, the model function `runModel`,
   and the equation `eqRUN`. These two files hold almost no proof.
2. `RunLaw.lean` and `RunNext.lean` for `Post`, `PostN` and the form of the law that the induction
   carries. Their heads say why a first, simpler form of the law was too weak (it lacked premises: five
   small counterexamples are listed there).
3. One simple case in full: `RunOne.lean` (`[%1 k]` toward `%done` and `%pick`), then `RunSeven.lean`.
4. `RunClose.lean` for the induction and the two main theorems.
5. `RunSoft.lean`, then section 7.6 in its order, for the soft calls.
6. `RunEmptyTable.lean`, `RunVwDef.lean` and `RunViewTop.lean` for section 8.

## 12. What this sketch did not check

This sketch was written from the heads of the files and then checked against the sources in a second
pass. What the second pass covered: every quoted statement was compared with the source. Sections 3, 5,
6, 7.1, 7.5, 7.7, 8.1, 8.2, 9 and 10 were compared with the definitions and with the proofs they
describe. Every Hoon line number was looked up, and each named theorem was looked up in the list of
declarations that the final theorem reaches. What it did not cover:

1. The table of section 7.3 (the laws of the arms) and the lists of sections 7.2 and 7.6 are still from
   the first lines of each file. The second pass confirmed that every file exists and is used, and it
   read none of those proofs. A file may hold more than its line says.
2. In the table of section 7.4 the theorem that the induction cites for each case was looked up in the
   file named for it (the list under the table). The proofs of those theorems were not read. The worked
   case `[%7 p q]` is told from the Hoon and from the statement of `law_seven`, not from its proof.
3. The table of section 8.3 (the passes): the end theorems named under the table were found in the files
   named, and the proof of `walkGivesOptimizerInput` was read. The files of each pass were not.
4. The column "read by" of section 9 is from a search for the declarations that use each name. How they
   use it was not read.
5. Section 5.3: what `CallOK` asks of one recorded call was not read field by field.
6. The use of the plain theorems `cls_lawRUNSP_done` and `all_lawRUN_H_done` inside the backward
   direction (summary, 7.7) was traced by name only: `cls_lawRUNSP_done`, `runS_done_enter`,
   `fin_of_cls`, `finAtW_of_naryI`, `contractBwdT_naryI`. What the backward proof does with the law at
   that point was not read.
7. Some comments in the Lean files of this directory still carry the history of the work (names of
   sessions, dates, "since run 34"), and a comment may describe an earlier state of a file. Where a
   comment and this sketch differ on what a theorem says, the Lean statement decides.
8. After the second pass, the declarations that the final theorem does not use were deleted from the
   Lean files. A third pass then looked up every path and every name in backquotes of this sketch in
   the tree that was left, and the file counts are counts of that tree. It was a search by name and did
   not read the sections again.

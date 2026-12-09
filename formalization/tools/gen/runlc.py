#!/usr/bin/env python3
"""Write lemmas/Ska/CompRunLC.lean: runLCX, the one model of +run over a call law
(the case %2) and a hint law (the cases %11, %12, %mean), its abbrev runLCG at no
hint case, and runLC, the abbrev at callL (CompCall.lean), generated from the text
of runL and of the %6 arms sixNextFork, sixNextSimple, sixNextL of
CompLazyRun.lean, and the hint cases below (README Gaps 24).

Run from formalization/.  Every extraction and replacement asserts its count.

* sixNextForkC, sixNextSimpleC, sixNextLC: the %6 arms with the code table
  `cod` that +hinted reads (`noCode` in the originals), recursion to the copies.
* runLCX env call hint: the parameter `sup` of +run (the head of the
  composition the nomm is the tail of: `some p` for q of [7 p q], inherited
  elsewhere, as the Hoon's `$(nomm q.nomm, sup `p.nomm)` and
  `$(nomm ..., goal ...)` do), the code table `env.cod` in place of `noCode`,
  recursion to itself, the case %2 as `call` with the runs of p and q, and the
  hint cases at `hint = some (snd, mono)` (the catch-all `none` at
  `hint = none`).  runLCG env call is runLCX env call none; runLC env is
  runLCG env (callL env); runLCM and runLCMR are the abbrevs at callLM and
  callLMR; runLCHG env snd mono call is runLCX env call (some (snd, mono))
  (runlch.py).  tools/gen/runtext.py rebuilds the texts of runLCG and runLCHG.
"""
import re, sys

src = open('lemmas/Ska/CompLazyRun.lean').read()

def extract(start, end):
    i = src.index(start)
    assert src.count(start) == 1, start
    j = src.index(end, i)
    return src[i:j]

def rep(s, old, new, n):
    c = s.count(old)
    assert c == n, (old, c, n)
    return s.replace(old, new)

# the %6 arms
fork = extract('def sixNextFork [HoonMapKeys Map]', '/-- The simpler branch of the case `%6`')
simple = extract('def sixNextSimple [HoonMapKeys Map]', '/-- **The case `%6` of `run` for a goal `%next laz th`**')
six = extract('def sixNextL [HoonMapKeys Map]', '/-- **On a fork-free goal the case `%6` takes its simpler branch.** -/')
run = extract('def runL [HoonMapKeys Map] :', '/-- **The case `%6` of `runL` for a goal `%next`**')

fork = rep(fork, 'def sixNextFork [HoonMapKeys Map] (rp', 'def sixNextForkC [HoonMapKeys Map] (cod : Bell → Option Bool) (rp', 1)
fork = rep(fork, 'noCode', 'cod', 1)
simple = rep(simple, 'def sixNextSimple [HoonMapKeys Map] (rp', 'def sixNextSimpleC [HoonMapKeys Map] (cod : Bell → Option Bool) (rp', 1)
simple = rep(simple, 'noCode', 'cod', 1)
six = rep(six, 'def sixNextL [HoonMapKeys Map] (rp', 'def sixNextLC [HoonMapKeys Map] (cod : Bell → Option Bool) (rp', 1)
six = rep(six, 'sixNextL rp rq rr', 'sixNextLC cod rp rq rr', 2)
six = rep(six, 'sixNextFork rp rq rr', 'sixNextForkC cod rp rq rr', 1)
six = rep(six, 'sixNextSimple rp rq rr', 'sixNextSimpleC cod rp rq rr', 1)
assert 'noCode' not in six

run = rep(run, 'def runL [HoonMapKeys Map] : Nomm → CGoalL S → List Nat → CM Map (NextL S)',
          'def runLC [HoonMapKeys Map] (env : CallEnv) : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)', 1)
run = rep(run, '  | Nomm.n0 ', '  | _, Nomm.n0 ', 1)
run = rep(run, '  | Nomm.n1 ', '  | _, Nomm.n1 ', 1)
run = rep(run, '  | Nomm.', '  | sup, Nomm.', 7)
run = rep(run, 'sixNextL (runL p) (runL q) (runL r) p q r 3',
          'sixNextLC env.cod (runLC env sup p) (runLC env sup q) (runLC env sup r) p q r 3', 1)
run = rep(run, 'noCode', 'env.cod', 7)
run = rep(run, '      let nex ← runL q goal region\n      runL p nex.goal region',
          '      let nex ← runLC env (some p) q goal region\n      runL p nex.goal region', 1)
run = rep(run, 'runL ', 'runLC env sup ', 19)
run = rep(run, '  | _, _, _ => fun _ => Option.none',
          '  | sup, Nomm.n2 p q info, goal, region =>\n'
          '      callL env (runLC env sup p) (runLC env sup q) p q info sup goal region\n'
          '  | _, _, _, _ => fun _ => Option.none', 1)
assert 'runL ' not in run and 'noCode' not in run

# the hint cases of +run (lines 4269 to 4360), which runL answers with `none` (track M48: runlch.py's text)
HINT = '''  | some (snd, mono), sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then RUN sup q goal region else do
      let nex ← simpleNextL goal
      let nex ← pastIfL snd nex q region
      let epil ← emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩
      let nexFol ← RUN sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← lazyBound nexFol region
      let prol ← emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩
      pure ⟨nexFol.laz, jmp0 prol⟩
  | some (snd, mono), sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← RUN sup q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← pastL env.cod nexFol h region
        let nexToke ← RUN sup h (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        copyL nexToke nexFol.laz
      else do
      let nex ← simpleNextL goal
      let nex ← pastIfL snd nex q region
      let toke ← re
      let epil ← emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩
      let nexFol1 ← RUN sup q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← lazyBound nexFol1 region
      let prol ← emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩
      let nexToke ← RUN sup h (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      copyL nexToke nexFol2.laz
  | some (snd, mono), sup, Nomm.mean p b q body k, goal, region =>
      match meanKonst env b k with
      | Option.none =>
          if mono then do
            let nex ← simpleNextL goal
            let nex ← pastIfL snd nex q region
            let toke ← re
            let epil ← emit ⟨[], [Pole.hde Tag.mean toke body], Termin.hop nex.th⟩
            let nexFol1 ← RUN sup q (CGoalL.next nex.laz (jmp0 epil)) region
            let nexFol2 ← lazyBound nexFol1 region
            let prol ← emit ⟨[], [Pole.hdp Tag.mean toke body], Termin.hop nexFol2.th⟩
            let nexToke ← RUN sup p (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
            copyL nexToke nexFol2.laz
          else fun _ => Option.none
      | some n => do
          let subNed ← needOrdAllocRegs NeedOrd.none
          let nex ← simpleNextL goal
          let nex ← pastIfL snd nex q region
          let epil ← emit ⟨[], [Pole.hce n body], Termin.hop nex.th⟩
          let nexFol1 ← RUN sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← lazyBound nexFol1 region
          let prol ← emit ⟨[], [Pole.hcp n body], Termin.hop nexFol2.th⟩
          if !(snd p NeedOrd.none) then fun _ => Option.none else do
          let nexTrap ← RUN sup p (CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol)) region
          copyL nexTrap nexFol2.laz
  | some (snd, mono), sup, Nomm.n12 p q, goal, region => do
      let nex ← simpleNextL goal
      let (out, pro) ← kerf nex
      let rPath ← re
      let rRef ← re
      let oSpy ← emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩
      let nexPath ← RUN sup q (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← pastL env.cod nexPath p region
      let nexRef ← RUN sup p (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      copyL nexRef nexPath.laz
'''.replace('RUN', 'runLCX env call (some (snd, mono))')
assert HINT.count('runLCX env call (some (snd, mono)) ') == 12

# the one run: the text of runLC with the case %2 as `call` and the hint cases at `some (snd, mono)`
CALLT = ('(call : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →\n'
         '      Option (Bell × Option Noun) → Option Nomm → CGoalL S → List Nat → CM Map (NextL S))')
gen = rep(run, 'def runLC [HoonMapKeys Map] (env : CallEnv) : Option Nomm →',
          '/-- **The one run**: `runLC` with the case `%2` as `call` applied to the runs of `p` and `q`, and\n'
          'the hint cases of `+run` at `hint = some (snd, mono)` (`none` at `hint = none`).  Its abbrevs:\n'
          '`runLCG` (no hint case: `runLC`, `runLCM`, `runLCMR`) and `runLCHG` (`runLCH`, `runLCHR`). -/\n'
          'def runLCX [HoonMapKeys Map] (env : CallEnv)\n    ' + CALLT + ' :\n'
          '    Option ((Nomm → NeedOrd → Bool) × Bool) → Option Nomm →', 1)
gen = rep(gen, 'callL env (runLC env sup p) (runLC env sup q)', 'call (runLC env sup p) (runLC env sup q)', 1)
gen = rep(gen, 'runLC env ', 'runLCX env call hint ', 25)
gen = rep(gen, '  | sup, Nomm.', '  | hint, sup, Nomm.', 8)
gen = rep(gen, '  | _, Nomm.n0 ', '  | _, _, Nomm.n0 ', 1)
gen = rep(gen, '  | _, Nomm.n1 ', '  | _, _, Nomm.n1 ', 1)
gen = rep(gen, '  | _, _, _, _ => fun _ => Option.none', HINT + '  | _, _, _, _, _ => fun _ => Option.none', 1)

head = '''import lemmas.Ska.CompCall

/-!
# `run` with calls and hints: `runLCX`, `runLCG` and `runLC` (generated)

Written by `tools/gen/runlc.py` from the text of `runL`, `sixNextFork`,
`sixNextSimple` and `sixNextL` of `CompLazyRun.lean` and the hint cases of
`+run`; do not edit by hand.

* `pastIfL snd nex nom region`: `+past-if` (line 5153).  The sure need of
  the product goes to a block of its own past the hint's epilogue, unless its
  lock is small and `+sound` of `nom` holds of its ordered form; `snd` is
  `+sound` (`+sound-far` with the code table and depth `3`), a parameter of
  the hinted run (`SofModel.lean` has its model, `soundFar`).
* `meanKonst env b k`: `+mean-konst` (line 4627), the constant pushed for a
  deferred `%mean` instead of its arm: `k` when the arm's code entry is pure.
* `sixNextForkC`, `sixNextSimpleC`, `sixNextLC`: the arms of `%6` for a goal
  `%next` with the code table `cod` that `+hinted` reads (the originals
  pass `noCode`, which answers no callee).
* `runLCX env call hint sup`: `runL` with the case `%2` as `call` applied to
  the runs of `p` and `q` (the call law), the code table `env.cod` for
  `+past` and `+past-fork`, the parameter `sup` of `+run` (`some p` when `q`
  of `[7 p q]` is compiled, inherited everywhere else: the Hoon's
  `$(nomm q.nomm, sup `p.nomm)` and `$(nomm ..., goal ...)`, which keeps the
  sample's `sup`), and the hint law `hint`: at `some (snd, mono)` the cases
  of `+run` for hints (lines 4269 to 4360) with `+sound` `snd` and the flag
  `mono`, at `none` the answer `none` there.  The hint cases:
  * `n11s`: a tag that is not `hint-static` is `q` alone; a static one gets
    `+simple-next`, `+past-if`, the epilogue `%hse`, `q`, `+lazy-bound`, the
    prologue `%hsp`;
  * `n11d`: a tag that is not `hint-dynamic` is `q`, then (unless
    `+safe-nomm` of the clue) `+past` and the clue run with no need, `+copy`;
    a dynamic one is the static case with a register `toke`, `%hde`, `%hdp`,
    and the clue run last into `toke`;
  * `mean`: with `mono` and no constant (`+mean-konst`) the dynamic case for
    `%mean`; with a constant the same with `%hce`/`%hcp` and the trap run
    with no need; with `mono` `|` and no constant `none` (not modelled here:
    the deferred `%mean` with the soft calls of `+soft-new`/`+soft-bond`,
    which `runLCS2` has);
  * `n12`: `+simple-next`, `+kerf`, the block of `%spy`, the path then the
    reference.
* `runLCG env call`: `runLCX env call none`.  `runLC env`: `runLCG` at
  `callL env` (README Gaps 12.9).  `runLCM` (`CompRunLCM.lean`) and `runLCMR`
  (`CompRingRun.lean`) are the abbrevs at `callLM env mono` and
  `callLMR env mono`; `runLCHG env snd mono call` (`CompRunLCH.lean`) is
  `runLCX env call (some (snd, mono))`.  A site that unfolds one of them by
  name also names `runLCG` or `runLCHG`, and `runLCX`
  (`simp only [runLC, runLCG, runLCX]`).

On nomms without `%2` and hints `runLC` is `runL` (`runLC_eq`, `CompRunLCEq.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `+past-if`. -/
def pastIfL (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    CM Map (NextL S) :=
  if HoonSet.small nex.laz.sure.lok = true ∧ snd nom (needToOrd nex.laz.sure.ned) = true then
    pure nex else do
  let o ← emit ⟨[], [], Termin.hop nex.th⟩
  setTag o region
  pure ⟨mk Sure.bunt nex.laz.fork ((o, mk nex.laz.sure [] []) :: nex.laz.bond), jmp0 o⟩

/-- `+mean-konst`. -/
def meanKonst (env : CallEnv) (b : Bell) (k : Option Noun) : Option Noun :=
  match k with
  | Option.none => Option.none
  | some n => if env.pure b then some n else Option.none

'''
ABBREV = '''/-- **`runLCG env call`**: the run over the call law `call` with no hint case (`runLCX` at
`none`).  Its abbrevs: `runLC`, `runLCM`, `runLCMR`. -/
abbrev runLCG [HoonMapKeys Map] (env : CallEnv)
    ''' + CALLT + ''' :
    Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCX env call Option.none

/-- **`runLC env`**: the run over a call law at `callL env` (`CompCall.lean`). -/
abbrev runLC [HoonMapKeys Map] (env : CallEnv) : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCG env (callL env)

'''
tail = '''end Comp
end SkaModel
end Formalization
'''
out = head + fork + simple + six + gen + ABBREV + tail
open('lemmas/Ska/CompRunLC.lean', 'w').write(out)
print('wrote lemmas/Ska/CompRunLC.lean', len(out.splitlines()), 'lines')

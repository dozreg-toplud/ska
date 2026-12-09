#!/usr/bin/env python3
"""Write lemmas/Ska/CompRunLCH.lean: runLCHG env snd mono call, the model of +run
over a call law with the hint cases (%11 static and dynamic, %12, %mean; README Gaps 24),
the abbrev `runLCX env call (some (snd, mono))` of the one run of lemmas/Ska/CompRunLC.lean
(written by runlc.py, which holds the text of the hint cases; track M52), and runLCH env snd
mono, its abbrev at the call law `callLM env mono` (runLCHR env snd mono at `callLMR env mono`:
CompRingRunH.lean, by hand).  Also the hint cases of runLCS2 (below), from the text of
runLCHG that tools/gen/runtext.py rebuilds.

Run from formalization/.  Every extraction and replacement asserts its count.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runtext

def rep(s, old, new, n):
    c = s.count(old)
    assert c == n, (old, c, n)
    return s.replace(old, new)

R = 'runLCHG env snd mono call'
run = runtext.text('runLCHG')
hint = run[run.index('  | sup, Nomm.n11s tag q body, goal, region =>'):]
assert hint.count(R) == 12, hint.count(R)

head = """import lemmas.Ska.CompHintArms

/-!
# `run` with hints: `runLCHG` and `runLCH` (generated)

Written by `tools/gen/runlch.py`; do not edit by hand.  README Gaps 24.

* `runLCHG env snd mono call`: the one run `runLCX` (`CompRunLC.lean`) at the
  hint law `some (snd, mono)`: `runLCG env call` with the cases of `+run` for
  hints (lines 4269 to 4360, described in `CompRunLC.lean`), which `runLCG`
  answers with `none`, with `snd` (`+sound`, read by `+past-if` and by the case
  `%mean`) and `mono`.
* `runLCH env snd mono`: `runLCHG` at the call law `callLM env mono`;
  `runLCHR` (`CompRingRunH.lean`) is the one at `callLMR env mono`.

Their cases unfold by `runLCX`'s equations (`simp only [runLCH, runLCHG, runLCX]`).
On nomms without hints `runLCH` is `runLCM` (`runLCH_eq`, `CompHintEq.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **`runLCHG env snd mono call`**: the hinted run over the call law `call` (`runLCX` at
`some (snd, mono)`).  Its abbrevs: `runLCH`, `runLCHR`. -/
abbrev runLCHG [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool)
    """ + runtext.CALLT + """ :
    Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCX env call (some (snd, mono))

/-- **`runLCH env snd mono`**: the hinted run at the call law `callLM env mono` (`CompDirectM.lean`). -/
abbrev runLCH [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) :
    Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S) :=
  runLCHG env snd mono (callLM env mono)

end Comp
end SkaModel
end Formalization
"""
out = head
open('lemmas/Ska/CompRunLCH.lean', 'w').write(out)
print('wrote lemmas/Ska/CompRunLCH.lean', len(out.splitlines()), 'lines')


# The hint cases of the SOFT run `runLCS2` (lemmas/Ska/SccLoopSoft2.lean, hand-written, monad CMS;
# track I8, finding F3: the n-ary runs had no hint case): the same text at `mono` `|`, every step of
# CM lifted by `liftS`, `+kerf` as `kerfS` (it reads `soft.gen` through `+kern`), the recursive runs
# `runLCS2 env snd`.  The case `%mean` is the soft run's own text (track I9, `MEAN_SOFT` below): at
# `mono` `|` the trap is pushed with the need of its arm (`+callee-need`: `env.need`; `%hmp` / `%hme`
# with the registers, `%hcp` / `%hce` for a constant), and where the trap formula does not make that
# need by conses (`+sound`) the push is a soft call of kind `%mean` (`+soft-new` with `aux`, then
# `+soft-bond`), lines 4319 to 4352; `runLCH` / `runLCHR` have no `soft.gen` and stay `none` at a
# `%mean` with no constant.  Written to
# OUT/s2hint.lean when a directory is given (the manifest splices it between the markers
# `-- BEGIN gen runlch:s2hint` / `-- END gen runlch:s2hint`).
import re, sys, os
MEAN_SOFT = '''  | sup, Nomm.mean p b q body k, goal, region =>
      let konst := meanKonst env b k
      match (match konst with | some _ => some NeedOrd.none | Option.none => env.need b) with
      | Option.none => fun _ => Option.none
      | some bNed => do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let subV := flattenNeed subNed
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hce n body | Option.none => Pole.hme b subV body], Termin.hop nex.th⟩)
          let nexFol1 ← runLCS2 env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
            softBond nexArg0 region : CMS Map (NextL S))
          let nexTrap ← runLCS2 env snd sup p (CGoalL.next nexArg.laz nexArg.th) region
          liftS (copyL nexTrap nexFol2.laz)
'''
mean_all = hint[hint.index('  | sup, Nomm.mean p b q body k, goal, region =>'):hint.index('  | sup, Nomm.n12 p q, goal, region => do')]
assert mean_all.count(R + ' ') == 4, mean_all.count(R + ' ')
soft = rep(hint, mean_all, '@MEAN@\n', 1)
lines = []
nl = nk = nc = 0
for ln in soft.split('\n'):
    m = re.match(r'^(\s*let .* ← )(.*)$', ln)
    if m and m.group(2).startswith('kerf '):
        ln = m.group(1) + 'kerfS ' + m.group(2)[len('kerf '):]; nk += 1
    elif m and not m.group(2).startswith(R + ' '):
        ln = m.group(1) + 'liftS (' + m.group(2) + ')'; nl += 1
    elif re.match(r'^\s*copyL ', ln):
        i = ln.index('copyL')
        ln = ln[:i] + 'liftS (' + ln[i:] + ')'; nc += 1
    lines.append(ln)
assert (nl, nk, nc) == (17, 1, 3), (nl, nk, nc)
soft = '\n'.join(lines)
soft = rep(soft, R + ' ', 'runLCS2 env snd ', 8)
soft = rep(soft, '@MEAN@\n', MEAN_SOFT, 1)
assert 'runLCH' not in soft and 'mono' not in soft
if len(sys.argv) > 1:
    soft = '-- the hint cases of `+run` (written by tools/gen/runlch.py from the text of `runLCH`)\n' + soft
    open(os.path.join(sys.argv[1], 's2hint.lean'), 'w').write(soft)
    print('wrote s2hint.lean', len(soft.splitlines()), 'lines')

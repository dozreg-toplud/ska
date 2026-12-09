#!/usr/bin/env python3
"""Write the runner text `csxRun` of checks/Ska/RawInvCLCheckSix.lean (track D,
README Gaps 14 (b)): `runLC` of lemmas/Ska/CompRunLC.lean with every recursive
call `runLC env sup x` replaced by `csxWrap M Sel tag x K (csxRun M Sel K env sup x)`,
`tag` the number of the call site in textual order.
Usage: csxrun.py FORMALIZATION_DIR OUT"""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runtext
root, out = sys.argv[1], sys.argv[2]
# runLC is the abbrev `runLCG env (callL env)` (track M48): its text is runLCG's at that law
# (runtext.py: the one run `runLCX` at no hint case, track M52)
t = runtext.text('runLCG', root).rstrip('\n')
t = 'def runLC [HoonMapKeys Map] (env : CallEnv) : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)' + t[t.index('\n  | '):]
assert t.count('call (runLCG env call sup p)') == 1
t = t.replace('call (runLCG env call sup p)', 'callL env (runLCG env call sup p)').replace('runLCG env call ', 'runLC env ')
t = t.replace('def runLC [HoonMapKeys Map] (env : CallEnv) : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)',
  'def csxRun (M : Nat) (Sel : Nat → Nomm → Bool) (K : List (Nat × List Nat)) (env : CallEnv) : '
  'Option Nomm → Nomm → CGoalL LS → List Nat → CM FM (NextL LS)')
t = t.replace('CM Map', 'CM FM').replace('CGoalL S', 'CGoalL LS').replace('NextL S', 'NextL LS')
n = [0]
def sub(m):
    n[0] += 1
    return '(csxWrap M Sel %d %s K (csxRun M Sel K env %s %s))' % (n[0], m.group(2), m.group(1), m.group(2))
t = re.sub(r'runLC env (sup|\(some p\)) (\w+)', sub, t)
open(out, 'w').write(t + '\n')

#!/usr/bin/env python3
"""Write lemmas/Ska/CompLCMod.lean (the model of the run `LCMod` and
`lcModC`) and lemmas/Ska/CompLCModM.lean (`lcModM`).

Run from formalization/:  python3 tools/gen/lokr.py

* `LCMod S Map`: a call environment `env`, a run `run` and the equations of
  the cases `cons`, `%0`, `%1`, `%2` without a bell, `%3`, `%4`, `%5`, `%7`,
  `%10` of `run`, each the text of the case of `runLC` (CompRunLC.lean) with
  `run` for `runLC env`.  `runLC env` (`lcModC env`) and `runLCM env mono`
  (`lcModM env mono`, the case `%2` by `callLM_none`) meet them.
* CompLCMod.lean imports CompRunLC.lean only, so that track C's constructors
  of `LOKS` can be stated over any model where they stand (CompConsLS.lean
  to CompFourTop.lean: `XMd` over `Md : LCMod S Map`, `LOKSR`, `LOKSFR`,
  `JNewLSR`, `JNewLSFR` over a run, each original `X` the instance at
  `lcModC env`); `lcModM` needs CompRunLCM.lean and has its own file.
"""
import re, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runtext

MOD = 'lemmas/Ska/CompLCMod.lean'
MODM = 'lemmas/Ska/CompLCModM.lean'
RT = 'Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)'

# ---- the laws: the cases of `runLCG` (the one run `runLCX` of CompRunLC.lean at no hint case,
# runtext.py) with `run` for `runLCG env call`
cases = re.split(r'\n(?=  \| )', runtext.text('runLCG').rstrip('\n'))[1:]
BIND = {'cons': '(p q : Nomm)', 'n0': '(ax : Nat)', 'n1': '(k : Noun)', 'n3': '(p : Nomm)', 'n4': '(p : Nomm)',
        'n5': '(p q : Nomm)', 'n7': '(p q : Nomm)', 'n10': '(a : Nat) (v q : Nomm)'}
laws = []
for c in cases:
    m = re.match(r'  \| (\w+), Nomm\.(\w+)((?: \w+)*), (\w+), (\w+) =>(.*)', c, re.S)
    if not m or m.group(2) not in BIND:
        continue
    k, args, body = m.group(2), m.group(3), m.group(6)
    body = re.sub(r'\brunLCG env call\b', 'run', body).rstrip()
    assert 'runLC' not in body, k
    head = body.split('\n', 1)
    body = head[0].strip() + ('\n' + head[1] if len(head) > 1 else '')
    laws.append(f'  {k} : ∀ (sup : Option Nomm) {BIND[k]} (goal : CGoalL S) (region : List Nat),\n'
                f'    run sup (Nomm.{k}{args}) goal region = ({body})')
assert [l.split(' :')[0].strip() for l in laws] == ['cons', 'n0', 'n1', 'n3', 'n4', 'n5', 'n7', 'n10'], laws
laws.insert(3, '  n2 : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),\n'
               '    run sup (Nomm.n2 p q Option.none) goal region =\n'
               '      callL env (run sup p) (run sup q) p q Option.none sup goal region')

PRE = '''set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

'''
tail = '''end Comp
end SkaModel
end Formalization
'''

ARITY = {'cons': 5, 'n0': 4, 'n1': 4, 'n2': 5, 'n3': 4, 'n4': 4, 'n5': 5, 'n7': 5, 'n10': 6}
def model(name, args, run, doc, n2):
    fields = '\n'.join(f'  {k} {"_ " * c}:= rfl' if k != 'n2' else f'  n2 sup p q goal region := {n2}'
                       for k, c in ARITY.items())
    return f'/-- {doc} -/\ndef {name} {args} : LCMod S Map where\n  env := env\n  run := {run}\n{fields}\n'
MODDOC = '''import lemmas.Ska.CompRunLC

/-!
# A model of the run (generated)

Written by `tools/gen/lokr.py`; do not edit by hand.  `LCMod S Map`: a call
environment, a run, and the equations of the cases of the run that the
generic lemmas over it unfold (`cons`, `%0`, `%1`, `%2` without a bell, `%3`,
`%4`, `%5`, `%7`, `%10`), each the text of the case of `runLC`
(CompRunLC.lean) with `run` for `runLC env`.  `lcModC env` (`runLC env`)
meets them; `lcModM env mono` (`runLCM env mono`) is in CompLCModM.lean.  The
generic lemmas over it: track C's constructors of `LOKS` (`XMd`, from
CompSevenG.lean to CompFourTop.lean, each original `X` its instance at
`lcModC env`) and track D's frame and liveness arms (RawInvCLFrameRun.lean,
RawInvCLFrameCons.lean, RawInvCLRunL.lean, RawInvCLConsArm.lean,
RawInvCLTen.lean).
-/

'''
mod = (MODDOC + PRE + '''/-- **A model of the run**: a call environment, a run, and the equations of
the cases of the run that the generic lemmas unfold (the text of the cases of
`runLC`, with `run` for `runLC env`). -/
structure LCMod (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] where
  env : CallEnv
  run : ''' + RT + '\n' + '\n'.join(laws) + '\n\n'
       + model('lcModC', '(env : CallEnv)', 'runLC env', '**`runLC env` is a model of the run.**', 'rfl') + '\n'
       + tail)
open(MOD, 'w').write(mod)
print('wrote', MOD, len(mod.splitlines()), 'lines')

MODMDOC = '''import lemmas.Ska.CompLCMod
import lemmas.Ska.CompRunLCM

/-!
# `runLCM env mono` as a model of the run (generated)

Written by `tools/gen/lokr.py`; do not edit by hand.  `lcModM env mono`:
`runLCM env mono` meets the equations of `LCMod` (CompLCMod.lean), each by
`rfl` but `%2` without a bell (`callLM_none`).
-/

'''
modm = (MODMDOC + PRE
        + model('lcModM', '(env : CallEnv) (mono : Bool)', 'runLCM env mono',
                '**`runLCM env mono` is a model of the run** (`%2` without a bell: `callLM_none`).',
                'callLM_none env mono _ _ p q sup goal region') + '\n' + tail)
open(MODM, 'w').write(modm)
print('wrote', MODM, len(modm.splitlines()), 'lines')

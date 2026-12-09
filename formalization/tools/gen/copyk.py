#!/usr/bin/env python3
"""Write the runner text of checks/Ska/RawInvCLCheckLab.lean (track D, README
Gaps 14 (b)): runLC / runLCH and the helpers that hold a `copyL`
(copyAll, callL, callDM, callLM, sixNextForkC, sixNextSimpleC, sixNextLC)
with every copyL replaced by `copyK M`, the parameter M threaded through.
Usage: copyk.py FORMALIZATION_DIR OUT; the text goes between the markers
`-- BEGIN copyk.py` and `-- END copyk.py` of the check file."""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runtext
root = sys.argv[1]
out = sys.argv[2]

def defs(path, names):
    lines = open(root + '/' + path).read().split('\n')
    res = {}
    for n in names:
        start = None
        for i, l in enumerate(lines):
            if re.match(r'def ' + re.escape(n) + r'\b', l):
                start = i
                break
        assert start is not None, n
        j = start + 1
        while j < len(lines) and (lines[j] == '' and j + 1 < len(lines) and lines[j + 1].startswith(' ') or lines[j].startswith(' ')):
            j += 1
        res[n] = '\n'.join(lines[start:j])
    return res

src = {}
src.update(defs('lemmas/Ska/CompLazyRun.lean', ['copyAll']))
src.update(defs('lemmas/Ska/CompCall.lean', ['callL']))
src.update(defs('lemmas/Ska/CompDirectM.lean', ['callDM', 'callLM']))
src.update(defs('lemmas/Ska/CompRunLC.lean', ['sixNextForkC', 'sixNextSimpleC', 'sixNextLC']))
# the texts of runLCG and runLCHG: the one run `runLCX` at its two hint laws (runtext.py, track M52)
src['runLCG'] = runtext.text('runLCG', root).rstrip('\n')
src['runLCHG'] = runtext.text('runLCHG', root).rstrip('\n')
# runLC and runLCH are abbrevs at a call law (track M48): their texts are the generic runs' at that law
def atLaw(t, head, gen, law, inst):
    t = head + t[t.index('\n  | '):]
    assert t.count('call (%s sup p)' % gen) == 1
    return t.replace('call (%s sup p)' % gen, '%s (%s sup p)' % (law, gen)).replace(gen + ' ', inst + ' ')
src['runLC'] = atLaw(src.pop('runLCG'), 'def runLC [HoonMapKeys Map] (env : CallEnv) : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)',
                     'runLCG env call', 'callL env', 'runLC env')
src['runLCH'] = atLaw(src.pop('runLCHG'), 'def runLCH [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)',
                      'runLCHG env snd mono call', 'callLM env mono', 'runLCH env snd mono')
order = ['copyAll', 'callL', 'callDM', 'callLM', 'sixNextForkC', 'sixNextSimpleC', 'sixNextLC', 'runLC', 'runLCH']
ren = order + ['copyL']
def tr(t):
    def sub(m):
        n = m.group(1)
        return (n if n != 'copyL' else 'copy') + 'K M'
    t = re.sub(r'\b(' + '|'.join(ren) + r')\b(?!\.)', sub, t)
    t = re.sub(r'^def (\w+)K M', r'def \1K (M : Nat)', t, flags=re.M)
    return t
body = '\n\n'.join(tr(src[n]) for n in order)
open(out, 'w').write(body + '\n')

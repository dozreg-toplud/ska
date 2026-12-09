"""The texts of the run `runLCG env call` (`runLCX env call none`) and of the hinted run
`runLCHG env snd mono call` (`runLCX env call (some (snd, mono))`), rebuilt from the one run
`runLCX` of lemmas/Ska/CompRunLC.lean (written by runlc.py; track M52) as if each were a
definition of its own: the column `hint` dropped, the hint cases kept for `runLCHG` and the
catch-all for `runLCG`.  For the generators that read a run's text (copyk, csxrun, lokr,
runlch, sixnxu).  `text(name, root)` is the text from `def name` to the last case."""
import os, re

CALLT = ('(call : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →\n'
         '      Option (Bell × Option Noun) → Option Nomm → CGoalL S → List Nat → CM Map (NextL S))')
RT = 'Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)'
HEAD = {'runLCG': 'def runLCG [HoonMapKeys Map] (env : CallEnv)\n    ' + CALLT + ' : ' + RT,
        'runLCHG': 'def runLCHG [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool)\n    '
                   + CALLT + ' : ' + RT}
REC = {'runLCG': 'runLCG env call ', 'runLCHG': 'runLCHG env snd mono call '}

def text(name, root='.'):
    src = open(os.path.join(root, 'lemmas/Ska/CompRunLC.lean')).read()
    a = src.index('def runLCX [HoonMapKeys Map]')
    b = src.index('\n/-- **`runLCG env call`**', a)
    cases = re.split(r'\n(?=  \| )', src[a:b].rstrip())[1:]
    out = []
    for c in cases:
        m = re.match(r'  \| (hint|_|some \(snd, mono\)), ', c)
        assert m, c[:60]
        if c.startswith('  | _, _, _, _, _ =>'):
            if name == 'runLCG': out.append('  | _, _, _, _ =>' + c[len('  | _, _, _, _, _ =>'):])
            continue
        if m.group(1) == 'some (snd, mono)' and name == 'runLCG': continue
        c = '  | ' + c[m.end():]
        out.append(c.replace('runLCX env call hint ', REC[name]).replace('runLCX env call (some (snd, mono)) ', REC[name]))
    t = HEAD[name] + '\n' + '\n'.join(out) + '\n'
    assert 'runLCX' not in t
    return t

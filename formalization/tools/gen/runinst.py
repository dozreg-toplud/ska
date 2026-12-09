"""Instances of a declaration stated over a run `R` whose `%2` is `callLM env
true` of the runs of its parts (the hypothesis `hR`): the direct-call lemmas
`runR_cal`, `callLBR_runF`, `lokSR_directF` (CompDirectMCal.lean),
`runR_tailP`, `tailR_doneF` (CompDirectMTailP.lean).  Imported by
`tools/gen/loksm.py` (the instances at `runLCM env true`) and
`tools/gen/lokh.py` (at `runLCH env snd true`); `hR` holds by `rfl` for both.

`rinst(gname, iname, subs, note)`: the statement of `gname` with the binders
`R` and `hR` dropped, named `iname`, with the replacements `subs` (each
`(old, new, count)`, counted), and the proof `gname` applied to the explicit
binders (`hR` by `rfl`).
"""
import re
from lokclosure import decls, split_decl, binders

RT = '    {R : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)}\n'
LAW = ('    (hR : ∀ sup p q info goal region,\n'
       '      R sup (Nomm.n2 p q info) goal region = callLM env true (R sup p) (R sup q) p q info sup goal region)\n')


def wrap(head, args, ind='    ', width=118):
    """`head a1 a2 ...`, broken into lines of at most `width` characters"""
    lines, cur = [], head
    for a in args:
        if len(cur) + 1 + len(a) > width:
            lines.append(cur)
            cur = ind + a
        else:
            cur += ' ' + a
    return '\n'.join(lines + [cur])


def rinst(gname, iname, subs, note):
    doc, stmt, proof = split_decl(decls[gname][2])
    assert stmt.count(RT) == 1 and stmt.count(LAW) == 1, gname
    args = [('(fun _ _ _ _ _ _ => rfl)' if x == 'hR' else x)
            for br, names, ty in binders(stmt) if br == '(' for x in names]
    st = stmt.replace(RT, '').replace(LAW, '')
    st = st.replace(f'theorem {gname} ', f'theorem {iname} ', 1)
    st = st.replace(' (env : CallEnv)\n    {P', ' (env : CallEnv) {P').replace(' {env : CallEnv}\n    {P', ' {env : CallEnv} {P')
    st = st.replace(' {env : CallEnv}\n    {sup', ' {env : CallEnv} {sup')
    for old, new, count in subs:
        n = len(re.findall(old, st))
        assert n == count, (gname, old, n, count)
        st = re.sub(old, new, st)
    assert not re.search(r'\bR\b|\bhR\b', st), (gname, 'R left')
    return f'/-- {note} -/\n' + st.rstrip() + ' :=\n' + wrap('  ' + gname, args) + '\n'

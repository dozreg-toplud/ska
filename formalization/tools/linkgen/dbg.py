# usage (from formalization/): python3 tools/linkgen/dbg.py TABLE 'ARM-NAME-PART' [ROUNDS]  -> lemmas/Link/Gen/TABLE/Dbg.lean
# (written by track L2M as S/l2m/kit/dbg2.py, from track PIL's first dbg.py; in the tree since 2026-12-23; run it through
# tools/linkgen/where.sh) The generated L2.lean with every proof but the named theorem's replaced by
# `sorry`; in the named one the loop `l2_rounds N (any_goals (first | A1 | A2 ..))` is rewritten so that it REPORTS
# (track PS, run two): the loop becomes `l2_why ROUNDS GOALS (first | A1 | A2 ..) then (THE LINES AFTER THE LOOP)`
# of lemmas/Link/L2Why.lean, which runs the same alternatives in the same way for ROUNDS rounds (default: N; 0: the
# state before the loop), says how often each alternative fired and failed and what it cost, runs the steps after
# the loop on each goal that is left (a goal they close is no stop), and then, for the first GOALS goals that are
# left after both, WHY each alternative does not fire there: its error (a name out of scope, a side condition left,
# a resource limit), and the errors of the alternatives of every `first` inside it.  Then the goals are traced.
# The lines are in the build log with `L2WHY` in front.  GOALS is `L2WHY` of the environment (default 5).
# L2WHY=0: the copy of before: every alternative that fires prints `ALT k` (and the round prints `ROUND`), and the
# state is traced after the loop; no report.
import sys, re, os
table, part = sys.argv[1], sys.argv[2]
rounds = sys.argv[3] if len(sys.argv) > 3 else None
why = os.environ.get('L2WHY', '5')
if not re.fullmatch(r'\d+', why): sys.exit('L2WHY is a number of goals (0: no report)')
L = open('lemmas/Link/Gen/%s/L2.lean' % table, encoding='utf8').read().split('\n')
def split_alts(s):
    out = []; depth = 0; cur = ''
    i = 0
    while i < len(s):
        c = s[i]
        if c in '([': depth += 1
        if c in ')]': depth -= 1
        if depth == 0 and s[i:i+3] == ' | ':
            out.append(cur); cur = ''; i += 3; continue
        cur += c; i += 1
    out.append(cur)
    return out
out = []; i = 0
while i < len(L):
    l = L[i]
    j = i
    while j > 0 and not re.match(r'(theorem|instance|example) ', L[j]) and L[j].strip() != '': j -= 1
    # the head of a proof: the statement's last line (PIL's dbg.py took a line indented by six for a :
    # the statement of a pure gate ends in such a line, so its proof was left whole)
    if l.rstrip().endswith(':= by') and re.match(r'(theorem|instance|example) ', L[j]) and all(x.startswith('    ') for x in L[j + 1:i + 1]):
        mine = part in L[j]
        out.append(l); i += 1
        body = []
        while i < len(L) and L[i].strip() != '':
            body.append(L[i]); i += 1
        if not mine: out.append('  sorry')
        else:
            if not any(b.startswith('  l2_rounds') for b in body):
                # (track PIL, run eleven) a proof with no loop (the trap of `+run` from its per-constructor statements,
                # `cases` of its entry): the body as it stands, its errors are the report
                out += body
                continue
            k = max(x for x, b in enumerate(body) if b.startswith('  l2_rounds'))
            m = re.match(r'  l2_rounds (\d+) \(any_goals \(first \| (.*)\)\)$', body[k])
            if why != '0':
                # the reporting loop: the alternatives as they stand, and the steps of the script after the loop
                # (its tail) as they stand; it traces the goals that are left after both and gives them up itself
                body[k] = '  l2_why %s %s (first | %s)' % (rounds or m.group(1), why, m.group(2))
                tail = body[k + 1:]
                if tail:
                    body[k] += ' then ('
                    tail[-1] += ')'
                out += body[:k + 1] + tail
                continue
            alts = split_alts(m.group(2))
            for n, a in enumerate(alts): print('ALT %d: %s' % (n, a[:150]))
            new = ' | '.join('((%s); trace "ALT %d")' % (a, n) for n, a in enumerate(alts))
            body[k] = '  l2_rounds %s ((any_goals (first | %s)); trace "ROUND")' % (rounds or m.group(1), new)
            out += body[:k + 1] + ['  all_goals (trace_state; sorry)']
        continue
    if l.startswith('#print axioms') or l.startswith('  have := @') : i += 1; continue
    out.append(l); i += 1
if why != '0':
    k0 = max(i for i, l in enumerate(out[:60]) if l.startswith('import '))
    out[k0 + 1:k0 + 1] = ['import lemmas.Link.L2Why']
open('lemmas/Link/Gen/%s/Dbg.lean' % table, 'w', encoding='utf8').write('\n'.join(out))

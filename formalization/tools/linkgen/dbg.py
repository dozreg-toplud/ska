# usage (from formalization/): python3 tools/linkgen/dbg.py TABLE 'ARM-NAME-PART' [ROUNDS]  -> lemmas/Link/Gen/TABLE/Dbg.lean
# (written by track L2M as S/l2m/kit/dbg2.py, from track PIL's first dbg.py; in the tree since 2026-12-23; run it through
# tools/linkgen/where.sh) The generated L2.lean with every proof but the named theorem's replaced by
# `sorry`; in the named one the loop `l2_rounds N (any_goals (first | A1 | A2 ..))` is rewritten so that every
# alternative that fires prints `ALT k` (and the round prints `ROUND`), the loop runs ROUNDS rounds (default: N),
# and the state is traced after it.  With ROUNDS = 0 the loop is cut out and the state is traced before it.
import sys, re
table, part = sys.argv[1], sys.argv[2]
rounds = sys.argv[3] if len(sys.argv) > 3 else None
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
            k = max(x for x, b in enumerate(body) if b.startswith('  l2_rounds'))
            m = re.match(r'  l2_rounds (\d+) \(any_goals \(first \| (.*)\)\)$', body[k])
            alts = split_alts(m.group(2))
            for n, a in enumerate(alts): print('ALT %d: %s' % (n, a[:150]))
            new = ' | '.join('((%s); trace "ALT %d")' % (a, n) for n, a in enumerate(alts))
            body[k] = '  l2_rounds %s ((any_goals (first | %s)); trace "ROUND")' % (rounds or m.group(1), new)
            out += body[:k + 1] + ['  all_goals (trace_state; sorry)']
        continue
    if l.startswith('#print axioms') or l.startswith('  have := @') : i += 1; continue
    out.append(l); i += 1
open('lemmas/Link/Gen/%s/Dbg.lean' % table, 'w', encoding='utf8').write('\n'.join(out))

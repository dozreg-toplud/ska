# usage (from formalization/): python3 proofs/generated/tools/linkgen/trace-file.py TABLE 'ARM-NAME-PART' [ROUNDS]  -> proofs/generated/Link/TABLE/Dbg.lean
# (run it through proofs/generated/tools/linkgen/where-stops.sh).  It writes the generated second-fact text of the table with every
# proof but the named theorem's replaced by `sorry`; in the named one the loop `link_rounds N (any_goals (first | A1 | A2 ..))`
# is rewritten so that it REPORTS: the loop becomes `link_why ROUNDS GOALS (first | A1 | A2 ..) then (THE LINES AFTER THE LOOP)`
# of proofs/Link/Support/SecondFactWhy.lean, which runs the same alternatives in the same way for ROUNDS rounds (default: N; 0: the
# state before the loop), says how often each alternative fired and failed and what it cost, runs the steps after
# the loop on each goal that is left (a goal they close is no stop), and then, for the first GOALS goals that are
# left after both, WHY each alternative does not fire there: its error (a name out of scope, a side condition left,
# a resource limit), and the errors of the alternatives of every `first` inside it.  Then the goals are traced.
# The lines are in the build log with `LINKWHY` in front.  GOALS is `LINKWHY` of the environment (default 5).
# LINKWHY=0: the copy of before: every alternative that fires prints `ALT k` (and the round prints `ROUND`), and the
# state is traced after the loop; no report.
# THE WORD `sorry` IN THIS SCRIPT: it is written only into the temporary copy Dbg.lean, in place of the proofs that are
# not traced, so that their statements stay available while one proof is elaborated.  where-stops.sh deletes that
# copy after the run, and no file of the repository uses the word: no proof here is given up.
import sys, re, os
table, part = sys.argv[1], sys.argv[2]
rounds = sys.argv[3] if len(sys.argv) > 3 else None
why = os.environ.get('LINKWHY', '5')
if not re.fullmatch(r'\d+', why): sys.exit('LINKWHY is a number of goals (0: no report)')
L = open('proofs/generated/Link/%s/SecondFact.lean' % table, encoding='utf8').read().split('\n')
if not any(re.match(r'(theorem|instance|example) ', l) for l in L):
    # the table is one module per entry (secondfact.py, `write_modules`): the entry that holds the named theorem
    import glob
    hits = []
    for f in sorted(glob.glob('proofs/generated/Link/%s/SecondFact/*.lean' % table)):
        t = open(f, encoding='utf8').read().split('\n')
        if any(part in l for l in t if re.match(r'(theorem|instance|example) ', l)): hits.append((f, t))
    if len(hits) != 1:
        sys.exit('trace-file.py: %d entry modules of %s hold a theorem with %s in its name: %s' % (len(hits), table, part, ' '.join(f for f, _ in hits)[:400]))
    print('the entry module: ' + hits[0][0])
    L = hits[0][1]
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
    # the head of a proof: the statement's last line ends in `:= by` (the indentation is no test: the
    # statement of a pure gate ends in a line indented by six)
    if l.rstrip().endswith(':= by') and re.match(r'(theorem|instance|example) ', L[j]) and all(x.startswith('    ') for x in L[j + 1:i + 1]):
        mine = part in L[j]
        out.append(l); i += 1
        body = []
        while i < len(L) and L[i].strip() != '':
            body.append(L[i]); i += 1
        # the proof stands inside `link_no_info ( .. )` (no info trees in a build): traced, it is a plain block
        if len(body) >= 2 and body[0] == '  link_no_info (' and body[-1] == '  )': body = body[1:-1]
        if not mine: out.append('  sorry')
        else:
            if not any(b.startswith('  link_rounds') for b in body):
                # a proof with no loop (the trap of `+run` from its per-constructor statements,
                # `cases` of its entry): the body as it stands, its errors are the report
                out += body
                continue
            k = max(x for x, b in enumerate(body) if b.startswith('  link_rounds'))
            m = re.match(r'  link_rounds (\d+) \(any_goals \(first \| (.*)\)\)$', body[k])
            if why != '0':
                # the reporting loop: the alternatives as they stand, and the steps of the script after the loop
                # (its tail) as they stand; it traces the goals that are left after both and fails on them itself
                body[k] = '  link_why %s %s (first | %s)' % (rounds or m.group(1), why, m.group(2))
                tail = body[k + 1:]
                if tail:
                    body[k] += ' then ('
                    tail[-1] += ')'
                out += body[:k + 1] + tail
                continue
            alts = split_alts(m.group(2))
            for n, a in enumerate(alts): print('ALT %d: %s' % (n, a[:150]))
            new = ' | '.join('((%s); trace "ALT %d")' % (a, n) for n, a in enumerate(alts))
            body[k] = '  link_rounds %s ((any_goals (first | %s)); trace "ROUND")' % (rounds or m.group(1), new)
            out += body[:k + 1] + ['  all_goals (trace_state; sorry)']
        continue
    if l.startswith('#print axioms') or l.startswith('  have := @') : i += 1; continue
    out.append(l); i += 1
if why != '0':
    k0 = max(i for i, l in enumerate(out[:60]) if l.startswith('import '))
    out[k0 + 1:k0 + 1] = ['import proofs.Link.Support.SecondFactWhy']
open('proofs/generated/Link/%s/Dbg.lean' % table, 'w', encoding='utf8').write('\n'.join(out))

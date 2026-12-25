# proofs/generated/tools/linkgen/spec-call-all-paste.py SPEC AFTER BEFORE TEXT [FROM]: a step of spec-call-all.sh.  Replaces, in
# the spec file SPEC, the lines behind the one line that starts with AFTER, down to the first later line that starts
# with BEFORE (to the end of the file where BEFORE is empty), by the text of the file TEXT; with FROM, by that text
# from its first line that starts with FROM.  Refuses where AFTER is not the start of exactly one line.
import sys
spec, after, before, text = sys.argv[1:5]
frm = sys.argv[5] if len(sys.argv) > 5 else None
L = open(spec, encoding='utf8').read().split('\n')
ia = [i for i, l in enumerate(L) if l.startswith(after)]
if len(ia) != 1: sys.exit('%s: %d lines start with %r' % (spec, len(ia), after))
i = ia[0] + 1
if before:
    jb = [j for j in range(i, len(L)) if L[j].startswith(before)]
    if not jb: sys.exit('%s: no line starts with %r behind %r' % (spec, before, after))
    j = jb[0]
else:
    j = len(L)
N = open(text, encoding='utf8').read().rstrip('\n').split('\n')
if frm:
    k = [n for n, l in enumerate(N) if l.startswith(frm)]
    if len(k) != 1: sys.exit('%s: %d lines start with %r' % (text, len(k), frm))
    N = N[k[0]:]
open(spec, 'w', encoding='utf8').write('\n'.join(L[:i] + N + L[j:]) + ('\n' if not before else ''))
print(spec, 'lines', i + 1, 'to', j, 'replaced by', len(N))

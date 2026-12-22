#!/usr/bin/env python3
"""libat.py: the library of the laws as an instance of the section (track BWD, 2026-12-23).  Run in formalization/.
  tools/libat/libat.py line FILE..   adds `variable {libS : Lib} [LibAt libS]` after the imports of each FILE that
                                     imports lemmas.Run.Model.Ska.CompDirect (transitively) and has no such line
  tools/libat/libat.py fix LOG       reads the log of a `lake build` and repairs its two mechanical errors (below);
                                     prints what it did and the errors it does not know.  Build again, repeat.

A file of laws opens with the line.  A declaration then takes `{libS} [LibAt libS]` exactly when its statement (or
the body of a def) names the library, i.e. `libT` or a definition that takes it; nothing else changes.

The two errors that `fix` repairs:
 A. `@name a ..` where `name` now takes the library and its instance first ("is expected to have type Lib"):
    `@name _ _ a ..`.
 B. "failed to synthesize LibAt ?m": a proof uses a lemma about the library while its own statement does not
    name one, so no library is in scope.  It gets `haveI : LibAt libRow := <>` as its first line (`libRow` is the
    library of the executed rows; any library would do, the fact proved does not depend on it).
B is right ONLY for a fact that does not mention the library (a fact of the compiler's output read off a law).
If the statement SHOULD be about the library, the error means the statement lost it: name `libT` in the
statement, do not add the `haveI`.  Never write a global `instance : LibAt ..`."""
import re, sys, os, collections, functools
T = '.'
LINE = 'variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]\n'
ROOT = 'lemmas.Run.Model.Ska.CompDirect'
imps = {}
def get(m):
    if m not in imps:
        p = os.path.join(T, m.replace('.', '/') + '.lean')
        imps[m] = re.findall(r"^import ([\w.]+)", open(p).read(), re.M) if os.path.exists(p) else []
    return imps[m]
sys.setrecursionlimit(100000)
@functools.lru_cache(None)
def reach(m): return m == ROOT or any(reach(i) for i in get(m))
def addline(p):
    s = open(p).read()
    if LINE in s or 'Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩\n' in s.split('/-!')[0]: return False
    ms = list(re.finditer(r"^import [^\n]*\n", s, re.M))
    if not ms: return False
    e = ms[-1].end()
    open(p, 'w').write(s[:e] + '\n' + LINE + s[e:]); return True
if len(sys.argv) < 3 or sys.argv[1] not in ('line', 'fix'):
    print(__doc__); sys.exit(1)
if sys.argv[1] == 'line':
    for f in sys.argv[2:]:
        m = os.path.normpath(f)[:-5].replace('/', '.')
        if m == ROOT: print('skip (the model file)', f)
        elif not reach(m): print('skip (does not import the class)', f)
        elif addline(f): print('line added', f)
        else: print('has it', f)
    sys.exit(0)
log = sys.argv[2]; out = sys.argv[3] if len(sys.argv) > 3 else os.devnull
STOP = re.compile(r'^(error|warning|info|trace)[: ]|^[ℹ✔✖⚠]|^Some required|^- lemmas')
HAVE = 'haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩'
L = open(log).read().split('\n')
A = collections.defaultdict(set); Bs = collections.defaultdict(set); other = []
errfiles = collections.Counter()
for i, l in enumerate(L):
    m = re.match(r'error: (lemmas/[^:]+\.lean):(\d+):(\d+): (.*)', l)
    if not m: continue
    blk = [m.group(4)]
    for x in L[i + 1:i + 60]:
        if STOP.match(x): break
        blk.append(x)
    blk = '\n'.join(blk); p = m.group(1); errfiles[p] += 1
    if blk.startswith('Application type mismatch') and re.search(r'but is expected to have type\n  Lib\n(of sort `Type` )?in the application\n  @', blk):
        A[p].add((int(m.group(2)), int(m.group(3))))
    elif 'failed to synthesize' in blk and re.search(r'^\s*(Comp\.|Formalization\.SkaModel\.Comp\.)?LibAt \?', blk, re.M):
        Bs[p].add(int(m.group(2)))
    else: other.append((p, l[:170]))
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|instance|abbrev|example)\b')
def split_stmt(text, start=0):
    depth = 0; i = start; n = len(text)
    while i < n:
        c = text[i]
        if c == '-' and text[i:i + 2] == '--':
            j = text.find('\n', i); i = n if j < 0 else j; continue
        if c == '/' and text[i:i + 2] == '/-':
            j = text.find('-/', i); i = n if j < 0 else j + 2; continue
        if c in '([{⟨': depth += 1
        elif c in ')]}⟩': depth -= 1
        elif c == ':' and text[i:i + 2] == ':=' and depth == 0: return i
        i += 1
    return -1
nA = nB = 0; fixedfiles = set()
for p in set(A) | set(Bs):
    path = os.path.join(T, p)
    lines = open(path).read().split('\n')
    for (ln, col) in sorted(A[p], reverse=True):
        s = lines[ln - 1]; lines[ln - 1] = s[:col] + '_ _ ' + s[col:]
        open(out, 'a').write(f'A {p}:{ln}:{col}\n'); nA += 1; fixedfiles.add(p)
    heads = set()
    for ln in Bs[p]:
        i = ln - 1
        while i >= 0 and not DECL.match(lines[i]): i -= 1
        if i < 0: other.append((p, f'B no declaration above line {ln}')); continue
        heads.add(i)
    for i in sorted(heads, reverse=True):
        text = '\n'.join(lines[i:])
        k = split_stmt(text)
        pm = re.search(r'\n\s*\| [^\n]*=>', text)
        if k < 0 or (pm and pm.start() < k):
            # a declaration by pattern matching: the instance goes on the line before each failing tactic
            for ln in sorted((x for x in Bs[p] if x - 1 > i and not any(i < j <= x - 1 for j in heads)), reverse=True):
                cur = lines[ln - 1]; ind = re.match(r'[ \t]*', cur).group(0)
                if lines[ln - 2].strip() == HAVE: other.append((p, f'B again at line {ln}')); continue
                lines.insert(ln - 1, ind + HAVE)
                open(out, 'a').write(f'B* {p}:{ln} {cur.strip()[:80]}\n'); nB += 1; fixedfiles.add(p)
            continue
        rest = text[k + 2:]
        if HAVE in rest[:200]: other.append((p, f'B again at line {i + 1}')); continue
        if re.match(r' by[ \t]*\n', rest):
            e = k + 2 + rest.index('\n') + 1
            ind = re.match(r'[ \t]*', text[e:]).group(0)
            new = text[:e] + ind + HAVE + '\n' + text[e:]
        elif re.match(r' by ', rest):
            new = text[:k + 2] + ' by\n  ' + HAVE + '\n  ' + rest[4:]
        else:
            new = text[:k + 2] + '\n  ' + HAVE + '\n ' + rest
        lines[i:] = new.split('\n')
        open(out, 'a').write(f'B {p}:{i + 1} {lines[i][:90]}\n'); nB += 1; fixedfiles.add(p)
    open(path, 'w').write('\n'.join(lines))
other = [o for o in other if o[0] not in fixedfiles]
print('fixed A', nA, 'B', nB, 'other', len(other), 'in files', len(set(o[0] for o in other)))
for o in other[:40]: print('OTHER', o[1])

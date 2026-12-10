#!/usr/bin/env python3
# usage: python3 tools/run/split.py CLOSURE.tsv OLDREV [--also MODULE:NAME].. [--drop-open MODULE:NAMESPACE].. [--subst MODULE::OLD::NEW].. [--opts-file FILE] [--apply] [--copy OUTDIR PREFIX SKIP.tsv [--whole REGEX]..]   (from formalization/: moves the declarations of CLOSURE.tsv out of their files into lemmas/Run/Model/, the old file importing the new one; without --apply it only reports; --copy writes COPIES of the declarations that SKIP.tsv does not hold into OUTDIR as modules PREFIX.*, and edits no file of the tree)
"""CLOSURE.tsv is the output of tools/run/closure_tail.lean, made on a built tree at the git revision OLDREV:
name, kind, module, first line, last line of every constant that the root file depends on.  For a file that
changed since OLDREV the lines are carried over to the present text by a line diff.

A module `lemmas.A.B` gets `lemmas/Run/Model/A/B.lean` (a module `checks.A.B` gets `lemmas/Run/Model/Checks/A/B.lean`)
with: the imports (the Model files of every module of the closure that the old file imports, directly or not),
the commands that set the context (namespace, section, end, open, variable, universe, set_option, local ..) and
the declarations of the closure, in the order of the old file.  The old file loses those declarations and gains
one import.  `core/` is never edited: its modules are imported as they are."""
import sys, re, os, subprocess, collections, difflib

MODEL = 'lemmas.Run.Model'

def path(m):
    return m.replace('.', '/') + '.lean'

def model_name(m, prefix=MODEL):
    parts = m.split('.')
    if parts[0] == 'lemmas':
        return prefix + '.' + '.'.join(parts[1:])
    if parts[0] == 'checks':
        return prefix + '.Checks.' + '.'.join(parts[1:])
    raise ValueError(m)

IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)')

def imports_of(text):
    out = []
    for line in text.split('\n'):
        g = IMPORT.match(line)
        if g and g.group(1) not in out:
            out.append(g.group(1))
    return out

def read_closure(p):
    rows = [l.rstrip('\n').split('\t') for l in open(p, encoding='utf-8') if l.strip()]
    return [r for r in rows if len(r) == 5]

def old_text(rev, f):
    r = subprocess.run(['git', 'show', f'{rev}:formalization/{f}'], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None

def line_map(old, new):
    """old line number (1-based) -> new line number, for lines of equal blocks; for a changed line the nearest."""
    a, b = old.split('\n'), new.split('\n')
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    m = {}
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == 'equal':
            for k in range(i2 - i1):
                m[i1 + k + 1] = (j1 + k + 1, True)
        else:
            for k in range(i2 - i1):
                m[i1 + k + 1] = (min(j1 + k, max(j2 - 1, j1)) + 1, False)
    return m

STARTERS = ('namespace ', 'section', 'end', 'open ', 'variable', 'universe ', 'set_option ', 'local ',
            'attribute [local', 'noncomputable section', '@[expose] public section', 'public section',
            '@[expose] section')
SCOPES = ('namespace ', 'section ', 'noncomputable section', '@[expose] public section', 'public section',
          '@[expose] section')

def is_context(line):
    if not line or line[0].isspace():
        return False
    if line.rstrip().endswith(' in'):
        return False
    if line.startswith('end'):
        return line.rstrip() == 'end' or line.startswith('end ')
    if line.startswith('section'):
        return line.rstrip() == 'section' or line.startswith('section ')
    return line.startswith(STARTERS)

def find_decl(text, name):
    """The lines of the declaration `name` in the present text (for a declaration that the old tree did not have
    in this file): from its doc comment to the line before the next command at column 0."""
    L = text.split('\n')
    hits = [i for i, s in enumerate(L) if re.match(r'^(@\[[^\]]*\]\s*)?(def|abbrev|structure|inductive|theorem|instance)\s+' + re.escape(name) + r'\b', s)]
    assert len(hits) == 1, (name, hits)
    a = hits[0]
    if a > 0 and L[a - 1].rstrip().endswith('-/'):
        k = a - 1
        while not L[k].startswith('/--'):
            k -= 1
        a = k
    b = hits[0] + 1
    while b < len(L) and (not L[b].strip() or L[b][0].isspace() or L[b].startswith(('termination_by', 'decreasing_by', 'where', 'deriving', '|'))):
        b += 1
    while not L[b - 1].strip():
        b -= 1
    return (a + 1, b)

def extent_from(L, a):
    """The last line of the declaration that starts at line `a` (1-based; a doc comment or the declaration)."""
    k = a - 1
    if L[k].startswith('/--'):
        while not L[k].rstrip().endswith('-/'):
            k += 1
        k += 1
    b = k + 1
    while b < len(L) and (not L[b].strip() or L[b][0].isspace() or L[b].startswith(('termination_by', 'decreasing_by', 'where', 'deriving', '|'))):
        b += 1
    while not L[b - 1].strip():
        b -= 1
    return b

def plan_module(m, ranges, text):
    """ranges: set of (a, b) 1-based inclusive in the present text.  Returns (moved line set, def body lines)."""
    L = text.split('\n')
    n = len(L)
    need = [False] * (n + 2)
    for a, b in ranges:
        for i in range(a, b + 1):
            need[i] = True
    # a declaration's `open .. in` / `set_option .. in` prefix lines
    for a, b in sorted(ranges):
        i = a - 1
        while i >= 1 and L[i - 1].rstrip().endswith(' in') and not L[i - 1][0:1].isspace() and \
                L[i - 1].startswith(('open ', 'set_option ')):
            need[i] = True
            i -= 1
    # mutual blocks and the scope stack
    dead = [False] * (n + 2)
    incomment = [False] * (n + 2)
    k = 1
    while k <= n:
        if L[k - 1].startswith('/-'):
            e = k
            while e <= n and '-/' not in L[e - 1]:
                e += 1
            for i in range(k, min(e, n) + 1):
                incomment[i] = True
            k = e + 1
        else:
            k += 1
    stack = []
    mutual = {}   # line of `mutual` -> line of its `end`
    scopes = []   # (first line, last line) of every namespace and section
    for i in range(1, n + 1):
        s = L[i - 1]
        if incomment[i]:
            continue
        if s.startswith('mutual') and s.rstrip() == 'mutual':
            stack.append(('mutual', i))
        elif s.rstrip() == 'section' or s.startswith(SCOPES):
            stack.append(('scope', i))
        elif s.rstrip() == 'end' or s.startswith('end '):
            if stack:
                k, j = stack.pop()
                if k == 'mutual':
                    mutual[j] = i
                else:
                    scopes.append((j, i))
    mut_lines = set()
    for j, e in mutual.items():
        inside = [need[i] for i in range(j + 1, e)]
        mut_lines.update((j, e))
        if any(inside):
            for i in range(j, e + 1):
                # the whole block moves: every declaration of a mutual block is in the closure, or the block breaks
                need[i] = True
    # block comments at column 0 (module docs) are not commands
    k = 1
    while k <= n:
        if L[k - 1].startswith('/-') and not need[k]:
            e = k
            while e <= n and '-/' not in L[e - 1]:
                e += 1
            for i in range(k, min(e, n) + 1):
                dead[i] = True
            k = e + 1
        else:
            k += 1
    # a namespace or section that holds no declaration of the closure is left out with its variables
    for j, e in scopes:
        if not any(need[i] for i in range(j, e + 1)):
            for i in range(j, e + 1):
                dead[i] = True
    out = []
    i = 1
    while i <= n:
        s = L[i - 1]
        if dead[i]:
            i += 1
            continue
        if need[i]:
            out.append(s)
            i += 1
            continue
        if i in mut_lines:
            i += 1
            continue
        if is_context(s):
            out.append(s)
            i += 1
            while i <= n and L[i - 1][:1].isspace() and L[i - 1].strip() and not need[i]:
                out.append(L[i - 1])
                i += 1
            continue
        if not s.strip() and out and out[-1].strip():
            out.append('')
        i += 1
    moved = {i for i in range(1, n + 1) if need[i]}
    return moved, out

def squeeze(lines):
    out = []
    for s in lines:
        if not s.strip() and out and not out[-1].strip():
            continue
        out.append(s)
    while out and not out[-1].strip():
        out.pop()
    return out

def main():
    args = sys.argv[1:]
    while '--opts-file' in args:             # more options, one token a line
        i = args.index('--opts-file')
        args[i:i + 2] = [s for s in open(args[i + 1], encoding='utf-8').read().split('\n') if s]
    apply = '--apply' in args
    if apply:
        args.remove('--apply')
    copy = None
    if '--copy' in args:
        i = args.index('--copy')
        copy = (args[i + 1], args[i + 2], args[i + 3])
        del args[i:i + 4]
    drop = collections.defaultdict(set)   # module -> namespaces that its Model file must not open
    while '--drop-open' in args:
        i = args.index('--drop-open')
        m_, n_ = args[i + 1].split(':')
        drop[m_].add(n_)
        del args[i:i + 2]
    subst = collections.defaultdict(list)   # module -> (old, new) replacements in its Model file
    while '--subst' in args:
        i = args.index('--subst')
        m_, o_, n_ = args[i + 1].split('::')
        subst[m_].append((o_, n_))
        del args[i:i + 2]
    whole = []                               # (copy mode) modules whose present text is copied whole: regenerated data
    while '--whole' in args:
        i = args.index('--whole')
        whole.append(args[i + 1])
        del args[i:i + 2]
    also = []
    while '--also' in args:
        i = args.index('--also')
        also.append(tuple(args[i + 1].split(':')))
        del args[i:i + 2]
    rows = read_closure(args[0])
    rev = args[1]
    skip = set()
    if copy:
        skip = {r[0] for r in read_closure(copy[2])}
    byname = {r[0]: r for r in rows}
    mods = collections.defaultdict(set)      # module -> ranges in OLD text
    orphan = collections.defaultdict(list)
    allmods = set()
    for n, k, m, a, b in rows:
        if m == '_root' or m.startswith('core.'):
            continue
        allmods.add(m)
        if n in skip:
            continue
        if a == '-':
            p = re.sub(r'^_private\.[\w.]+?\.0\.', '', n)
            while '.' in p:
                p = p.rsplit('.', 1)[0]
                q = byname.get(p)
                if q and q[3] != '-' and q[2] == m:
                    mods[m].add((int(q[3]), int(q[4])))
                    break
            else:
                orphan[m].append(n)
        else:
            mods[m].add((int(a), int(b)))
    cores = sorted({r[2] for r in rows if r[2].startswith('core.')})
    # the present text, and the old ranges carried over
    text, ranges = {}, {}
    for m in sorted(allmods):
        f = path(m)
        new = open(f, encoding='utf-8').read()
        text[m] = new
        old = old_text(rev, f)
        if old is None or old == new:
            ranges[m] = set(mods[m])
            continue
        if any(re.search(w, m) for w in whole):
            ranges[m] = {(0, 0)}
            continue
        lm = line_map(old, new)
        rs = set()
        for a, b in mods[m]:
            (na, ea), (nb, eb) = lm[a], lm[b]
            if not (ea and eb):
                if not ea:
                    print(f"NOTE {m}: lines {a}-{b} of {rev} are not in the present text (first line changed): dropped")
                    continue
                nb = extent_from(new.split(chr(10)), na)
                print(f"NOTE {m}: lines {a}-{b} of {rev} changed; taken as {na}-{nb} of the present text: "
                      f"{new.split(chr(10))[na - 1][:60]!r} .. {new.split(chr(10))[nb - 1][:40]!r}")
            rs.add((na, nb))
        ranges[m] = rs
    for m, name in also:
        allmods.add(m)
        if m not in text:
            text[m] = open(path(m), encoding='utf-8').read()
            ranges[m] = set()
        ranges[m].add(find_decl(text[m], name))
    # the import closure of each module among the modules of the closure
    imps = {m: imports_of(text[m]) for m in allmods}
    cache = {}
    def trans(m):
        if m in cache:
            return cache[m]
        cache[m] = set()
        seen, todo = set(), list(imps.get(m) or (imports_of(open(path(m), encoding='utf-8').read()) if os.path.exists(path(m)) else []))
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            if x in imps:
                todo.extend(imps[x])
            elif os.path.exists(path(x)):
                todo.extend(imports_of(open(path(x), encoding='utf-8').read()))
        cache[m] = seen
        return seen
    total_moved = 0
    report = []
    for m in sorted(allmods):
        if not ranges[m] and not orphan[m]:
            continue
        if any(re.search(w, m) for w in whole):
            L0 = text[m].split('\n')
            last0 = max([i for i, s in enumerate(L0) if IMPORT.match(s)], default=-1)
            moved, body = set(range(last0 + 2, len(L0) + 1)), L0[last0 + 1:]
        else:
            moved, body = plan_module(m, ranges[m], text[m])
        if drop[m]:
            body2 = []
            for ln in body:
                if ln.startswith('open ') and '(' in ln and ln.split()[1] in drop[m]:
                    continue
                if ln.startswith('open ') and '(' not in ln:
                    toks = [t for t in ln.split()[1:] if t not in drop[m]]
                    if not toks:
                        continue
                    ln = 'open ' + ' '.join(toks)
                body2.append(ln)
            body = body2
        if copy:
            # `open NS (a b ..)`: only the names that the closure holds
            body2 = []
            for ln in body:
                g = re.match(r'^open (\S+) \(([^)]*)\)\s*$', ln)
                if g:
                    ns = g.group(1)
                    keep = [x for x in g.group(2).split() if any(n == ns + '.' + x or n.endswith('.' + ns + '.' + x) for n in byname)]
                    if not keep:
                        continue
                    ln = f"open {ns} ({' '.join(keep)})"
                body2.append(ln)
            body = body2
        is_mod = text[m].lstrip().startswith('module')
        t = trans(m)
        prefix = copy[1] if copy else MODEL
        deps = sorted(model_name(x, prefix) for x in t if x in allmods and (ranges.get(x) or not copy))
        if copy:
            # a copy stands on the Model file of its own module and of every module below it
            deps = sorted(set(deps) | {x for x in t if x.startswith(MODEL + '.')} |
                          ({model_name(m)} if os.path.exists(path(model_name(m))) else set()))
        core_deps = sorted(x for x in t if x in cores)
        other = [x for x in imps[m] if not os.path.exists(path(x))]
        imp = 'public import' if is_mod else 'import'
        head = (['module', ''] if is_mod else []) + [f'{imp} {x}' for x in core_deps + other + deps]
        what = 'copied from' if copy else 'moved from'
        head += ['', f'/-! Definitions {what} `{path(m)}` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that',
                 'the statements of `lemmas/Run` depend on, with no proof about them.' + (' -/' if not copy else
                 '  A COPY for a test: the tree is not edited. -/'), '']
        deftext = '\n'.join(head + squeeze(body)) + '\n'
        for o_, n_ in subst[m]:
            assert deftext.count(o_) >= 1, (m, o_)
            deftext = deftext.replace(o_, n_)
        L = text[m].split('\n')
        priv = [i for i in sorted(moved) if re.match(r'^(@\[[^\]]*\]\s*)?private ', L[i - 1])]
        syn = [i + 1 for i, s in enumerate(L) if (i + 1) not in moved and
               re.match(r'^(scoped |local )?(notation|infix|infixl|infixr|prefix|postfix|macro|syntax|macro_rules|elab|declare_syntax_cat)\b', s)]
        total_moved += len(moved)
        report.append((m, len(L), len(moved), len(orphan[m]), priv, syn))
        if copy:
            out = os.path.join(copy[0], path(model_name(m, prefix)))
            os.makedirs(os.path.dirname(out), exist_ok=True)
            open(out, 'w', encoding='utf-8').write(deftext)
        elif apply:
            out = path(model_name(m))
            os.makedirs(os.path.dirname(out), exist_ok=True)
            open(out, 'w', encoding='utf-8').write(deftext)
            rest = [s for i, s in enumerate(L) if (i + 1) not in moved]
            last = max([i for i, s in enumerate(rest) if IMPORT.match(s)], default=-1)
            rest.insert(last + 1, f'{imp} {model_name(m)}')
            open(path(m), 'w', encoding='utf-8').write('\n'.join(rest))
    for m, n, mv, orp, priv, syn in report:
        flag = (f"  PRIVATE at {priv}" if priv else '') + (f"  SYNTAX left at {syn}" if syn else '') + \
               (f"  {orp} constants with no range" if orp else '')
        print(f"{n:6d} {mv:6d}  {m}{flag}")
    print(f"{len(report)} files, {total_moved} lines {'copied' if copy else 'moved' if apply else 'to move'}; core modules imported whole: {cores}")

main()

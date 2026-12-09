"""Track C's constructors of `LOKS` / `LOKSF` / `JNewLS` / `JNewLSF` and the
`DoneOK` lemmas at the top, stated once over any model of the run (`LCMod`,
CompLCMod.lean) where they stand (CompSevenG.lean to CompFourTop.lean): each
`X` is `XMd` over `Md : LCMod S Map` (`runLC_x` is `runMd_x`; `LOKS`,
`LOKSF`, `JNewLS`, `JNewLSF` are `LOKSR`, ... over a run `R`), followed by
the original `X`, its instance at `lcModC env` (`runLC env`).
`tools/gen/loksm.py` writes the instances for `runLCM env true`.  Imported by
it and by the generators that read the original text (`original_text`).

* `decls[name] = (file base, first line, text)` over lemmas/Ska/*.lean.
* `gens`: every declaration over a model in FILES, by its original name.
* `copy`: the originals `X` of FILES that are there with their generic
  `gname(X)` (the instances nothing used are gone), in the order of FILES
  (import order) and of the lines.  `LOKS` itself is not in it (EXISTING).
* `original_text(X)`: the text of the generic declaration with the model
  mapped back (`Md.run` -> `runLC env`, the names `XMd` -> `X`, the weak
  kind of a part -> the old one in the statement); exact up to the proof
  steps that read the kind (`pastL_pure _ _ h` reads `(h _)`,
  `totalC_of_minkEq h` reads `h`), which a reader patches itself.
* `convert(X, ...)`: the instance of `X` for another run (tools/gen/loksm.py
  for `runLCM env true`, tools/gen/lokh.py for `runLCH env snd true`): the
  statement of `X` with the run and the names substituted (counted), the
  proof the declaration over the model at that run's model.
"""
import re, glob, os

EXISTING = {'LOKS': 'LOKSM', 'runLC': 'runLCM'}
# the source files in import order (a copy is emitted in this order)
FILES = ['CompRunLC', 'CompRunLCEq', 'CompSevenG', 'CompIndirect', 'CompNCFour', 'CompConsCallTop',
         'CompCallTreeTop', 'CompConsLS', 'CompConsLSCall', 'CompSevenLS', 'CompFourLS', 'CompConsLSF',
         'CompThreeLS', 'CompFiveLS', 'CompOneLS', 'CompFourTop']
CONS_OUT = lambda n, fn: ('cons' in n and n.startswith(('lokS_', 'jNewLS')))

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
                  r'(theorem|def|structure|lemma|abbrev|inductive)\s+([^\s(:{\[]+)')
STOP = re.compile(r'^(/-!|end |section|namespace|variable|open |set_option|macro|local macro|syntax|attribute|'
                  r'/--|theorem|def|structure|lemma|abbrev|inductive|@\[|private|noncomputable|example|#)')

decls = {}
for fn in sorted(glob.glob('lemmas/Ska/*.lean')):
    base = os.path.basename(fn)[:-5]
    lines = open(fn).read().split('\n')
    i = 0
    while i < len(lines):
        m = DECL.match(lines[i])
        if not m:
            i += 1
            continue
        s = i
        if s > 0 and lines[s - 1].rstrip().endswith('-/'):
            k = s - 1
            while k >= 0 and not lines[k].startswith('/--'):
                k -= 1
            if k >= 0:
                s = k
        j = i + 1
        while j < len(lines) and not STOP.match(lines[j]):
            j += 1
        name = m.group(2)
        if base in FILES:
            assert name not in decls or decls[name][0] not in FILES, ('duplicate', name)
        if name not in decls or base in FILES:
            decls[name] = (base, s, '\n'.join(lines[s:j]).rstrip() + '\n')
        i = j

def strip(text):
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
def refs(text):
    return {t for t in IDENT.findall(strip(text)) if t in decls}

def gname(n):
    """the name of `n` over a model"""
    if n.startswith('runLC_'):
        return 'runMd_' + n[len('runLC_'):]
    if '.' in n:
        a, b = n.split('.', 1)
        return gname(a) + '.' + b
    if n in ('LOKS', 'LOKSF', 'JNewLS', 'JNewLSF'):
        return n + 'R'
    return n + 'Md'

# the kind of a part (the old one)
KIND = re.compile(r'\((\w+)\.pure = true ∧ MinkEq lib (\w+) (\w+) \1\) ∨ hinted env\.cod \1 = some true')

def kind_of(n):
    """'thm', 'def' or 'structure'"""
    for l in decls[n][2].split('\n'):
        m = DECL.match(l)
        if m:
            return {'theorem': 'thm', 'lemma': 'thm', 'def': 'def', 'abbrev': 'def', 'structure': 'structure'}[m.group(1)]
    raise ValueError(n)

OPEN = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}
def split_decl(text):
    """(doc, statement, proof) of a declaration's text: the doc comment, the text from the keyword to the first `:=`
    (or ` where` of a structure) at depth 0, and the rest from that `:=` on."""
    doc = ''
    if text.startswith('/--'):
        k = text.index('-/') + 2
        doc, text = text[:k], text[k:].lstrip('\n')
    depth = 0
    i = 0
    while i < len(text):
        ch = text[i]
        if ch in OPEN:
            depth += 1
        elif ch in OPEN.values():
            depth -= 1
        elif depth == 0 and text.startswith(':=', i):
            return doc, text[:i], text[i:]
        elif depth == 0 and text.startswith(' where\n', i):
            return doc, text[:i], text[i:]
        i += 1
    raise ValueError('no := in ' + text[:80])

def binders(stmt):
    """the binder groups before the type's colon at depth 0: list of (bracket, names, type)"""
    m = DECL.match(stmt)
    t = stmt[m.end():]
    out = []
    depth = 0; cur = None
    for i, ch in enumerate(t):
        if ch in OPEN:
            if depth == 0:
                cur = i
            depth += 1
        elif ch in OPEN.values():
            depth -= 1
            if depth == 0:
                g = t[cur:i + 1]
                inner = g[1:-1]
                if ':' in inner:
                    nm, ty = inner.split(':', 1)
                    out.append((g[0], nm.split(), ty.strip()))
                else:
                    out.append((g[0], [], inner.strip()))
        elif depth == 0 and ch == ':':
            break
    return out

def ungname(g):
    """the original name of a declaration `g` over a model (`gname` backwards), or None"""
    if g.startswith('runMd_'):
        return 'runLC_' + g[len('runMd_'):]
    if '.' in g:
        a, b = g.split('.', 1)
        u = ungname(a)
        return u and u + '.' + b
    if g in ('LOKSR', 'LOKSFR', 'JNewLSR', 'JNewLSFR'):
        return g[:-1]
    return g[:-2] if g.endswith('Md') else None

# every declaration over a model in FILES, by its original name (the instance may have been dropped as unused)
gens = {ungname(g): g for g, (b, s, t) in decls.items() if b in FILES and ungname(g)}
assert all(gname(n) == g for n, g in gens.items())
copy = [n for n in gens if n not in EXISTING and n in decls and decls[n][0] == decls[gens[n]][0]]
copy.sort(key=lambda n: (FILES.index(decls[n][0]), decls[n][1]))

RT = 'Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)'
WEAK = re.compile(r'\(\(∀ \(nex : NextL S\) \(region : List Nat\), \(pastL env\.cod nex (\w+) region : CM Map \(NextL S\)\) = '
                  r'pure nex\) ∧ TotalC lib (\w+) (\w+)\) ∨ hinted env\.cod \1 = some true')


def original_text(n):
    """the text of `n` (or of `LOKS`) read from its generic declaration, the model mapped back"""
    g = gname(n)
    text = decls[g][2]
    if kind_of(g) == 'thm':
        text = re.sub(r'\bN Md\.run\b', 'N env', text)
        text = re.sub(r'\b(JNewLSF?R) \(S := S\) \(Map := Map\) Md\.run\b', r'\1 (S := S) (Map := Map) env', text)
        text = re.sub(r'\bMd\.run\b', 'runLC env', text)
        text = re.sub(r'\bMd\.env\.cod\b', 'env.cod', text)
        text = text.replace('(Md : LCMod S Map)', '(env : CallEnv)').replace('{Md : LCMod S Map}', '{env : CallEnv}')
        text = re.sub(r'(?<![.\w])Md\b', 'env', text)
        text = WEAK.sub(r'(\1.pure = true ∧ MinkEq lib \2 \3 \1) ∨ hinted env.cod \1 = some true', text)
    else:
        text = text.replace(f'(R : {RT})', '(env : CallEnv)')
        text = re.sub(r'(?<![.\w])R\b', 'runLC env', text)
    for r in sorted({x for x in gens if '.' not in x}, key=lambda x: -len(gname(x))):
        text = re.sub(r"(?<![A-Za-z0-9_.'])" + re.escape(gname(r)) + r"(?![A-Za-z0-9_'])", r, text)
    return text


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


def instance(n, text, gen, run, mod):
    """the copy `text` (statement and proof) of `n` with the proof replaced by the declaration over the model at
    `mod` (a relation: the relation over a run at `run`)"""
    doc, stmt, proof = split_decl(text)
    note = f'/-- (Generated by `tools/gen/{gen}.py`: `{n}` for `{run}`, an instance of `{gname(n)}`.) -/\n'
    bs = binders(stmt)
    k = kind_of(n)
    if k == 'thm':
        named, args = [], []
        for br, names, ty in bs:
            if br == '(':
                for x in names:
                    args.append(f'({mod})' if x == 'env' else f'(kindW {x})' if KIND.fullmatch(ty) else x)
            elif br == '{' and 'env' in names:
                named.append(f'(Md := {mod})')
        return note + stmt + ':=\n' + wrap('  ' + gname(n), named + args) + '\n'
    args = [f'({run})' if 'env' in names else x for br, names, ty in bs for x in (names or ['?'])]
    assert '?' not in args, n
    if k == 'structure':
        assert stmt.startswith('structure '), n
        stmt = 'abbrev ' + stmt[len('structure '):]
    return note + stmt.rstrip() + ' :=\n' + wrap(f'  {gname(n)} (S := S) (Map := Map)', args) + '\n'


def convert(n, subs, rename, gen, run, mod):
    """(the instance of `n` for `run`, the counts): the statement of `n` with each (key, regex, replacement) of
    `subs` and each name `X` of `rename` as `rename[X]`, counted; no `runLC` left (asserted)"""
    doc, stmt, proof = split_decl(decls[n][2])
    text = stmt + proof
    counts = {}
    for key, rx, rp in subs:
        text, c = rx.subn(rp, text)
        if c:
            counts[key] = c
    assert not re.findall(r'\brunLC\b', text), ('runLC left in', n)
    tot = 0
    for r in sorted(rename, key=len, reverse=True):
        text, c = re.subn(r"(?<![A-Za-z0-9_.'])" + re.escape(r) + r"(?![A-Za-z0-9_'])", rename[r], text)
        tot += c
    counts['names'] = tot
    return instance(n, text, gen, run, mod), counts

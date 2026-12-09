"""The closure of track C's constructors of `LOKS` / `LOKSF` / `JNewLS` /
`JNewLSF` and of the `DoneOK` lemmas at the top: the declarations that
`tools/gen/lokr.py` states over any model of the run (`LCMod`, the generic
file `CompLSR.lean`) and of which `tools/gen/loksm.py` writes the instances
for `runLCM env true`.  Imported by both (no output of its own).

* The declarations are the closure of ROOTS: every declaration of FILES that
  a copied one names (outside comments) and whose text names `runLC` or a
  copied declaration.  References are followed only into FILES.  `LOKS` and
  `runLC` themselves are not in the closure.
* `decls[name] = (file base, first line, text)`; `copy` is the closure in the
  order of FILES (import order) and of the lines.
"""
import re, glob, os

ROOTS = ['LOKS.toF', 'JNewLS.toF',
         'lokS_consF', 'jNewLSF_cons', 'lokS_consS', 'jNewLS_cons', 'lokS_consH', 'jNewLS_consH',
         'lokS_indirectF', 'jNewLS_indirectF', 'lokS_sevenF', 'jNewLSF_seven', 'lokS_seven', 'jNewLS_seven',
         'lokS_four', 'jNewLS_four', 'lokS_three', 'jNewLS_three', 'lokS_five', 'jNewLS_five',
         'lokS_doneF', 'done_of_lokSF', 'four_doneB', 'three_doneB', 'five_doneB']
EXISTING = {'LOKS': 'LOKSM', 'runLC': 'runLCM'}
TYPES = ['LOKS', 'LOKSF', 'JNewLS', 'JNewLSF', 'JNewL']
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

reach, stack = set(), list(ROOTS)
while stack:
    n = stack.pop()
    if n in reach or n not in decls or decls[n][0] not in FILES:
        continue
    reach.add(n)
    stack.extend(refs(decls[n][2]))
need = set(TYPES)
changed = True
while changed:
    changed = False
    for n in reach:
        if n not in need and (re.search(r'\brunLC\b', strip(decls[n][2])) or
                              any(r in need for r in refs(decls[n][2]) if r != n)):
            need.add(n)
            changed = True
copy = [n for n in need if n in reach and n not in EXISTING]
for n in copy:
    assert decls[n][0] in FILES, ('source file not in FILES', n, decls[n][0])
copy.sort(key=lambda n: (FILES.index(decls[n][0]), decls[n][1]))

def gname(n):
    """the name of `n` over a model (CompLSR.lean)"""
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

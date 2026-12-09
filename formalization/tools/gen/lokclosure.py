"""Track C's constructors of `LOKS` / `LOKSF` / `JNewLS` / `JNewLSF` and the
`DoneOK` lemmas at the top, stated once over any model of the run (`LCMod`,
CompLCMod.lean) where they stand (CompSevenG.lean to CompFourTop.lean): each
`X` is `XMd` over `Md : LCMod S Map` (`runLC_x` is `runMd_x`; `LOKS`,
`LOKSF`, `JNewLS`, `JNewLSF` are `LOKSR`, ... over a run `R`), followed by
the original `X`, its instance at `lcModC env` (`runLC env`).
Imported by tools/gen/loksm.py (`decls`, `strip`) and by the generators that
read the original text (`original_text`).

* `decls[name] = (file base, first line, text)` over lemmas/Ska/*.lean.
* `gens`: every declaration over a model in FILES, by its original name.
* `original_text(X)`: the text of the generic declaration with the model
  mapped back (`Md.run` -> `runLC env`, the names `XMd` -> `X`, the weak
  kind of a part -> the old one in the statement); exact up to the proof
  steps that read the kind (`pastL_pure _ _ h` reads `(h _)`,
  `totalC_of_minkEq h` reads `h`), which a reader patches itself.
"""
import re, glob, os

# the source files in import order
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

def kind_of(n):
    """'thm', 'def' or 'structure'"""
    for l in decls[n][2].split('\n'):
        m = DECL.match(l)
        if m:
            return {'theorem': 'thm', 'lemma': 'thm', 'def': 'def', 'abbrev': 'def', 'structure': 'structure'}[m.group(1)]
    raise ValueError(n)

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


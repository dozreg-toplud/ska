#!/usr/bin/env python3
"""Write lemmas/Compiler/CompRunHint{Res,Leaf,Cons,Five,Ten,SixS,SixN,SixF,
SixL,SixAll}.lean: copies of track K's case lemmas of +run against
`runLCM env true msup` (`CompRunR*.lean`, themselves made by `runr.py`)
against the model with hints `runLCHR env snd mo msup` (README Gaps 25).

Track K14 (2026-12-04): `mo` (the `mono` of the model) is a VARIABLE of the output, so one
text serves `mono` `&` and `|`: where the rules below say `env snd true` read `env snd mo`.
No case of these files reads `mono` but the indirect call, which `callLMR_noneH` (written at
the head of the first file) and the rule `monorfl` settle at either value.
The case lemmas of the hint-free constructors are then usable on parts that
hold hints.  The originals are not changed; rerun after they change.  Run
from formalization/.

Every declaration `n` of the copied files is renamed `nH` (and so are its
uses).  The rules are textual and each asserts its count per file
(`--counts` prints them, to update `EXPECT` after a change upstream):

* model: `runLCM (S := ..) (Map := ..) env true` and `runLCM env true` ->
  the same with `runLCHR .. env snd true`; `runLCM` in simp sets and
  `unfold` -> `runLCHR`; the two model equations of `CompRunRBase.lean`
  (`runLCM_n2_none`, `runLCM_cons_done`) are copied as `runLCHR_n2_none`,
  `runLCHR_cons_done` at the head of the first file;
* parts: `PartR env msup` -> `PartH env snd msup` (`CompRunHintS.lean`),
  `SixPartsR env msup` -> `SixPartsRH env snd mo msup` (the structure gets the
  parameter `snd`);
* every file gets `variable {snd : Nomm → NeedOrd → Bool}`.

THREADED IN PLACE (K13, 2026-12-01, README Gaps 19 (h)): the link lemmas are
copied from their THREADED forms (`CompRunT*.lean`, made by `runt.py` from the
same `CompRunR*.lean`; `comp_run_n7T` of `CompRunTClass.lean` for
`comp_run_n7CR`), so the copies thread the rest (`CompRunAtXT .. X Y`, a first
binder `hYk : YOk X Y`), under the same names `nH`: each declaration of `TN`
is replaced by the chunk of its `nT` before the renaming, `PartRT env msup ctx
X Y p region` becomes `PartRTR env msup ctx X Y p region (runLCHR env snd true
msup)`, and the run-free threaded steps (`cr6s_s01T`, `cr6s_s01_gT`,
`cr6f_s03T`, `cr6l_eqT`) are used from `CompRunTSix*.lean`.  A caller with no
miss takes `Y = (· = ·)` (`yOk_eq`, `partH_iff`).  Rerun after `runt.py`.
"""
import re, sys

D = 'lemmas/Compiler/'
COUNTS = '--counts' in sys.argv
FILES = ['Res', 'Leaf', 'Cons', 'Five', 'Ten', 'SixS', 'SixN', 'SixF', 'SixL', 'SixAll']
SRC = {f: open(D + 'CompRunR%s.lean' % f).read() for f in FILES}

# the threaded link lemmas: R name -> the chunk of its threaded copy (`runt.py`)
TN = {
    'Leaf': ['hp_toLR', 'comp_run_n4CR', 'comp_run_n3CR', 'comp_run_n4_nextR', 'comp_run_n4LR',
             'comp_run_n3_nextR', 'comp_run_n3LR'],
    'Cons': ['crc_ntailLR', 'crc_nextLR', 'crc_pickLR', 'comp_run_consLR'],
    'Five': ['cr5_tailLR', 'comp_run_n5LR', 'cr2_tailLR', 'cr2_kfLR', 'comp_run_n2LR'],
    'Ten': ['cr10_tailLR', 'comp_run_n10LR'],
    'SixS': ['SixPartsR', 'cr6s_pR', 'cr6s_lyn_dpR', 'cr6s_midR', 'comp_run_n6_dpR'],
    'SixN': ['cr6s_lyn_nR', 'comp_run_n6_nfR', 'cr6k_eqR', 'comp_run_n6_kR'],
    'SixF': ['cr6f_pR', 'cr6f_lynR', 'cr6f_midR', 'comp_run_n6_fR'],
    'SixL': ['comp_run_n6_lR', 'comp_run_n6_l_nfR', 'comp_run_n6_l_kR', 'comp_run_n6_l_twR',
             'comp_run_n6_l_nf_twR', 'comp_run_n6_l_k_twR'],
    'SixAll': ['comp_run_n6_neR', 'comp_run_n6_nlR', 'comp_run_n6_l_fR', 'comp_run_n6_l_neR',
               'comp_run_n6_nextR', 'comp_run_n6_allR'],
}
# (file, R name) -> (source file, its name there), outside the T file of the same part
TX = {('Leaf', 'comp_run_n7CR'): ('CompRunTClass', 'comp_run_n7T')}

TOP = re.compile(r'^(?:/--|/-!|theorem |def |noncomputable def |structure |end |example|@\[|abbrev |variable |open |namespace |set_option )', re.M)
CDECL = re.compile(r'^(?:/--.*?-/\s*)?(?:theorem|def|noncomputable def|structure) (\S+)', re.S)

def chunks(src):
    """The top-level chunks of a file (a doc comment goes with its declaration); their join is the file."""
    st = [m.start() for m in TOP.finditer(src)]
    cs = [src[:st[0]]] + [src[a:b] for a, b in zip(st, st[1:] + [len(src)])]
    out = []
    i = 0
    while i < len(cs):
        if cs[i].startswith('/--') and i + 1 < len(cs):
            out.append(cs[i] + cs[i + 1]); i += 2
        else:
            out.append(cs[i]); i += 1
    return out

def chunk_of(src, name):
    got = [c for c in chunks(src) if (CDECL.match(c) and CDECL.match(c).group(1) == name)]
    assert len(got) == 1, (name, len(got))
    return got[0]

def thread(f, s):
    """The file `s` (CompRunR<f>) with each link lemma of TN replaced by its threaded copy, under its R name."""
    want = {n: ('CompRunT' + f, n + 'T') for n in TN.get(f, [])}
    want.update({n: v for (ff, n), v in TX.items() if ff == f})
    if not want:
        return s, 0
    cs = chunks(s)
    done = 0
    for i, c in enumerate(cs):
        m = CDECL.match(c)
        if m and m.group(1) in want:
            tf, tn = want[m.group(1)]
            t = chunk_of(open(D + tf + '.lean').read(), tn)
            cs[i] = t.rstrip() + '\n\n'
            done += 1
    assert done == len(want), (f, done, len(want))
    s = ''.join(cs)
    for ff in TN:
        for n in TN[ff]:
            s = re.sub(r"(?<![\w.])" + re.escape(n) + r"T(?![\w'])", n, s)
    for (ff, n), (tf, tn) in TX.items():
        s = re.sub(r"(?<![\w.])" + re.escape(tn) + r"(?![\w'])", n, s)
    return s, done

DECL = re.compile(r'^(?:theorem|def|noncomputable def|structure|abbrev) ([^\s(:{\[]+)', re.M)
names = set()
for f in FILES:
    names |= set(DECL.findall(SRC[f]))
base = open(D + 'CompRunRBase.lean').read()
i = base.index('section\nvariable {S : Type} [HoonSet S]')
j = base.index('end\n', i) + 4
MODEL = base[i:j]
assert 'runLCM_n2_none' in MODEL and 'runLCM_cons_done' in MODEL
assert MODEL.count('variable {S : Type} [HoonSet S]') == 1
MODEL = MODEL.replace('variable {S : Type} [HoonSet S]', 'variable {snd : Nomm → NeedOrd → Bool} {mo : Bool} {S : Type} [HoonSet S]')

# the indirect call at either `mono` (track K14: `mono` is a variable of these files)
CALLNONE = """/-- The indirect call of `callLMR` reads no `mono`. -/
theorem callLMR_noneH {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] (env : CallEnv) (mono : Bool)
    (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm) (sup : Option Nomm) (goal : CGoalL S)
    (region : List Nat) :
    (callLMR env mono rp rq p q Option.none sup goal region : CM Map (NextL S)) =
      callL env rp rq p q Option.none sup goal region := by
  cases mono <;> rfl

"""

SNDDEFS = set()
for f in FILES:
    SNDDEFS |= set(re.findall(r'^(?:noncomputable )?def (\S+) \(env : CallEnv\) \(msup', SRC[f], re.M))

def rename(s):
    for n in sorted(names, key=len, reverse=True):
        s = re.sub(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", n + 'H', s)
    return s

RULES = [
    ('modelS', r'\brunLCM((?: \((?:S|Map) := [^)]*\))+) env true\b', r'runLCHR\1 env snd mo'),
    ('model', r'\brunLCM env true\b', 'runLCHR env snd mo'),
    ('modelM', r'\brunLCM env mono\b', 'runLCHR env snd mono'),
    ('bare', r'\brunLCM\b', 'runLCHR'),
    ('callnone', r'\bcallLM_none\b', 'callLM_none, callLMR_noneH'),
    ('monorfl', r':= by\n    rfl\n  rw \[hmod, cr2_noun', ':= by\n    cases mo <;> rfl\n  rw [hmod, cr2_noun'),
    ('n2none', r'\brunLCM_n2_none\b', 'runLCHR_n2_none'),
    ('consdone', r'\brunLCM_cons_done\b', 'runLCHR_cons_done'),
    ('part', r'\bPartR env msup\b', 'PartH env snd msup'),
    ('partT', r'\bPartRT env msup ctx X Y (\w+) region\b', r'PartRTR env msup ctx X Y \1 region (runLCHR env snd mo msup)'),
    ('six', r'\bSixPartsRH env msup\b', 'SixPartsRH env snd mo msup'),
    ('sixdef', r'structure SixPartsRH \(env : CallEnv\) \(msup', 'structure SixPartsRH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mo : Bool) (msup'),
    ('var', r'^variable \{ctx : Noun\}', 'variable {ctx : Noun} {snd : Nomm → NeedOrd → Bool} {mo : Bool} {Y : GenRest → GenRest → Prop}'),
]
EXPECT = {
    'Res': {'modelS': 0, 'model': 45, 'modelM': 0, 'bare': 12, 'callnone': 1, 'monorfl': 0, 'n2none': 2, 'consdone': 1, 'part': 0, 'partT': 0, 'six': 0, 'sixdef': 0, 'var': 1, 'snddefs': 0, 'threaded': 0},
    'Leaf': {'modelS': 4, 'model': 24, 'modelM': 0, 'bare': 22, 'callnone': 0, 'monorfl': 0, 'n2none': 0, 'consdone': 0, 'part': 0, 'partT': 0, 'six': 0, 'sixdef': 0, 'var': 1, 'snddefs': 0, 'threaded': 8},
    'Cons': {'modelS': 4, 'model': 18, 'modelM': 0, 'bare': 2, 'callnone': 0, 'monorfl': 0, 'n2none': 0, 'consdone': 1, 'part': 0, 'partT': 6, 'six': 0, 'sixdef': 0, 'var': 1, 'snddefs': 0, 'threaded': 4},
    'Five': {'modelS': 4, 'model': 23, 'modelM': 0, 'bare': 2, 'callnone': 0, 'monorfl': 1, 'n2none': 0, 'consdone': 0, 'part': 0, 'partT': 6, 'six': 0, 'sixdef': 0, 'var': 1, 'snddefs': 3, 'threaded': 5},
    'Ten': {'modelS': 2, 'model': 12, 'modelM': 0, 'bare': 1, 'callnone': 0, 'monorfl': 0, 'n2none': 0, 'consdone': 0, 'part': 0, 'partT': 2, 'six': 0, 'sixdef': 0, 'var': 1, 'snddefs': 0, 'threaded': 2},
    'SixS': {'modelS': 3, 'model': 24, 'modelM': 0, 'bare': 0, 'callnone': 0, 'monorfl': 0, 'n2none': 0, 'consdone': 0, 'part': 0, 'partT': 0, 'six': 3, 'sixdef': 1, 'var': 1, 'snddefs': 7, 'threaded': 5},
    'SixN': {'modelS': 1, 'model': 23, 'modelM': 0, 'bare': 0, 'callnone': 0, 'monorfl': 0, 'n2none': 0, 'consdone': 0, 'part': 0, 'partT': 0, 'six': 6, 'sixdef': 0, 'var': 1, 'snddefs': 8, 'threaded': 4},
    'SixF': {'modelS': 3, 'model': 31, 'modelM': 0, 'bare': 0, 'callnone': 0, 'monorfl': 0, 'n2none': 0, 'consdone': 0, 'part': 0, 'partT': 0, 'six': 3, 'sixdef': 0, 'var': 1, 'snddefs': 10, 'threaded': 4},
    'SixL': {'modelS': 0, 'model': 21, 'modelM': 0, 'bare': 0, 'callnone': 0, 'monorfl': 0, 'n2none': 0, 'consdone': 0, 'part': 0, 'partT': 0, 'six': 12, 'sixdef': 0, 'var': 1, 'snddefs': 0, 'threaded': 6},
    'SixAll': {'modelS': 0, 'model': 29, 'modelM': 0, 'bare': 0, 'callnone': 0, 'monorfl': 0, 'n2none': 0, 'consdone': 0, 'part': 0, 'partT': 0, 'six': 20, 'sixdef': 0, 'var': 1, 'snddefs': 3, 'threaded': 6},
}
IMPORT = {
    'Res': ['lemmas.Compiler.CompRunHintS', 'lemmas.Compiler.CompRunTSixAll'],
    'Leaf': ['lemmas.Compiler.CompRunHintRes'],
    'Cons': ['lemmas.Compiler.CompRunHintLeaf'],
    'Five': ['lemmas.Compiler.CompRunHintCons'],
    'Ten': ['lemmas.Compiler.CompRunHintFive'],
    'SixS': ['lemmas.Compiler.CompRunHintTen'],
    'SixN': ['lemmas.Compiler.CompRunHintSixS'],
    'SixF': ['lemmas.Compiler.CompRunHintSixN'],
    'SixL': ['lemmas.Compiler.CompRunHintSixN'],
    'SixAll': ['lemmas.Compiler.CompRunHintSixF', 'lemmas.Compiler.CompRunHintSixL'],
}
counts = {}
for f in FILES:
    s = SRC[f]
    s = re.sub(r'^import .*\n', '', s, flags=re.M)
    s, nthr = thread(f, s)
    s = rename(s)
    if f == 'Res':
        k = s.index('variable {ctx : Noun}')
        s = s[:k] + CALLNONE + MODEL + '\n' + s[k:]
    c = {}
    for nm, pat, rep in RULES:
        s, n = re.subn(pat, rep, s, flags=re.M)
        c[nm] = n
    # defs of the model take `snd` explicitly
    nd = 0
    for d in SNDDEFS:
        s, n1 = re.subn(r'def %sH \(env : CallEnv\) \(msup' % d,
                        'def %sH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mo : Bool) (msup' % d, s)
        s, n2 = re.subn(r'\b%sH env msup\b' % d, '%sH env snd mo msup' % d, s)
        left = len(re.findall(r"\b%sH env (?!snd)" % d, s))
        assert left == 0, (f, d, left)
        nd += n1 + n2
    c['snddefs'] = nd
    c['threaded'] = nthr
    counts[f] = c
    assert 'runLCM' not in s.replace('runLCM_true', ''), (f, s[s.index('runLCM') - 80:s.index('runLCM') + 80])
    hdr = ''.join('import %s\n' % m for m in IMPORT[f])
    hdr += '\n/-! Generated by `tools/gen/runhintr.py` from `CompRunR%s.lean` (README Gaps 25):\nthe same lemmas against `runLCHR env snd mo msup` at EITHER value of `mo` (the `mono` of the pill;\ntrack K14: one text serves `mono` `&` and `|`, no case of these files reads it), every name `n` as `nH`; the link lemmas from their threaded\nforms (`CompRunT*.lean`): `CompRunAtXT .. X Y`, `hYk : YOk X Y`. -/\n' % f
    if not COUNTS:
        open(D + 'CompRunHint%s.lean' % f, 'w').write(hdr + s)
if COUNTS:
    for f in FILES:
        print(repr(f), ':', counts[f], ',')
else:
    for f in FILES:
        if f in EXPECT:
            assert counts[f] == EXPECT[f], (f, counts[f], EXPECT[f])
    print('wrote', len(FILES), 'files;', len(names), 'names renamed')

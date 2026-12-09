#!/usr/bin/env python3
"""Write lemmas/Ska/CompLCMod.lean (the model of the run `LCMod`, `lcModC`,
`lcModM`) and lemmas/Ska/CompLSR.lean: track C's constructors of `LOKS` / `LOKSF`
/ `JNewLS` / `JNewLSF` and the `DoneOK` lemmas at the top (the closure of
tools/gen/lokclosure.py), stated once over ANY model of the run, from their
source text (no source is changed).  The copies for `runLCM env true`
(tools/gen/loksm.py), for `runLCH env snd true` (tools/gen/lokh.py) and for
the kind `KindU` (tools/gen/lokhu.py) are instances of these.

Run from formalization/:  python3 tools/gen/lokr.py

* `LCMod S Map`: a call environment `env`, a run `run` and the equations of
  the cases `cons`, `%0`, `%2` without a bell, `%3`, `%4`, `%5`, `%7` of
  `run` that the closure unfolds, each the text of the case of `runLC`
  (CompRunLC.lean) with `run` for `runLC env`.  `runLC env`, `runLCM env
  true` and `runLCH env snd true` meet them by `rfl` (the case `%2` of
  `runLCM` is `callLM`, which is `callL` without a bell).
* `LOKSR`, `LOKSFR`, `JNewLSR`, `JNewLSFR`: `LOKS`, `LOKSF`, `JNewLS`,
  `JNewLSF` over a run `R` in place of `runLC env`.
* Every theorem `X` of the closure as `XMd` (`runLC_x` as `runMd_x`) over `Md :
  LCMod S Map` in place of `env : CallEnv`: `runLC env` -> `Md.run`,
  `env.cod` -> `Md.env.cod`, the relations' argument `env` -> `Md.run`, every
  other `env` -> `Md`; the sites that unfold `runLC` use the equations of `Md`
  (SITES, counts asserted).
* The kind of a part, `(p.pure = true ∧ MinkEq lib P fb p) ∨ hinted env.cod
  p = some true`, becomes the weak kind `((∀ nex region, pastL Md.env.cod nex
  p region = pure nex) ∧ TotalC lib P fb) ∨ hinted Md.env.cod p = some true`,
  which the old kind (`kindW`) and `KindU` (`kindWU`, CompHintLSU.lean) both
  give: the closure reads the old kind's first branch only through
  `pastL_pure _ _ h` and `totalC_of_minkEq h` (asserted).
"""
import re, sys
sys.path.insert(0, 'tools/gen')
from lokclosure import decls, copy, strip, kind_of, split_decl, gname, KIND

OUT = 'lemmas/Ska/CompLSR.lean'
MOD = 'lemmas/Ska/CompLCMod.lean'
RT = 'Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)'

NAMES = sorted(set(copy) | {'LOKS'}, key=len, reverse=True)
NAMES = [n for n in NAMES if '.' not in n]
ALL = {n for n, d in decls.items() if d[0] != 'CompLSR'}
for n in NAMES:
    assert gname(n) not in ALL, ('name taken', gname(n))

WEAK = (r'((∀ (nex : NextL S) (region : List Nat), (pastL env.cod nex \1 region : CM Map (NextL S)) = pure nex) ∧ '
        r'TotalC lib \2 \3) ∨ hinted env.cod \1 = some true')

def X(o, n, k=1):
    return (o, n, k)
UNF4 = 'exact (Md.n4 _ _ _ _).trans rfl'
SITES = {
    'runLC_n7': [X('  cases goal <;> simp only [runLC]', '  exact Md.n7 sup p q goal region')],
    'runLC_n2_none': [X('simp only [runLC, callL,', 'simp only [Md.n2, callL,')],
    'runLC_n4_last': [X('      conv => lhs; unfold runLC\n      rfl\n', f'      {UNF4}\n'),
                      X('      conv => lhs; unfold runLC\n', f'      {UNF4}\n')],
    'runLC_cons_done': [X('  conv => lhs; unfold runLC\n  rfl', '  simp only [Md.cons] <;> rfl')],
    'runLC_done_next': [X('simp only [runLC, callL,', 'simp only [Md.n2, callL,'),
                        X('simp only [runLC, e, if_false', 'simp only [Md.n0, e, if_false')],
    'runLC_n4_next': [X('  conv => lhs; unfold runLC\n  rfl', f'  {UNF4}')],
    'runLC_n3_next': [X('  conv => lhs; unfold runLC\n  rfl', '  exact (Md.n3 _ _ _ _).trans rfl')],
    'runLC_n5_next': [X('  conv => lhs; unfold runLC\n  rfl', '  exact (Md.n5 _ _ _ _ _).trans rfl')],
    'runLC_n5_done_split': [X('(conv => lhs; unfold runLC)', 'exact (Md.n5 _ _ _ _ _).trans rfl')],
    'four_done_pre': [X('        conv => lhs; unfold runLC\n', f'        {UNF4}\n', 2)],
    'three_done_pre': [X('      conv => lhs; unfold runLC\n', '      exact (Md.n3 _ _ _ _).trans rfl\n', 2)],
    'lokS_cons_run': [X('copyL nex1 nex2.laz) := rfl', 'copyL nex1 nex2.laz) := (Md.cons _ _ _ _ _).trans rfl')],
    'lokS_cons_runF': [X('copyL nex1 nex2.laz) := rfl', 'copyL nex1 nex2.laz) := (Md.cons _ _ _ _ _).trans rfl')],
    'lokS_cons_runH': [X('copyL nex1 nex2.laz) := rfl', 'copyL nex1 nex2.laz) := (Md.cons _ _ _ _ _).trans rfl')],
}
for n in ('lokS_consS', 'lokS_consF', 'lokS_consH'):
    SITES[n] = SITES['lokS_cons_run']

def generic(n, text, thm):
    """the text of `n` over a model: `M : LCMod S Map` (a theorem) or a run `R` (a relation)"""
    for o, nw, k in SITES.get(n, []):
        assert text.count(o) == k, ('site', n, o, text.count(o), k)
        text = text.replace(o, nw)
    if KIND.search(text):
        text = KIND.sub(WEAK, text)
        text, c1 = re.subn(r'\bpastL_pure _ _ (\w+)', r'(\1 _)', text)
        text, c2 = re.subn(r'\btotalC_of_minkEq (\w+)', r'\1', text)
        assert not re.search(r'pastL_pure|totalC_of_minkEq|MinkEq', strip(text)), ('old kind read otherwise', n)
    if thm:
        text = re.sub(r'\brunLC((?:\s+\(Map := Map\))?)\s+env\b', 'Md.run', text)
        text = re.sub(r'\benv\.cod\b', 'Md.env.cod', text)
        text = re.sub(r'\bN env\b', 'N Md.run', text)
        text = re.sub(r'\b(JNewLSF?) \(S := S\) \(Map := Map\) env\b', r'\1 (S := S) (Map := Map) Md.run', text)
        text = text.replace('(env : CallEnv)', '(Md : LCMod S Map)').replace('{env : CallEnv}', '{Md : LCMod S Map}')
        text = re.sub(r'(?<![.\w])env\b', 'Md', text)
    else:
        text = re.sub(r'\brunLC((?:\s+\(Map := Map\))?)\s+env\b', 'R', text)
        text = text.replace('(env : CallEnv)', f'(R : {RT})')
        assert not re.search(r'\benv\b', strip(text)), ('env left in a relation', n)
    assert not re.search(r'\brunLC\b', strip(text)), ('runLC left', n)
    for r in NAMES:
        text = re.sub(r"(?<![A-Za-z0-9_.'])" + re.escape(r) + r"(?![A-Za-z0-9_'])", gname(r), text)
    doc, stmt, proof = split_decl(text)
    note = f'/-- `{n}` over any model of the run (generated by `tools/gen/lokr.py`). -/\n'
    return note + stmt + proof

# ---- the laws: the cases of `runLC` (CompRunLC.lean) with `run` for `runLC env`
src = open('lemmas/Ska/CompRunLC.lean').read()
a = src.index('def runLC [HoonMapKeys Map] (env : CallEnv)')
b = src.index('\nend Comp', a)
cases = re.split(r'\n(?=  \| )', src[a:b])[1:]
BIND = {'cons': '(p q : Nomm)', 'n0': '(ax : Nat)', 'n1': '(k : Noun)', 'n3': '(p : Nomm)', 'n4': '(p : Nomm)',
        'n5': '(p q : Nomm)', 'n7': '(p q : Nomm)', 'n10': '(a : Nat) (v q : Nomm)'}
laws = []
for c in cases:
    m = re.match(r'  \| (\w+), Nomm\.(\w+)((?: \w+)*), (\w+), (\w+) =>(.*)', c, re.S)
    if not m or m.group(2) not in BIND:
        continue
    k, args, body = m.group(2), m.group(3), m.group(6)
    body = re.sub(r'\brunLC env\b', 'run', body).rstrip()
    assert 'runLC' not in body, k
    head = body.split('\n', 1)
    body = head[0].strip() + ('\n' + head[1] if len(head) > 1 else '')
    laws.append(f'  {k} : ∀ (sup : Option Nomm) {BIND[k]} (goal : CGoalL S) (region : List Nat),\n'
                f'    run sup (Nomm.{k}{args}) goal region = ({body})')
assert [l.split(' :')[0].strip() for l in laws] == ['cons', 'n0', 'n1', 'n3', 'n4', 'n5', 'n7', 'n10'], laws
laws.insert(3, '  n2 : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),\n'
               '    run sup (Nomm.n2 p q Option.none) goal region =\n'
               '      callL env (run sup p) (run sup q) p q Option.none sup goal region')

# ---- `LOKSR`: the text of `LOKS` (CompConsLS.lean) over a run `R`
cl = open('lemmas/Ska/CompConsLS.lean').read()
a = cl.index('structure LOKS (')
b = cl.index('\n/-! ## `+from`', a)
loks = generic('LOKS', cl[a:b].rstrip() + '\n', False)
assert loks.count('structure LOKSR (') == 1

out = []
counts = {}
for n in copy:
    out.append(generic(n, decls[n][2], kind_of(n) == 'thm'))

macro = re.search(r'/-- `omega` after reducing.*?\n\n', open('lemmas/Ska/CompFourTop.lean').read(), re.S).group(0)
PRE = '''set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

'''
tail = '''end Comp
end SkaModel
end Formalization
'''

# ---- CompLCMod.lean: the model and its instances `runLC env`, `runLCM env mono`
ARITY = {'cons': 5, 'n0': 4, 'n1': 4, 'n2': 5, 'n3': 4, 'n4': 4, 'n5': 5, 'n7': 5, 'n10': 6}
def model(name, args, run, doc, n2):
    fields = '\n'.join(f'  {k} {"_ " * c}:= rfl' if k != 'n2' else f'  n2 sup p q goal region := {n2}'
                       for k, c in ARITY.items())
    return f'/-- {doc} -/\ndef {name} {args} : LCMod S Map where\n  env := env\n  run := {run}\n{fields}\n'
MODDOC = '''import lemmas.Ska.CompRunLCM

/-!
# A model of the run (generated)

Written by `tools/gen/lokr.py`; do not edit by hand.  `LCMod S Map`: a call
environment, a run, and the equations of the cases of the run that the
generic lemmas over it unfold (`cons`, `%0`, `%1`, `%2` without a bell, `%3`,
`%4`, `%5`, `%7`, `%10`), each the text of the case of `runLC`
(CompRunLC.lean) with `run` for `runLC env`.  `lcModC env` (`runLC env`) and
`lcModM env mono` (`runLCM env mono`, whose `%2` without a bell is `callL`:
`callLM_none`) meet them.  The generic lemmas over it: track C's constructors
of `LOKS` (CompLSR.lean) and track D's frame and liveness arms
(RawInvCLFrameRun.lean, RawInvCLFrameCons.lean, RawInvCLRunL.lean,
RawInvCLConsArm.lean, RawInvCLTen.lean).
-/

'''
mod = (MODDOC + PRE + '''/-- **A model of the run**: a call environment, a run, and the equations of
the cases of the run that the generic lemmas unfold (the text of the cases of
`runLC`, with `run` for `runLC env`). -/
structure LCMod (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] where
  env : CallEnv
  run : ''' + RT + '\n' + '\n'.join(laws) + '\n\n'
       + model('lcModC', '(env : CallEnv)', 'runLC env', '**`runLC env` is a model of the run.**', 'rfl') + '\n'
       + model('lcModM', '(env : CallEnv) (mono : Bool)', 'runLCM env mono',
               '**`runLCM env mono` is a model of the run** (`%2` without a bell: `callLM_none`).',
               'callLM_none env mono _ _ p q sup goal region') + '\n' + tail)
open(MOD, 'w').write(mod)
print('wrote', MOD, len(mod.splitlines()), 'lines')

# ---- CompLSR.lean
head = '''import lemmas.Ska.CompFourTop
import lemmas.Ska.CompLCMod

/-!
# Track C's constructors of `LOKS` over any model of the run (generated)

Written by `tools/gen/lokr.py` from the text of track C's lemmas (the closure
of `tools/gen/lokclosure.py`); do not edit by hand.  Over a model of the run
`LCMod S Map` (CompLCMod.lean): `LOKSR`, `LOKSFR`, `JNewLSR`, `JNewLSFR` are
`LOKS`, `LOKSF`, `JNewLS`, `JNewLSF` over a run `R`; every theorem `X` of the
closure is `XMd` (`runLC_x` is `runMd_x`) over a model `Md`, with the weak
kind of a part (`kindW` gives it from the old one).  The copies for `runLCM
env true`, `runLCH env snd true` and the kind `KindU` are instances of these.
-/

''' + PRE + macro + '''/-- **The kind of a part gives the weak kind** (`pastL_pure`, `totalC_of_minkEq`). -/
theorem kindW {cod : Bell → Option Bool} {lib : Lib} {P : Noun → Prop} {f : Noun} {p : Nomm}
    (h : (p.pure = true ∧ MinkEq lib P f p) ∨ hinted cod p = some true) :
    ((∀ (nex : NextL S) (region : List Nat), (pastL cod nex p region : CM Map (NextL S)) = pure nex) ∧
      TotalC lib P f) ∨ hinted cod p = some true :=
  h.imp_left fun ⟨pp, M⟩ => ⟨fun nex region => pastL_pure _ _ pp region, totalC_of_minkEq M⟩

''' + loks + '\n'
text = head + '\n'.join(out) + '\n' + tail
open(OUT, 'w').write(text)
print('wrote', OUT, len(text.splitlines()), 'lines,', len(copy), 'declarations')

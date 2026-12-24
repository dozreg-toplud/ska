#!/usr/bin/env python3
# usage: python3 tools/linkgen/l2gen.py TABLE ARM [ARM...]     (light; run from formalization/)
#        python3 tools/linkgen/l2gen.py --spec [ARM...]         (print the merged SPEC table and exit)
#        python3 tools/linkgen/l2gen.py --mold MOLD...          (print what the generator makes of each mold)
#        python3 tools/linkgen/l2gen.py --mold-index            (write lemmas/Link/Mold/All.lean: every mold module)
"""l2gen.py (track PIL): LAYER TWO of an arm, generated.

Layer one (gen.py, lemmas/Link/Gen/TABLE/Links.lean) says that `+mink` on the arm's Nock is the nomm of the dump.
Layer two says that on the subject built from typed arguments this is the MODEL FUNCTION of the tracks:

    minkR lib gul tr [fol [sample ctx]] fol = some (Tone.zero (enc (model args)))

What is read, and from where:
  * the sample and its molds: the `|=` line of the arm in desk/lib/nock-compilation.hoon;
  * the Lean type and the encoder of a mold: DATA, tools/linkgen/molds.txt and molds-*.txt (`mold_entry`; the
    Lean side of a mold is lemmas/Link/Mold/NAME.lean, the older ones lemmas/Link/Molds.lean, MoldsGen.lean);
  * the model function: the camel case of the arm's name in `Formalization.SkaModel.Comp`, unless SPEC names it;
  * SPEC, what an arm needs beyond the defaults: DATA, tools/linkgen/spec.txt and spec-*.txt (`load_spec`);
  * the row of the arm and the name of its formula: lemmas/Link/Gen/TABLE/Links.lean.
The proof is one script for every arm: the induction of the model function (`fun_induction`), layer one, the
simp set that runs the nomm (`l2_simp`), a case split wherever the Nock looks into an encoded argument
(`l2_peek`), and the split of what is left.  Lean checks all of it; nothing here is trusted.
Writes lemmas/Link/Gen/TABLE/L2.lean.
"""
import sys, os, re
HERE = os.path.dirname(os.path.abspath(__file__))
FORM = os.path.normpath(os.path.join(HERE, '..', '..'))
HOON = os.path.join(FORM, '..', 'desk', 'lib', 'nock-compilation.hoon')

# THE DOOR `+comp` (`|_  gen=line-short`, Hoon line 3882): an arm of it is a gate whose context is the door's
# core `[battery gen payload]`; the model threads `Gen` (`CM`), the Hoon the noun `genNoun g fr`, `fr` the frame
# `[cache soft sofp sofs]` (lemmas/Link/MoldsGen.lean).  The theorem is stated where the model returns.
DOOR_BINDERS = '{bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF))'
DOOR_CTX = '(C bat (C (genNoun g fr) pay))'
DOOR_SIMPS = ['blob_fold', 'genNoun_fold']
# THE FINAL-CACHE FORM (`cache=dict(..)` of an entry; an arm of the door through which `cache.gen` can grow:
# `+callee-compiled`, `+callee-need`, `+run`, `+run-shape`): the frame is `[cache rest]` with the cache a typed
# value, the product's cache is ANOTHER one, tied to the first by a graded relation `R` and a carried fact `P`
CACHE_BINDERS = "{bat pay fr' : Noun} (g : Gen (TreapMap Hoon.mugF)) (c : CacheX)"
CACHE_FR = "(C (Frame.cacheNoun %s) fr')"
CACHE_REL = ['(R : CacheX → List Bell → CacheX → Prop)', '(hR0 : ∀ c, R c [] c)',
             "(hRt : ∀ c a c1 b c', R c a c1 → R c1 b c' → R c (a ++ b) c')", '(P : CacheX → Prop)']


def binder_names(text):
    """the names of the explicit binders `(a b : T)` of a binder text, in order (the groups by matching brackets)"""
    out = []; i = 0
    while i < len(text):
        ch = text[i]
        if ch in '({[':
            close = {'(': ')', '{': '}', '[': ']'}[ch]; d = 0; j = i
            while j < len(text):
                if text[j] in '({[': d += 1
                elif text[j] in ')}]':
                    d -= 1
                    if d == 0: break
                j += 1
            if ch == '(' and ' : ' in text[i:j]:
                out += text[i + 1:j].split(' : ')[0].split()
            i = j + 1
        else:
            i += 1
    return out
def implicit_binders(text):
    """the binder text with every explicit group `(a b : T)` made implicit, `{a b : T}`: the groups by matching
    brackets, so that the parentheses INSIDE a type stay (`(tops : List (Nat × Nat))`; track PS: a substitution of
    the innermost pair of parentheses wrote `(tops : List {Nat × Nat})`)"""
    out = ''; i = 0
    while i < len(text):
        ch = text[i]
        if ch in '({[':
            d = 0; j = i
            while j < len(text):
                if text[j] in '({[': d += 1
                elif text[j] in ')}]':
                    d -= 1
                    if d == 0: break
                j += 1
            out += '{%s}' % text[i + 1:j] if ch == '(' else text[i:j + 1]
            i = j + 1
        else:
            out += ch; i += 1
    return out
DOOR_HYPS = ['(hrun : g.drop = false)']
# THE DOOR ON `GenSf` (run nine; lemmas/Link/SfForm.lean): an arm of the door whose model is in `CMS` (it reads or
# writes `soft.gen` / `sofp.gen`).  The state noun is `genSfNoun g cache sofs` (the frame's cache and `sofs` any
# nouns; in the final-cache form the cache is `Frame.cacheNoun c`).  The arm is written by the door's own code and
# its lines are then put through `sfy`: the state type, the frame's binders, the state noun, the mode.  A line that
# is about a `Gen` (the fact of a pure callee, the `.call` theorem) writes the type as `Gen (Compiler.TreapMap ..)`
# and is left as it is.
SF_SIMPS = ['liftS', 'genSfNoun', 'softFrame']
# the budget of the script's tail on a goal that still holds a run, in thousands of heartbeats (`l2_tail`); the key
# `tail` of an entry gives another
TAIL_BUDGET = 25000
def sfy(l):
    if 'Compiler.TreapMap' in l: return l
    l = l.replace('Gen (TreapMap Hoon.mugF)', 'GenSf (TreapMap Hoon.mugF)')
    l = l.replace("{bat pay fr' : Noun}", '{bat pay sofs : Noun}')
    l = l.replace("{bat pay fr' ", '{bat pay sofs ')         # a trap in the final-cache form: more nouns follow
    l = re.sub(r"\{bat pay fr\b(?!')", '{bat pay cache sofs', l)
    l = re.sub(r"genNoun ([\w.']+) \(C \(Frame\.cacheNoun ([\w']+)\) fr'\)", r'genSfNoun \1 (Frame.cacheNoun \2) sofs', l)
    l = re.sub(r"genNoun ([\w.']+) fr\b(?!')", r'genSfNoun \1 cache sofs', l)
    l = re.sub(r"\bKeepsDrop \((.*) : CM \(TreapMap", r'KeepsDropS (\1 : CMS (TreapMap', l)
    l = re.sub(r"\bkeeps_drop\b", 'keeps_dropS', l)
    # (helper k20; applied by track PG on the coordinator's word) not after a dot: the invariant of `spin_alt` on a
    # `GenSf` gate is `fun s => s.g.drop = false` already, and `\bg` matched it (`s.g.g.drop`: the alternative never fired)
    return re.sub(r"(?<![\w.])g\.drop = false", 'g.g.drop = false', l)
# THE FORM `RM` (track PS, run three, 2026-12-24): the arms of the `|^` of `+to-straight` (Hoon 7148 to 7420) thread
# a state of their own, `gen=[re-gen=@uvre m=(map @uvre @uvre)]`, pushed last before the `|^`: the core of the `|^`
# is `[bat [gen rest]]`, the state at axis 6 exactly as in the door.  The model's monad is `RM Map = StateT (Nat ×
# Map Nat) Option` (lemmas/Run/Model/Ska/ToStraight.lean).  Such an arm is written by the door's own code and its
# lines are then put through `rmy`: the state type, the state noun (`rmNoun`, lemmas/Link/RmForm.lean; no frame), and
# NO MODE (`hrun`, `g.drop` are the door's; the state has no `drop`).  `pay` is `[start ren run n-in r0 ins proxies
# unproxy blocks gate-core]`; the model's parameters are tied to it by hypotheses of the entry.  Chosen by the
# model's type (`RM`), or by `rm=True` in the entry.  A trap of the form is written as a trap of the door (`{door}`
# in its `subj`); its entry gives the model's parameters as `binders` (a typed hypothesis is filled by `assumption`
# in a caller's step, which takes any `Bool` for `proxies`).  Closed with it (scratch, spec-ps.txt): `+rer`, the trap
# and the gate of `+rewrite-input`.  NOT covered: `keeps` (there is no mode to keep), the final-cache form.  A `+spin`
# over a gate of this form (`fold=dict(thm='spin_l2', ..)`): `spin_alt` (track PG, run five).
# The state noun STAYS FOLDED in the goal (`rmNoun_fold` in the place of `genNoun_fold`): the theorem of a callee is
# stated at `rmNoun g`, and its rewrite finds the call only where the run stands at that text.
RM_SIMPS = ['liftR']
RM_ST = '(Nat × TreapMap Hoon.mugF Nat)'
def rmy(l):
    if 'Compiler.TreapMap' in l: return l
    l = l.replace('Gen (TreapMap Hoon.mugF)', RM_ST)
    l = re.sub(r"\{bat pay fr\b(?!')", '{bat pay', l)
    l = re.sub(r"genNoun ((?:\([^()]*\)|[\w.'])+) fr\b(?!')", r'rmNoun \1', l)
    l = l.replace('⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩', '⟨g_n, g_m⟩')
    l = l.replace('; dsimp only at hrun; subst hrun', '')
    l = l.replace(' (hrun : g.drop = false)', '')
    l = re.sub(r"[\w']+\.drop = false → ", '', l)         # a trap's statement, the fact of a pure callee at any state
    l = re.sub(r"^(\s*fun g' .*?) hd gul tr =>", r'\1 gul tr =>', l)
    l = re.sub(r" hrun\b", '', l)
    return l.replace('genNoun_fold', 'rmNoun_fold')
# A TRAP OF THE DOOR ON `GenSf` (run ten): the state is THREE binders (`gg`, `soft`, `sofp`) and the state noun is
# written out, in the statement itself.  With one binder `g : GenSf ..` the subject holds `genSfNoun g ..`, and a use
# of the theorem where the run stands (an induction hypothesis at the state an earlier call returned, the gate at
# its opened state) would ask the unifier for a `?g` with `genSfNoun ?g cache sofs = genNoun gg (C cache (C (..
# soft) ..))`: it finds none.  With three binders the subject fixes them, and the model's hypothesis `CALL ⟨gg,
# soft, sofp⟩ = some rs` is closed by `assumption` (a returned state `w` fits by eta: `⟨w.g, w.soft, w.sofp⟩`).
SF3_ST = '⟨gg, soft, sofp⟩'
def sf3_noun(g_, ca_, so_, sp_):
    return 'genNoun %s (C %s (C (HoonMap.toNoun softCallNoun %s) (C (HoonMap.toNoun softPartNoun %s) sofs)))' % (g_, ca_, so_, sp_)
def sf3y(l):
    if 'Compiler.TreapMap' in l: return l
    l = sfy(l)
    l = l.replace('∀ (g : GenSf (TreapMap Hoon.mugF)) ', '∀ (gg : Gen (Compiler.TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) ')
    ca_ = r"(cache|\(Frame\.cacheNoun [\w']+\))"
    l = re.sub(r"genSfNoun g %s sofs" % ca_, lambda m: sf3_noun('gg', m.group(1), 'soft', 'sofp'), l)
    l = re.sub(r"genSfNoun rs\.2 %s sofs" % ca_, lambda m: sf3_noun('rs.2.g', m.group(1), 'rs.2.soft', 'rs.2.sofp'), l)
    l = l.replace('g.g.drop = false', 'gg.drop = false')
    l = re.sub(r"\bintro g (c )?rs\b", r'intro gg soft sofp \1rs', l)
    return l.replace('obtain ⟨⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩, g_soft, g_sofp⟩ := g;',
                     'obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := gg;')
# what opens a model in `CM` (`StateT (Gen Map) Option`) at a hypothesis `model args g = some r`
CM_SIMPS = ['bind', 'StateT.bind', 'pure', 'StateT.pure', 'Option.bind_some', 'Option.bind_eq_some_iff', 'Option.map_eq_some_iff',
            'Option.some.injEq', 'Prod.mk.injEq', 'Bool.false_eq_true', '↓reduceIte', 'reduceCtorEq', 'Prod.exists',
            'exists_and_left', 'exists_eq_left', 'exists_eq_right', 'exists_eq_left\'', 'exists_eq_right\'', 'true_and', 'and_true']
# THE TABLES ARE DATA, parsed by `ast`, nothing of them executed; the keys are documented at the head of each:
#   SPEC   per arm, what the defaults do not give: tools/linkgen/spec.txt (track PIL) and spec-*.txt (other
#          tracks; `spec-l2m.txt` is track L2M's);
#   MOLDS  per mold, the Lean type, the encoder and its simp lemmas: tools/linkgen/molds.txt (track PIL) and
#          molds-*.txt (one file per helper).  THE KIT: S/pil/MOLD-KIT.md.
SPEC_LISTS = ('extra', 'hyps', 'pre', 'inline', 'assume', 'imports')
MOLD_LISTS = ('simp', 'imports')


def _spec_value(n, f):
    import ast
    if isinstance(n, ast.Constant): return n.value
    if isinstance(n, ast.List): return [_spec_value(x, f) for x in n.elts]
    if isinstance(n, ast.Tuple): return tuple(_spec_value(x, f) for x in n.elts)
    if isinstance(n, ast.Dict): return {_spec_value(k, f): _spec_value(v, f) for k, v in zip(n.keys, n.values)}
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'dict' and not n.args:
        return {k.arg: _spec_value(k.value, f) for k in n.keywords}
    sys.exit('%s:%d: not a literal (strings, lists, tuples, numbers, True/False/None, dict(k=v))' % (f, getattr(n, 'lineno', 0) - 1))


def load_table(stem, lists, files=None):
    """the entries of tools/linkgen/STEM.txt and STEM-*.txt, a later entry merged over an earlier one"""
    import ast, glob
    if files is None:
        files = [os.path.join(HERE, stem + '.txt')] + sorted(glob.glob(os.path.join(HERE, stem + '-*.txt')))
    spec = {}
    for f in files:
        try:
            tree = ast.parse('{\n' + open(f, encoding='utf8').read() + '\n}', mode='eval').body
        except SyntaxError as e:
            sys.exit('%s:%d: %s' % (f, (e.lineno or 1) - 1, e.msg))
        for k, v in zip(tree.keys, tree.values):
            arm = _spec_value(k, f); e = _spec_value(v, f)
            if not isinstance(arm, str) or not isinstance(e, dict):
                sys.exit("%s:%d: an entry is  'NAME': dict(..)," % (f, k.lineno - 1))
            old = spec.setdefault(arm, {})
            for key, val in e.items():
                if key in lists:
                    if not isinstance(val, list): sys.exit('%s:%d: %s of %s is a list' % (f, k.lineno - 1, key, arm))
                    old[key] = old.get(key, []) + [x for x in val if x not in old.get(key, [])]
                else:
                    old[key] = val
            # (track PS, run three) which file gave `open` and which `opaque` (None: one entry gives both, the growing
            # form): for the note of `main` where an `open` is not used
            for key in ('open', 'opaque'):
                if e.get(key): old['_' + key] = None if (e.get('open') and e.get('opaque')) else os.path.basename(f)
            old.setdefault('_files', []).append(os.path.basename(f))
    return spec


def load_spec(files=None):
    return load_table('spec', SPEC_LISTS, files)


SPEC = load_spec()
MOLDTAB = load_table('molds', MOLD_LISTS)
for _k, _e in MOLDTAB.items():
    if 'type' not in _e or 'enc' not in _e: sys.exit('molds: %s has no `type` or no `enc` (%s)' % (_k, ' '.join(_e['_files'])))
MOLD_USED = []      # the molds with an entry that a run has used (for the imports of the generated file)


def _split_top(s):
    """the parts of `a=M1 [b c] (list d)` at depth 0"""
    parts = []; depth = 0; cur = ''
    for ch in s:
        if ch in '([': depth += 1
        if ch in ')]': depth -= 1
        if ch == ' ' and depth == 0:
            if cur: parts.append(cur)
            cur = ''
        else: cur += ch
    if cur: parts.append(cur)
    return parts


def mold_fn(e):
    """the encoder of a mold entry as a function"""
    if e.get('fn'): return e['fn']
    enc = e['enc']
    if enc == '{}.toNoun' and re.fullmatch(r'[A-Za-z0-9_.]+', e['type']): return e['type'] + '.toNoun'
    m = re.fullmatch(r'\(([^{}]+) \{0?\}\)', enc)
    if m: return m.group(1) if ' ' not in m.group(1) else '(%s)' % m.group(1)
    return '(fun x => %s)' % enc.format('x')


def mold_entry(mo):
    """the entry of a mold: its own (molds*.txt), or DERIVED from its parts; None if a part has none"""
    mo = mo.strip()
    if mo in MOLDTAB:
        if mo not in MOLD_USED: MOLD_USED.append(mo)
        return MOLDTAB[mo]
    if re.fullmatch(r'@[a-z]+', mo): return mold_entry('@')
    m = re.fullmatch(r'\((list|lest|unit|pair|trel|qual) (.+)\)', mo)
    if m and m.group(1) in ('list', 'lest'):
        e = mold_entry(m.group(2))
        if e is None or e['enc'] is None: return None
        return dict(type='List %s' % (e['type'] if ' ' not in e['type'] else '(%s)' % e['type']), enc='(listNoun %s {})' % mold_fn(e),
                    simp=['listNoun'] + [x for x in e.get('simp', []) if x != 'listNoun'])
    if m and m.group(1) == 'unit':
        e = mold_entry(m.group(2))
        if e is None or e['enc'] is None: return None
        us = ['unitNoun_l2_none', 'unitNoun_l2_some']
        return dict(type='Option %s' % (e['type'] if ' ' not in e['type'] else '(%s)' % e['type']), enc='(unitNoun %s {})' % mold_fn(e),
                    simp=us + [x for x in e.get('simp', []) if x not in us])
    parts = None
    if m: parts = _split_top(m.group(2))
    elif mo.startswith('[') and mo.endswith(']'): parts = _split_top(mo[1:-1])
    if parts and len(parts) >= 2:
        es = []
        for x in parts:
            # a face: `a=M`, `=sock` (the face is the mold's name)
            fm = re.match(r'[a-z0-9-]*=(.+)$', x)
            e = mold_entry(fm.group(1) if fm else x)
            if e is None or e['enc'] is None: return None
            es.append(e)
        acc = lambda k: '{0}' + ''.join(['.2'] * k) + ('.1' if k < len(es) - 1 else '')
        tys = [(e['type'] if '×' not in e['type'] else '(%s)' % e['type']) for e in es[:-1]] + [es[-1]['type']]
        def cell(k):
            # the part's value is a projection of the whole, `{0}` of the product's own format
            x = es[k]['enc'].replace('{}', '{0}').replace('{0}', '\x00').replace('\x00', acc(k))
            return x if k == len(es) - 1 else '(C %s %s)' % (x, cell(k + 1))
        simp = []
        for e in es: simp += [x for x in e.get('simp', []) if x not in simp]
        return dict(type=' × '.join(tys), enc=cell(0), simp=simp)
    return None


def has_mold(mo):
    return mold_entry(mo) is not None


def mold(mo):
    """(Lean type, encoder as a format, simp lemmas) of a mold"""
    e = mold_entry(mo)
    if e is None: sys.exit('no mold %s: an entry of tools/linkgen/molds*.txt (S/pil/MOLD-KIT.md)' % mo)
    return (e['type'], e['enc'], list(e.get('simp', [])))


def mold_dec(mo):
    """(decoder, "is an encoding", simp lemmas) of a mold that has a decoder, else None"""
    e = MOLDTAB.get(mo, {}).get('dec')
    return (e['fn'], e['pred'], e['simp']) if e else None
IMPORTS = ['lemmas.Link.L2Base', 'lemmas.Link.Molds', 'lemmas.Link.MoldsGen', 'lemmas.Link.StdLib', 'lemmas.Link.L2Fold', 'lemmas.Link.Lib.All', 'lemmas.Link.ModelAux',
           'lemmas.Run.Model.Ska.CompTop', 'lemmas.Run.Model.Ska.ShapeCollapse', 'lemmas.Run.Model.Ska.CollapseSpecSoft', 'lemmas.Run.Model.Ska.CoerceSoft', 'lemmas.Run.Model.Ska.CoerceLazy', 'lemmas.Compiler.Axes', 'lemmas.Hoon.Layer1', 'lemmas.Ska.Sock']
# THE CALLEES OUTSIDE THE TABLE: an arm of the library with a link that stands (lemmas/Hoon), written once per
# arm: the fact a caller's script needs, as tactic lines, `{j}` the callee's row in the caller's table.
# It is the standing link moved to `minkR` on the formula `fol{j}` and to the model's own function.
STDLIB = {
    's16/cap/$': [
        'have hcap{j} : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →',
        '      minkR lib gul tr (C Pill.cap.battery (C (A a) Pill.layer1)) fol{j} = some (Tone.zero (A (cap a))) := fun a gul tr h => by',
        '    rw [← Compiler.capF_eq_cap, show fol{j} = Pill.cap.battery by kernel_rfl]',
        '    exact minkR_of_nock lib gul tr (Hoon.cap_gate Pill.layer1 Hoon.arith_layer1.2.2.2.2.2.2.2.2.2.2.1 a h)'],
    's16/mas/$': [
        'have hmas{j} : ∀ (a : Nat) (gul : Noun) (tr : Trace), 2 ≤ a →',
        '      minkR lib gul tr (C Pill.mas.battery (C (A a) Pill.layer1)) fol{j} = some (Tone.zero (A (mas a))) := fun a gul tr h => by',
        '    obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := Hoon.arith_layer1',
        '    rw [← Compiler.masF_eq_mas, show fol{j} = Pill.mas.battery by kernel_rfl]',
        '    exact minkR_of_nock lib gul tr (Hoon.mas_gate Pill.layer1 ⟨hadd, hmod, hmul, hdiv⟩ a h)'],
}
STDFACT = {'s16/cap/$': 'hcap{j}', 's16/mas/$': 'hmas{j}'}
# The same by the name of the callee's formula (an arm of a door of the library has no arm name in the dump), for
# the links that stand in lemmas/Link/StdLib.lean: `simp` (an unconditional equation) or `rw` (with what it asks).
STDARMS = ['s15/weld', 's15/turn']      # the named arms among them (for tools/linkgen/progress.py)
STDLEM = {
    'Pill.weld.battery': dict(simp='weld_l2'),
    # a gate passed as a value: `turn_l2` asks for the gate's link; a small gate is run as Nock, `F` read off it
    'Pill.turn.battery': dict(rw='turn_l2 lib _ _ _ _ _ _ _ _ (by intro x _; (try simp only [nock_exec]); exact rfl)'),
    # THE ARM OF THE WET `+spin` (track PG, run three; lemmas/Link/Pg/SpinArm.lean): its bunt is computed (`(list)`
    # kicked, a gate that holds the subject), so the bell `s15/spin` is CALLED by a caller's nomm, unlike the arms of
    # `+turn` and `+roll` (a constant bunt: the analysis runs them).  `imports`: the module of the fact, for a table
    # with such a caller (STD_IMPORTS)
    'Pill.spin.arm': dict(simp='spinArm_l2', imports=['lemmas.Link.Pg.SpinArm']),
}
STD_IMPORTS = []      # the modules of the rows of STDLEM that the arms of this table used
# THE STANDING LINKS OF ROWS WHOSE FORMULA HAS NO NAME (track PG, run three).  `STDLEM` and `FOLDS` find a row by the
# name of its formula in a Links.lean (`def fol3 : Noun := Pill.zing.battery`).  The arm of the wet `+spin-split` and
# the battery of the gate it builds are arms of nock-compilation.hoon itself: their formulas are printed as raw nouns
# (`def fol2 : Noun := (C (A 8) x638)`).  Such a row is found by its BELL NAME (the comment `the formula of row N:
# NAME` of the Links.lean); `name` is the Lean noun its link is stated at, and one generated line per table ties the
# table's formula to it (`theorem folN_std : folN = NAME := by kernel_rfl`), which joins the simp set in the place of
# `folN`.  `simp`: an equation of the link, as in STDLEM; `imports`: its module.  A row with `fold=True` is the
# battery of a row of FOLDS.
STDROW = {
    's6/spin-split': dict(name='spsArm', simp='spinSplitArm_l2', imports=['lemmas.Link.Pg.SpinSplit']),
    's6/spin-split/$': dict(name='spsBat', fold=True, imports=['lemmas.Link.Pg.SpinSplit']),
}
STD_NAMED = []        # the rows of this table that are tied to their name already

# THE LINKS THAT TAKE A GATE (the SPEC key `fold`: the theorem's NAME is data of the caller's entry).  What the
# script must know of a theorem beyond its name, all of them in the binder order of `roll_l2` (the item encoder,
# `toN`, `gf`, `I`; then `hr`, the container's equation, `hx`, `h0`, `hI`, `hf`):
#   penc   the name of the binder that encodes the item (`pn`), or the value of a map (`f`), or None (a set of atoms,
#          a set of the driver: the theorem fixes the encoder)
#   item   how the gate's item variables are read off the binders of `hf`: `p` (one item `p`, or a cell of typed
#          parts `p.1`, `p.2`..), `pair` (a key and a value: `p.1`, `p.2`), `kv` (`hf` is asked at a key `p` WITH its
#          value `v` and `hv : get m p = some v`, the model's step takes the key only), `fst` (`p.1` of `κ × Unit`)
#   bat    the formula's name in a Links.lean (its `folN` joins the simp set, so that the run shows the battery)
FOLDS = {
    'roll_l2': dict(penc='pn', item='p', bat='Pill.roll.battery'),
    # `+roll` with a TOTAL gate (track L2M's `rollT_l2` of lemmas/Link/ModelEq/AliasLink.lean, the entry imports it):
    # the product is `toN (L.foldl (fun s p => f p s) s)`, with no side condition "the fold returns" (`hr` of `roll_l2`
    # stands before the rewrite has fixed the list: with a total gate no hypothesis gives it).  `tot`: the gate is
    # pure and total, a bell (`gate=, item=, acc=`) or inlined (`item=(NAME, MOLD), acc=(NAME, MOLD), step=`)
    'rollT_l2': dict(penc='pn', item='p', bat='Pill.roll.battery', tot=True),
    'rep_l2': dict(penc='pn', item='p', bat='Pill.by.rep.battery'),
    'repBy_l2': dict(penc='f', item='pair', bat='Pill.by.rep.battery'),
    'repByK_l2': dict(penc='f', item='kv', bat='Pill.by.rep.battery'),
    'repByT_l2': dict(penc='f', item='pair', bat='Pill.by.rep.battery'),
    'repIn_l2': dict(penc=None, item='fst', bat='Pill.by.rep.battery'),
    'repInLS_l2': dict(penc=None, item='p', bat='Pill.by.rep.battery'),
    'repInCS_l2': dict(penc=None, item='p', bat='Pill.by.rep.battery'),
    # `+turn` (track PG; lemmas/Link/Lib/Higher.lean): no accumulator, the gate's product has an encoder of its own
    # (`pb`).  `kind='turn'`: `turnT_l2` for a gate whose model is total (`F`, the product `L.map F`), `turnM_l2` for
    # a gate that may fail (`g`, where `L.mapM g` returns: the model's fold must stand as `L.mapM (fun p => STEP p)`
    # in a hypothesis).  `first`: the alternative stands BEFORE the standing lines of the formula (the registry's
    # `turn_l2` with the gate run as Nock would take the call with an `F` that is no model text).
    'turnT_l2': dict(kind='turn', part=False, bat='Pill.turn.battery', first=True),
    'turnM_l2': dict(kind='turn', part=True, bat='Pill.turn.battery', first=True),
    # the folds of a TEST gate (track PG; lemmas/Link/Lib/Lists.lean): `pn` and the test `p`, a total gate whose
    # product is a flag; the two forms of the gate as for `+turn` (`step` = the Bool of the model at the item)
    'lien_l2': dict(kind='test', part=False, bat='Pill.lien.battery', first=True),
    'levy_l2': dict(kind='test', part=False, bat='Pill.levy.battery', first=True),
    'skim_l2': dict(kind='test', part=False, bat='Pill.skim.battery', first=True),
    'skip_l2': dict(kind='test', part=False, bat='Pill.skip.battery', first=True),
    # `+levy` with a gate that MAY CRASH (track PG, run two; `levyM_l2` of lemmas/Link/Pg/LevyM.lean): the model's test
    # `g : α → Option Bool`, the product where `allOpt g L` returns (the fold stops at the first `false`: a gate that
    # crashes on a later item does not crash the arm).  The model's fold must stand as `allOpt (fun p => STEP p) L =
    # some r` in a hypothesis (the arm's `open`, from a lemma that says so of the model's own recursion)
    'levyM_l2': dict(kind='test', part=True, bat='Pill.levy.battery', first=True),
    # `+murn` (track PG, run two; lemmas/Link/Lib/Higher.lean): a TOTAL gate whose product is a unit, the model's
    # `g : α → Option β`, the product `L.filterMap g`.  The two forms of `+turn`: (a) `gate=BELL, item=VAR`, the gate's
    # `res` a mold `(unit M)`; (b) `item=(NAME, MOLD), res=M, step='LEAN TEXT'`, the text an `Option` of M's type
    'murn_l2': dict(kind='murn', part=False, bat='Pill.murn.battery', first=True),
    # `+spin` (track PG, run two): a gate of the door on `[item gen]` whose product is `[value gen]` (the state of
    # the spin is `gen` alone): `gate=BELL, item=VAR`; the model's spin must stand as `spinT (fun p s => CALL p s) L g
    # = some (R, g')` in a hypothesis (`spinT_mapM` turns a `mapM` in the monad into it)
    'spin_l2': dict(kind='spin', bat='Pill.spin.battery', first=True),
    # `+spin-split` (track PG, run three; `spinSplit_l2` of lemmas/Link/Pg/SpinSplit.lean): `+spin` whose gate returns
    # `[[h t] gen]`, the heads in one list and the tails in the other.  The entry as for `spin_l2`; the gate's `res`
    # is a cell mold `[H T]`; the model's fold must stand as `spinSplitT (fun p s => CALL p s) L g = some (R, g')`
    # (`spinSplitT_model` turns the model's `spinSplit` into it).  The link asks for the core that holds
    # `+spin-split` with layer two at its slot 65535: a hypothesis of the entry (`slot? 65535 K = some Pill.layer2`).
    # The battery has no name in a Links.lean: the row `s6/spin-split/$` of STDROW
    'spinSplit_l2': dict(kind='spin', bat='spsBat', first=True, split=True),
    # `+run:in` on a set of atoms (track PG, run two; `runIn_l2` of lemmas/Link/Lib/SetOps.lean): a gate on atoms whose
    # model is the total `F : Nat → Nat`, the product `setRun F s`; the theorem fixes the encoders.  Forms (b), (c) of
    # `+turn` with `item=(NAME, '@')` and no `res`.  The link is asked at the MEMBERS of the set (`hp : p ∈
    # HoonSet.toList s`): a gate that crashes off them (`(peg axe x)` at a look 0) takes `hf=` with the arm's fact
    # (the registration of this battery put the `folN` of `run:in` into the simp sets of the committed table From, whose
    # `+from-sure` calls `run:in` and is closed by hand: regenerated with the row's first consumer, `+laze-from-sure`)
    'runIn_l2': dict(kind='run', part=False, bat='Pill.in.run.battery', first=True),
}
for _f in FOLDS.values(): STDLEM.setdefault(_f['bat'], dict(fold=True))

# THE LIBRARY LINKS OF TRACK LIB (lemmas/Link/Lib/*.lean): one line each of lemmas/Link/Lib/registry.txt (track
# LIB's file, closed), then of tools/linkgen/registry-pil.txt (track PIL's: the links that LIB left for PIL to place
# and the two that stood in lemmas/Link/StdLib.lean, `got:by` and `put:by`, each with its twin at a map of the driver)
STDMORE = {}
REGFOLS = set()     # (run eleven) every formula of the registries, the `held` ones too: gen.py's `standing`
REGS = [os.path.join(FORM, 'lemmas', 'Link', 'Lib', 'registry.txt'), os.path.join(HERE, 'registry-pil.txt')]
for REG in REGS:
    if not os.path.exists(REG): continue
    for _line in open(REG, encoding='utf8'):
        if _line.startswith('#') or '|' not in _line: continue
        _arm, _bat, _how, _text = [x.strip() for x in _line.split('|', 3)]
        REGFOLS.add(_bat)
        if _how == 'held': continue      # (run eleven) a formula kept out of the rows of a grown table; its link is applied by an entry's `alts`
        if _how not in ('simp', 'rw'): sys.exit('%s: simp or rw expected: %s' % (os.path.basename(REG), _line))
        # SEVERAL LINES FOR ONE FORMULA (`tap:by` at `TreapMap` and at `FinMap`: one arm of the pill, two instances
        # of the model): the first is the entry, the others are tried after it (`STDMORE`)
        if _bat in STDLEM and STDLEM[_bat].get('reg'): STDMORE.setdefault(_bat, []).append({_how: _text, 'reg': True})
        else: STDLEM[_bat] = {_how: _text, 'reg': True}
        if _arm != '-' and _arm not in STDARMS: STDARMS.append(_arm)


MODEL_DEFS = None


def model_defs():
    """name -> the modules that define it: the model tree (lemmas/Run/Model, Link/ModelEq, Link/ModelAux, Link/Mold, Link/Drv) first, then
    the live files named by "main", then the rest of lemmas/{Ska,Total,Fin,Compiler}; the first definer is imported"""
    global MODEL_DEFS
    if MODEL_DEFS is None:
        import glob
        MODEL_DEFS = {}
        fs = sorted(glob.glob(os.path.join(FORM, 'lemmas', 'Run', 'Model', '**', '*.lean'), recursive=True))
        fs += sorted(glob.glob(os.path.join(FORM, 'lemmas', 'Link', 'ModelEq', '*.lean')))
        fs += [os.path.join(FORM, 'lemmas', 'Link', 'ModelAux.lean')]
        # a model twin that a mold file defines (`safeN`, `softSpotN` of lemmas/Link/Mold/Raw.lean, helper k4)
        fs += sorted(glob.glob(os.path.join(FORM, 'lemmas', 'Link', 'Mold', '*.lean')))
        # the twins of the driver arms (track DRV, lemmas/Link/Drv)
        fs += sorted(glob.glob(os.path.join(FORM, 'lemmas', 'Link', 'Drv', '**', '*.lean'), recursive=True))
        # the live models outside lemmas/Run/Model (the driver, the analysis, the optimizer, the registration;
        # the list of "main", 2026-12-23): a name defined in lemmas/Run/Model too is taken from there
        for pat in ('Ska/Bake.lean', 'Ska/CallGraph.lean', 'Ska/Analysis.lean', 'Ska/EvalFin.lean', 'Ska/PokeFlags.lean', 'Ska/Opt*.lean',
                    'Ska/PokeModel.lean', 'Ska/Types.lean', 'Total/RegFast.lean', 'Total/PokeFuel.lean', 'Total/Inlined.lean',
                    'Total/SccArm.lean', 'Total/InstanceX.lean', 'Fin/FinEnvDef.lean'):
            fs += sorted(glob.glob(os.path.join(FORM, 'lemmas', pat)))
        # last, every other file of the live trees (track L2M, 2026-12-23: `msgCa` is in Ska/RunStep.lean, `capeSize`
        # in Compiler/CapeSize.lean).  That the module BUILDS is not known here: column two says it
        for d in ('Ska', 'Total', 'Fin', 'Compiler'):
            fs += [f for f in sorted(glob.glob(os.path.join(FORM, 'lemmas', d, '*.lean'))) if f not in fs]
        for f in fs:
            mod = os.path.relpath(f, FORM)[:-5].replace(os.sep, '.')
            for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected |partial )*(?:def|abbrev) ([^\s:({\[]+)',
                                 open(f, encoding='utf8').read(), re.M):
                MODEL_DEFS.setdefault(m.group(1).split('.')[-1], []).append(mod)
    return MODEL_DEFS


def model_recursive(model):
    """does the definition of the model function name itself (so `fun_induction` has a theorem to use)?  Read off
    the text of its first definer: from `def NAME` to the next declaration at the left margin.  None: not found."""
    name = model.split('.')[-1]
    mods = model_defs().get(name, [])
    if not mods: return None
    txt = open(os.path.join(FORM, mods[0].replace('.', os.sep) + '.lean'), encoding='utf8').read()
    m = re.search(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected |partial )*(?:def|abbrev) (?:[\w.]+\.)?%s\b' % re.escape(name), txt, re.M)
    if not m: return None
    rest = txt[m.end():]
    e = re.search(r'^(?:@\[|/--|/-!|def |theorem |lemma |abbrev |instance |structure |inductive |noncomputable |private |protected |partial |end |namespace |section |open |mutual|termination_by|decreasing_by|#)', rest, re.M)
    body = rest[:e.start()] if e else rest
    return re.search(r'(?<![\w.])%s(?![\w\'])' % re.escape(name), body) is not None


def model_sig(model):
    """(number of explicit arguments, result type) of the model function, read off the text of its first definer
    (`def f (a b : T) (c : U) : R`, or the form with patterns `def f : T → U → R`); None when it is not found."""
    name = model.split('.')[-1]
    mods = model_defs().get(name, [])
    if not mods: return None
    txt = open(os.path.join(FORM, mods[0].replace('.', os.sep) + '.lean'), encoding='utf8').read()
    m = re.search(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected |partial )*(?:def|abbrev) (?:[\w.]+\.)?%s(?![\w\'])' % re.escape(name), txt, re.M)
    if not m: return None
    i = m.end(); n = 0
    while True:
        while i < len(txt) and txt[i] in ' \n': i += 1
        if i >= len(txt) or txt[i] not in '({[': break
        close = {'(': ')', '{': '}', '[': ']'}[txt[i]]; d = 0; j = i
        while j < len(txt):
            if txt[j] == txt[i]: d += 1
            elif txt[j] == close:
                d -= 1
                if d == 0: break
            j += 1
        if txt[i] == '(' and ':' in txt[i:j]: n += len(txt[i + 1:j].split(':')[0].split())
        i = j + 1
    if i >= len(txt) or txt[i] != ':': return (n, '')
    e = re.search(r':=|\n\s*\||\bwhere\b', txt[i:])
    ty = ' '.join(txt[i + 1:i + e.start()].split()) if e else ''
    parts = []; d = 0; cur = ''
    for ch in ty:
        if ch in '([{': d += 1
        elif ch in ')]}': d -= 1
        if ch == '→' and d == 0: parts.append(cur.strip()); cur = ''
        else: cur += ch
    parts.append(cur.strip())
    return (n + len(parts) - 1, parts[-1])


def camel(s):
    p = s.split('-')
    return p[0] + ''.join(x.capitalize() for x in p[1:])


SAMPLE_TREE = {}      # the tree of a nested sample, by the arm's short name (filled by hoon_header)
HEADER_LINE = {}      # the line of the `|=` of a gate header, by the name hoon_header was asked for
HEADER_END = {}       # the last line of its sample (the `==` of a `|=  $:`; else the line of the `|=`)


def _read_mold(s, i=0):
    """one mold at `s[i:]`: up to the first blank or `]` outside its own brackets (`(map [@uvre @] @uvre)`, `$@(~ *)`)"""
    depth = 0; k = i
    while k < len(s):
        ch = s[k]
        if ch in '([': depth += 1
        elif ch in ')]':
            if depth == 0: break
            depth -= 1
        elif ch == ' ' and depth == 0: break
        k += 1
    return s[i:k], k


def _parse_sample(s):
    """the sample of a `|=` as a tree: a part `face=mold` is the pair (face, mold) (`=sock` is `sock=sock`), a cell
    `[a b ..]` the list of its parts.  A part `face=[a=M b=N]` whose inner parts all have faces is read as the cell
    `[a=M b=N]` (the models take the inner parts: `pes=[sub=@uvre o=@uwoo]` of `+mono-try-call`); a part that is
    a bare mold name (`soft-walk`) has that name as its face; any other part with no face is refused"""
    pos = [0]
    def part(top=False):
        while pos[0] < len(s) and s[pos[0]] == ' ': pos[0] += 1
        if s[pos[0]] == '[':
            pos[0] += 1; kids = []
            while True:
                while s[pos[0]] == ' ': pos[0] += 1
                if s[pos[0]] == ']': pos[0] += 1; return kids
                kids.append(part())
        t, pos[0] = _read_mold(s, pos[0])
        m = re.match(r'([a-z0-9-]*)=(.+)$', t)
        if not m and re.fullmatch(r'[a-z][a-z0-9-]*', t): return ('', t)
        if not m or not t: raise ValueError('a part of the sample has no face: ' + t)
        if m.group(2).startswith('[') and not top:        # the whole sample `s=[ned=* lok=(set @)]` keeps its face
            try: return _parse_sample(m.group(2))
            except (ValueError, IndexError): pass
        return (m.group(1), m.group(2))
    t = part(True)
    while pos[0] < len(s) and s[pos[0]] == ' ': pos[0] += 1
    if pos[0] != len(s): raise ValueError('text after the sample: ' + s[pos[0]:])
    return t


def _bucol(L, j, rest):
    """a `$:  part .. ==` that starts at `rest` of line j: (the parts as one `[..]`, the line of its `==`)"""
    parts = [rest[2:].split('::')[0].strip()]
    k = j + 1
    while k < len(L) and L[k].strip() != '==':
        parts.append(L[k].split('  ::')[0].strip()); k += 1
    return '[%s]' % ' '.join(x for x in parts if x), k


def hoon_header(arm):
    """([(name, mold)], result mold) of the gate `++  arm`.  `arm` is the short name (the first `++  arm` of the
    file) or the path of the dump (`s6/comp/$/run`: the first `++  run` AFTER `++  comp`, so that an arm of a core
    is not taken for an arm of the same name before it).  Read: `|=  face=mold`, `|=  [a=M b=N]` (nested cells
    too), `|=  $:  a=M` over lines up to `==`; then `^-  mold` (or `^-  $:  .. ==`) within three lines.  A mold is
    read with its brackets balanced.
    THE HEADER CASES OF RUN THREE (track PG):
    (B) the cast is not within three lines (`+soft-cut`: `|=  $: .. ==`, pushes, `=*  res  $: .. ==`, `|-  ^-  [res
        _gen]`): the lines after the sample are read on over comments, one-line pushes (`=/`, `=|`, `=.`) and mold
        aliases (`=*  NAME  $: .. ==`, `=*  NAME  mold`) up to `|-  ^-  mold`; a cast that is an alias is its mold.
    (C), (D) NO `|=` TO READ: a mold arm `+$  NAME` called as a gate, a wet gate `|*` (`+uni-ju`: `|*  a=(jug)`, `|*
        b=_a`): `([], None)`.  The entry states such an arm by itself (`binders`, `sample`, `call`, `renc` / `rtype`;
        a mold gate at its bunt: the key `bunt`); without them l2gen stops at the product.
    An arm with NO SAMPLE that is no mold (`++  simple-next` / `^-  [next _gen]`, `+soft-done`) is no gate at all: its
    subject is its core.  It is stated by a `trap` entry with `subj`, and this function is not asked."""
    L = open(HOON, encoding='utf8').read().split('\n')
    start = 0
    arm0 = arm
    if '/' in arm:
        comps = [c for c in arm.split('/')[1:] if c != '$' and not c.startswith('^')]
        for c in comps[:-1]:
            for i in range(start, len(L)):
                if re.match(r'\s*\+\+  ' + re.escape(c) + r'(\s|$)', L[i]):
                    start = i + 1; break
        arm = comps[-1]
    for i, l in enumerate(L):
        if i < start: continue
        if re.match(r'\s*\+\+  ' + re.escape(arm) + r'(\s|$)', l):
            for j in range(i, i + 6):
                m = re.match(r'\s*(?:\+\+  \S+\s+)?\|=\s+(.*)$', L[j]) or re.search(r'\|=\(([^ ]+) ', L[j])
                if m:
                    sam = m.group(1).strip()
                    end = j
                    if sam.startswith('$:'): sam, end = _bucol(L, j, sam)
                    res = None
                    for k in range(end, end + 3):
                        r = re.search(r'\^-\s+\[(.*) _gen\]', L[k])
                        if r:
                            res = ('gen', r.group(1)); break
                        r = re.search(r'\^[-+]\s+(\S.*)$', L[k])
                        if r and r.group(1).startswith('$:'):
                            res = _bucol(L, k, r.group(1))[0]; break
                        if r:
                            res = _read_mold(r.group(1))[0]; break
                        r = re.search(r'`([a-z?@-]+)`', L[k])
                        if r:
                            res = r.group(1); break
                        # (track PG) the wide form on the line of a wide gate: `++  rn  |=(r=@uvre ^-(@uvre ..))`
                        r = re.search(r'\|=\([^ ]+ \^-\(', L[k])
                        if r:
                            res = _read_mold(L[k], r.end())[0]; break
                    if res is None:
                        # (B) the cast at the trap, behind pushes and mold aliases
                        k = end + 1; alias = {}
                        while k < min(len(L) - 1, end + 40):
                            l = L[k].strip()
                            if l == '' or l.startswith('::'): k += 1; continue
                            ma = re.match(r'=\*\s+([a-z0-9-]+)\s*$', l)
                            if ma and L[k + 1].strip().startswith('$:'):
                                alias[ma.group(1)], k = _bucol(L, k + 1, L[k + 1].strip()); k += 1; continue
                            ma = re.match(r'=\*\s+([a-z0-9-]+)\s\s+(\S.*)$', l)
                            if ma: alias[ma.group(1)] = ma.group(2).split('  ::')[0].strip(); k += 1; continue
                            if re.match(r'=[/|.]\s', l): k += 1; continue
                            ma = re.match(r'\|-\s+\^-\s+(\S.*)$', l)
                            if ma:
                                c = ma.group(1).split('  ::')[0].strip()
                                r = re.match(r'\[(.*) _gen\]$', c)
                                body = r.group(1) if r else _read_mold(c)[0]
                                res = ('gen', alias.get(body, body)) if r else alias.get(body, body)
                            break
                    tr = _parse_sample(sam)
                    if isinstance(tr, list) and any(isinstance(x, list) for x in tr):
                        # a nested sample (`[[at=@ pre=@] x=@]`): the faces in order, and the tree for the noun
                        flat = lambda t: [t] if isinstance(t, tuple) else [x for k in t for x in flat(k)]
                        args = flat(tr)
                        SAMPLE_TREE[arm] = tr
                    else:
                        args = tr if isinstance(tr, list) else [tr]
                    # `=blob` is `blob=blob`; a face with a hep (`o-0`, `b-callee`) is no Lean name: `o_0`
                    lf = lambda t: ((t[0] or t[1]).replace('-', '_'), t[1]) if isinstance(t, tuple) else [lf(k) for k in t]
                    args = [lf(x) for x in args]
                    if arm in SAMPLE_TREE: SAMPLE_TREE[arm] = lf(SAMPLE_TREE[arm])
                    HEADER_LINE[arm0] = j; HEADER_END[arm0] = end
                    return args, res
    # (C), (D): the arm is there and has no `|=`: a mold arm `+$`, a wet gate `|*`
    for i, l in enumerate(L):
        if i < start: continue
        if re.match(r'\s*\+\$  ' + re.escape(arm) + r'(\s|$)', l): return [], None
        if re.match(r'\s*\+\+  ' + re.escape(arm) + r'(\s|$)', l) and any(re.match(r'\s*(?:\+\+  \S+\s+)?\|\*\s', L[k]) for k in range(i, min(len(L), i + 4))):
            return [], None
    sys.exit('no gate header for ' + arm)


BUNT = [(r'@\w*', '0'), (r'\(list .*\)', '[]'), (r'\(unit .*\)', 'none'), (r'\?', 'true')]


def derive_trap(arm):
    """THE `trap` ENTRY OF THE BELL `GATE/$/^0/$`, DERIVED from the Hoon of the gate, or None.  The form read: the
    gate header `|=  sample`, then only `^-` lines and pushes WITH A MOLD (`=|  v=mold`, `=/  v=mold  value`), then
    `|-`.  The trap's subject is then `[trap v_k .. v_1 [gate [sample context]]]`, its variables the faces of the
    sample and the pushed ones (a trap may change any of them at `$(..)`), its product the gate's.  Besides the
    entry: `init`, the Lean text of each pushed variable at the trap's entry where it is plain (the bunt of an
    atom, a list, a unit, a flag; a face of the sample), for the gate's call."""
    m = re.fullmatch(r'(.*)/\$/\^0/\$', arm)
    if not m: return None
    gate = m.group(1)
    try:
        args, res = hoon_header(gate)
    except (SystemExit, ValueError, IndexError):
        return None
    if res is None: return None
    L = open(HOON, encoding='utf8').read().split('\n')
    pushed = []; k = HEADER_END[gate] + 1; guard = False
    while k < len(L):
        l = L[k].strip(); k += 1
        if l.startswith('^-') or l.startswith('::') or l == '': continue
        # (track PG, run three) a mold alias pushes nothing: `=*  NAME  $: .. ==` (the lines up to `==`), `=*  NAME  mold`
        if re.match(r'=\*\s+[a-z0-9-]+\s*$', l) and k < len(L) and L[k].strip().startswith('$:'):
            while k < len(L) and L[k].strip() != '==': k += 1
            k += 1; continue
        m1 = re.match(r'=\|\s+([a-z0-9-]+)=(\S.*?)\s*$', l)
        m2 = re.match(r'=/\s+([a-z0-9-]+)=(\([^)]*\)|\[[^\]]*\]|\S+)\s\s+(\S.*?)\s*$', l)
        if m1: pushed.append((m1.group(1).replace('-', '_'), m1.group(2), None))
        elif m2: pushed.append((m2.group(1).replace('-', '_'), m2.group(2), m2.group(3).replace('-', '_') if re.fullmatch(r'[a-z0-9-]+', m2.group(3)) else m2.group(3)))
        elif re.match(r'\|-(\s|$)', l): break
        elif re.match(r'\?[<>]\s', l) and '  ' not in l[4:].strip(): guard = True       # `?<  =(0 axe)`: an assertion pushes nothing
        else: return None
    else:
        return None
    names = [a for a, _ in args]
    if len(set(names + [p[0] for p in pushed])) != len(names) + len(pushed): return None      # a face shadowed
    door = isinstance(res, tuple)
    short = gate.split('/')[-1]
    def tnoun(t):
        if isinstance(t, tuple): return '{%s}' % (t[0] or t[1])
        r = tnoun(t[-1])
        for x in reversed(t[:-1]): r = '(C %s %s)' % (tnoun(x), r)
        return r
    sam = tnoun(SAMPLE_TREE[short]) if short in SAMPLE_TREE else tnoun([(a, mo) for a, mo in args])
    subj = '(C {row:%s/$} (C %s %s))' % (gate, sam, '{door}' if door else '{ctx}')
    for v, _, _ in pushed: subj = '(C {%s} %s)' % (v, subj)
    init = {}
    for v, mo, val in pushed:
        if val is None:
            for pat, txt in BUNT:
                if re.fullmatch(pat, mo): init[v] = txt
        elif val in names: init[v] = val
    return dict(of=gate + '/$', res=res[1] if door else res, vars=args + [(v, mo) for v, mo, _ in pushed],
                subj='C {fol} ' + subj, init=init, derived=True, guard=guard)


def bell_base(arm):
    """(track PG, run three) ONE BELL OF SEVERAL OF A NAME.  Layer one (gen.py) names the bells of a root NAME that
    has several `NAME#1 .. NAME#k`, in the order of the dump.  In a layer-two list such a bell stands under that
    name: the ROW (formula, what the bell knows, layer one) is the one of `NAME#k`; the Hoon header, the model and
    the entry are those of NAME (an entry under the key `NAME#k` itself goes first: one bell stated otherwise).
    The theorem is `«NAME#k».l2` (the `/$` at the end of NAME dropped, as for any arm).  This is NAME."""
    return re.sub(r'#\d+$', '', arm)


def thm_name(arm):
    """the name of the theorem of an arm: `ARM/$` is `ARM`, `ARM/$@TAG` is `ARM@TAG`, `ARM/$#k` is `ARM#k`"""
    return re.sub(r'/\$(@\w+)?(#\d+)?$', r'\1\2', arm)


def bound_scopes(text):
    """the binders `∀`, `∃`, `fun`, `λ` of a Lean text: (names, start, end), the names (typed groups `(a b : T)`, bare
    names up to `,`, `=>`, `:` or `∈`) and the stretch of the text they are bound in: from the binder word to the end
    of the bracket group it stands in (a `∀ b ∈ SET,` binds in SET too: it is `∀ b, b ∈ SET → ..`)"""
    out = []
    for m in re.finditer(r"∀|∃|λ|(?<![\w.'])fun(?![\w'])", text):
        j = m.end(); depth = 0; flat = []; names = set(); head = True
        while j < len(text):
            ch = text[j]
            if ch in '([{':
                if depth == 0 and head:
                    g_ = re.match(r"[(\[{]\s*((?:[A-Za-z_][\w']*\s+)+):", text[j:])
                    if g_: names |= set(g_.group(1).split())
                depth += 1
            elif ch in ')]}':
                if depth == 0: break
                depth -= 1
            elif depth == 0 and head:
                if ch == ',' or text.startswith('=>', j): head = False
                else: flat.append(ch)
            j += 1
        names |= set(re.findall(r"[A-Za-z_][\w']*", re.split(r'[:∈]', ''.join(flat))[0]))
        out.append((names, m.end(), j))
    return out


def spec_of(arm, bells=()):
    """the entry of `arm` with what is DERIVED: the `trap` of a bell `GATE/$/^0/$` that has none written (keys
    written under `trap` stay), and, for a gate whose trap `ARM/^0/$` is among `bells` and that says nothing of its
    own model: `opaque`, the trap's model, hypotheses and partiality, and the trap's call at the entry values.
    `arm` may be one bell of several, `NAME#k` (see `bell_base`): the entry and the header are those of NAME."""
    row_ = arm; arm = bell_base(arm)
    sp = dict(SPEC[row_] if row_ in SPEC else SPEC.get(arm, {}))
    if 'like' in sp:
        # (track PIL, run eleven) A STATEMENT LIKE ANOTHER ENTRY's: that entry, this one's keys over it
        base = spec_of(sp['like'], bells); own = sp; sp = {k_: v_ for k_, v_ in base.items() if k_ not in ('cases', 'script')}
        for k_, v_ in own.items():
            if k_ in ('trap', 'cache') and isinstance(v_, dict) and isinstance(sp.get(k_), dict): sp[k_] = dict(sp[k_], **v_)
            else: sp[k_] = v_
        # the texts of the general statement, for the induction hypotheses (`ih`)
        sp['_gen'] = dict(call=base.get('call'), grow=(base.get('cache') or {}).get('grow'),
                          binders=list((base.get('cache') or {}).get('binders', [])), fix=dict((base.get('trap') or {}).get('fix', {})))
        for v_, tx_ in sp.get('at', {}).items():
            # (run thirteen; found by tracks RUM and CAS C at `%mean`) NO CAPTURE: `at` is a substitution of TEXT, so a
            # name of the value that a binder of the base text binds over the variable would be the bound one
            # (`∀ b ∈ meanB nomm, ..` at `nomm := Nomm.mean p b q body k` asked its conclusion of EVERY bell: a stronger
            # premise, the case builds and no induction can use it).  Such an entry is refused; the binder of the base
            # entry is renamed (`bm`), or the field
            free_ = set(re.findall(r"(?<![\w.'])[A-Za-z_][\w']*(?![\w'.])", tx_))
            for what_, txt_ in [('call', sp.get('call') or ''), ('cache.grow', (sp.get('cache') or {}).get('grow') or '')] + \
                               [('cache.binders', x) for x in (sp.get('cache') or {}).get('binders', [])]:
                occ_ = [m_.start() for m_ in re.finditer(r"(?<![\w.'])%s(?![\w'])" % re.escape(v_), txt_)]
                if occ_:
                    # (found by track CAS A: `at=dict(goal=..)` in a generic case rewrote the `goal` that the base's
                    # `hRR`, `hRRd` bind) the variable itself bound in the text: `at` would rewrite a bound name
                    if any(v_ in ns_ and any(a_ <= o_ < b_ for o_ in occ_) for ns_, a_, b_ in bound_scopes(txt_)):
                        sys.exit('l2gen: %s: CAPTURE: `at` rewrites %s, which a binder of the base entry binds (%s: %s); state the value by a premise (`assume`) and `subst` it'
                                 % (row_, v_, what_, txt_[:160]))
                    cap_ = sorted(set(n_ for ns_, a_, b_ in bound_scopes(txt_) if any(a_ <= o_ < b_ for o_ in occ_) for n_ in ns_ & free_))
                    if cap_:
                        sys.exit('l2gen: %s: CAPTURE: `at` puts %s := %s into a text of the base entry that binds %s (%s: %s)'
                                 % (row_, v_, tx_, ' '.join(cap_), what_, txt_[:160]))
            sb_ = lambda s: re.sub(r"(?<![\w.'])%s(?![\w'])" % re.escape(v_), lambda m: tx_, s)
            if 'call' in sp: sp['call'] = sb_(sp['call'])
            if isinstance(sp.get('cache'), dict):
                c_ = dict(sp['cache'])
                if c_.get('grow'): c_['grow'] = sb_(c_['grow'])
                if c_.get('binders'): c_['binders'] = [sb_(x) for x in c_['binders']]
                sp['cache'] = c_
            if isinstance(sp.get('trap'), dict):
                sp['trap'] = dict(sp['trap'], fix=dict(sp['trap'].get('fix', {}), **{v_: tx_}))
    if arm.endswith('/^0/$') and 'subj' not in sp.get('trap', {}):
        d = derive_trap(arm)
        if d:
            sp['trap'] = dict(d, **sp.get('trap', {}))
            if 'door' not in sp and '{door}' in d['subj']: sp['door'] = True
        elif 'trap' in sp: sys.exit('%s: the trap entry has no `subj` and none is derived from the Hoon' % arm)
    if 'trap' in sp and '{part:' in sp['trap'].get('subj', ''):
        # A LEAF `{part:NAME}` (run eight; helper k3's `+laze-split-sure` hands the bell of the gate of `+split-sure`
        # to `+roll`: ONE bell in two gates, which knows of the gate it stands in what the two have in common): the
        # noun NAME is free and the theorem takes "what the bell knows of that place" as a hypothesis, which a
        # caller closes from its own noun by evaluation (`den_fit!`)
        tsub_ = parse_subj(sp['trap']['subj'])
        hy_ = list(sp.get('hyps', []))
        for x in subj_leaves(tsub_):
            if x.startswith('{part:'):
                pth = subj_path(tsub_, (x,))
                h = '(hk_%s : den st (K.slotP st [%s] «%s».row.k) %s)' % (x[6:-1], ', '.join('true' if b else 'false' for b in pth), row_, x[6:-1])
                if h not in hy_: hy_.append(h)
        sp['hyps'] = hy_
    if 'bunt' in sp:
        # THE `$` OF A MOLD `+$`, CALLED FOR ITS BUNT (run eight; the bell knows its sample, which is the bunt: the
        # default sample of a mold gate): `bunt` = the Lean text of that noun (the encoding of the model's default
        # value, or the literal), `lit` = the same noun written out in `C` / `A` (the run is on the literal; the two
        # are equal by `rfl`).  The theorem: for `sam = BUNT`, the gate on `sam` returns `BUNT`; a caller closes
        # `sam = BUNT` by `rfl` whatever way its own run wrote the constant
        b_ = sp['bunt']; l_ = sp.get('lit', b_)
        sp = dict(dict(binders='(sam : Noun) (hs : sam = %s)' % b_, sample='sam', call=b_, renc='{}', rtype='Noun', recursive=False,
                       open='subst hs' + ('; rw [show (%s) = %s from (by first | rfl | kernel_rfl)]' % (b_, l_) if l_ != b_ else '')), **sp)
    tarm = arm + '/^0/$'
    if arm.endswith('/$') and tarm in bells and not any(k in sp for k in ('call', 'open', 'roll', 'fold', 'trap', 'opaque')):
        tsp = spec_of(tarm)
        tr = tsp.get('trap')
        if tr and tr.get('derived') and not tr.get('guard') and 'call' in tsp and all(v in tr['init'] or v in dict(hoon_header(arm[:-2])[0]) for v, _ in tr['vars']):
            call = re.sub(r'\b(%s)\b' % '|'.join(re.escape(v) for v in tr['init']) if tr['init'] else r'(?!)', lambda m: tr['init'][m.group(1)], tsp['call'])
            sp.update(opaque=True, call=call)
            fx = tr.get('fix', {})
            short = arm[:-2].split('/')[-1]
            if fx: sp['_fix'] = fx
            if fx and short not in SAMPLE_TREE and 'binders' not in sp:
                # a face of the sample that the bells know: the gate is stated at the constant too
                gargs = hoon_header(arm[:-2])[0]
                sp['binders'] = ' '.join('(%s : %s)' % (a, mold(mo)[0]) for a, mo in gargs if a not in fx)
                sp['sample'] = sample_noun([mold(mo)[1].format(fx.get(a, a)) for a, mo in gargs])
            for k in ('model', 'partial', 'door'):
                if k in tsp and k not in sp: sp[k] = tsp[k]
            sp['hyps'] = sp.get('hyps', []) + [h for h in tsp.get('hyps', []) if h not in sp.get('hyps', [])]
    return sp


def turn_alt(fo, F, sp, arms, door):
    """THE GATE OF A `+turn` (track PG): `fold=dict(thm='turnT_l2' | 'turnM_l2', ..)`, in one of two forms.
    (a) `gate=BELL, item=VAR`: the gate is a bell of its own (it is not inlined in the bell of `+turn`), a `trap`
        entry with `rec=False` OUTSIDE the door (a pure gate, stated on `{ctx}`: in an arm of the door its context is
        the door's core); `item` is its variable that is the item (a list: the typed parts of a cell item); any other
        variable of the gate is a variable of the arm with the same name.  With `turnM_l2` a gate whose model is
        total is the step `some (call)`; `turnT_l2` asks for a total model.
    (b) `item=(NAME, MOLD), res=MOLD, step=LEAN TEXT`: the gate is INLINED in the bell of `+turn` (a few Nock
        operators with no bell and no row): `step` is the model's text of the gate's product at the item `NAME` (it may
        name the variables of the arm), and the gate's link is proved where it is asked, by running the Nock of the
        gate on the encoding of the item (`simp` with `nock_exec` and the encoders of the two molds, the item opened
        by its constructor where the Nock reads into it).  With `turnM_l2` (run two) the text is an `Option`: `none`
        where the gate crashes; the run is then under the model's hypothesis that the step returns, split by its test.
    (c) `item=(NAME, MOLD), res=MOLD, step=LEAN TEXT, hf='TACTIC'` (run two; CLASS V, the gate is a VALUE: a face of
        the sample, a noun `C gb (C gs gc)` of the arm's `binders`, with its link a hypothesis of the entry, e.g.
        `(f : Nat → Nat) (hren : ∀ x gul tr, minkR lib gul tr (C gb (C (A x) gc)) gb = some (Tone.zero (A (f x))))`):
        `step` is the model's text (`f e`), and `hf` closes the gate's link where the theorem asks it, after `intro p
        hp gul tr` (`exact hren p gul tr`); with `turnM_l2` after `intro p hp y hy gul tr`.
    `args=dict(VAR='LEAN TEXT')` with form (a) (run two): a variable of the gate that is no variable of the arm under
    its own name (a value the arm BUILDS before the fold and the gate reads from its context, `index` of `+laze-copy`):
    the text is the model's value, over the arm's variables; the noun at the variable's place must be its encoding up
    to `rfl`.
    A GATE THAT READS `gen` WITHOUT CHANGING IT (`sofs.gen`) is form (a) too: the gate is stated OUTSIDE the door, and
    what it reads is a hypothesis on its context, written in the SAME TEXT in the `hyps` of the gate's entry and of
    the arm's (`'(sofs : S)'`, `'(hlsofs : slot? AXIS ctx = some (HoonSet.toNoun sofs))'`): a hypothesis of the gate
    whose text stands among the arm's is passed by its name.
    The list is any noun that is the encoding of a list by the item's encoder (`hl`, by `rfl`: it fixes the list)."""
    par = lambda t: '(%s)' % t if ' ' in t else t
    encs = []
    if fo.get('gate'):
        if F['kind'] == 'run': sys.exit('fold: runIn_l2 is written for an inlined gate or a gate that is a value (`step`)')
        gsp = spec_of(fo['gate'], arms); gname = thm_name(fo['gate'])
        gtrap = gsp['trap']
        if gsp.get('door'): sys.exit('fold: the gate %s of a `+turn` is stated outside the door (no form for a gate that reads `gen`)' % fo['gate'])
        gargs = list(gtrap['vars']); gmold = dict(gargs)
        gpart = bool(gsp.get('partial'))
        if gpart and not F['part']: sys.exit('fold: the gate %s has a partial model: turnM_l2' % fo['gate'])
        items = fo['item'] if isinstance(fo['item'], list) else [fo['item']]
        tup = lambda root, k, n: root if n == 1 else root + ''.join(['.2'] * k) + ('.1' if k < n - 1 else '')
        proj = {a: tup('p', k, len(items)) for k, a in enumerate(items)}
        for a, t in fo.get('args', {}).items():
            if a in proj or a not in gmold: sys.exit('fold: `args` names a variable of the gate %s that is no item (%s)' % (fo['gate'], a))
            proj[a] = '(%s)' % t
        sub = lambda txt: re.sub(r"(?<![\w.])(%s)(?![\w'])" % '|'.join(re.escape(a) for a in proj), lambda m: '(%s)' % proj[m.group(1)] if '.' in proj[m.group(1)] and not proj[m.group(1)].startswith('(') else proj[m.group(1)], txt)
        gcall = sub(gsp['call'])
        if F['kind'] == 'murn':
            mu = re.fullmatch(r'\(unit (.+)\)', gtrap['res'].strip())
            if not mu or gpart: sys.exit('fold: the gate %s of a `+murn` has a total model and a product `(unit M)`' % fo['gate'])
            gres = mold(mu.group(1))
        else: gres = mold(gtrap['res'])
        pty = ' × '.join(par(mold(gmold[a])[0]) if k < len(items) - 1 else mold(gmold[a])[0] for k, a in enumerate(items))
        pn = sample_noun([mold(gmold[a])[1].format(proj[a] if '.' not in proj[a] else '(%s)' % proj[a]) for a in items])
        gbind = [a for a, _ in gargs if a not in gtrap.get('fix', {})]
        ghy = [(re.match(r'\((\w+)', h).group(1) if h in sp.get('hyps', []) else '(by den_fit!)' if re.match(r'\(hk_', h) else '(by first | assumption | (simp [nock_exec, *]; done))') for h in gsp.get('hyps', [])]
        # a callee of the gate that rides as a hypothesis (`assume` of the gate's entry) is found at the arm
        ghy += ['(by assumption)' for _ in gsp.get('assume', [])]
        barg = ' '.join('(%s)' % proj.get(a, a) for a in gbind)
        xs_ = ' '.join('_' for _ in gargs); rf = ' '.join('rfl' for _ in gargs)
        dn = '(by first | den_fit! | den_door!)'
        ex_ = 'exact'; after_ = ''
        if fo.get('args'):
            # (helper k20, `+skip` of `+copy-lazy`; track PG, run four) A GATE WITH `args`: a variable of the gate is a
            # value the arm builds, its noun in the subject is that value's encoding only up to `rfl`, and under
            # `exact` the blocks for the gate's hypotheses and context ran before the goal had fixed the context.
            # `refine` with those left as goals, closed in their order after it
            after_ = ''.join('; (· %s)' % x[4:-1] for x in ghy + [dn] if x.startswith('(by '))
            ghy = ['?_' if x.startswith('(by ') else x for x in ghy]; dn = '?_'; ex_ = 'refine'
        tot = "%s «%s».l2 lib %s %s %s %s %s gul tr%s" % (ex_, gname, barg, ' '.join(ghy), xs_, dn, rf, after_)
        if not F['part']: hf = '(intro p hp gul tr; %s)' % tot
        elif gpart: hf = "(intro p hp y hy gul tr; %s «%s».l2 lib %s %s y %s %s hy %s gul tr%s)" % (ex_, gname, barg, ' '.join(ghy), xs_, dn, rf, after_)
        else: hf = '(intro p hp y hy gul tr; injection hy with hy; subst hy; %s)' % tot
        step = gcall if (gpart or not F['part']) else 'some (%s)' % gcall
        for a in items: encs += [x for x in mold(gmold[a])[2] if x not in encs]
    else:
        iname, imold = fo['item']
        gres = mold(fo.get('res', '?') if F['kind'] == 'test' else fo.get('res', '@') if F['kind'] == 'run' else fo['res'])
        pty = mold(imold)[0]
        pn = mold(imold)[1].format('p')
        step = re.sub(r"(?<![\w.])%s(?![\w'])" % re.escape(iname), 'p', fo['step'])
        for x in mold(imold)[2] + gres[2] + sp.get('extra', []) + ['listNoun'] + (['unitNoun_l2_none', 'unitNoun_l2_some'] if F['kind'] == 'murn' else []):
            if x not in encs: encs.append(x)
        # `open=[NAME ..]`: what only the run of the gate unfolds (its formula where the table writes it by a name
        # of lemmas/Pill, an encoder the arm keeps folded); a test in the gate: its cases (see roll_inl_alt)
        # a test gate whose product is the flag of a Nock `5` itself: `eqCode` is opened (under a `6` it never stands)
        run0 = 'simp [nock_exec, flag, %s, *]' % ', '.join(encs + [x for x in fo.get('open', []) + (['eqCode'] if F['kind'] == 'test' else []) if x not in encs])
        run = '%s; done' % run0
        cas = '%s; split <;> simp [nock_exec, eq_comm, *]; done' % run0
        if F['kind'] == 'murn':
            # the unit of the model's step stands under its test: the cases first, then the run with the encoders
            full = 'simp [nock_exec, flag, eq_comm, %s, *]' % ', '.join(encs)
            cas = '%s; split <;> %s; done) | (split <;> %s; done' % (run0, full, full)
        hf = ('(intro p hp gul tr; refine minkR_of_nock lib gul tr ?_; first | (%s) | (%s) | (cases p; first | (%s) | (%s)))'
              % (run, cas, run, cas))
        if F['part']:
            # A PARTIAL INLINED GATE (run two): the theorem asks the link where the model's step returns (`hy`); the
            # step's test is split in `hy` (the crash case has no goal), the value is read off it, then the run
            prun = 'injection hy with hy; subst hy; first | (%s) | (%s)' % (run, cas)
            hy1 = '(%s) | (split at hy <;> first | contradiction | (%s))' % (prun, prun)
            hf = ('(intro p hp y hy gul tr; refine minkR_of_nock lib gul tr ?_; first | %s | (cases p; dsimp only at hy; first | %s))' % (hy1, hy1))
        if fo.get('hf'):
            # THE GATE IS A VALUE (class V): its link is a hypothesis of the entry, used by the entry's own tactic
            hf = '(intro p hp %sgul tr; %s)' % ('y hy ' if F['part'] else '', fo['hf'])
    encs += [x for x in gres[2] if x not in encs]
    encs += [x for x in ('listNoun',) if x not in encs]
    if F['kind'] == 'test':
        named = ['(pn := fun (p : %s) => %s)' % (pty, pn), '(%s := fun (p : %s) => %s)' % ('g' if F['part'] else 'p', pty, step)]
    elif F['kind'] == 'run':
        # the set type is named (`S`, the tables' own): the theorem's instances are found at the rewrite
        named = ['(S := S)', '(F := fun (p : Nat) => %s)' % step]
    elif F['kind'] == 'murn':
        named = ['(pn := fun (p : %s) => %s)' % (pty, pn), '(pb := fun (y : %s) => %s)' % (gres[0], gres[1].format('y')),
                 '(g := fun (p : %s) => %s)' % (pty, step)]
    else:
        named = ['(pn := fun (p : %s) => %s)' % (pty, pn), '(pb := fun (y : %s) => %s)' % (gres[0], gres[1].format('y')),
                 '(%s := fun (p : %s) => %s)' % ('g' if F['part'] else 'F', pty, step)]
    return ('(l2_rw (%s lib %s) (first | assumption | rfl | %s | (simp [%s]; done)))' % (fo['thm'], ' '.join(named), hf, ', '.join(encs)))


def roll_inl_alt(fo, F, sp):
    """THE INLINED GATE OF A `+roll` (track PG): `fold=dict(thm='roll_l2', item=(NAME, MOLD), acc=(NAME, MOLD),
    step='LEAN TEXT')`.  The gate has no bell of its own (its Nock stands in the bell of `+roll`); `step` is its model
    on the item and the accumulator, a total function: `gf := fun p s => some STEP`.  The link of the gate is the run
    of its Nock (`minkR_of_nock` + `simp` over the molds' lists and the arm's `extra`).  The theorem's `hr`, that the
    model's fold returns, must stand as a hypothesis of that very fold (a `pre` line of the entry, from a lemma that
    says what the fold is in the model's words): `L.foldlM (fun ACC ITEM => some STEP) s0 = some r`.
    `open=[NAME ..]` of the key: what the run of the gate unfolds and the arm's own steps do not (the gate's formula
    where the table writes it by its name of lemmas/Pill, `Pill.recursive_call.cnt`; an encoder that the arm keeps
    folded, `Ana.identNoun`)."""
    if fo['thm'] not in ('roll_l2', 'rollT_l2'): sys.exit('fold: an inlined gate (`step`) of a fold is linked by roll_l2 or rollT_l2 only')
    (iname, imold), (aname, amold) = fo['item'], fo['acc']
    ie, ae = mold(imold), mold(amold)
    ren = lambda txt: re.sub(r"(?<![\w.])%s(?![\w'])" % re.escape(aname), 's',
                             re.sub(r"(?<![\w.])%s(?![\w'])" % re.escape(iname), 'p', txt))
    encs = []
    for x in ie[2] + ae[2] + sp.get('extra', []) + ['listNoun']:
        if x not in encs: encs.append(x)
    run = 'simp [nock_exec, flag, %s, *]' % ', '.join(encs + [x for x in fo.get('open', []) if x not in encs])
    # a test of the gate leaves an `if` on each side (the formula's and the model's, which may read the equation
    # the other way round): the cases of the first, the second by the case's hypothesis.  No `simp_all`: among the
    # arm's hypotheses it runs out of recursion depth, an error that `first` does not catch
    fin = "(%s; done) | (%s; split <;> simp [nock_exec, eq_comm, *]; done)" % (run, run)
    hf = ("(intro p hp s s' hi h gul tr; injection h with h; subst h; refine minkR_of_nock lib gul tr ?_; "
          "first | %s | (cases p; first | %s))" % (fin, fin))
    if F.get('tot'):
        # `rollT_l2`: the step itself, the gate's link asked at an item and any accumulator
        hf = "(intro p hp s gul tr; refine minkR_of_nock lib gul tr ?_; first | %s | (cases p; first | %s))" % (fin, fin)
        named = ['(pn := fun (p : %s) => %s)' % (ie[0], ie[1].format('p')), '(toN := fun (s : %s) => %s)' % (ae[0], ae[1].format('s')),
                 '(f := fun (p : %s) (s : %s) => %s)' % (ie[0], ae[0], ren(fo['step']))]
        return ('(l2_rw (%s lib %s) (first | assumption | rfl | %s | (simp [%s]; done)))' % (fo['thm'], ' '.join(named), hf, ', '.join(encs)))
    named = ['(pn := fun (p : %s) => %s)' % (ie[0], ie[1].format('p')), '(toN := fun (s : %s) => %s)' % (ae[0], ae[1].format('s')),
             '(gf := fun (p : %s) (s : %s) => some (%s))' % (ie[0], ae[0], ren(fo['step'])), '(I := fun _ => True)']
    return ('(l2_rw (roll_l2 lib %s) (first | assumption | rfl | trivial | (intros; trivial) | %s | (simp [%s]; done)))'
            % (' '.join(named), hf, ', '.join(encs)))


def spin_alt(fo, F, sp, arms, door):
    """THE GATE OF A `+spin` (track PG, run two): `fold=dict(thm='spin_l2', gate=BELL, item=VAR)`.  The gate is a bell of
    its own, a `trap` entry with `rec=False` and `door=True` whose sample is `[item gen]` (`{gen}` in its subject; the
    door's own state is stale there, `{door0}`) and whose product is `[value gen]`: the state of the spin is `gen`, the
    invariant its mode.  `item`: the gate's variable that is the item (a list: the typed parts of a cell item); any
    other variable of the gate is a variable of the arm with the same name.  `hr` of `spin_l2`, that the model's spin
    returns, is found among the hypotheses: it must stand as `spinT (fun p s => CALL p s) L g = some (R, g')`.
    `args=dict(VAR='LEAN TEXT')` as in `turn_alt` (run three; helper k9's first run, `+copy-lazy`: the gate's `idx` is
    a map the arm builds).  A GATE ON `GenSf` (its model in `CMS`; the arm is then on `GenSf` too and its lines go
    through `sfy`, which turns the state's type): the invariant is the mode of `s.g`, kept by `drop_ofS`; the keys
    `cache`, `sofs` of the fold (default: the variables of those names) are the nouns of the frame in `toN`.
    A GATE OF THE FORM `RM` (track PG, run five; the gates of `+rewrite-par`, `+rewrite-body`, `+rewrite-args` in the
    `|^` of `+to-straight`; `spin_l2` is stated for any state type): the state is `Nat × TreapMap Hoon.mugF Nat`, its
    noun `rmNoun s`, and there is NO MODE: the invariant is `True`, and the gate's theorem takes no mode fact.  The
    caller is of the form too, so the type and the noun are written by `rmy` from the door's text.  A gate whose entry
    states `binders` (the model's parameters before its variables): they are given by NAME, the item in its place (the
    caller has the parameters under the same names); the gate's `assume` hypotheses follow its `hyps`."""
    par = lambda t: '(%s)' % t if ' ' in t else t
    gsp = spec_of(fo['gate'], arms); gname = thm_name(fo['gate'])
    gtrap = gsp['trap']
    if not gsp.get('door'): sys.exit('fold: spin_l2 is written for a gate of the door whose state is `gen` (%s is none)' % fo['gate'])
    gargs = list(gtrap['vars']); gmold = dict(gargs)
    gms = model_sig(gsp['model']) if gsp.get('model') else None
    gsf = bool(gsp.get('sf', bool(gms and 'CMS' in gms[1])))
    grm = bool(not gsf and gsp.get('rm', bool(gms and re.search(r'\bRM\b', gms[1]))))
    items = fo['item'] if isinstance(fo['item'], list) else [fo['item']]
    tup = lambda root, k, n: root if n == 1 else root + ''.join(['.2'] * k) + ('.1' if k < n - 1 else '')
    proj = {a: tup('p', k, len(items)) for k, a in enumerate(items)}
    for a, t in fo.get('args', {}).items():
        if a in proj or a not in gmold: sys.exit('fold: `args` names a variable of the gate %s that is no item (%s)' % (fo['gate'], a))
        proj[a] = '(%s)' % t
    sub = lambda txt: re.sub(r"(?<![\w.])(%s)(?![\w'])" % '|'.join(re.escape(a) for a in proj), lambda m: '(%s)' % proj[m.group(1)] if '.' in proj[m.group(1)] and not proj[m.group(1)].startswith('(') else proj[m.group(1)], txt)
    gcall = sub(gsp['call'])
    gres = mold(gtrap['res'])
    Gty_ = 'Gen (TreapMap Hoon.mugF)'
    pty = ' × '.join(par(mold(gmold[a])[0]) if k < len(items) - 1 else mold(gmold[a])[0] for k, a in enumerate(items))
    pn = sample_noun([mold(gmold[a])[1].format(proj[a] if '.' not in proj[a] else '(%s)' % proj[a]) for a in items])
    if F.get('split'):
        # the two encoders of `spinSplit_l2`: the gate's product is a cell mold `[H T]`
        r_ = gtrap['res'].strip()
        if not (r_.startswith('[') and r_.endswith(']')): sys.exit('fold: the gate of spinSplit_l2 returns a cell `[H T]` (%s: %s)' % (fo['gate'], r_))
        mh_, k_ = _read_mold(r_[1:-1], 0); mt_ = r_[1:-1][k_:].strip()
        strip_ = lambda m: m.split('=', 1)[1] if re.match(r'[a-z0-9-]+=', m) else m
        gh_, gt_ = mold(strip_(mh_)), mold(strip_(mt_))
        pbs = ['(ph := fun (y : %s) => %s)' % (gh_[0], gh_[1].format('y')), '(pt := fun (y : %s) => %s)' % (gt_[0], gt_[1].format('y'))]
        gres = ('(%s) × (%s)' % (gh_[0], gt_[0]), None, [x for x in gh_[2]] + [x for x in gt_[2] if x not in gh_[2]])
    else:
        pbs = ['(pb := fun (y : %s) => %s)' % (gres[0], gres[1].format('y'))]
    named = ['(pn := fun (p : %s) => %s)' % (pty, pn)] + pbs + [
             # (run four) on `GenSf` the state noun is written here, not by `sfy`: `cache` / `sofs` of the fold = the Lean
             # text of the noun at that place of the frame where the arm's `pre` has replaced the variable (`+copy-lazy`
             # reads `sofs = A 0` off its bell and substitutes it: the name `sofs` is gone, and the step did not elaborate)
             '(toN := fun (s : %s) => %s)' % (Gty_, 'genSfNoun s %s %s' % (fo.get('cache', 'cache'), fo.get('sofs', 'sofs')) if gsf else 'genNoun s fr'),
             '(gf := fun (p : %s) (s : %s) => (%s) s)' % (pty, Gty_, gcall),
             '(I := fun _ => True)' if grm else '(I := fun s => s.%sdrop = false)' % ('g.' if gsf else '')]
    hI = "(intro p s r hi h; exact (%s (m := %s) h).trans hi)" % ('drop_ofS' if gsf else 'drop_of', gcall)
    if grm: hI = '(intro p s r hi h; exact True.intro)'
    gbind = [a for a, _ in gargs if a not in gtrap.get('fix', {})]
    # (run five) a gate whose entry states its binders: one argument per explicit binder of that text, by name
    if 'binders' in gsp: gbind = binder_names(gsp['binders'])
    ghy = []
    for h in gsp.get('hyps', []) + gsp.get('assume', []):
        n = re.match(r'\((\w+)', h).group(1)
        ghy.append(n if h in sp.get('hyps', []) else '(by den_fit!)' if n.startswith('hk_') else '(by first | assumption | (simp [nock_exec, *]; done))')
    barg = ' '.join('(%s)' % proj.get(a, a) for a in gbind)
    xs_ = ' '.join('_' for _ in gargs); rf = ' '.join('rfl' for _ in gargs)
    # (helper k20, the first `+spin` that fired: `+copy-lazy`; track PG, run four) `refine` with the gate's context
    # left as a goal: under `exact` the block `(by den_door)` ran before the goal had fixed the context and took
    # `hctx`.  A GATE ON `GenSf`: its theorem takes the state by three binders (PIL's `sf3y`), and the stale state of
    # the door in its subject is given as a triple (the unifier does not find it)
    ex = "intro p hp s r hi h gul tr; refine «%s».l2 lib %s%s %s %s r %s ?_ %sh %s gul tr; den_door" % (
        gname, '(g0 := ⟨_, _, _⟩) ' if gsf and '{door0}' in gtrap['subj'] else '', barg, ' '.join(ghy), 's.g s.soft s.sofp' if gsf else 's', xs_, '' if grm else 'hi ', rf)
    encs = list(gres[2])
    for a in items: encs += [x for x in mold(gmold[a])[2] if x not in encs]
    encs += [x for x in ('listNoun', 'genNoun_fold', 'blob_fold') if x not in encs]
    return ('(l2_rw (%s lib %s) (first | assumption | rfl | trivial | %s | (%s) | (simp [%s]; done)))'
            % (fo['thm'], ' '.join(named), hI, ex, ', '.join(encs)))


def fold_alt(fo, sp, arms, door):
    """THE FOLD OF A GATE OF THE ARM (`fold=dict(thm=, gate=, item=, acc=)` of the caller's entry; `roll=dict(..)`
    is `fold` with `thm='roll_l2'`): one alternative of the loop, `l2_rw` with the theorem `thm` (a row of FOLDS)
    at the gate's own theorem.  The gate is a `trap` entry with `rec=False`: an arm of the door (its accumulator is
    value and `gen`, the invariant the mode of `gen`) or a pure gate (stated on any context; in an arm of the door
    its context is the door's core).  `item`: the gate's variable that is the item (a list of them: the parts of a
    cell item, or key and value); `acc`: its variables that are the accumulator, in order; any other variable of
    the gate is a variable of the caller of the same name (a face of the caller's sample that the gate reads from
    its context).  The side conditions are closed after the rewrite has fixed the nouns, in the theorem's order."""
    if fo['thm'] not in FOLDS: sys.exit('fold: no row of FOLDS (l2gen.py) for the theorem %s' % fo['thm'])
    F = FOLDS[fo['thm']]
    if F.get('kind') in ('turn', 'test', 'murn', 'run'): return turn_alt(fo, F, sp, arms, door)
    if F.get('kind') == 'spin': return spin_alt(fo, F, sp, arms, door)
    if 'step' in fo: return roll_inl_alt(fo, F, sp)
    gsp = spec_of(fo['gate'], arms); gname = thm_name(fo['gate'])
    gtrap = gsp['trap']
    gargs = list(gtrap['vars']); gmold = dict(gargs)
    gdoor = bool(gsp.get('door'))
    gpart = gdoor or bool(gsp.get('partial'))
    items = fo['item'] if isinstance(fo['item'], list) else [fo['item']]
    acc = fo['acc']
    proj = {}
    tup = lambda root, k, n: root if n == 1 else root + ''.join(['.2'] * k) + ('.1' if k < n - 1 else '')
    if F['item'] == 'kv':
        if len(items) != 2: sys.exit('fold: %s asks for item=[key, value]' % fo['thm'])
        proj[items[0]] = 'p'; proj[items[1]] = 'v'
    elif F['item'] == 'fst':
        proj[items[0]] = 'p.1'
    else:
        for k, a in enumerate(items): proj[a] = tup('p', k, len(items))
    sroot = 's.1' if gdoor else 's'
    for k, a in enumerate(acc): proj[a] = tup(sroot, k, len(acc))
    sub = lambda txt, pr: re.sub(r'(?<![\w.])(%s)(?![\w\'])' % '|'.join(re.escape(a) for a in pr), lambda m: '(%s)' % pr[m.group(1)] if '.' in pr[m.group(1)] else pr[m.group(1)], txt)
    # the model's step: the gate's call at the item and the accumulator (at a key with its value: the key only)
    gfproj = {a: x for a, x in proj.items() if not (F['item'] == 'kv' and a == items[1])}
    gcall = sub(gsp['call'], gfproj)
    gres = mold(gtrap['res'])
    Gty_ = 'Gen (TreapMap Hoon.mugF)'
    sty = '(%s) × %s' % (gres[0], Gty_) if gdoor else gres[0]
    # the type of the item as the theorem folds over it
    ity = lambda a: mold(gmold[a])[0]
    par = lambda t: '(%s)' % t if ' ' in t else t
    if F['item'] == 'kv': pty = ity(items[0])
    elif F['item'] == 'fst': pty = '%s × Unit' % par(ity(items[0]))
    else: pty = ' × '.join(par(ity(a)) if k < len(items) - 1 else ity(a) for k, a in enumerate(items))
    if gdoor:
        gf = 'fun (p : %s) (s : %s) => (%s) s.2' % (pty, sty, gcall)
        toN = 'fun s : %s => C %s (genNoun s.2 fr)' % (sty, gres[1].format('s.1'))
        inv = 'fun s => s.2.drop = false'
        hI = "(intro p s s' hi h; exact (drop_of (m := %s) h).trans hi)" % gcall
    else:
        gf = 'fun (p : %s) (s : %s) => %s' % (pty, sty, gcall if gpart else 'some (%s)' % gcall)
        toN = 'fun s : %s => %s' % (sty, gres[1].format('s'))
        inv = 'fun _ => True'
        hI = '(intros; trivial)'
    named = []
    if F['penc'] == 'pn':
        ie = [mold(gmold[a])[1].format(proj[a] if '.' not in proj[a] else '(%s)' % proj[a]) for a in items]
        named.append('(pn := fun (p : %s) => %s)' % (pty, sample_noun(ie)))
    elif F['penc'] == 'f':
        e = mold_entry(gmold[items[-1]])
        named.append('(f := %s)' % mold_fn(e))
    if F.get('tot'):
        if gpart: sys.exit('fold: %s is written for a pure gate with a total model (%s is none): roll_l2' % (fo['thm'], fo['gate']))
        named += ['(toN := %s)' % toN, '(f := fun (p : %s) (s : %s) => %s)' % (pty, sty, gcall)]
    else: named += ['(toN := %s)' % toN, '(gf := %s)' % gf, '(I := %s)' % inv]
    # (track PG, run three; two causes helper k9 met at `+into-need`)  `init` of the fold: the Lean text of the FIRST
    # accumulator.  The theorem asks `x = toN s` for the accumulator's noun `x` of the run; where `x` is a literal (the
    # bunt of the gate's sample, `[%none ~]`) no unifier finds `s` in `needNoun ?s`, so the entry names it.
    # `den` of the fold: the tactic for "the gate's context fits what its bell knows".  Default `den_door` (the
    # context is the door's core, or the caller's own context unchanged); a gate built INSIDE A TRAP of the door has
    # the trap's subject for its context, cells over the door's core: `den='den_over'` (lemmas/Link/Pg/HgForm.lean,
    # which the entry imports) takes the cells one by one and the door at the end.
    if 'init' in fo: named.append('(s := %s)' % fo['init'])
    dn_ = '(by %s)' % fo.get('den', 'den_door')
    gbind = [a for a, _ in gargs if a not in gtrap.get('fix', {})]
    hyn = [re.match(r'\((\w+)', h).group(1) for h in sp.get('hyps', [])]
    ghy = []
    for h in gsp.get('hyps', []):
        n = re.match(r'\((\w+)', h).group(1)
        # a hypothesis the caller has under the same name and text; any other is found where the theorem asks
        # a hypothesis `hk_NAME` of the gate (PIL's template leaf `{part:NAME}`: what the gate's bell knows of a place
        # of its subject) is a `den` fact of the caller's store
        ghy.append(n if h in sp.get('hyps', []) else '(by den_fit!)' if n.startswith('hk_') else '(by first | assumption | (simp [nock_exec, *]; done))')
    barg = ' '.join('(%s)' % proj.get(a, a) for a in gbind)
    xs_ = ' '.join('_' for _ in gargs); rf = ' '.join('rfl' for _ in gargs)
    intro = "intro p v hv s s' hi h gul tr" if F['item'] == 'kv' else "intro p hp s s' hi h gul tr"
    if gdoor:
        ex = "exact «%s».l2 lib %s %s s.2 s' %s %s hi h %s gul tr" % (gname, barg, ' '.join(ghy), xs_, dn_, rf)
    elif gpart:
        ex = "exact «%s».l2 lib %s %s s' %s %s h %s gul tr" % (gname, barg, ' '.join(ghy), xs_, dn_, rf)
    else:
        ex = "injection h with h; subst h; exact «%s».l2 lib %s %s %s %s %s gul tr" % (gname, barg, ' '.join(ghy), xs_, dn_, rf)
    encs = list(gres[2])
    for a in items + acc:
        encs += [x for x in mold(gmold[a])[2] if x not in encs]
    encs += [x for x in ('listNoun', 'flag', 'HoonSet.toNoun_empty') if x not in encs]
    if F.get('tot'):
        ex = "intro p hp s gul tr; exact «%s».l2 lib %s %s %s %s %s gul tr" % (gname, barg, ' '.join(ghy), xs_, dn_, rf)
        return ('(l2_rw (%s lib %s) (first | assumption | rfl | (%s) | (simp [%s]; done)))' % (fo['thm'], ' '.join(named), ex, ', '.join(encs)))
    return ('(l2_rw (%s lib %s) (first | assumption | rfl | trivial | %s | (%s; %s) | (simp [%s]; done)))'
            % (fo['thm'], ' '.join(named), hI, intro, ex, ', '.join(encs)))


def called_rows(links, root):
    """the rows that the nomm `root` of Links.lean calls directly, the rows with no arm name followed"""
    body = dict(re.findall(r'noncomputable def (\S+) : Nomm := (.*)', links))
    seen = set(); rows = set(); todo = [root]
    while todo:
        x = todo.pop()
        if x in seen or x not in body: continue
        seen.add(x)
        # a shared piece `n12` of the nomm; NOT the constructors `Nomm.n6` (found by track L2M: they sent the walk
        # into the pieces `n6`, `n7` of another arm of the table, and the arm got the callee facts of that arm)
        for n in re.findall(r'(?<![.\w])n\d+\b', body[x]):
            todo.append(n)
        for r in re.findall(r'bellAt st tab (\d+)', body[x]):
            if int(r) not in rows:
                rows.add(int(r)); todo.append('«row%s/».nomm' % r)
    return rows


def bell_of(links, arm):
    """`NAME#of:CALLER` resolved to the `NAME#k` of this table: the one bell of NAME (a root: layer one has
    `theorem «NAME#k».at`) whose row the nomm of CALLER calls.  Any other name is returned as it is."""
    mof = re.fullmatch(r'(.*)#of:(.*)', arm)
    if not mof: return arm
    if '«%s».nomm' % mof.group(2) not in links: sys.exit('%s: %s is no root of the table (no nomm of it)' % (arm, mof.group(2)))
    cs_ = called_rows(links, '«%s».nomm' % mof.group(2))
    ks_ = [k for k, j_ in re.findall(r'theorem «%s#(\d+)»\.at : tab\.get (\d+) = ' % re.escape(mof.group(1)), links) if int(j_) in cs_]
    if len(ks_) != 1: sys.exit('%s: %d bells of %s are called by the nomm of %s (one expected)' % (arm, len(ks_), mof.group(1), mof.group(2)))
    return '%s#%s' % (mof.group(1), ks_[0])


def parse_subj(tmpl):
    """the template of a subject, `C a (C b c)`, as nested tuples ('C', a, b) with the leaves as strings"""
    toks = re.findall(r'\(|\)|[^\s()]+', tmpl)
    pos = [0]
    def atom():
        t = toks[pos[0]]; pos[0] += 1
        if t == '(':
            e = expr()
            # (track PS, run three; item 3(b) of run two) the usual cause, said: a leaf that is a literal or an application
            if pos[0] >= len(toks) or toks[pos[0]] != ')':
                sys.exit('subject template: `)` expected after `%s` in %s\n  A LEAF IS A NAME OR A `{var}`: a literal (`(A 0)`) or an application (`(f x)`) is not read.  '
                         'Make it a variable of `vars` and give its value: `fix={\'NAME\': \'VALUE\'}` in the trap\'s dict (a constant that the bell knows; '
                         'for an atom the value is the number, the mold writes `A`), or a variable of a mold whose encoder is the application.'
                         % (' '.join(toks[max(0, pos[0] - 2):pos[0]]), tmpl))
            pos[0] += 1
            return e
        return t
    def expr():
        if toks[pos[0]] == 'C':
            pos[0] += 1
            a = atom(); b = atom()
            return ('C', a, b)
        return atom()
    e = expr()
    if pos[0] != len(toks): sys.exit('subject template: text left in ' + tmpl)
    return e


def subj_path(e, leaves, p=()):
    """the path (False = head) of the first leaf of `leaves` in the template, or None"""
    if isinstance(e, tuple):
        r = subj_path(e[1], leaves, p + (False,))
        return r if r is not None else subj_path(e[2], leaves, p + (True,))
    return p if e in leaves else None


def subj_leaves(e):
    return subj_leaves(e[1]) + subj_leaves(e[2]) if isinstance(e, tuple) else [e]


def subj_text(e, f, top=True):
    if isinstance(e, tuple):
        t = 'C %s %s' % (subj_text(e[1], f, False), subj_text(e[2], f, False))
        return t if top else '(%s)' % t
    return f(e)


def row_of(links, arm):
    m = re.search(r'theorem %s\.at : tab\.get (\d+) = ' % re.escape('«%s»' % arm), links)
    if not m:       # a callee that is no root of the table: by the comment of its formula
        m = re.search(r'/-- the formula of row (\d+): %s -/' % re.escape(arm), links)
    if not m: sys.exit('no row of ' + arm)
    return int(m.group(1))


def sample_noun(encs):
    if len(encs) == 1:
        return encs[0]
    return '(C %s %s)' % (encs[0], sample_noun(encs[1:]))


def main():
    if sys.argv[1:2] == ['--spec']:
        # the merged table, or the entries of the arms named: what the generator reads after the merge of the files
        import pprint
        for a in (sys.argv[2:] or sorted(SPEC)):
            if a not in SPEC: sys.exit('no entry for ' + a)
            print(repr(a) + ':'); pprint.pprint(SPEC[a], width=150, sort_dicts=False)
        print('%d entries' % len(SPEC))
        return
    if sys.argv[1:2] == ['--mold']:
        for mo in sys.argv[2:]:
            e = mold_entry(mo)
            if e is None: print('%r: NO MOLD (no entry, and not derived: a part has none)' % mo); continue
            print('%r:%s' % (mo, '' if mo in MOLDTAB else '   (derived)'))
            print('  type     %s\n  enc      %s\n  fn       %s\n  simp     %s' % (e['type'], e['enc'], mold_fn(e) if e['enc'] else None, ', '.join(e.get('simp', []))))
            print('  imports  %s' % ' '.join(x for k in MOLD_USED for x in MOLDTAB[k].get('imports', [])))
            del MOLD_USED[:]
        return
    if sys.argv[1:2] == ['--trap']:
        for a in sys.argv[2:]:
            d = derive_trap(a)
            print('%s:%s' % (a, '' if d else '   NOT DERIVED (the bell is no `GATE/$/^0/$`, or the gate is not: header, `^-`, pushes with a mold, `?<` / `?>`, `|-`)'))
            if d:
                for k in ('of', 'res', 'vars', 'subj', 'init', 'guard'): print('  %-5s %s' % (k, d[k]))
                print('  entry written: %s' % SPEC.get(a, {}))
                print('  the gate, derived: %s' % {k: v for k, v in spec_of(d['of'], (a,)).items() if k != '_files'})
        return
    if sys.argv[1:2] == ['--mold-index']:
        mods = []
        for e in MOLDTAB.values(): mods += [m for m in e.get('imports', []) if m not in mods]
        p = os.path.join(FORM, 'lemmas', 'Link', 'Mold', 'All.lean')
        os.makedirs(os.path.dirname(p), exist_ok=True)
        # and every module of the directory itself (run eight): a helper's file of twins or of restated links
        # (`Keys`, `Cole`, ..) is the import of no mold entry
        for f in sorted(os.listdir(os.path.dirname(p))):
            m = 'lemmas.Link.Mold.' + f[:-5]
            if f.endswith('.lean') and f != 'All.lean' and m not in mods: mods.append(m)
        txt = '\n'.join(['import ' + m for m in sorted(mods)] + ['', '/-!', '# Every module of a mold of tools/linkgen/molds*.txt and every module of this directory (track PIL)', '',
                         'Generated by `tools/linkgen/l2gen.py --mold-index` (run by tools/linkgen/regen.sh); do not edit.  It makes',
                         '`lake build lemmas.Link.All` build the Lean side of a mold that no generated table uses yet.', '-/', ''])
        if not os.path.exists(p) or open(p, encoding='utf8').read() != txt: open(p, 'w', encoding='utf8').write(txt)
        print('%s: %d modules' % (p, len(mods)))
        return
    table = sys.argv[1]; arms = sys.argv[2:]
    links = open(os.path.join(FORM, 'lemmas', 'Link', 'Gen', table, 'Links.lean'), encoding='utf8').read()
    # (track PG, run three) ONE BELL OF SEVERAL OF A NAME, in the list of arms: `NAME#k` as layer one names it (see
    # `bell_base`), or `NAME#of:CALLER` = "the bell of NAME that the nomm of CALLER calls" (CALLER a root of the
    # table too), so that a list need not carry a number of the dump
    arms = [bell_of(links, a) for a in arms]
    imports = list(IMPORTS)
    for arm in arms:
        sp_ = spec_of(arm, arms)
        imports += [m for m in sp_.get('imports', []) if m not in imports]
        if (sp_.get('cache') or {}).get('grow') and 'lemmas.Link.GrowForm' not in imports: imports.append('lemmas.Link.GrowForm')
        # the module of the model function, found by its name in the model tree (the first, if several define it)
        nm_ = bell_base(arm); nm_ = nm_[:-2] if nm_.endswith('/$') else nm_
        mods = model_defs().get(sp_.get('model', camel((sp_['trap']['of'][:-2] if 'trap' in sp_ else nm_).split('/')[-1])).split('.')[-1], [])
        if mods and 'bunt' not in sp_ and not any(m in imports for m in mods): imports.append(mods[0])    # a mold gate at its bunt has no model function
    out = ['import lemmas.Link.Gen.%s.Links' % table] + ['import ' + m for m in imports]
    out += ['', '/-', 'Generated by tools/linkgen/l2gen.py (track PIL) from the gate headers of the Hoon and the layer one of',
            'gen.py; do not edit.  Arms: %s.' % ' '.join(arms), '-/', '', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', 'set_option Elab.async false', '',
            'namespace Formalization', 'namespace Link', 'namespace Gen.%s' % table, '',
            'open Nock SkaModel SkaModel.Comp Compiler', '', # THE LOOK SETS ARE STATED AT THE INSTANCE `LS` (the treap the whole proof runs the model at), not at a class:
            # a mold that holds a set (`sure`, `laze`, `need-lazy`) is then an ordinary mold with the type `.. S`
            '/-- The set type of the look sets: the instance `LS`. -/', 'abbrev S : Type := LS', '']
    thms = []
    assumed = []   # the arms whose theorem takes the link of a callee as a hypothesis
    done = []      # the arms of this file that have their layer two: (fact name, tactic lines, simp lemmas)
    # the bells with no arm name (the body of a `~+`, a trap): their layer one, on the formula's name
    rows = [int(x) for x in re.findall(r'theorem «row(\d+)/»\.run ', links)]
    # (run eleven) A LIBRARY BELL WITH A STANDING LINK HAS NO RUN STEP.  gen.py keeps such a bell out of the rows of
    # an `--alone` table (`standing`); a closed table and a wide slice keep it as a checked row with `rowJ/.run`,
    # and the loop's `rw [rowJ_run ..]` then ran the bell's Nock where the registry has the link.  The test is
    # gen.py's: the name of the row's formula is a formula of the registries.
    _std = set(int(j) for j, body in re.findall(r'^def fol(\d+) : Noun := (\S+)$', links, re.M) if body in REGFOLS)
    rows = [r for r in rows if r not in _std]
    for r in rows:
        out += ['theorem row%d_run (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : den st «row%d/».row.k x) :' % (r, r),
                '    minkR lib gul t x fol%d = nommG lib gul t x «row%d/».nomm :=' % (r, r),
                '  (show st.env «row%d/».row.f = fol%d by kernel_rfl) ▸ «row%d/».run lib gul t hx' % (r, r, r), '']
    # a formula written out in a nomm (the battery of a callee) is folded to its name
    folds = []
    armrows = set()
    for arm in arms:
        m = re.search(r'theorem «%s»\.at : tab\.get (\d+) = ' % re.escape(arm), links)
        if m: armrows.add(m.group(1))
    fbody = []
    # (track PG, run four; found by helper k19 at the five bells `s15/set/$/^0/$#1..#5`) ROWS THAT SHARE ONE FORMULA
    # (several bells of one name: `NAME#k`): each has its fold with the same left side, `simp` folds the battery in
    # a subject to ONE of the names, and the call in a caller's nomm has the name of its own row, so the callee's
    # link, stated at its own name, did not match.  `canon`: row -> the first row of the file with the same
    # formula.  Where an arm of the list is such a row, every row of its group gets `folJ_canon : folJ = folC`, in
    # the simp set of the file (the goal is brought to the first name), and the forms of the arm that a caller uses
    # are stated at the first name (`jc` below).  A table with no such arm in its list is written as before
    first_ = {}; canon = {}
    for fj, body in re.findall(r'^def fol(\d+) : Noun := (.*)$', links, re.M):
        b_ = body.strip()
        if re.fullmatch(r'[A-Za-z_.0-9]+', b_): continue
        if b_ in first_: canon[int(fj)] = int(first_[b_])
        else: first_[b_] = fj
    cgroups = set(canon[int(r)] for r in armrows if int(r) in canon) | set(int(r) for r in armrows if int(r) in canon.values())
    canon = {j_: c_ for j_, c_ in canon.items() if c_ in cgroups}
    for fj, body in re.findall(r'^def fol(\d+) : Noun := (.*)$', links, re.M):
        if not re.fullmatch(r'[A-Za-z_.0-9]+', body.strip()) or fj in armrows:
            out += ['theorem fol%s_fold : %s = fol%s := rfl' % (fj, body.strip(), fj)]
            folds.append('fol%s_fold' % fj)
            fbody.append((fj, body.strip()))
    for j_ in sorted(canon):
        out += ['theorem fol%d_canon : fol%d = fol%d := rfl' % (j_, j_, canon[j_])]
        folds.append('fol%d_canon' % j_)
    # A FORMULA THAT HOLDS ANOTHER ROW'S FORMULA (a gate holds the battery of its trap; an arm under `~+` its
    # body): `simp` folds the inner one first, and the fold above, whose left side has it written out, never
    # fires (found by track L2M at `+msg-need-ord-fix-aware`).  The second form: the inner formulas by their names
    for fj, body in fbody:
        b2 = body
        for fk, bk in sorted(fbody, key=lambda x: -len(x[1])):
            if fk != fj and bk.startswith('('): b2 = b2[0] + b2[1:].replace(bk, 'fol%s' % fk)
        if b2 != body:
            out += ['theorem fol%s_fold2 : %s = fol%s := rfl' % (fj, b2, fj)]
            folds.append('fol%s_fold2' % fj)
    out += ['']
    rowsimp = ', '.join('row%d_run' % r for r in rows)
    rownomm = ['«row%d/».nomm' % r for r in rows]
    owner = []; prev_arm = None    # the arm of each item of `done`
    sf_from = None; sf_any = False; sf_fn = sfy; rm_any = False
    hg_any = []         # (track PG) not empty: a fact in the hg form was written (the import of its tactics)
    for arm in arms:
        if sf_from is not None:
            out[sf_from:] = [sf_fn(l) for l in out[sf_from:]]; sf_from = None
        owner += [prev_arm] * (len(done) - len(owner)); prev_arm = arm
        sp = spec_of(arm, arms)
        # A SECOND STATEMENT ON ONE ROW (run eight; key `row`): ONE bell, two models.  `'OTHER/$': dict(row='ARM/$')`
        # is a second Hoon arm with the same formula (`+laze-ent-if` on the row of `+ent-if`: header and model are
        # read from its own name); `'ARM/$@TAG': dict(row='ARM/$', model=.., ..)` is the same arm read at another
        # mold (`+need-fits` at need-ordered: the header is the arm's, the entry writes `binders`, `sample`,
        # `call`).  Layer one, the formula and the bell's knowledge are the row's; the theorem is `«NAME».l2` of
        # the entry's own name; in tables.txt the entry stands in the layer-two list only
        # ONE BELL OF SEVERAL OF A NAME (track PG, run three; `+walk-lazy` has four bells, one per caller, each of
        # which knows its caller's gate): layer one names them `NAME#1..#4` when NAME is a root of the table (the
        # order of the dump).  `'NAME@TAG': dict(row='NAME#2', ..)` states that bell; `row='NAME#of:CALLER'` is "the
        # bell of NAME that the nomm of CALLER calls" (a root of the table too), so that no number is written
        if '#of:' in sp.get('row', ''): sp = dict(sp, row=bell_of(links, sp['row']))
        q = '«%s»' % sp.get('row', arm)
        # `NAME#k` IN THE LIST (one bell of several, see `bell_base`): the theorem keeps the number (`«NAME#k».l2`), the
        # names of its own lemmas too (`t` below); the header, the model's name and the sample's tree are those of NAME
        name = thm_name(arm)
        bk_ = re.search(r'#(\d+)$', name)
        hname = name[:bk_.start()] if bk_ else name
        short = hname.split('/')[-1]
        if 'bunt' in sp and short.startswith('^'): short = '%s-g%s' % (hname.split('/')[-3], short[1:])     # the inner gate of a mold builder (`(set @)`)
        m = re.search(r'theorem %s\.at : tab\.get (\d+) = ' % re.escape(q), links)
        if not m: sys.exit('no row of ' + arm)
        j = int(m.group(1))
        # the name that a caller's goal holds for this arm's formula, and the arm's link read at that name
        jc = canon.get(j, j)
        # (`NAME.l2c`: the link with its formula at the first name, a definition after the theorem; written in the step
        # itself, `(fol_canon ▸ @thm) lib`, the term is postponed by `l2_rw` and the step fails silently)
        cn_ = (lambda th: th + 'c') if jc != j else (lambda th: th)
        if 'def fol%d ' % j not in links and 'def fol%d : Noun := st.env %s.row.f' % (j, q) not in out:
            out += ['/-- The Nock of `%s`. -/' % arm, 'def fol%d : Noun := st.env %s.row.f' % (j, q), '']
        trap = sp.get('trap')
        if trap:
            # a trap or an inner gate: no gate header; its variables and their molds are those of SPEC
            short = trap['of'][:-2].split('/')[-1] + '-' + trap.get('name', 'trap')
            # (track PG, run five) a trap of a bell whose own name is a number (`../to-straight/$/^3/$`, the `$` of a
            # `|^`): `^3-gate` is no Lean name; the named arm above it goes in front (`to-straight-3-gate`).  No
            # table had such a trap before (its file did not parse).
            if short.startswith('^'):
                short = [c for c in trap['of'].split('/') if c != '$' and not c.startswith('^')][-1] + '-' + short[1:]
            # (run eleven) a second statement of a trap's row made by `like` (a case of the trap): its own names
            # (a `@TAG` entry that is the only statement of its trap keeps the trap's names: three committed tables)
            if '@' in name and sp.get('like'): short += '@' + name.split('@')[-1]
            args, res = list(trap['vars']), ('gen', trap['res'])
            tsub = parse_subj(trap['subj'])
            dpath = subj_path(tsub, ('{door}', '{door0}', '{ctx}'))
            stale = '{door0}' in subj_leaves(tsub)
            if dpath is None: sys.exit('the subject template of %s names neither the door nor the context' % arm)
        else:
            # A MOLD GATE AT ITS BUNT (key `bunt`, run eight): no gate header to read (the arm is a `+$`)
            args, res = ([], '*') if 'bunt' in sp else hoon_header(sp.get('hoon', hname.split('@')[0]))
            # a face that is a Lean keyword (`at`), or that the model names otherwise
            args = [(sp.get('rename', {}).get(a, a), mo) for a, mo in args]
            if not any(k in sp for k in ('call', 'binders', 'sample')):
                # a face that is a name of the theorem's own text (`r` is the model's value, `g` the door's `gen`):
                # `r_` (found at `+forl`, whose sample `[r=@uvre o=@uwoo]` made `forl r o g = some r` ill-typed)
                args = [(a + '_' if a in ('r', 'g', 'rs', 'gul', 'tr', 'lib', 'ctx', 'fr', 'bat', 'pay', 'st', 'he', 'hctx', 'hrun') else a, mo) for a, mo in args]
        if res is None and 'renc' not in sp:
            # (track PG, run three) a mold arm `+$`, a wet gate `|*`: there is no `|=` to read the sample and the cast of
            sys.exit('%s: the arm has no `|=` header (a mold arm, a wet gate): its entry states it (`binders`, `sample`, `call`, `renc` / `rtype`)' % arm)
        model = sp.get('model', camel(short))
        if 'recursive' not in sp and not trap and not any(k in sp for k in ('open', 'opaque')) and model_recursive(model) is False:
            # the model does not name itself: there is no induction to run (`unfold`, as with `recursive=False`)
            sp = dict(sp, recursive=False)
        # (track PG, run three) AN ENTRY THAT STATES ITS SAMPLE ITSELF (`binders`, `sample`, `call`): a face of the header
        # whose mold has no entry (the gate `$-([@uwoo sure _gen] _gen)` in the sample of `+walk-lazy`) is not asked for
        # one; where a text below still names it, it is a noun
        own_ = not trap and all(k in sp for k in ('binders', 'sample', 'call'))
        tys = [('Noun', '{}', []) if own_ and not has_mold(mo) else mold(mo) for (_, mo) in args]
        if 'renc' in sp:
            # THE PRODUCT WRITTEN OUT BY THE ENTRY (an arm of the driver returns `[value core]`, the core with a new
            # state: no mold says that): `renc` is the Lean text of the product's noun with `{}` for the model's
            # value, `rtype` the Lean type of that value.  With `binders`, `sample`, `call` and `hyps` (the state a
            # typed binder, `slot? AXIS ctx = some (enc st)` a hypothesis) an entry states such an arm by itself
            rty = (sp.get('rtype', '_'), sp['renc'], [])
        else:
            rty = mold(res[1]) if isinstance(res, tuple) else mold(res)
        msig = model_sig(model)
        nopt = lambda t: len(re.match(r'(?:\(*Option\s*)*', t).group(0).split('Option')) - 1
        if (msig and 'partial' not in sp and not trap and not any(k in sp for k in ('open', 'opaque'))
                and nopt(msig[1]) == nopt(rty[0]) + 1):
            # the model returns one `Option` more than the product's type (a crash of the Hoon is `none`; a `unit`
            # of the Hoon is an `Option` of its own): the theorem is stated where the model returns
            sp = dict(sp, partial=True)
        # an arm whose product is `[x _gen]` or `_gen` is an arm of the door `comp`, written or not in its entry
        door = sp.get('door', bool(not trap and (isinstance(res, tuple) or res in ('_gen', 'gen'))))
        sf = bool(door and sp.get('sf', bool(msig and 'CMS' in msig[1])))
        sf3 = bool(sf and trap)     # a trap on `GenSf`: the state by its three binders (`sf3y`)
        rm = bool(door and not sf and sp.get('rm', bool(msig and re.search(r'\bRM\b', msig[1]))))     # the form `RM` (`rmy`)
        if rm and (sp.get('keeps') or sp.get('cache')):
            sys.exit('%s: the form `RM` has no `keeps` and no cache form (see `rmy`)' % arm)
        gst = SF3_ST if sf3 else 'g'
        if rty[1] is None and not door:
            sys.exit('%s: the product `%s` has no encoder and the arm is no arm of the door (a `GenSf` product: no form yet)' % (arm, res))
        # a variable of a trap whose value THE BELL KNOWS (`max` of `+need-ord-regs` is 6 in the pill: the analysis
        # saw the one caller): no binder, the constant in its place (`fix` of the trap's entry: name -> Lean text)
        fixv = trap.get('fix', {}) if trap else {}
        binders = ' '.join('(%s : %s)' % (a, t[0]) for (a, _), t in zip(args, tys) if a not in fixv)
        nlive = len([a for a, _ in args if a not in fixv])      # the variables that have a binder
        # (track PS, run three) a trap whose entry states its binders itself (the model's parameters before the trap's
        # variables): a caller's step gives one `_` per explicit binder of THAT text
        if trap and 'binders' in sp: nlive = len(binder_names(sp['binders']))
        if fixv: args = [(fixv.get(a, a), mo) for a, mo in args]
        cache = sp.get('cache')
        grow = cache.get('grow') if cache is not None else None
        if grow:
            # THE GROWING FORM (run nine; key `grow` of `cache`): the conjunct is track DRV's `Grow` of the model as
            # a function of the environment (`grow` = that function's Lean text), the `∃` text is DRV's `ArmGrow`.
            # It is written for a TRAP too (the induction of the model, `c` and `P c` quantified inside) and for a
            # gate that only calls its trap (`opaque`).  The composition of a branch is `l2_grow`
            # (lemmas/Link/GrowForm.lean): DRV's `armGrow_bind` / `armGrow_const` along the binds of the model
            if not door: sys.exit('%s: the growing form is written for an arm of the door' % arm)
            rv_ = 'rs' if trap else ('r' if cache.get('state', True) else '(r, g)')
            cache = dict(cache, conj='Grow %s %s (E {c}) (B {asks} {c}) %s' % (grow, gst, rv_))
            if not trap: cache.setdefault('arm', "ArmGrow R P E B %s g c %s (fun c' => {run})" % (grow, rv_))
        elif cache is not None and (trap or not door or not sp.get('partial') or sp.get('recursive', True)):
            sys.exit('%s: the final-cache form without the key `grow` is written for a gate of the door with a partial model that is opened' % arm)
        ctx = DOOR_CTX if door else 'ctx'
        if cache is not None: ctx = DOOR_CTX.replace('fr', CACHE_FR % 'c')
        sample = sample_noun([t[1].format(a) for (a, _), t in zip(args, tys)]) if args else 'A 0'
        if not trap and short in SAMPLE_TREE:
            it = iter([t[1].format(a) for (a, _), t in zip(args, tys)])
            def tnoun(t):
                if isinstance(t, tuple): return next(it)
                return sample_noun([tnoun(k) for k in t])
            sample = tnoun(SAMPLE_TREE[short])
        if 'binders' in sp: binders = sp['binders']
        if 'sample' in sp: sample = sp['sample']
        call = '%s %s' % (model, ' '.join(a for a, _ in args))
        if 'call' in sp: call = sp['call']
        call0 = call
        if door and not (cache is not None and not cache.get('state', True)): call += ' ' + gst
        simps = []
        for t in tys + [rty]:
            for s in t[2]:
                if s not in simps: simps.append(s)
        # the callees with a standing link (lemmas/Link/StdLib.lean): their formula is read by its name
        stdsimp = []; stdrw = []; stdl2rw = []
        for cj, cbody in re.findall(r'^def fol(\d+) : Noun := (.*)$', links, re.M):
          for sd in [STDLEM.get(cbody.strip())] + STDMORE.get(cbody.strip(), []):
            if sd and int(cj) in called_rows(links, '%s.nomm' % q):
                stdsimp += ['fol%s' % cj] + ([sd['simp']] if 'simp' in sd else [])
                STD_IMPORTS.extend(m for m in sd.get('imports', []) if m not in STD_IMPORTS)
                if 'rw' in sd and sd.get('reg'):
                    # a line of track LIB: the theorem's head, its side conditions closed AFTER the rewrite has
                    # fixed the values (a `(by omega)` in the term would run before), by the line's own tactics,
                    # then by the caller's (`disch` of SPEC)
                    head = re.split(r' _| \(by ', sd['rw'])[0]
                    tacs = re.findall(r'\(by ([^()]*(?:\([^()]*\)[^()]*)*)\)', sd['rw'])
                    tl = []
                    for x in tacs + ['assumption', '(simp [nock_exec, *]; done)'] + (['(%s)' % sp['disch']] if sp.get('disch') else []):
                        if x not in tl: tl.append(x)
                    stdl2rw.append('(l2_rw (%s) (first | %s))' % (head, ' | '.join(tl)))
                elif 'rw' in sd: stdrw.append(sd['rw'])
        # (track PG, run three) the rows found by their bell name: STDROW
        for cj, cname in re.findall(r'^/-- the formula of row (\d+): (\S+) -/$', links, re.M):
            sd = STDROW.get(cname)
            if sd and int(cj) in called_rows(links, '%s.nomm' % q):
                if cj not in STD_NAMED:
                    STD_NAMED.append(cj)
                    out += ['/-- The formula of the row `%s` is the noun that its standing link is stated at. -/' % cname,
                            'theorem fol%s_std : fol%s = %s := by kernel_rfl' % (cj, cj, sd['name']), '']
                stdsimp += ['fol%s_std' % cj] + ([sd['simp']] if 'simp' in sd else [])
                STD_IMPORTS.extend(m for m in sd.get('imports', []) if m not in STD_IMPORTS)
        # `{row:ARM}` in `extra` is the name of that row's formula in THIS table (`fol2`): an entry never writes a
        # row number (the row of `+murn` is 1 in one table and 2 in another)
        xtra = [re.sub(r'\{row:([^}]*)\}', lambda m: 'fol%d' % row_of(links, m.group(1)), x) for x in sp.get('extra', [])]
        simps = ['%s.nomm' % q] + rownomm + folds + simps + xtra + stdsimp + (DOOR_SIMPS if door else []) + (SF_SIMPS if sf else []) + (RM_SIMPS if rm else [])
        # a hypothesis `hl1 : slot? 131071 ctx = ..` no longer matches once the run has opened `ctx` into a cell (the
        # read stands as `slot? 65535 w`): the simproc of `slot?` at a literal axis, for the hypotheses too (L2M)
        if any(re.match(r'\(hl\w+ ', h) for h in sp.get('hyps', [])) and not door: simps.append('slotLit')
        simps = [x for k, x in enumerate(simps) if x not in simps[:k]]       # an `extra` that a mold names already
        sl = ', '.join(simps)
        t = short.replace('-', '_').replace('@', '_') + ('_%s' % bk_.group(1) if bk_ else '')
        if sf: sf_from = len(out); sf_any = True; sf_fn = sf3y if sf3 else sfy
        if rm: sf_from = len(out); rm_any = True; sf_fn = rmy
        out += ['/-- What the bell of `%s` knows of the context of its gate. -/' % arm,
                'abbrev %s_ctxK : K := K.slotP st [%s] %s.row.k' % (t, ', '.join(('true' if b else 'false') for b in dpath) if trap else 'true, true', q), '',
                'theorem %s_fol : st.env %s.row.f = fol%d := by kernel_rfl' % (t, q, j), '',
                'theorem %s_run (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : den st %s.row.k x) :' % (t, q),
                '    minkR lib gul t x fol%d = nommG lib gul t x %s.nomm := %s_fol ▸ %s.run lib gul t hx' % (j, q, t, q), '']
        if cache is not None:
            # the continuation form: for every `Q`, from `Q` at the product with ANY cache that `R` reaches from `c`
            # and that has `P` (and the entry's conjunct `conj`, DRV's text), `Q` at the run.  The witness of the
            # `∃` text is the cache of the LAST callee, which is in scope only where the run has reached it.
            if not cache.get('state', True):
                kout = lambda cc: 'C %s (genNoun g %s)' % (rty[1].format('r'), CACHE_FR % cc)
            else:
                kout = lambda cc: ('genNoun r.2 %s' % (CACHE_FR % cc) if rty[1] is None else 'C %s (genNoun r.2 %s)' % (rty[1].format('r.1'), CACHE_FR % cc))
            kconj = lambda cc, aa: cache['conj'].replace('{c}', cc).replace('{asks}', aa) if cache.get('conj') else None
            kgood = lambda cc, aa: ' → '.join(x for x in ['R c %s %s' % (aa, cc), 'P %s' % cc, ('(%s)' % kconj(cc, aa)) if kconj(cc, aa) else None] if x)
            krun = 'minkR lib gul tr (C fol%d (C %s %s)) fol%d' % (j, sample, ctx, j)
            concl = ('∀ r, %s = some r →\n    ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),\n      (∀ c\' asks, %s → Q (some (Tone.zero (%s)))) →\n      Q (%s)'
                     % (call, kgood("c'", 'asks'), kout("c'"), krun))
            renc = None; rlean = rty[0]
        elif door:
            renc = 'genNoun r.2 fr' if rty[1] is None else 'C %s (genNoun r.2 fr)' % rty[1].format('r.1')
            rlean = 'Unit' if rty[1] is None else rty[0]
            concl = ('∀ r, %s = some r →\n    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C fol%d (C %s %s)) fol%d\n      = some (Tone.zero (%s))'
                     % (call, j, sample, ctx, j, renc))
        elif sp.get('partial'):
            concl = ('∀ r, %s = some r →\n    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C fol%d (C %s ctx)) fol%d = some (Tone.zero %s)'
                     % (call, j, sample, j, rty[1].format('r')))
        else:
            concl = ('∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C fol%d (C %s ctx)) fol%d\n      = some (Tone.zero %s)'
                     % (j, sample, j, rty[1].format('(' + call + ')')))
        nommtxt = links
        rowfol = lambda x: re.sub(r'\{row:([^}]*)\}', lambda m: 'fol%d' % row_of(links, m.group(1)), x)
        # (track PS, run three) `{row:ARM}` also in `hyps` and in `open` (it was read in `extra`, `assume`, `subj`,
        # `pre`, `alts` only: the `open` of `+soft-look` wrote `fol0` / `fol1` by number and held in ONE order of rows)
        if any('{row:' in x for x in sp.get('hyps', [])): sp = dict(sp, hyps=[rowfol(x) for x in sp['hyps']])
        if '{row:' in sp.get('open', ''): sp = dict(sp, open=rowfol(sp['open']))
        if cache is not None:
            # `rel`: the binders of the relation in the entry's own text (track DRV: `{Le} {R} {P} {E} {B}
            # (L : GrowLaws Le R E B) ..`, with `nil='L.nil'`, `app='L.app'`); by default `R` with its two laws, `P`
            sp = dict(sp, hyps=sp.get('hyps', []) + cache.get('rel', CACHE_REL) + cache.get('binders', []))
        if sp.get('assume'):
            sp = dict(sp, hyps=sp.get('hyps', []) + [rowfol(x) for x in sp['assume']])
            assumed.append(arm)
        if cache is not None and not trap:
            sp = dict(sp, hyps=sp['hyps'] + ['(hP : P c)'])
        thm = '«%s».l2' % name
        if cache is not None: thm = '«%s».l2k' % name
        # a theorem in the form as the term of a caller's `l2_kont`: the binders of the relation and of the entry by
        # NAME (the caller has them under the same names; left to the unifier, `P ?c` would take any fact about `c`)
        kuse_ = lambda th: '%s lib %s' % (th, ' '.join('(%s := %s)' % (n_, n_) for n_ in binder_names(' '.join(cache.get('rel', CACHE_REL) + cache.get('binders', [])))))
        thms.append(thm)
        Gty = 'Gen (TreapMap Hoon.mugF)'
        if trap:
            rec = trap.get('rec', True)
            # the mode of `gen` through the model, for `l2_drops` at the `gen` a call returned
            if sp.get('keeps'):
                out += ['instance «%s».keeps %s : KeepsDrop (%s : CM (TreapMap Hoon.mugF) _) := by' % (name, binders, call0),
                        '  fun_induction %s <;> keeps_drop' % call0 if rec else '  unfold %s; keeps_drop' % model, '']
            xs = ['x_' + a for a, _ in trap['vars']]
            vnames = [a for a, _ in trap['vars']]
            special = {'{fol}': 'fol%d' % j, '{door}': ctx, '{door0}': '(C bat (C (genNoun g0 fr) pay))', '{gen}': '(genNoun g fr)',
                       '{gen1}': '(genNoun g1 fr)', '{ctx}': 'ctx'}
            if '{gen1}' in subj_leaves(tsub):
                sp = dict(sp, hyps=sp.get('hyps', []) + ['(hg1 : g1.drop = false)'])
            def leaf(x):
                if x in special: return special[x]
                if x.startswith('{row:'): return 'fol%d' % row_of(links, x[5:-1])
                if x.startswith('{part:'): return x[6:-1]
                if x.startswith('{'):
                    if x[1:-1] not in vnames: sys.exit('subject template: %s is no variable of %s' % (x, arm))
                    return 'x_' + x[1:-1]
                return x
            nouns = []
            for x in subj_leaves(tsub):
                if x.startswith('{part:'): x = x[6:-1]
                if not x.startswith('{') and x not in nouns: nouns.append(x)
            subj = subj_text(tsub, leaf)
            dctx0 = special['{door0}'] if stale else ctx
            if sp.get('ih') and cache is not None and sp.get('_gen'):
                # (run eleven) THE INDUCTION HYPOTHESES OF A TRAP PROVED ONE CONSTRUCTOR AT A TIME: the statement of the
                # general trap (`like`) at a part of the constructor, in the text of the final-cache trap below
                G_ = sp['_gen']; ihd = sp['ih']
                gargs_ = [(G_['fix'].get(a, a), mo) for a, mo in trap['vars']]
                for x_ in ihd['vars']:
                    sb_ = lambda s, x_=x_: re.sub(r"(?<![\w.'])%s(?![\w'])" % re.escape(ihd.get('of', 'nomm')), lambda m: x_, s)
                    prem_ = []
                    for h_ in G_['binders']:
                        m_ = re.match(r'\((\w+) : (.*)\)$', h_, re.S)
                        if m_ and m_.group(1) in ihd.get('hyps', []): prem_.append('(%s) → ' % sb_(m_.group(2)))
                    eqs_ = ' → '.join('%s = %s' % (x, sb_(ty[1].format(a))) for x, (a, _), ty in zip(xs, gargs_, tys))
                    conj_ = 'Grow %s %s (E c\') (B asks c\') rs' % (sb_(G_['grow']), gst)
                    ih_ = ("(ih_%s : ∀ %s, ∀ (g : %s) (c : CacheX) (rs : (%s) × %s) (%s : Noun), den st %s_ctxK %s → g.drop = false → P c → %s %s = some rs → %s → %s"
                           "∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop), (∀ c' asks, R c asks c' → P c' → (%s) → Q (some (Tone.zero (C %s (genNoun rs.2 %s))))) → Q (minkR lib gul tr (%s) fol%d))"
                           % (x_, ihd['binders'], Gty, rty[0], Gty, ' '.join(xs), t, ctx, sb_(G_['call']), gst, eqs_, ''.join(prem_), conj_, rty[1].format('rs.1'), CACHE_FR % "c'", subj, j))
                    sp = dict(sp, hyps=sp.get('hyps', []) + [ih_])
            if not door:
                # A TRAP OUTSIDE THE DOOR (a pure arm's loop; the model may be a loop with fuel): no state
                out += ['l2_timed "%s" in' % arm,
                        '/-- **Layer two of the trap `%s` of `+%s`** (generated), in the call form: on its subject with the variables'
                        % (trap.get('name', 'trap'), trap['of'][:-2].split('/')[-1]),
                        '`%s` any nouns that are their encodings, where the model `%s` returns, the Nock of the pill returns its value. -/' % (' '.join(vnames), model),
                        'theorem %s (lib : Lib) {ctx%s : Noun} %s%s :' % (thm, ''.join(' ' + n for n in nouns), binders, ''.join(' ' + h for h in sp.get('hyps', []))),
                        # a TOTAL model (no `Option`): the value is the model's call itself
                        ('    ∀ (rs : %s)%s,' % (rty[0], ' (%s : Noun)' % ' '.join(xs) if xs else '')) if sp.get('partial') else ('    ∀ (%s : Noun),' % ' '.join(xs) if xs else None),
                        '      den st %s_ctxK ctx → %s = some rs →' % (t, call) if sp.get('partial') else '      den st %s_ctxK ctx →' % t,
                        ('      %s →' % ' → '.join('%s = %s' % (x, ty[1].format(a)) for x, (a, _), ty in zip(xs, args, tys))) if xs else None,
                        '      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (%s) fol%d' % (subj, j),
                        '        = some (Tone.zero %s) := by' % rty[1].format('rs' if sp.get('partial') else '(' + call + ')')]
                out[:] = [x for x in out if x is not None]
            elif cache is not None:
                # A TRAP IN THE FINAL-CACHE FORM (run nine): the call form with the cache `c` and `P c` inside, so
                # that an induction hypothesis serves at the cache (and the `gen`) an earlier call returned, and
                # the conclusion in the continuation form (the cache of the product is the last callee's)
                if stale or '{gen1}' in subj_leaves(tsub): sys.exit('%s: no final-cache form with a stale `gen` in the subject' % arm)
                out += ['l2_timed "%s" in' % arm,
                        '/-- **Layer two of the trap `%s` of `+%s` in the final-cache form** (generated): the call form, in the'
                        % (trap.get('name', 'trap'), trap['of'][:-2].split('/')[-1]),
                        'continuation text; the cache `c` and `P c` stand inside (the induction hypotheses of `%s` serve at any cache). -/' % model,
                        "theorem %s (lib : Lib) {bat pay fr' %s : Noun} %s%s :" % (thm, ' '.join(nouns), binders, ''.join(' ' + h for h in sp.get('hyps', []))),
                        '    ∀ (g : %s) (c : CacheX) (rs : (%s) × %s) (%s : Noun),' % (Gty, rty[0], Gty, ' '.join(xs)),
                        '      den st %s_ctxK %s → g.drop = false → P c → %s = some rs →' % (t, ctx, call),
                        '      %s →' % ' → '.join('%s = %s' % (x, ty[1].format(a)) for x, (a, _), ty in zip(xs, args, tys)),
                        '      ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),',
                        "        (∀ c' asks, R c asks c' → P c'%s → Q (some (Tone.zero (C %s (genNoun rs.2 %s))))) →"
                        % ((' → (%s)' % cache['conj'].replace('{c}', "c'").replace('{asks}', 'asks')) if cache.get('conj') else '', rty[1].format('rs.1'), CACHE_FR % "c'"),
                        '        Q (minkR lib gul tr (%s) fol%d) := by' % (subj, j)]
            else:
              out += ['l2_timed "%s" in' % arm,
                    '/-- **Layer two of the %s `%s` of `+%s`** (generated), in the call form: on its subject with the variables `%s`'
                    % ('trap' if rec else 'gate', trap.get('name', 'trap'), trap['of'][:-2].split('/')[-1], ' '.join(vnames)),
                    'any nouns that are their encodings, the Nock of the pill is `%s`. -/' % model,
                    'theorem %s (lib : Lib) {bat pay fr %s : Noun}%s %s%s :' % (thm, ' '.join(nouns), ''.join(' {%s : %s}' % (v, Gty) for v in ('g0', 'g1') if '{%s}' % ('door0' if v == 'g0' else 'gen1') in subj_leaves(tsub)), binders, ''.join(' ' + h for h in sp.get('hyps', []))),
                    # (track PG, run three) A TRAP WITH NO VARIABLE (an arm of the door with no sample, `+soft-done`: its
                    # subject is the door) has no nouns to name; a product `^+  gen` (the mold `gen`, no encoder) is the
                    # state alone, as for a gate of the door
                    '    ∀ (g : %s) (rs : (%s) × %s)%s,' % (Gty, rty[0], Gty, ' (%s : Noun)' % ' '.join(xs) if xs else ''),
                    '      den st %s_ctxK %s → g.drop = false → %s = some rs →' % (t, dctx0, call),
                    ('      %s →' % ' → '.join('%s = %s' % (x, ty[1].format(a)) for x, (a, _), ty in zip(xs, args, tys))) if xs else None,
                    '      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (%s) fol%d' % (subj, j),
                    '        = some (Tone.zero (%s)) := by' % ('genNoun rs.2 fr' if rty[1] is None else 'C %s (genNoun rs.2 fr)' % rty[1].format('rs.1'))]
              out[:] = [x for x in out if x is not None]
        else:
            # (track PS) THE MODE OF `gen` THROUGH A GATE OF THE DOOR THAT RECURSES ON ITSELF: by the model's induction
            # (as the instance of a trap), and BEFORE the theorem: `l2_drops` asks for it at the `gen` that the
            # arm's own call returned
            rec_keeps = bool(door and sp.get('keeps') and sp.get('recursive', True) and model_recursive(model) and 'opaque' not in sp)
            if rec_keeps:
                out += ['instance «%s».keeps %s : KeepsDrop (%s : CM (TreapMap Hoon.mugF) _) := by' % (name, binders, call0),
                        '  fun_induction %s <;> keeps_drop' % call0.replace(model, model + ' (Map := TreapMap Hoon.mugF)', 1), '']
            out += ['l2_timed "%s" in' % arm,
                    '/-- **Layer two of `+%s`** (generated): on the gate with the sample `[%s]`, the Nock of the pill is `%s`. -/'
                    % (short, ' '.join(a for a, _ in args), model),
                    'theorem %s (lib : Lib) %s (hctx : den st %s_ctxK %s) %s%s :' % (thm, (CACHE_BINDERS if cache is not None else DOOR_BINDERS) if door else '{ctx : Noun}', t, ctx, binders, ''.join(' ' + h for h in (DOOR_HYPS if door else []) + sp.get('hyps', []))),
                    '    ' + concl + ' := by']
        body_from = len(out)      # (run eleven) where the proof body starts: `script` of the entry replaces it
        # the facts about the callees: tactic lines; in a trap they stand after the induction (they read `hctx`)
        pre = [rowfol(x) for x in sp.get('pre', [])]      # `{row:ARM}` in a `pre` line: the formula of that row (run nine)
        facts = []
        for cj, cn in re.findall(r'/-- the formula of row (\d+): (\S+) -/', links):
            if cn in STDLIB and int(cj) in called_rows(links, '%s.nomm' % q):
                pre += [l.format(j=cj) for l in STDLIB[cn]]
                facts.append(STDFACT[cn].format(j=cj))
        decsimps = []; rwfacts = []
        callees = called_rows(links, '%s.nomm' % q)
        hgm = None if door else next((m_ for m_ in (re.match(r'\(hg : ctx = C (\w+) \(C \((.*)\) (\w+)\)\)$', h) for h in sp.get('hyps', [])) if m_), None)
        # the binder that is the model's state: `state=NAME` of the entry, else the last word of `call` where it is a
        # binder of the entry that the state noun of `hg` names
        hgs = None
        if hgm and 'binders' in sp:
            sb_ = sp.get('state', call0.split()[-1] if call0.split() else '')
            tb_ = [(n_, t_.strip()) for grp, t_ in re.findall(r'\(([^:()]*) : ((?:[^()]|\((?:[^()]|\([^()]*\))*\))*)\)', sp['binders']) for n_ in grp.split()]
            if sb_ in dict(tb_) and re.search(r"(?<![\w.])%s(?![\w'])" % re.escape(sb_), hgm.group(2)):
                hgs = (sb_, dict(tb_)[sb_])
        def hgf(new, old):
            # `new`: (the three lines of the fact with `{QS}` the binder of the state, `{QA}` its name, `{CTX}` the
            # context; the callee's own normalization)
            st_ = re.sub(r"(?<![\w.])%s(?![\w'])" % re.escape(hgs[0]), "sv'", hgm.group(2))
            cx_ = '(C %s (C (%s) %s))' % (hgm.group(1), st_, hgm.group(3))
            fill = lambda l: l.replace('{QS}', "(sv' : %s) " % hgs[1]).replace('{QA}', "sv' ").replace('{CTX}', cx_)
            hn_ = new[0][0].split()[1]; hg_any.append(hn_)
            nl = [fill(l) for l in new[0]] + ['l2_fields %s' % hn_] + new[1] + (['(try simp only [%s] at %s)' % (', '.join(xtra), hn_)] if xtra else [])
            return (['(first'] + ['  | (' + nl[0]] + ['     ' + l for l in nl[1:-1]] + ['     ' + nl[-1] + ')']
                    + ['  | (' + old[0]] + ['     ' + l for l in old[1:-1]] + ['     ' + old[-1] + '))'])
        kontuse = []
        for di_, (cj, hn, lines_, ds, nargs) in enumerate(done):
            # (run eleven) the marks `/*HK<*/` .. `/*HK>*/` around the block of a callee's `hk_NAME` premise: `hkfit=True` of THIS
            # entry closes that premise by evaluation (`den_fit!`); else the marks go and the text is the old one
            if isinstance(nargs, str) and '/*HK<*/' in nargs:
                nargs = re.sub(r'/\*HK<\*/.*?/\*HK>\*/', '(by den_fit!)', nargs) if sp.get('hkfit') else nargs.replace('/*HK<*/', '').replace('/*HK>*/', '')
            if cj not in callees: continue
            # a statement of the file that this arm must not use (`skip` of its entry: the other statement of a row)
            if owner[di_] in sp.get('skip', []): continue
            # (run eleven) `use` of the entry: only these callees of the file get their fact stated
            if sp.get('use') is not None and owner[di_] not in sp['use']: continue
            if ds == 'kont':
                # a callee in the final-cache form: its `.l2k`, for a caller in the form (no other caller can use it)
                if cache is not None:
                    # (track RUM, run two) `kontargs={CALLEE: {NAME: TERM}}` of the CALLER's entry: a binder of that
                    # callee is passed as TERM, not as the caller's binder of the same name.  A gate stated at constants
                    # passes the trap's variables (the unifier cannot read `goalNoun ?goal` out of `[%done ~]`); a
                    # binder that the caller's script has substituted away (`snd` by `hsnd_eq`) is `_`, its equation `rfl`
                    for n_, t_ in sp.get('kontargs', {}).get(owner[di_], {}).items():
                        nargs, k_ = re.subn(r'\(%s := %s\)' % (re.escape(n_), re.escape(n_)), lambda m_: '(%s := %s)' % (n_, t_), nargs)
                        if not k_: nargs += ' (%s := %s)' % (n_, t_)
                    kontuse.append(nargs)
                continue
            # (track PG, run three) A CALLER IN THE hg FORM (no arm of the door by its entry; its context is the door's
            # core by a hypothesis `(hg : ctx = C bat (C STATE pay))`: helper k3's soft arms, the arms of the shape walk)
            # WHOSE MODEL HAS A STATE (`hgs`): the fact of a pure callee at the core with the state noun at ANY values
            # of the model's state, so that it serves where the call stands (`+laze-sect` calls `+laze-side` after two
            # `+id`).  The callee's context: `den_door_edit` (lemmas/Link/Pg/HgForm.lean), the caller's own context
            # fact with the edited places unknown to the callee.  Where that fails (the callee's bell knows an edited
            # place) the fact on the entry context is taken, as before
            if ds == 'typed' and hgs: lines_ = hgf(lines_[4], lines_[0])
            elif ds == 'typed': lines_ = lines_[3 if sf else 2 if cache is not None else 1 if door else 0]
            if ds == 'typed' or (isinstance(ds, list) and lines_):
                # the fact on the caller's OWN context: where the callee is called on another one (an arm of the door
                # calls an arm of the outer core at `slot? 31 ctx`) its `den_fit` fails, and the fact is not stated;
                # the callee's theorem is then used where the run stands (`l2rw` below, any context)
                lines_ = ['(try ('] + ['  ' + l for l in lines_] + ['  skip))']
            pre += lines_
            if ds == 'typed':
                pass        # used as a hypothesis (the `*` of every simp); named in a simp set it would rewrite itself away
            elif ds == 'door':
                # a callee of the door: by `rw`, the callee's `gen` is not dropping, its model returned (a hypothesis)
                stdrw.append(nargs)
            elif ds == 'l2rw':
                # `/*D*/`: the place of the CALLER's own discharger (`disch` of its entry)
                stdl2rw.append(nargs.replace('/*D*/', ' | (%s)' % sp['disch'] if sp.get('disch') else ''))
            else:
                rwfacts.append((hn, nargs))
                decsimps += [x for x in ds if x not in decsimps]
        if trap:
            hx = ['hx_' + a for a, _ in trap['vars']]
            sb_ = lambda sep: (sep + 'subst ' + ' '.join(hx)) if hx else ''
            if not door and not rec:
                # A GATE THAT IS NO LOOP (the gate handed to `+roll` / `+rep`, outside the door or in an arm of the
                # door without reading `gen`): no induction, the model is opened; where it is partial its hypothesis
                # `he` takes its branches with the run (`l2_split_sym at he`)
                if sp.get('partial'):
                    out += ['  intro rs %s hctx he %s gul tr%s; unfold %s at he' % (' '.join(xs), ' '.join(hx), sb_('; '), model)]
                else:
                    out += ['  intro %s hctx %s gul tr%s; unfold %s' % (' '.join(xs), ' '.join(hx), sb_('; '), model)]
            elif not door and not sp.get('partial'):
                out += ['  fun_induction %s <;> intro %s hctx %s gul tr%s' % (call0, ' '.join(xs), ' '.join(hx), sb_(' <;> '))]
            elif not door:
                # the model's hypothesis in each case of the induction: no value (the fuel is out: no goal), a
                # value (it is `rs`), or the next round (the induction hypothesis: `l2_rec`)
                out += ['  fun_induction %s <;> intro rs %s hctx he %s gul tr%s' % (call0, ' '.join(xs), ' '.join(hx), sb_(' <;> ')),
                        '  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))',
                        '  all_goals (try subst he)']
            elif cache is not None:
                # the continuation and the induction hypotheses are boxed (`l2_box`): no `simp .. at *` rewrites
                # them, no `simp [*]` reads them as rewrite rules
                if rec:
                    out += ['  fun_induction %s <;> intro g c rs %s hctx hrun hP he %s gul tr Q hk <;> subst %s' % (call0, ' '.join(xs), ' '.join(hx), ' '.join(hx))]
                else:
                    out += ['  intro g c rs %s hctx hrun hP he %s gul tr Q hk; subst %s; unfold %s at he%s' % (' '.join(xs), ' '.join(hx), ' '.join(hx), model, '; ' + sp['open'] if sp.get('open') else '')]
                out += ['  all_goals l2_box']
            elif rec:
                out += ['  fun_induction %s <;> intro g rs %s hctx hrun he %s gul tr <;> subst %s' % (call0, ' '.join(xs), ' '.join(hx), ' '.join(hx))]
            else:
                # (track PG, run three) no variable: nothing to substitute; `opaque` of the entry: the model is not opened
                # (an arm of the door with no sample that only calls its loop, `+soft-done`)
                out += ['  intro g rs %s hctx hrun he %s gul tr%s%s' % (' '.join(xs), ' '.join(hx), sb_('; '), '' if sp.get('opaque') else '; unfold %s at he' % model)]
            if pre:
                out += ['  all_goals ('] + ['    ' + l for l in pre[:-1]] + ['    ' + pre[-1] + ')']
        else:
            out += ['  ' + l for l in pre]
        if trap:
            pass
        elif grow:
            # a gate in the growing form: the continuation boxed; an opened model is opened in its hypothesis only
            # (the conjunct keeps the model's name)
            out += ['  intro r he gul tr Q hk', '  l2_box'] + ([] if sp.get('opaque') else ['  unfold %s at he' % model])
        elif sp.get('opaque'):
            # (track PS, run three; item 3(c) of run two) `opaque` of one spec file beside `open` of another: the `open`
            # is NOT used.  Said here, where before it was silent (k6's `open` of the gate of `+kern-need` under
            # k5's `opaque`).  The order is not changed: two committed tables close with it as it is.
            if sp.get('open') and sp.get('_open') and sp.get('_opaque') and sp['_open'] != sp['_opaque']:
                sys.stderr.write('l2gen: NOTE: %s: `opaque` (%s) and `open` (%s) come from two spec files; `opaque` wins, the `open` is NOT used (write `opaque=False` in the later entry to use its `open`)\n' % (arm, sp['_opaque'], sp['_open']))
            out += ['  intros']
        elif sp.get('open'):
            out += ['  %s; intros' % sp['open']]
        elif sp.get('recursive', True) and door:
            # (track PS) A GATE OF THE DOOR THAT RECURSES ON ITSELF: the model is a function of its arguments INTO
            # `CM`, the state is no argument of its recursion (`fun_induction model args g` is refused: one argument
            # too many), and the call of the arm inside itself runs on ANOTHER `gen`.  So the induction is over the
            # arguments with `gen` generalized: `g` goes back into the goal with what speaks of it (`hctx`, `hrun`, a
            # hypothesis of the entry that names `g`), and comes out again in each case; an induction hypothesis is
            # then `∀ g, den .. → g.drop = false → ∀ r, model args' g = some r → ∀ gul tr, minkR .. = ..`, used where
            # the run stands at the arm's own call (`l2_rec` among the steps of the loop, as in a trap)
            gh = [re.match(r'\((\w+)', h).group(1) for h in sp.get('hyps', []) if re.search(r"(?<![\w.])g(?![\w'])", h.split(' : ', 1)[-1])]
            # (the map of the state is named: with it left to the goal the instance `HoonMap ?m` was stuck at `softWalkM`)
            out += ['  revert g', '  fun_induction %s <;> intro g hctx hrun%s <;> intros' % (call0.replace(model, model + ' (Map := TreapMap Hoon.mugF)', 1), ''.join(' ' + x for x in gh))]
        elif sp.get('recursive', True):
            out += ['  fun_induction %s <;> intros' % call]
            # a flag of the sample that a case fixes: the induction hypotheses hold `flag true`, the run `A 0`
            if any(mo == '?' for _, mo in args):
                out += ['  all_goals (try simp only [l2_flag_true, l2_flag_false] at *)']
        else:
            # `cases`: the model is a `match` on this argument with calls in a row inside a branch (the facts of
            # `l2_drops` are per branch, so the branches part before the hypotheses are opened)
            if sp.get('partial'):
                # a partial model that is not recursive: its hypothesis is named and takes its branches with the
                # run (`l2_split_sym at he`), a callee's value is opened when the run reads it (`l2_peek`)
                out += ['  unfold %s; intro r he gul tr' % model + (' Q hk' if cache is not None else '')]
                if cache is not None:
                    # the continuation, with the product any noun EQUAL to the encoding (the run leaves its own text)
                    out += ["  have hk' : ∀ c' asks (n : Noun), %s → n = %s → Q (some (Tone.zero n)) :=" % (kgood("c'", 'asks'), kout("c'")),
                            "    fun c' asks n h1 h2 %shn => hn ▸ hk c' asks h1 h2%s" % (('h3 ', ' h3') if cache.get('conj') else ('', '')),
                            '  clear hk']
            else:
                out += ['  unfold %s; intros' % model + ('; cases %s' % sp['cases'] if 'cases' in sp else '')]
        if door:
            # `gen` by its fields, the mode a constant: no `g.drop` is left to rewrite
            out += ['  all_goals (obtain %s := g; dsimp only at hrun; subst hrun)' % ('⟨⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩, g_soft, g_sofp⟩' if sf else '⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩'),
                    '  all_goals (try (simp only [%s] at *))' % ', '.join(sp.get('inline', []) + CM_SIMPS + (SF_SIMPS if sf else []) + (RM_SIMPS if rm else [])),
                    '  all_goals (try l2_hyps)',
                    # a callee after another gets the `gen` the first returned: its mode, by the first's model
                    '  all_goals (try l2_drops)'] + (['  all_goals (try l2_dropsS)'] if sf else [])
        if decsimps:
            simps = simps + [x for x in decsimps if x not in ('OrdIs', 'LayIs')]
            sl = ', '.join(simps)
        fl = ', '.join(facts + ['*'])
        ex = ', '.join(simps[1 + len(rownomm) + len(folds):] + (sp.get('inline', []) + CM_SIMPS if door else []) + (SF_SIMPS if sf else []) + (RM_SIMPS if rm else []))     # the encoders and what the arm adds: for the hypotheses
        if sp.get('partial') and not sp.get('recursive', True):
            # the model's hypothesis is opened by these (a bind of two callees, a map over the second)
            ex = ', '.join(x for x in ['Option.bind_eq_some_iff', 'Option.map_eq_some_iff', ex] if x)
        steps = ([# the model's hypothesis through `Option.bind` / `Option.map` is taken apart: the induction hypotheses
                  # ask for `model p = some a` (track L2M's `l2_opt`, `+count-args`)
                  '  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.pure_def, Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq] at *))',
                  '  all_goals (try contradiction)',
                  # a witness that the model's hypothesis holds AS WRITTEN (`Option.map_eq_some_iff`); not `‹Exists _›`,
                  # which also finds `hctx` (`den` of a cell is an existence up to unfolding) and takes it apart
                  '  all_goals (try (repeat l2_cases_hyp))',
                  '  all_goals (try l2_ih)',
                  '  all_goals (try subst_vars)'] if sp.get('partial') and sp.get('recursive', True) else []) + [
                '  all_goals (try l2_norm [%s])' % ex if not (sp.get('partial') or door or trap) else None,
                '  all_goals (try rw [%s_run lib _ _ (by den_fit)])' % t,
                '  all_goals (try l2_simp [%s])' % sl,
                # THE TAIL: for what the loop leaves behind a finished run.  `l2_tail N` is `try` with a budget of N
                # thousand heartbeats where the goal still holds a run (the loop stopped before its end): unbounded,
                # `simp_all` took 14 GB there before any error message (lemmas/Link/L2Base.lean)
                '  all_goals (l2_tail %d ((repeat\' split) <;> simp_all [%s]))' % (sp.get('tail', TAIL_BUDGET), ', '.join(x for x in simps[1 + len(rownomm) + len(folds):])),
                '  all_goals (try grind)', '']
        steps = [x for x in steps if x is not None]
        if True:
            # THE LOOP: one step per goal and round, in this order: run the nomm (the induction hypotheses are in
            # `*`); a row with no arm name; a callee's fact; LAZILY open the value that the next step reads
            # (`l2_peek`); layer one again; a test that the hypotheses do not settle.  It ends when no goal moves.
            i = [k for k, x in enumerate(steps) if 'simp_all' in x][-1]
            alts = ['l2_simp [%s]' % sl]
            for r in rows: alts.append('(rw [row%d_run lib _ _ (by den_fit)])' % r)
            dis = sp.get('disch', 'omega')
            if facts: alts.append('(simp (disch := %s) [%s])' % (dis, ', '.join(facts + ['*'])))
            # a callee of this file: its fact on nouns, by `rw` (the side goals: the nouns are encodings)
            dd = 'simp [%s]' % ', '.join(decsimps + simps[1 + len(rownomm) + len(folds):])
            for x in stdrw: alts.append('(rw [%s])' % x)
            alts += stdl2rw
            if any(mo == '?' for _, mo in args) and sp.get('recursive', True) and not trap:
                # a flag of the sample fixed by a branch: the induction hypotheses hold `flag true`, the run `A 0`
                alts.append('(simp only [l2_flag_true, l2_flag_false] at *)')
            if trap:
                encs_ = []
                for ty in tys:
                    encs_ += [x for x in ty[2] if x not in encs_]
                rtac_ = 'first | assumption | den_door | rfl | (simp [%s]; done)%s' % (
                    ', '.join(encs_ + ['genNoun_fold', 'blob_fold']), ' | (%s)' % sp['disch'] if sp.get('disch') else '')
                if cache is not None:
                    # the final-cache form: the induction hypothesis is boxed and in the continuation text; its
                    # cache, asks and facts enter the context as a PIECE (`hR'`, `hP'`, `hA'`)
                    alts.append("((l2_krec (%s)); intro c' asks hR' hP'%s)" % (rtac_, " hA'" if cache.get('conj') else ''))
                else:
                    alts.append('(l2_rec (%s))' % rtac_)
            elif door and sp.get('recursive', True) and cache is None and not any(k in sp for k in ('open', 'opaque')):
                # (track PS) the gate of the door that recurses on itself: its own call, by an induction hypothesis
                # (the context of the door with the new `gen`, the mode of that `gen`, the model's hypothesis)
                alts.append('(l2_rec (first | assumption | den_door | rfl | (simp [nock_exec, *]; done)%s))' % (
                    ' | (%s)' % sp['disch'] if sp.get('disch') else ''))
            # (not in the final-cache form: there a hypothesis ends in `Q (minkR ..)`, and a rewrite with it against
            # a goal `Q (..)` would make the unifier run the Nock; its callees are the `kont` of the entry)
            if sp.get('assume') and not trap and cache is None:
                # a callee that rides as a hypothesis, where its model returned: by `rw`, the side goals in order
                alts.append('(l2_rec (first | assumption | (simp [nock_exec, *]; done)%s))' % (' | (%s)' % sp['disch'] if sp.get('disch') else ''))
            fo = sp.get('fold') or (dict(sp['roll'], thm='roll_l2') if sp.get('roll') else None)
            # (track PG) `fold` may be a LIST (an arm with several gates: three `+turn` in `+laze-split`); the
            # alternative of a row of FOLDS marked `first` stands right after the run of the nomm
            for f1 in (fo if isinstance(fo, list) else [fo] if fo else []):
                if FOLDS.get(f1['thm'], {}).get('first'): alts.insert(1, fold_alt(f1, sp, arms, door))
                else: alts.append(fold_alt(f1, sp, arms, door))
            # loop steps that the entry writes itself (a library arm that takes a gate and has no key yet)
            # (run thirteen; met by helper k33 at `+soft-ask` in the union table) `{,fol:BODY}` in an `alts` line: `, folN`
            # when a row of THIS table has the formula BODY, nothing otherwise.  Such a row's fold lemma
            # (`folN_fold : BODY = folN`, in the file's simp set) puts the name wherever the formula stood, also
            # inside a noun that a step of the entry runs as Nock itself (the lens handed to `+jab:by`: `[0 28]`
            # is the whole formula of a nameless bell of the union table); that step's simp list must open the name
            folof = lambda x: re.sub(r'\{,fol:([^}]*)\}', lambda m: (lambda r: ', ' + r.group(1) if r else '')(
                re.search(r'^def (fol\d+) : Noun := %s$' % re.escape(m.group(1)), links, re.M)), x)
            alts += [folof(rowfol(x)) for x in sp.get('alts', [])]
            if cache is not None:
                # A CALLEE IN THE FORM (a hypothesis of the entry, `kont` names them; later: the `.l2k` of an arm of
                # the file), in the continuation form or in the `∃` text (`ArmGrow`): the call is abstracted out of
                # the goal, the callee's premises closed in order, then its cache, its asks and its facts (`hR'`,
                # `hP'`, with a conjunct `hA'`) enter the context; `hRc` is `R` from `c` to the cache now
                kd = 'first | assumption | den_door | rfl | (simp [nock_exec, *]; done)' + (' | (%s)' % sp['disch'] if sp.get('disch') else '')
                kin = ("intro c' asks hR' hP'" + (" hA'" if cache.get('conj') else '') +
                       ('' if grow else "; (first | (replace hRc := %s _ _ _ _ _ hRc hR') | (have hRc := hR'))" % cache.get('app', 'hRt')))
                # F9 (run nine): a callee of THIS FILE that has its `.l2k` is a `kont` that no entry names (`kontuse`)
                for kh in cache.get('kont', []) + kontuse:
                    alts.append('((l2_kont (%s) (%s)); %s)' % (kh, kd, kin))
                # THE END OF A BRANCH: `Q` at a product; the cache is the last callee's (`hRc`) or `c` itself
                ask = '(by %s)' % cache.get('ask', "first | assumption | (intro k hk; cases hk)") if cache.get('conj') else ''
                if grow:
                    # THE GROWING FORM: the boxed continuation at the `ArmGrow` of the whole model, composed ONCE from
                    # the pieces along the binds of the model's text (`l2_grow`); `unfold` of the entry: a tactic that
                    # shows the binds of the branch (the model's equation), `mono`: the monotony theorems of the
                    # front parts that read the environment (a recursive call: the model's own)
                    mono_ = 'first | (exact fun _ _ _ => Formalization.SkaModel.Total.SLe.refl _)' + ''.join(' | (exact %s)' % x for x in cache.get('mono', []))
                    alts.append('(l2_kend; %s%s (%s) (%s))' % ('(%s); ' % cache['unfold'] if cache.get('unfold') else '', cache.get('growtac', 'l2_grow'), cache.get('laws', 'L'), mono_))
                else:
                    alts.append("(l2_at_end; (first | (refine hk' _ _ _ hRc (by assumption) %s ?_) | (refine hk' _ _ _ (%s _) hP %s ?_)))" % (ask, cache.get('nil', 'hR0'), ask))
            for hn, nargs in rwfacts:
                alts.append('(rw [%s %s %s])' % (hn, ' '.join(['_'] * nargs), ' '.join(['(by %s)' % dd] * nargs)))
            # (the final-cache form keeps the equation that names a computed value: the conjunct at the end of a
            # branch is a statement about the model, which the entry's `ask` closes from the facts of the branch)
            alts.append('(l2_peek%s <;> (try l2_norm [%s]) <;> try l2_simp [%s])' % ('k' if cache is not None else '', ex, sl))
            # a read of the context that the bell knows to be there and no hypothesis names
            alts.append('l2_ctx')
            # the Hoon recurses where the model does not (`$(a b, b a)`): layer one again
            if sp.get('again'): alts.append('(rw [%s_run lib _ _ (by den_fit)])' % t)
            # a partial recursive model that matches on its own calls (`orB (f a) (f b)`): the hypothesis is split,
            # and the induction hypotheses are taken at the values the cases name
            if sp.get('partial') and sp.get('recursive', True) and not trap and not door:
                alts.append('(l2_hsplit <;> (try l2_norm [%s]) <;> (try (repeat l2_ih)))' % ex)
            # a test decided: in a gate whose model is not opened by cases, the model's own tests are settled with it
            if sp.get('partial') and not sp.get('recursive', True):
                alts.append('((l2_split_sym at he) <;> (try l2_norm [%s]))' % ex)
            else:
                alts.append('(l2_split_sym at he)' if trap and not trap.get('rec', True) and (door or sp.get('partial')) else 'l2_split_if')
            if sp.get('hsplit'):
                # (run eleven) the key `hsplit`: a `match` of the model on a computed value that is no call of an arm
                # with a link by hypothesis (`match fromL ax laz with | some laz => .. | none => fun _ => none`): the
                # hypothesis that holds it is split (`True`: `l2_hsplit` of lemmas/Link/L2Base.lean; or the name of a
                # tactic, `l2_hmatchS` of lemmas/Link/GrowSf.lean), the branch that did not return is closed
                alts.append('(%s <;> (try contradiction) <;> (try l2_norm [%s]))' % ('l2_hsplit' if sp['hsplit'] is True else sp['hsplit'], ex))
            # THE HYPOTHESIS ROUND (run ten), LAST: where no step above moves a goal that still holds a run, the model's
            # hypotheses are opened once more (after a split inside the loop they are not in the form a callee's step
            # reads) and the mode facts of the new states are derived; `norm=False` in an entry leaves it out
            if sp.get('norm', True):
                alts.append('(l2_stuck [%s]%s)' % (ex, (' <;> (try l2_drops)' + (' <;> (try l2_dropsS)' if sf else '')) if door else ''))
            steps[i:i] =['  l2_rounds %d (any_goals (first | %s))' % (sp.get('rounds', 40), ' | '.join(alts))]
        out += [x for x in steps if x is not None]
        if sp.get('dendoor'):
            # (run eleven) the key `dendoor`: the tactic that fits a callee's context at a NEW state, in this entry's
            # own proof, in place of `den_door` (`den_doorS` of lemmas/Link/GrowSf.lean: a state with new soft tables)
            for k_ in range(body_from, len(out)):
                out[k_] = re.sub(r'\bden_door(!?)(?![\w])', lambda m_: sp['dendoor'] + m_.group(1), out[k_])
        if sp.get('cases') and trap and cache is not None:
            # (run eleven) THE TRAP FROM ITS PER-CONSTRUCTOR STATEMENTS
            co_ = sp.get('casesof', dict(var='nomm', rest='goal region sup'))
            del out[body_from:]
            out += ['  induction %s generalizing %s with' % (co_['var'], co_['rest'])]
            nx_ = len(xs)
            for case_ in sp['cases']:
                # (run twelve) an optional fourth field: the constructor, where the tag of the case's statement is not
                # its name (`('Bn0', 'ax', '', 'n0')`: the statement `..$@Bn0` derived from the generic case `..$@Rn0`)
                tag_, fields_, nf_ = case_[:3]; ctor_ = case_[3] if len(case_) > 3 else tag_
                csp = spec_of('%s@%s' % (arm, tag_), arms)
                cc_ = csp.get('cache') or {}
                names_ = binder_names(csp.get('binders', '')) + [x for h in csp.get('hyps', []) + cc_.get('rel', CACHE_REL) + cc_.get('binders', []) + csp.get('assume', []) for x in binder_names(h)]
                ihd_ = csp.get('ih') or {}
                np_ = len(ihd_.get('hyps', []))
                lam_ = ['x%d' % k for k in range(nx_)] + ['h1', 'h2', 'h3', 'h4'] + ['y%d' % k for k in range(nx_)]
                pr_ = ['p%d' % k for k in range(np_)]
                ihs_ = ' '.join('(ih_%s := fun %s g_ so_ sp_ c_ rs_ %s %s => ihx_%s %s %s g_ so_ sp_ c_ rs_ %s)'
                                % (x, co_['rest'], ' '.join(lam_), ' '.join(pr_), x, co_['rest'], ' '.join(pr_), ' '.join(lam_)) for x in ihd_.get('vars', []))
                out += ['  | %s %s %s => exact «%s@%s».l2k lib %s %s' % (ctor_, fields_, ' '.join('ihx_' + x for x in nf_.split()), name, tag_,
                                                                   ' '.join('(%s := %s)' % (n_, n_) for n_ in names_), ihs_)]
            out += ['']
        if sp.get('script'):
            # (run eleven) THE ENTRY WRITES ITS PROOF BODY ITSELF
            del out[body_from:]
            # (run thirteen) `{byname:ENTRY}` in a script line: `(n := n)` for every explicit binder of ENTRY's statement
            # (the list the trap's `cases=` passes: `binders`, `hyps`, the relation, `cache.binders`, `assume`), so that a
            # call of another statement does not go by position: a binder added to the trap reaches every entry that is
            # `like` it, and a positional call then hands the next argument in its place (`@Bmean`, 2026-12-24).
            # `{byname:ENTRY -x -y}` leaves `x`, `y` out: the script gives them itself (`(x := TERM)`)
            def byname_(m_):
                ws_ = m_.group(1).split(); csp_ = spec_of(ws_[0], arms); cc_ = csp_.get('cache') or {}
                ns_ = binder_names(csp_.get('binders', '')) + [x for h in csp_.get('hyps', []) + cc_.get('rel', CACHE_REL) + cc_.get('binders', []) + csp_.get('assume', []) for x in binder_names(h)]
                bad_ = [w for w in ws_[1:] if not w.startswith('-') or w[1:] not in ns_]
                if bad_: sys.exit('l2gen: %s: {byname:%s}: no binder of that entry: %s' % (arm, m_.group(1), ' '.join(bad_)))
                return ' '.join('(%s := %s)' % (n_, n_) for n_ in ns_ if '-' + n_ not in ws_[1:])
            out += ['  ' + rowfol(re.sub(r'\{byname:([^}]*)\}', byname_, l)) for l in sp['script']] + ['']
        if jc != j and not door:
            out += ['set_option linter.defProp false in', '/-- `%s` at the name of the first row with its formula (`fol%d`): what a caller\'s goal holds. -/' % (thm, jc),
                    'noncomputable def %sc := fol%d_canon ▸ @%s' % (thm, j, thm), '']
        # the fact of this arm for the callers after it in the file: on nouns that are encodings
        if trap:
            # the theorem is its own call form; the model's hypothesis stands before the equations of the nouns
            encs = []
            for ty in tys:
                encs += [x for x in ty[2] if x not in encs]
            hy = sp.get('hyps', [])
            if cache is not None:
                done.append((j, thm, [], 'kont', kuse_(thm)))
                continue
            if not door:
                # A TRAP OUTSIDE THE DOOR, for its gate (an `opaque` arm whose `call` is the trap's at the entry
                # arguments): by `l2_rw`; the values are fixed by the rewrite and by the premises in their order
                # (the context, the model's hypothesis of a partial model, the equations of the nouns)
                use = '(l2_rw (%s lib) (first | assumption | den_fit | rfl | (simp [%s]; done)%s))' % (
                    cn_(thm), ', '.join(encs + ['nock_exec', '*']), ' | (%s)' % sp['disch'] if sp.get('disch') else '')
                done.append((j, thm, [], 'l2rw', use))
                continue
            # (helper k21, at `+coerce-soft`; track PG, run four) the theorem has NO binder for a variable of `fix`: one
            # `_` per binder (with one per variable the step did not elaborate, and the caller stopped silently at the
            # call of the trap); the nouns `x_` are one per variable, fixed or not
            use = '%s lib %s %s %s %s (by den_door) (by first | rfl | assumption) (by assumption) %s' % (
                thm, ' '.join('_' for _ in range(nlive)), ' '.join((lambda b_: '/*HK<*/' + b_ + '/*HK>*/' if re.match(r'\(hk_', h_) else b_)('(by first | assumption | (simp [nock_exec, *]; done)%s)' % (' | (%s)' % sp['disch'] if sp.get('disch') else '')) for h_ in hy),
                '_ _ _ _' if sf3 else '_ _', ' '.join('_' for _ in args), ' '.join('(by first | rfl | (simp [%s]; done))' % ', '.join(encs + ['genNoun_fold', 'blob_fold']) for _ in args))
            if rm: use = use.replace('(by den_door) (by first | rfl | assumption) ', '(by den_door) ', 1).replace('genNoun_fold, blob_fold', 'rmNoun_fold')
            done.append((j, thm, [], 'door', use))
        elif cache is not None:
            # DRV's TEXT, a corollary: ONE cache for every `gul`, `tr`.  With `arm` of the entry the conclusion is
            # written by the entry's definition (`ArmGrow R P E B (fun e => ..) g c r (fun c' => {run})`, which
            # unfolds to the `∃` text) and `P c` is a premise after the colon, as track DRV's hand theorems have it
            hyb = [h for h in sp.get('hyps', []) if h != '(hP : P c)']
            done.append((j, thm, [], 'kont', kuse_(thm)))
            exn = ['lib', 'g', 'c', 'hctx'] + binder_names(binders) + ['hrun'] + [x for h in sp.get('hyps', []) for x in binder_names(h)]
            good = ' ∧ '.join(x for x in ["R c asks c'", "P c'", ('(%s)' % kconj("c'", 'asks')) if kconj("c'", 'asks') else None] if x)
            nh = 3 if cache.get('conj') else 2
            hs = ['h%d' % (k + 1) for k in range(nh)]
            l2 = '«%s».l2' % name
            thms.append(l2)
            runt = "∀ (gul : Noun) (tr : Trace), %s = some (Tone.zero (%s))" % (krun, kout("c'"))
            out += ['/-- **Layer two of `+%s` in the final-cache form** (generated, a corollary of `%s`): ONE cache `c\'` for every' % (short, thm),
                    'scry gate `gul` and trace `tr`.  The continuation theorem is used at the EMPTY scry gate `gul = A 0`: the run',
                    'returns `%0` there (the arm asks no scry on this input), a `%0` under the empty scry gate is a product of `nock`',
                    '(`nock_of_minkR`), and a product of `nock` is what `minkR` returns under every `gul` (`minkR_of_nock`).  So the',
                    'independence of `gul` costs the theorem at `A 0` and nothing else; it is not free of it. -/',
                    'theorem %s (lib : Lib) %s (hctx : den st %s_ctxK %s) %s%s :' % (l2, CACHE_BINDERS, t, ctx, binders, ''.join(' ' + h for h in DOOR_HYPS + hyb))]
            if cache.get('arm'):
                out += ['    P c → ∀ r, %s = some r →' % call,
                        '      %s := by' % cache['arm'].replace('{run}', runt),
                        '  intro hP r he',
                        '  show ∃ c\' asks, %s ∧ %s' % (good, runt)]
            else:
                out += ["    P c → ∀ r, %s = some r → ∃ c' asks, %s ∧" % (call, good),
                        '      %s := by' % runt,
                        '  intro hP r he']
            out += ["  obtain ⟨c', asks, ⟨%s⟩, h⟩ := l2_kont_ex lib (fun c' asks => %s) (fun c' => %s)" % (', '.join(hs), good, kout("c'")),
                    "    (fun gul tr Q hk => %s %s r he gul tr Q (fun c' asks %s => hk c' asks ⟨%s⟩))" % (thm, ' '.join(exn), ' '.join(hs), ', '.join(hs)),
                    "  exact ⟨c', asks, %s, h⟩" % ', '.join(hs), '']
        elif door:
            # THE CALL FORM, for the callers after it in the file: the sample is any noun equal to the encoding (a
            # caller's script may have opened the encoder), the arguments are read off the model's hypothesis.
            # A caller uses it by `rw`, with no local copy (a `simp .. at *` would rewrite a local copy).
            # (helper k7, track PS) the explicit arguments of the theorem are its BINDERS (an entry's `binders` need not
            # be the faces of the header: `+past` takes `cod` before them), each made implicit here with its type as it is
            an = binder_names(binders)
            cthm = '«%s».call' % name
            ib = implicit_binders(binders)
            hy = sp.get('hyps', [])
            hn_ = [re.match(r'\((\w+)', h).group(1) for h in hy]
            # (track PG, run four; found by helper k14 at `+soft-split`, which calls `+soft-make@sf` with `s := 1`) A
            # HYPOTHESIS OF THE ENTRY THAT NAMES AN ARGUMENT OF THE MODEL (`(hsz : s ≠ 0)`) stands AFTER `he`: a caller
            # uses the theorem by `rw` with its premises closed in their order, and the arguments are fixed only by
            # `he` (`by assumption`); before it the premise was `?s ≠ 0`.  The others (about the context) stay first
            an_re = re.compile(r"(?<![\w.'])(%s)(?![\w'])" % '|'.join(re.escape(a) for a in an)) if an else None
            # (a hypothesis with a `∀` is left where it was: the name may be bound there, as `less` in `h_col`)
            hy_late = [h for h in hy if an_re is not None and '∀' not in h and an_re.search(h.split(' : ', 1)[-1])]
            hy_early = [h for h in hy if h not in hy_late]
            if sf:
                # the state by its three parts and the state noun written out: the caller's run stands at that text
                # (its own state is opened), and a state that a callee returned fits by its projections
                sN_ = lambda g_, so_, sp_: 'genNoun %s (C cache (C (HoonMap.toNoun softCallNoun %s) (C (HoonMap.toNoun softPartNoun %s) sofs)))' % (g_, so_, sp_)
                cin_ = '(C bat (C (%s) pay))' % sN_('gg', 'soft', 'sofp')
                cres_ = sN_('r.2.g', 'r.2.soft', 'r.2.sofp') if rty[1] is None else 'C %s (%s)' % (rty[1].format('r.1'), sN_('r.2.g', 'r.2.soft', 'r.2.sofp'))
                out += ['theorem %s (lib : Lib) {bat pay cache sofs : Noun} {gg : Gen (Compiler.TreapMap Hoon.mugF)} {soft : TMk SoftCall} {sofp : TMk SoftPart} %s {r : (%s) × GenSf (Compiler.TreapMap Hoon.mugF)} {xN : Noun}' % (cthm, ib, rlean),
                        # (track PG, run three; found by helper k13 at `+walk-lazy`, an entry with `(h0 : I g)`) a hypothesis
                        # of the entry that names the state `g`: here the state is written by its parts
                        '    (hctx : den st %s_ctxK %s) (hrun : gg.drop = false)%s' % (t, cin_, ''.join(' ' + re.sub(r"(?<![\w.'])g(?![\w'])", '(⟨gg, soft, sofp⟩ : GenSf (Compiler.TreapMap Hoon.mugF))', h) for h in hy_early)),
                        '    (he : %s ⟨gg, soft, sofp⟩ = some r)%s (hx : xN = %s) (gul : Noun) (tr : Trace) :' % (call0, ''.join(' ' + re.sub(r"(?<![\w.'])g(?![\w'])", '(⟨gg, soft, sofp⟩ : GenSf (Compiler.TreapMap Hoon.mugF))', h) for h in hy_late), sample),
                        '    minkR lib gul tr (C fol%d (C xN %s)) fol%d = some (Tone.zero (%s)) := by' % (jc, cin_, jc, cres_),
                        '  subst hx; exact %s lib (cache := cache) (sofs := sofs) ⟨gg, soft, sofp⟩ hctx %s hrun %s r he gul tr' % (thm, ' '.join(an), ' '.join(hn_)), '']
            else:
              out += ['theorem %s (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} %s {r : (%s) × Gen (TreapMap Hoon.mugF)} {x : Noun}' % (cthm, ib, rlean),
                    '    (hctx : den st %s_ctxK %s) (hrun : g.drop = false)%s' % (t, ctx, ''.join(' ' + h for h in hy_early)),
                    '    (he : %s = some r)%s (hx : x = %s) (gul : Noun) (tr : Trace) :' % (call, ''.join(' ' + h for h in hy_late), sample),
                    '    minkR lib gul tr (C fol%d (C x %s)) fol%d = some (Tone.zero (%s)) := by' % (jc, ctx, jc, renc),
                    '  subst hx; exact %s lib g hctx %s hrun %s r he gul tr' % (thm, ' '.join(an), ' '.join(hn_)), '']
            encs = []
            for ty in tys:
                encs += [x for x in ty[2] if x not in encs]
            use = '%s lib (by den_door) (by first | rfl | assumption) %s (by assumption)%s (by first | rfl | (simp [%s]; done))' % (
                cthm, ' '.join('(by first | assumption | (simp [nock_exec, *]; done))' for _ in hy_early),
                ''.join(' (by first | assumption | (simp [nock_exec, *]; done))' for _ in hy_late), ', '.join(encs + ['genNoun_fold', 'blob_fold']))
            if rm: use = use.replace('(by den_door) (by first | rfl | assumption) ', '(by den_door) ', 1).replace('genNoun_fold, blob_fold', 'rmNoun_fold')
            done.append((j, cthm, [], 'door', use))
            if sp.get('keeps'):
                # the arm keeps the mode of `gen` (for a caller that calls another arm after it)
                # (a model that recurses has its instance before its theorem, see `rec_keeps`)
                if not rec_keeps:
                    out += ['instance «%s».keeps %s : KeepsDrop (%s : CM (TreapMap Hoon.mugF) _) := by' % (name, binders, call0),
                            '  unfold %s; keeps_drop' % model, '']
        if not trap and not door:
            # A PURE ARM, FOR ANY CALLER AND ANY CONTEXT (an arm of the door calls an arm of the outer core on a part
            # of its context; a PARTIAL callee, used where its model returned): the theorem itself, by `l2_rw` where
            # the run stands at the call.  Its premises in their order: the context (`den_fit` from what the caller's
            # bell knows of the part, `den_door`), the hypotheses about the context (`l2_part`: a part of a part),
            # the model's hypothesis (`assumption`: it fixes the value)
            encs = []
            for ty in tys:
                encs += [x for x in ty[2] if x not in encs]
            use = '(l2_rw (%s lib) (first | assumption | den_fit! | den_door! | rfl | l2_part | (simp [%s]; done)%s/*D*/))' % (
                cn_(thm), ', '.join(encs + ['nock_exec', '*']), ' | (%s)' % sp['disch'] if sp.get('disch') else '')
            done.append((j, thm, [], 'l2rw', use))
        if trap or door:
            pass
        elif not sp.get('partial') and (('binders' in sp and '_fix' not in sp) or not all(mold_dec(mo) for (a, mo) in args if a not in sp.get('_fix', {}))
                                        or not all(re.match(r'\(hl\w+ : slot\? \d+ ctx = ', h) for h in sp.get('hyps', []))):
            # a pure arm called with encodings of typed values (a part of the caller's own argument): the fact as it
            # is, on the caller's context: its own (a pure caller), or the door with any `gen` that is not dropping
            hn = 'h_' + t
            an = [a for a, _ in args]
            if 'binders' in sp:
                an = [x for grp in re.findall(r'\(([^:()]*):', sp['binders']) for x in grp.split()]
            others = ['(by first | assumption | (simp [nock_exec, *]; done))' for _ in sp.get('hyps', [])]
            # (`xtra`: the entry's `extra` with `{row:ARM}` expanded; helper k5 found the template left literally here)
            norm = ['(try simp only [%s] at %s)' % (', '.join(xtra), hn)] if xtra else []
            fl_ = ['have %s : ∀ %s (gul : Noun) (tr : Trace), minkR lib gul tr (C fol%d (C %s ctx)) fol%d' % (hn, binders, jc, sample, jc),
                   '        = some (Tone.zero %s) :=' % rty[1].format('(' + call + ')'),
                   '    fun %s gul tr => %s lib (ctx := ctx) (by den_fit!) %s %s gul tr' % (' '.join(an), thm, ' '.join(an), ' '.join(others))] + norm
            dctx = "(C bat (C (genNoun g' fr) pay))"
            fd_ = ['have %s : ∀ (g\' : Gen (TreapMap Hoon.mugF)) %s, g\'.drop = false → ∀ (gul : Noun) (tr : Trace),' % (hn, binders),
                   '      minkR lib gul tr (C fol%d (C %s %s)) fol%d = some (Tone.zero %s) :=' % (jc, sample, dctx, jc, rty[1].format('(' + call + ')')),
                   '    fun g\' %s hd gul tr => %s lib (ctx := %s) (by den_door!) %s %s gul tr' % (' '.join(an), thm, dctx, ' '.join(an), ' '.join(others))] + norm
            # the same for a caller in the final-cache form: at any `gen` and ANY cache in the frame (the cache
            # grows between two calls of the caller; found at `+lax-whole` under the trap of `+copy-need-make-ops`)
            kctx = "(C bat (C (genNoun g' (C (Frame.cacheNoun c') fr')) pay))"
            fk_ = ['have %s : ∀ (g\' : Gen (TreapMap Hoon.mugF)) (c\' : CacheX) %s, g\'.drop = false → ∀ (gul : Noun) (tr : Trace),' % (hn, binders),
                   '      minkR lib gul tr (C fol%d (C %s %s)) fol%d = some (Tone.zero %s) :=' % (jc, sample, kctx, jc, rty[1].format('(' + call + ')')),
                   '    fun g\' c\' %s hd gul tr => %s lib (ctx := %s) (by den_door!) %s %s gul tr' % (' '.join(an), thm, kctx, ' '.join(an), ' '.join(others))] + norm
            # the same for a caller on `GenSf` (with or without the final cache): any `gen`, any cache, any two nouns
            # at the places of the soft tables
            sctx = "(C bat (C (genNoun g' (C ca' (C so' (C sp' sofs)))) pay))"
            fs_ = ['have %s : ∀ (g\' : Gen (Compiler.TreapMap Hoon.mugF)) (ca\' so\' sp\' : Noun) %s, g\'.drop = false → ∀ (gul : Noun) (tr : Trace),' % (hn, binders),
                   '      minkR lib gul tr (C fol%d (C %s %s)) fol%d = some (Tone.zero %s) :=' % (jc, sample, sctx, jc, rty[1].format('(' + call + ')')),
                   '    fun g\' ca\' so\' sp\' %s hd gul tr => %s lib (ctx := %s) (by den_door!) %s %s gul tr' % (' '.join(an), thm, sctx, ' '.join(an), ' '.join(others))] + norm
            # (track PG, run three) for a caller in the hg form (see `hgf` at the caller): `{QS}` the binder of the
            # model's state, `{QA}` its name, `{CTX}` the door's core with the state noun at that binder
            fh_ = (['have %s : ∀ {QS}%s (gul : Noun) (tr : Trace), minkR lib gul tr (C fol%d (C %s {CTX})) fol%d' % (hn, binders, jc, sample, jc),
                    '        = some (Tone.zero %s) :=' % rty[1].format('(' + call + ')'),
                    '    fun {QA}%s gul tr => %s lib (ctx := {CTX}) (by subst hg; den_door_edit) %s %s gul tr' % (' '.join(an), thm, ' '.join(an), ' '.join(others).replace('(simp [nock_exec, *]', '(simp [slotLit, nock_exec, *]'))], norm)
            done.append((j, hn, (fl_, fd_, fk_, fs_, fh_), 'typed', len(args)))
        elif not sp.get('partial'):
            # THE DECODER FORM, for a caller whose run may have opened the argument: on any nouns that ARE encodings
            # (`OrdIs x`), at the decoded values.  A face that the bell knows (`_fix`) is its constant, with no noun;
            # the hypotheses that only speak of the context (`hl1`) are found at the caller
            fxg = sp.get('_fix', {})
            live = [k for k, (a, _) in enumerate(args) if a not in fxg]
            xs = {k: 'x%d' % i for i, k in enumerate(live)}
            ds = {k: mold_dec(args[k][1]) for k in live}
            hn = 'h_' + t
            dsam = sample_noun([xs[k] if k in xs else tys[k][1].format(fxg[args[k][0]]) for k in range(len(args))])
            decs = {args[k][0]: '(%s %s)' % (ds[k][0], xs[k]) for k in live}
            dcall = (re.sub(r'\b(%s)\b' % '|'.join(re.escape(a) for a in decs), lambda m: decs[m.group(1)], sp['call']) if 'call' in sp
                     else '%s %s' % (model, ' '.join(decs[a] for a, _ in args)))
            others = ['(by first | assumption | (simp [nock_exec, *]; done))' for _ in sp.get('hyps', [])]
            fl_ = ['have %s : ∀ (%s : Noun), %s → ∀ (gul : Noun) (tr : Trace),' % (hn, ' '.join(xs[k] for k in live), ' → '.join('%s %s' % (ds[k][1], xs[k]) for k in live)),
                   '      minkR lib gul tr (C fol%d (C %s ctx)) fol%d = some (Tone.zero %s) := by' % (jc, dsam, jc, rty[1].format('(%s)' % dcall)),
                   '    intro %s %s gul tr' % (' '.join(xs[k] for k in live), ' '.join('h%d' % k for k in live)),
                   '    have h := %s lib (ctx := ctx) (by den_fit!) %s gul tr' % (thm, ' '.join([decs[args[k][0]] for k in live] + others)),
                   '    rw [%s] at h' % ', '.join('show %s = %s from h%d' % (tys[k][1].format(decs[args[k][0]]), xs[k], k) for k in live),
                   '    exact h']
            alld = []
            for k in live:
                alld += [x for x in ds[k][2] if x not in alld]
            done.append((j, hn, fl_, alld, len(live)))
    if sf_from is not None: out[sf_from:] = [sf_fn(l) for l in out[sf_from:]]
    out += ['#print axioms %s' % t for t in thms]
    # one aggregate with a short name: a tool that reads the build log by lines sees ONE line for the file (the
    # list of a long name is wrapped by Lean)
    out += ['', '/-- Every layer two of this file, used: its axioms are the axioms of all of them. -/',
            'theorem l2_axioms : True := by'] + ['  have := @%s' % t for t in thms] + ['  trivial', '', '#print axioms l2_axioms']
    if assumed:
        out += ['', '-- ASSUMED: a callee with no link yet is a hypothesis of: ' + ' '.join(assumed)]
    out += ['', 'end Gen.%s' % table, 'end Link', 'end Formalization', '']
    # the modules of the molds that the arms of this table used
    mimp = (['import lemmas.Link.SfForm'] if sf_any else []) + (['import lemmas.Link.RmForm'] if rm_any else [])        # the Lean side of the door on `GenSf`
    if hg_any: mimp.append('import lemmas.Link.Pg.HgForm')      # (track PG) a callee's context after a state edit, for a caller in the hg form
    mimp += ['import ' + m for m in STD_IMPORTS if 'import ' + m not in mimp and 'import ' + m not in out]
    for k in MOLD_USED: mimp += ['import ' + m for m in MOLDTAB[k].get('imports', []) if 'import ' + m not in mimp and 'import ' + m not in out]
    k0 = max(i for i, l in enumerate(out[:40]) if l.startswith('import '))
    out[k0 + 1:k0 + 1] = mimp
    p = os.path.join(FORM, 'lemmas', 'Link', 'Gen', table, 'L2.lean')
    open(p, 'w', encoding='utf8').write('\n'.join(out))
    print('%s: %d lines, %d arms' % (p, len(out), len(arms)))


if __name__ == '__main__':
    main()

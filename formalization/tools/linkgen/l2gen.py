#!/usr/bin/env python3
# usage: python3 tools/linkgen/l2gen.py TABLE ARM [ARM...]     (light; run from formalization/)
"""l2gen.py (track PIL): LAYER TWO of an arm, generated.

Layer one (gen.py, lemmas/Link/Gen/TABLE/Links.lean) says that `+mink` on the arm's Nock is the nomm of the dump.
Layer two says that on the subject built from typed arguments this is the MODEL FUNCTION of the tracks:

    minkR lib gul tr [fol [sample ctx]] fol = some (Tone.zero (enc (model args)))

What is read, and from where:
  * the sample and its molds: the `|=` line of the arm in desk/lib/nock-compilation.hoon;
  * the Lean type and the encoder of a mold: MOLDS below (written once per mold; the encoders of the molds
    that have none in the model are in lemmas/Link/Molds.lean);
  * the model function: the camel case of the arm's name in `Formalization.SkaModel.Comp`, unless SPEC names it;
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

# mold -> (Lean type, encoder as a format, simp lemmas that open the encoder)
MOLDS = {
    # `$need-inter2`, `$cape`: by their encoders, never opened (the trap of the collapse reads neither)
    '[at=@ pre=@]': ('Nat × Nat', '(C (A {0}.1) (A {0}.2))', []),
    '(unit @)': ('Option Nat', '(unitNoun A {})', ['unitNoun_l2_none', 'unitNoun_l2_some']),
    'need-inter2': ('I2', '{}.toNoun', []),
    'cape': ('Cape', '{}.toNoun', []),
    'need-ordered': ('NeedOrd', '{}.toNoun', ['NeedOrd.toNoun', 'Tag.none', 'Tag.this', 'Tag.both', 'Tag.lax']),
    'lay': ('Lay', '(layNoun {})', ['layNoun']),
    '?': ('Bool', '(flag {})', []),
    '@': ('Nat', '(A {})', []),
    '@uwoo': ('Nat', '(A {})', []),
    '@uvre': ('Nat', '(A {})', []),
    '@uxid': ('Nat', '(A {})', []),
    '@ud': ('Nat', '(A {})', []),
    '(list pole)': ('List Pole', '(listNoun Pole.toNoun {})', []),
    'blob': ('Blob', '{}.toNoun', []),
    '(list @uvre)': ('List Nat', '(listNoun A {})', ['listNoun']),
    '(lest pole)': ('List Pole', '(listNoun Pole.toNoun {})', ['listNoun', 'listNoun_map', 'listNoun_map_append', 'Pole.toNoun', 'Tag.mov', 'Tag.imm']),
    'need': ('Need', '(needNoun {})', ['needNoun', 'needNoun_wut', 'needNoun_ne_atom', 'atom_ne_needNoun', 'Tag.none', 'Tag.this', 'Tag.both', 'Tag.lax']),
    '(pair @uvre $>(?(%both %this) need))': ('Nat × Need', '(C (A {0}.1) (needNoun {0}.2))', ['needNoun', 'needNoun_wut', 'needNoun_ne_atom', 'atom_ne_needNoun', 'Tag.none', 'Tag.this', 'Tag.both', 'Tag.lax']),
    '[need (list pole)]': ('Need × List Pole', '(C (needNoun {0}.1) (listNoun Pole.toNoun {0}.2))',
                           ['needNoun', 'needNoun_wut', 'needNoun_ne_atom', 'atom_ne_needNoun', 'Tag.none', 'Tag.this', 'Tag.both', 'Tag.lax',
                            'listNoun', 'Pole.toNoun', 'Tag.mov', 'Tag.imm']),
    # `+$  sure  [ned=need lok=(set @)]`: the set by the encoder of the class (`HoonSet.toNoun`)
    'sure': ('Sure S', '(C (needNoun {0}.ned) (HoonSet.toNoun {0}.lok))',
             ['needNoun', 'needNoun_wut', 'needNoun_ne_atom', 'atom_ne_needNoun', 'Tag.none', 'Tag.this', 'Tag.both', 'Tag.lax']),
    '[need need]': ('Need × Need', '(C (needNoun {0}.1) (needNoun {0}.2))', ['needNoun', 'needNoun_wut', 'needNoun_ne_atom', 'atom_ne_needNoun', 'Tag.none', 'Tag.this', 'Tag.both', 'Tag.lax']),
    # the product `^+  gen` of an arm of the door `+comp`: the model returns no value, the state is the product
    'gen': ('Unit', None, []),
}
# THE DOOR `+comp` (`|_  gen=line-short`, Hoon line 3882): an arm of it is a gate whose context is the door's
# core `[battery gen payload]`; the model threads `Gen` (`CM`), the Hoon the noun `genNoun g fr`, `fr` the frame
# `[cache soft sofp sofs]` (lemmas/Link/MoldsGen.lean).  The theorem is stated where the model returns.
DOOR_BINDERS = '{bat pay fr : Noun} (g : Gen (TreapMap Hoon.mugF))'
DOOR_CTX = '(C bat (C (genNoun g fr) pay))'
DOOR_SIMPS = ['blob_fold', 'genNoun_fold']
DOOR_HYPS = ['(hrun : g.drop = false)']
# what opens a model in `CM` (`StateT (Gen Map) Option`) at a hypothesis `model args g = some r`
CM_SIMPS = ['bind', 'StateT.bind', 'pure', 'StateT.pure', 'Option.bind_some', 'Option.bind_eq_some_iff', 'Option.map_eq_some_iff',
            'Option.some.injEq', 'Prod.mk.injEq', 'Bool.false_eq_true', '↓reduceIte', 'reduceCtorEq', 'Prod.exists',
            'exists_and_left', 'exists_eq_left', 'exists_eq_right', 'exists_eq_left\'', 'exists_eq_right\'', 'true_and', 'and_true']
# mold -> (decoder, "is an encoding", simp lemmas that compute them): what a caller needs to hand the arm a noun
# that it built (lemmas/Link/Molds.lean)
DECS = {
    'need-ordered': ('ordDec', 'OrdIs', ['OrdIs', 'ordDec', 'ordDec_pair', 'ordDec_toNoun', 'ordIs_toNoun']),
    'lay': ('layDec', 'LayIs', ['LayIs', 'layDec', 'layDec_layNoun', 'layIs_layNoun']),
}
# per arm, what the defaults do not give: model (the function), imports, recursive (default True),
# again (the Hoon recurses where the model does not, as `$(a b, b a)`: layer one is applied again),
# partial (the model returns an Option: the theorem is stated where it returns), extra (simp lemmas),
# pre (tactic lines before the script: the facts about callees outside the table),
# opaque (the model is not opened: the arm only calls its trap, whose theorem speaks of the same model call),
# trap (THE ARM IS A BELL OF ITS OWN WITH NO GATE HEADER OF ITS OWN SHAPE: a trap `|-` that calls `$`, or a gate
#   built inside an arm and handed to `+roll`.  `of` = the gate it stands in; `vars` = the typed variables of its
#   subject with their molds; `subj` = the subject as a template: `{fol}` its own battery, `{row:ARM}` the battery
#   of another row, `{v}` a typed variable, `{gen}` the state where it is a part of the sample (the gate of a
#   roll), `{door}` the core of the door with the state, `{door0}` the core of the door with a STALE state (the
#   gate of a roll overwrites it by `=.  gen  gen-init`), `{gen1}` a state that is not read any more but of which
#   the bell knows the mode (the `gen-init` of the roll's gate, seen from its trap), `{ctx}` the context of the
#   gate for a trap OUTSIDE the door (no state: the statement has no `gen`), any other name an opaque noun; `res` = the mold of the
#   product; `call` = the model call on the variables; `rec` (default True): the theorem is by the induction of
#   the model (`fun_induction`), else the model `unfold` is opened.  The statement is the CALL FORM, with `gen`
#   and the nouns quantified inside, so that an induction hypothesis serves at the `gen` an earlier call
#   returned: `l2_rec`.)
# assume (A CALLEE WITH NO LINK YET, AS A HYPOTHESIS of the theorem: a NAMED PREMISE, counted apart by
#   progress.py; `{row:ARM}` is the callee's battery),
# open (a tactic in place of `unfold model`: the model restated, `lemmas/Link/ModelAux.lean`),
# roll (the arm hands a gate of its own to `+roll`: `gate` = the gate's arm, a `trap` entry with `rec=False`;
#   `item` = its variable that is the item, `acc` = its variables that are the accumulator: `roll_l2`)
SPEC = {
    's6/movable/$': dict(),
    's6/lay-join/$': dict(),
    's6/lay-slot/$': dict(hyps=['(hl1 : slot? 131071 ctx = some Pill.layer1)', '(h0 : axe ≠ 0)'],
                          pre=['have hmp : ∀ a, 2 ≤ a → ¬ mas a = 0 := fun a h => Nat.pos_iff_ne_zero.mp (mas_pos a h)'],
                          disch='first | omega | (apply hmp; omega)'),
    's6/uni-need-ord/$': dict(model='uniOrd', extra=['consOrd', 'uniBoth'], again=True),
    's6/lax-ord/$': dict(extra=['laxSh', 'laxSt', 'ordHed', 'ordTel', 'consOrd', 'layHed', 'layTel']),
    's6/lay-edit/$': dict(partial=True, extra=['layHed', 'layTel'], hyps=['(hl1 : slot? 131071 ctx = some Pill.layer1)']),
    # in the pill the bell of a code-emitting arm KNOWS `mode.gen = %run` (`dropping` is folded to `|`): `hrun`
    's6/comp/$/add-ops/$': dict(door=True, recursive=False, hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)']),
    's6/comp/$/emir/$': dict(door=True, recursive=False, hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)']),
    's6/comp/$/must/$': dict(door=True, recursive=False, inline=['re'], keeps=True),
    # arms of the door that do not read `gen`: stated on any context
    's6/comp/$/flatten-need/$': dict(hyps=['(hl2 : slot? 1048575 ctx = some Pill.layer2)']),
    # the Hoon takes the need whole and asserts `%lax`, the model takes its fields
    's6/comp/$/lax-whole/$': dict(model='laxWholeOps', recursive=False, binders='(src g r : Nat) (h t : Need)',
                                 sample='(C (A src) (needNoun (Need.lax g r h t)))', call='laxWholeOps src g r h t',
                                 extra=['needNoun', 'needNoun_wut', 'Tag.lax', 'Tag.both', 'Tag.this', 'Tag.none'],
                                 hyps=['(hl2 : slot? 1048575 ctx = some Pill.layer2)']),
    # `oo` is an arm with no gate, inlined in the nomm: its model is opened
    's6/comp/$/emit/$': dict(door=True, recursive=False, inline=['oo'], hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)']),
    's6/comp/$/must-at/$': dict(door=True, recursive=False, inline=['re'], keeps=True, hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)']),
    # the first arm through CLAIMS (layer one needs what `+add-ops` and `+must-at` return); `+lax-parts` is inlined
    's6/comp/$/split-need/$': dict(door=True, recursive=False, cases='ned', inline=['re'], extra=['laxPartsOps'], keeps=True,
                                  hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)']),
    # KIND (a), a recursive door arm: the trap of `+copy-need-make-ops` (`=/ l`, `=/ r`, `=| ops`, `|-`), which
    # recurses twice with `gen` threaded between the calls; `+lax-parts`, `+cons-need` and `re` are inlined
    's6/comp/$/copy-need-make-ops/$/^0/$': dict(door=True, model='copyNeed', call='copyNeed l r ops', inline=['re'],
                                               extra=['consNeed', 'laxParts_fold'], keeps=True,
                                               trap=dict(of='s6/comp/$/copy-need-make-ops/$', res='[need (list pole)]',
                                                         vars=[('ops', '(list pole)'), ('r', 'need'), ('l', 'need')],
                                                         subj='C {fol} (C {ops} (C {r} (C {l} (C {row:s6/comp/$/copy-need-make-ops/$} (C sam {door})))))'),
                                               hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)']),
    's6/comp/$/copy-need-make-ops/$': dict(door=True, recursive=False, opaque=True, model='copyNeed', call='copyNeed first second []',
                                          hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)']),
    # KIND (b), `gen` THROUGH `+roll`: `+sure-require-look` rolls a gate of its own over the looks; the gate
    # (`=.  gen  gen-init`, then a trap that walks the axis) is a bell, its trap another.  The trap's model
    # `lookPath` returns at axis 0 where the Nock does not: `h0`, supplied by the gate's `?<  =(0 axe)`.
    's6/comp/$/sure-require-look/$/^0/$/^0/$': dict(
        door=True, model='lookPath', call='lookPath ned axe lop', inline=['re'], extra=['consNeed', 'split3', 'wrapN'], keeps=True,
        trap=dict(of='s6/comp/$/sure-require-look/$', name='look-path', res='[need (list pole)]',
                  vars=[('axe', '@'), ('ned', 'need'), ('lop', '(list pole)')],
                  subj='C {fol} (C {row:s6/comp/$/sure-require-look/$/^0/$} (C (C {axe} (C (C {ned} {lop}) {gen1})) (C {row:s6/comp/$/sure-require-look/$} (C sur {door}))))'),
        pre=['have hmp : ∀ a, 2 ≤ a → ¬ mas a = 0 := fun a h => Nat.pos_iff_ne_zero.mp (mas_pos a h)'],
        disch='first | omega | (apply hmp; omega)',
        hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)', '(hl1 : slot? 524287 pay = some Pill.layer1)', '(h0 : axe ≠ 0)']),
    's6/comp/$/sure-require-look/$/^0/$': dict(
        door=True, model='lookStep', call='lookStep axe ned lop', keeps=True,
        trap=dict(of='s6/comp/$/sure-require-look/$', name='look-step', res='[need (list pole)]', rec=False,
                  vars=[('axe', '@'), ('ned', 'need'), ('lop', '(list pole)')],
                  subj='C {fol} (C (C {axe} (C (C {ned} {lop}) {gen})) (C {row:s6/comp/$/sure-require-look/$} (C sur {door0})))'),
        hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)', '(hl1 : slot? 524287 pay = some Pill.layer1)']),
    # A LIBRARY LINK OF TRACK LIB CONSUMED END TO END (`peg`, by the registry): `+soft-rel`, an arm of the door
    # that does not read `gen` (stated on any context the bell's knowledge fits).  `+gep` (bex, con, dis, met,
    # rsh: not linked) rides as a hypothesis.
    's6/comp/$/soft-rel/$': dict(partial=True, recursive=False, rename={'at': 'node'}, call='softRel node pre x', extra=['unitNoun_l2_none', 'unitNoun_l2_some'],
                                assume=['(h_gep : ∀ (c : Noun), slot? 31 ctx = some c → ∀ (a b : Nat) (r : Option Nat) (gul : Noun) (tr : Trace), gep a b = some r → '
                                        'minkR lib gul tr (C {row:s6/gep/$} (C (C (A a) (A b)) c)) {row:s6/gep/$} = some (Tone.zero (unitNoun A r)))'],
                                disch='first | omega | (exact gep_pos (by assumption))',
                                hyps=['(hl1 : slot? 2097151 ctx = some Pill.layer1)']),
    # THE BATCH OF 2026-12-23 (arms whose molds were all there and that no callee or library arm stops)
    's6/lax-out/$': dict(call='laxOut w ned', extra=['consOrd', 'uniBoth']),
    's6/meet-sure/$': dict(extra=['meetEnd']),
    's6/need-to-ordered/$': dict(model='needToOrd'),
    's6/msg-need-ord/$': dict(model='msgOrd', extra=['msgOne', 'msgNone', 'msgCap', 'consOrd']),
    's6/msg-need-ord-fix-aware/$': dict(model='msgFix', extra=['fixEnd', 'consOrd']),
    's6/comp/$/need-has-none/$': dict(),
    's6/comp/$/uses-up/$': dict(),
    's6/comp/$/proxy/$': dict(door=True, recursive=False, inline=['re'], rename={'r': 'src'}, call='proxy src o', extra=['l2_cond_fold'],
                              hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)']),
    's6/comp/$/need-ord-alloc-regs/$': dict(door=True, inline=['re'], keeps=True),
    's6/comp/$/insert-hop/$': dict(door=True, recursive=False, extra=['Tag.hop', 'Termin.toNoun', 'Jmp.toNoun'], hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)']),
    # KIND (c), A LOOP THE MODEL WRITES WITH FUEL: the trap of `+inter2-collapse` (`|-  =/  new  (inter2-fix-round
    # fix less)  ?:  =(new fix)  new  $(fix new)`) against `fixLoop less k fix`, where that returns.  A trap
    # outside the door.  Its callee `+inter2-fix-round` (a trap through `+turn` and a `+roll`) has no link yet.
    's6/inter2-collapse/$/^0/$': dict(
        model='fixLoop', call='fixLoop less k fix', binders='(less : Cape) (k : Nat) (fix : I2)',
        trap=dict(of='s6/inter2-collapse/$', res='need-inter2', vars=[('less', 'cape'), ('fix', 'need-inter2')],
                  subj='C {fol} (C {fix} (C {row:s6/inter2-collapse/$} (C (C intr {less}) {ctx})))'),
        assume=['(h_fix_round : ∀ (prev : I2) (less : Cape) (gul : Noun) (tr : Trace), '
                'minkR lib gul tr (C {row:s6/inter2-fix-round/$} (C (C prev.toNoun less.toNoun) ctx)) {row:s6/inter2-fix-round/$} '
                '= some (Tone.zero (fixRound less prev NeedOrd.none).toNoun))']),
    's6/comp/$/sure-require-look/$': dict(
        door=True, recursive=False, open='rw [sureRequireLook_eq]',
        roll=dict(gate='s6/comp/$/sure-require-look/$/^0/$', item='axe', acc=['ned', 'lop']),
        assume=['(h_looks : ∀ (c : Noun), slot? 7 pay = some c → ∀ (lok : S) (gul : Noun) (tr : Trace), '
                'minkR lib gul tr (C {row:s6/looks/$} (C (HoonSet.toNoun lok) c)) {row:s6/looks/$} = some (Tone.zero (listNoun A (looks lok))))'],
        hyps=['(hl2 : slot? 262143 pay = some Pill.layer2)', '(hl1 : slot? 524287 pay = some Pill.layer1)']),
}
IMPORTS = ['lemmas.Link.L2Base', 'lemmas.Link.Molds', 'lemmas.Link.MoldsGen', 'lemmas.Link.StdLib', 'lemmas.Link.Lib.All', 'lemmas.Link.ModelAux',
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
    'Pill.by.got.battery': dict(rw='gotBy_l2 lib _ _ _ _ _ _ (by assumption)'),
    'Pill.by.put.battery': dict(simp='putBy_l2'),
    'Pill.weld.battery': dict(simp='weld_l2'),
    # a gate passed as a value: `turn_l2` asks for the gate's link; a small gate is run as Nock, `F` read off it
    'Pill.turn.battery': dict(rw='turn_l2 lib _ _ _ _ _ _ _ _ (by intro x _; (try simp only [nock_exec]); exact rfl)'),
    # `+roll` over a gate of the arm itself: the `rw` is built from the SPEC key `roll` of the caller
    'Pill.roll.battery': dict(roll=True),
}

# THE LIBRARY LINKS OF TRACK LIB (lemmas/Link/Lib/*.lean): one line each of lemmas/Link/Lib/registry.txt
REG = os.path.join(FORM, 'lemmas', 'Link', 'Lib', 'registry.txt')
if os.path.exists(REG):
    for _line in open(REG, encoding='utf8'):
        if _line.startswith('#') or '|' not in _line: continue
        _arm, _bat, _how, _text = [x.strip() for x in _line.split('|', 3)]
        if _how not in ('simp', 'rw'): sys.exit('registry.txt: simp or rw expected: ' + _line)
        STDLEM[_bat] = {_how: _text, 'reg': True}
        if _arm != '-': STDARMS.append(_arm)


def camel(s):
    p = s.split('-')
    return p[0] + ''.join(x.capitalize() for x in p[1:])


SAMPLE_TREE = {}      # the tree of a nested sample, by the arm's short name (filled by hoon_header)


def hoon_header(arm):
    """([(name, mold)], result mold) of the gate `++  arm`"""
    L = open(HOON, encoding='utf8').read().split('\n')
    for i, l in enumerate(L):
        if re.match(r'\s*\+\+  ' + re.escape(arm) + r'(\s|$)', l):
            for j in range(i, i + 6):
                m = re.match(r'\s*(?:\+\+  \S+\s+)?\|=\s+(.*)$', L[j]) or re.search(r'\|=\(([^ ]+) ', L[j])
                if m:
                    sam = m.group(1).strip()
                    res = None
                    for k in range(j, j + 3):
                        r = re.search(r'\^-\s+\[(.*) _gen\]', L[k])
                        if r:
                            res = ('gen', r.group(1)); break
                        r = re.search(r'\^[-+]\s+(\([^)]*\)|\[[^\]]*\]|\S+)', L[k]) or re.search(r'`([a-z?@-]+)`', L[k])
                        if r:
                            res = r.group(1); break
                    if sam.startswith('[') and '[' in sam[1:-1]:
                        # a nested sample (`[[at=@ pre=@] x=@]`): the faces in order, and the tree for the noun
                        toks = re.findall(r'\[|\]|[a-z0-9-]*=(?:\([^)]*\)|[^\s\[\]]+)', sam)
                        pos = [0]
                        def tree():
                            t = toks[pos[0]]; pos[0] += 1
                            if t != '[': return tuple(t.split('=', 1))
                            kids = []
                            while toks[pos[0]] != ']': kids.append(tree())
                            pos[0] += 1
                            return kids
                        tr = tree()
                        flat = lambda t: [t] if isinstance(t, tuple) else [x for k in t for x in flat(k)]
                        args = flat(tr)
                        SAMPLE_TREE[arm] = tr
                    elif sam.startswith('['):
                        args = [tuple(x.split('=', 1)) for x in re.findall(r'[a-z0-9-]*=(?:\([^)]*\)|\S+)', sam[1:-1])]
                    else:
                        args = [tuple(sam.split('=', 1))]
                    args = [(a or mo, mo) for a, mo in args]      # `=blob` is `blob=blob`
                    return args, res
    sys.exit('no gate header for ' + arm)


def called_rows(links, root):
    """the rows that the nomm `root` of Links.lean calls directly, the rows with no arm name followed"""
    body = dict(re.findall(r'noncomputable def (\S+) : Nomm := (.*)', links))
    seen = set(); rows = set(); todo = [root]
    while todo:
        x = todo.pop()
        if x in seen or x not in body: continue
        seen.add(x)
        for n in re.findall(r'\bn\d+\b', body[x]):
            todo.append(n)
        for r in re.findall(r'bellAt st tab (\d+)', body[x]):
            if int(r) not in rows:
                rows.add(int(r)); todo.append('«row%s/».nomm' % r)
    return rows


def parse_subj(tmpl):
    """the template of a subject, `C a (C b c)`, as nested tuples ('C', a, b) with the leaves as strings"""
    toks = re.findall(r'\(|\)|[^\s()]+', tmpl)
    pos = [0]
    def atom():
        t = toks[pos[0]]; pos[0] += 1
        if t == '(':
            e = expr()
            if toks[pos[0]] != ')': sys.exit('subject template: ) expected in ' + tmpl)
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
    table = sys.argv[1]; arms = sys.argv[2:]
    links = open(os.path.join(FORM, 'lemmas', 'Link', 'Gen', table, 'Links.lean'), encoding='utf8').read()
    out = ['import lemmas.Link.Gen.%s.Links' % table] + ['import ' + m for m in IMPORTS]
    out += ['', '/-', 'Generated by tools/linkgen/l2gen.py (track PIL) from the gate headers of the Hoon and the layer one of',
            'gen.py; do not edit.  Arms: %s.' % ' '.join(arms), '-/', '', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', 'set_option Elab.async false', '',
            'namespace Formalization', 'namespace Link', 'namespace Gen.%s' % table, '',
            'open Nock SkaModel SkaModel.Comp Compiler', '', 'variable {S : Type} [HoonSet S]', '']
    thms = []
    assumed = []   # the arms whose theorem takes the link of a callee as a hypothesis
    done = []      # the arms of this file that have their layer two: (fact name, tactic lines, simp lemmas)
    # the bells with no arm name (the body of a `~+`, a trap): their layer one, on the formula's name
    rows = [int(x) for x in re.findall(r'theorem «row(\d+)/»\.run ', links)]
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
    for fj, body in re.findall(r'^def fol(\d+) : Noun := (.*)$', links, re.M):
        if not re.fullmatch(r'[A-Za-z_.0-9]+', body.strip()) or fj in armrows:
            out += ['theorem fol%s_fold : %s = fol%s := rfl' % (fj, body.strip(), fj)]
            folds.append('fol%s_fold' % fj)
    out += ['']
    rowsimp = ', '.join('row%d_run' % r for r in rows)
    rownomm = ['«row%d/».nomm' % r for r in rows]
    for arm in arms:
        sp = SPEC.get(arm, {})
        q = '«%s»' % arm
        name = arm[:-2] if arm.endswith('/$') else arm
        short = name.split('/')[-1]
        m = re.search(r'theorem %s\.at : tab\.get (\d+) = ' % re.escape(q), links)
        if not m: sys.exit('no row of ' + arm)
        j = int(m.group(1))
        if 'def fol%d ' % j not in links:
            out += ['/-- The Nock of `%s`. -/' % arm, 'def fol%d : Noun := st.env %s.row.f' % (j, q), '']
        trap = sp.get('trap')
        if trap:
            # a trap or an inner gate: no gate header; its variables and their molds are those of SPEC
            short = trap['of'][:-2].split('/')[-1] + '-' + trap.get('name', 'trap')
            args, res = list(trap['vars']), ('gen', trap['res'])
            tsub = parse_subj(trap['subj'])
            dpath = subj_path(tsub, ('{door}', '{door0}', '{ctx}'))
            stale = '{door0}' in subj_leaves(tsub)
            if dpath is None: sys.exit('the subject template of %s names neither the door nor the context' % arm)
        else:
            args, res = hoon_header(short)
            # a face that is a Lean keyword (`at`), or that the model names otherwise
            args = [(sp.get('rename', {}).get(a, a), mo) for a, mo in args]
        model = sp.get('model', camel(short))
        tys = [MOLDS[mo] for (_, mo) in args]
        rty = MOLDS[res[1]] if isinstance(res, tuple) else MOLDS[res]
        door = sp.get('door')
        binders = ' '.join('(%s : %s)' % (a, t[0]) for (a, _), t in zip(args, tys))
        ctx = DOOR_CTX if door else 'ctx'
        sample = sample_noun([t[1].format(a) for (a, _), t in zip(args, tys)])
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
        if door: call += ' g'
        simps = []
        for t in tys + [rty]:
            for s in t[2]:
                if s not in simps: simps.append(s)
        # the callees with a standing link (lemmas/Link/StdLib.lean): their formula is read by its name
        stdsimp = []; stdrw = []; stdl2rw = []
        for cj, cbody in re.findall(r'^def fol(\d+) : Noun := (.*)$', links, re.M):
            sd = STDLEM.get(cbody.strip())
            if sd and int(cj) in called_rows(links, '%s.nomm' % q):
                stdsimp += ['fol%s' % cj] + ([sd['simp']] if 'simp' in sd else [])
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
        simps = ['%s.nomm' % q] + rownomm + folds + simps + sp.get('extra', []) + stdsimp + (DOOR_SIMPS if door else [])
        sl = ', '.join(simps)
        t = short.replace('-', '_')
        out += ['/-- What the bell of `%s` knows of the context of its gate. -/' % arm,
                'abbrev %s_ctxK : K := K.slotP st [%s] %s.row.k' % (t, ', '.join(('true' if b else 'false') for b in dpath) if trap else 'true, true', q), '',
                'theorem %s_fol : st.env %s.row.f = fol%d := by kernel_rfl' % (t, q, j), '',
                'theorem %s_run (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : den st %s.row.k x) :' % (t, q),
                '    minkR lib gul t x fol%d = nommG lib gul t x %s.nomm := %s_fol ▸ %s.run lib gul t hx' % (j, q, t, q), '']
        if door:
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
        if sp.get('assume'):
            sp = dict(sp, hyps=sp.get('hyps', []) + [rowfol(x) for x in sp['assume']])
            assumed.append(arm)
        thm = '«%s».l2' % name
        thms.append(thm)
        Gty = 'Gen (TreapMap Hoon.mugF)'
        if trap:
            rec = trap.get('rec', True)
            # the mode of `gen` through the model, for `l2_drops` at the `gen` a call returned
            if sp.get('keeps'):
                out += ['instance «%s».keeps %s : KeepsDrop (%s : CM (TreapMap Hoon.mugF) _) := by' % (name, binders, call0),
                        '  fun_induction %s <;> keeps_drop' % call0 if rec else '  unfold %s; keeps_drop' % model, '']
            xs = ['x_' + a for a, _ in args]
            vnames = [a for a, _ in args]
            special = {'{fol}': 'fol%d' % j, '{door}': ctx, '{door0}': '(C bat (C (genNoun g0 fr) pay))', '{gen}': '(genNoun g fr)',
                       '{gen1}': '(genNoun g1 fr)', '{ctx}': 'ctx'}
            if '{gen1}' in subj_leaves(tsub):
                sp = dict(sp, hyps=sp.get('hyps', []) + ['(hg1 : g1.drop = false)'])
            def leaf(x):
                if x in special: return special[x]
                if x.startswith('{row:'): return 'fol%d' % row_of(links, x[5:-1])
                if x.startswith('{'):
                    if x[1:-1] not in vnames: sys.exit('subject template: %s is no variable of %s' % (x, arm))
                    return 'x_' + x[1:-1]
                return x
            nouns = []
            for x in subj_leaves(tsub):
                if not x.startswith('{') and x not in nouns: nouns.append(x)
            subj = subj_text(tsub, leaf)
            dctx0 = special['{door0}'] if stale else ctx
            if not door:
                # A TRAP OUTSIDE THE DOOR (a pure arm's loop; the model may be a loop with fuel): no state
                out += ['l2_timed "%s" in' % arm,
                        '/-- **Layer two of the trap `%s` of `+%s`** (generated), in the call form: on its subject with the variables'
                        % (trap.get('name', 'trap'), trap['of'][:-2].split('/')[-1]),
                        '`%s` any nouns that are their encodings, where the model `%s` returns, the Nock of the pill returns its value. -/' % (' '.join(vnames), model),
                        'theorem %s (lib : Lib) {ctx%s : Noun} %s%s :' % (thm, ''.join(' ' + n for n in nouns), binders, ''.join(' ' + h for h in sp.get('hyps', []))),
                        '    ∀ (rs : %s) (%s : Noun),' % (rty[0], ' '.join(xs)),
                        '      den st %s_ctxK ctx → %s = some rs →' % (t, call),
                        '      %s →' % ' → '.join('%s = %s' % (x, ty[1].format(a)) for x, (a, _), ty in zip(xs, args, tys)),
                        '      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (%s) fol%d' % (subj, j),
                        '        = some (Tone.zero %s) := by' % rty[1].format('rs')]
            else:
              out += ['l2_timed "%s" in' % arm,
                    '/-- **Layer two of the %s `%s` of `+%s`** (generated), in the call form: on its subject with the variables `%s`'
                    % ('trap' if rec else 'gate', trap.get('name', 'trap'), trap['of'][:-2].split('/')[-1], ' '.join(vnames)),
                    'any nouns that are their encodings, the Nock of the pill is `%s`. -/' % model,
                    'theorem %s (lib : Lib) {bat pay fr %s : Noun}%s %s%s :' % (thm, ' '.join(nouns), ''.join(' {%s : %s}' % (v, Gty) for v in ('g0', 'g1') if '{%s}' % ('door0' if v == 'g0' else 'gen1') in subj_leaves(tsub)), binders, ''.join(' ' + h for h in sp.get('hyps', []))),
                    '    ∀ (g : %s) (rs : (%s) × %s) (%s : Noun),' % (Gty, rty[0], Gty, ' '.join(xs)),
                    '      den st %s_ctxK %s → g.drop = false → %s = some rs →' % (t, dctx0, call),
                    '      %s →' % ' → '.join('%s = %s' % (x, ty[1].format(a)) for x, (a, _), ty in zip(xs, args, tys)),
                    '      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (%s) fol%d' % (subj, j),
                    '        = some (Tone.zero (C %s (genNoun rs.2 fr))) := by' % rty[1].format('rs.1')]
        else:
            out += ['l2_timed "%s" in' % arm,
                    '/-- **Layer two of `+%s`** (generated): on the gate with the sample `[%s]`, the Nock of the pill is `%s`. -/'
                    % (short, ' '.join(a for a, _ in args), model),
                    'theorem %s (lib : Lib) %s (hctx : den st %s_ctxK %s) %s%s :' % (thm, DOOR_BINDERS if door else '{ctx : Noun}', t, ctx, binders, ''.join(' ' + h for h in (DOOR_HYPS if door else []) + sp.get('hyps', []))),
                    '    ' + concl + ' := by']
        # the facts about the callees: tactic lines; in a trap they stand after the induction (they read `hctx`)
        pre = list(sp.get('pre', []))
        facts = []
        for cj, cn in re.findall(r'/-- the formula of row (\d+): (\S+) -/', links):
            if cn in STDLIB and int(cj) in called_rows(links, '%s.nomm' % q):
                pre += [l.format(j=cj) for l in STDLIB[cn]]
                facts.append(STDFACT[cn].format(j=cj))
        decsimps = []; rwfacts = []
        callees = called_rows(links, '%s.nomm' % q)
        for (cj, hn, lines_, ds, nargs) in done:
            if cj not in callees: continue
            if ds == 'typed': lines_ = lines_[1 if door else 0]
            pre += lines_
            if ds == 'typed':
                pass        # used as a hypothesis (the `*` of every simp); named in a simp set it would rewrite itself away
            elif ds == 'door':
                # a callee of the door: by `rw`, the callee's `gen` is not dropping, its model returned (a hypothesis)
                stdrw.append(nargs)
            else:
                rwfacts.append((hn, nargs))
                decsimps += [x for x in ds if x not in decsimps]
        if trap:
            hx = ['hx_' + a for a, _ in args]
            if not door:
                # the model's hypothesis in each case of the induction: no value (the fuel is out: no goal), a
                # value (it is `rs`), or the next round (the induction hypothesis: `l2_rec`)
                out += ['  fun_induction %s <;> intro rs %s hctx he %s gul tr <;> subst %s' % (call0, ' '.join(xs), ' '.join(hx), ' '.join(hx)),
                        '  all_goals (try (simp only [Option.some.injEq, reduceCtorEq] at he))',
                        '  all_goals (try subst he)']
            elif rec:
                out += ['  fun_induction %s <;> intro g rs %s hctx hrun he %s gul tr <;> subst %s' % (call0, ' '.join(xs), ' '.join(hx), ' '.join(hx))]
            else:
                out += ['  intro g rs %s hctx hrun he %s gul tr; subst %s; unfold %s at he' % (' '.join(xs), ' '.join(hx), ' '.join(hx), model)]
            if pre:
                out += ['  all_goals ('] + ['    ' + l for l in pre[:-1]] + ['    ' + pre[-1] + ')']
        else:
            out += ['  ' + l for l in pre]
        if trap:
            pass
        elif sp.get('opaque'):
            out += ['  intros']
        elif sp.get('open'):
            out += ['  %s; intros' % sp['open']]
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
                out += ['  unfold %s; intro r he gul tr' % model]
            else:
                out += ['  unfold %s; intros' % model + ('; cases %s' % sp['cases'] if 'cases' in sp else '')]
        if door:
            # `gen` by its fields, the mode a constant: no `g.drop` is left to rewrite
            out += ['  all_goals (obtain ⟨g_re, g_bo, g_id, g_drop, g_blocks, g_tags, g_cond⟩ := g; dsimp only at hrun; subst hrun)',
                    '  all_goals (try (simp only [%s] at *))' % ', '.join(sp.get('inline', []) + CM_SIMPS),
                    '  all_goals (try l2_hyps)',
                    # a callee after another gets the `gen` the first returned: its mode, by the first's model
                    '  all_goals (try l2_drops)']
        if decsimps:
            simps = simps + [x for x in decsimps if x not in ('OrdIs', 'LayIs')]
            sl = ', '.join(simps)
        fl = ', '.join(facts + ['*'])
        ex = ', '.join(simps[1 + len(rownomm) + len(folds):] + (sp.get('inline', []) + CM_SIMPS if door else []))     # the encoders and what the arm adds: for the hypotheses
        if sp.get('partial') and not sp.get('recursive', True):
            # the model's hypothesis is opened by these (a bind of two callees, a map over the second)
            ex = ', '.join(x for x in ['Option.bind_eq_some_iff', 'Option.map_eq_some_iff', ex] if x)
        steps = (['  all_goals (try (simp only [Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at *))',
                  '  all_goals (try contradiction)',
                  '  all_goals (try (obtain ⟨_, _, _⟩ := ‹Exists _›))',
                  '  all_goals (try l2_ih)',
                  '  all_goals (try subst_vars)'] if sp.get('partial') and sp.get('recursive', True) else []) + [
                '  all_goals (try l2_norm [%s])' % ex if not (sp.get('partial') or door or trap) else None,
                '  all_goals (try rw [%s_run lib _ _ (by den_fit)])' % t,
                '  all_goals (try l2_simp [%s])' % sl,

                '  all_goals (try (repeat\' split) <;> simp_all [%s])' % ', '.join(x for x in simps[1 + len(rownomm) + len(folds):]),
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
                alts.append('(l2_rec (first | assumption | den_door | rfl | (simp [%s]; done)%s))' % (
                    ', '.join(encs_ + ['genNoun_fold', 'blob_fold']), ' | (%s)' % sp['disch'] if sp.get('disch') else ''))
            if sp.get('assume') and not trap:
                # a callee that rides as a hypothesis, where its model returned: by `rw`, the side goals in order
                alts.append('(l2_rec (first | assumption | (simp [nock_exec, *]; done)%s))' % (' | (%s)' % sp['disch'] if sp.get('disch') else ''))
            if sp.get('roll'):
                # THE ROLL OF A GATE OF THE ARM: `roll_l2` with the gate's theorem; the accumulator is value and `gen`
                ro = sp['roll']; gsp = SPEC[ro['gate']]; gname = ro['gate'][:-2]
                gargs = gsp['trap']['vars']
                proj = {ro['item']: 'p'}
                acc = ro['acc']
                for k, a in enumerate(acc):
                    proj[a] = 's.1' + ''.join(['.2'] * k) + ('.1' if k < len(acc) - 1 else '')
                gcall = re.sub(r'\b(%s)\b' % '|'.join(re.escape(a) for a in proj), lambda m: proj[m.group(1)], gsp['call'])
                gres = MOLDS[gsp['trap']['res']]
                gmold = dict(gargs)
                Gty_ = 'Gen (TreapMap Hoon.mugF)'
                ghy = [re.match(r'\((\w+)', h).group(1) for h in gsp.get('hyps', [])]
                alts.append('(rw [roll_l2 lib (pn := fun p => %s) (toN := fun s : (%s) × %s => C %s (genNoun s.2 fr)) (gf := fun p s => (%s) s.2) (I := fun s => s.2.drop = false) '
                            '(by assumption) (by first | rfl | (simp [listNoun]; done)) (by first | rfl | (simp [%s]; done)) (by first | rfl | assumption) '
                            '(fun p s s\' hi h => (drop_of (m := %s) h).trans hi) '
                            '(fun p _ s s\' hi h gul tr => «%s».l2 lib %s %s s.2 s\' %s (by den_door) hi h %s gul tr)])' % (
                                MOLDS[gmold[ro['item']]][1].format('p'), gres[0], Gty_, gres[1].format('s.1'), gcall,
                                ', '.join(gres[2]), gcall, gname, ' '.join('(%s)' % proj[a] for a, _ in gargs), ' '.join(ghy),
                                ' '.join('_' for _ in gargs), ' '.join('rfl' for _ in gargs)))
            for hn, nargs in rwfacts:
                alts.append('(rw [%s %s %s])' % (hn, ' '.join(['_'] * nargs), ' '.join(['(by %s)' % dd] * nargs)))
            alts.append('(l2_peek <;> (try l2_norm [%s]) <;> try l2_simp [%s])' % (ex, sl))
            # a read of the context that the bell knows to be there and no hypothesis names
            alts.append('l2_ctx')
            # the Hoon recurses where the model does not (`$(a b, b a)`): layer one again
            if sp.get('again'): alts.append('(rw [%s_run lib _ _ (by den_fit)])' % t)
            # a test decided: in a gate whose model is not opened by cases, the model's own tests are settled with it
            if sp.get('partial') and not sp.get('recursive', True):
                alts.append('((l2_split_sym at he) <;> (try l2_norm [%s]))' % ex)
            else:
                alts.append('(l2_split_sym at he)' if trap and not trap.get('rec', True) else 'l2_split_if')
            steps[i:i] = ['  l2_rounds %d (any_goals (first | %s))' % (sp.get('rounds', 40), ' | '.join(alts))]
        out += [x for x in steps if x is not None]
        # the fact of this arm for the callers after it in the file: on nouns that are encodings
        if trap:
            # the theorem is its own call form; the model's hypothesis stands before the equations of the nouns
            encs = []
            for ty in tys:
                encs += [x for x in ty[2] if x not in encs]
            hy = sp.get('hyps', [])
            if not door: continue       # a trap outside the door: its gate is not generated yet (no caller's form)
            use = '%s lib %s %s _ _ %s (by den_door) (by first | rfl | assumption) (by assumption) %s' % (
                thm, ' '.join('_' for _ in args), ' '.join('(by first | assumption | (simp [nock_exec, *]; done)%s)' % (' | (%s)' % sp['disch'] if sp.get('disch') else '') for _ in hy),
                ' '.join('_' for _ in args), ' '.join('(by first | rfl | (simp [%s]; done))' % ', '.join(encs + ['genNoun_fold', 'blob_fold']) for _ in args))
            done.append((j, thm, [], 'door', use))
        elif door:
            # THE CALL FORM, for the callers after it in the file: the sample is any noun equal to the encoding (a
            # caller's script may have opened the encoder), the arguments are read off the model's hypothesis.
            # A caller uses it by `rw`, with no local copy (a `simp .. at *` would rewrite a local copy).
            an = [a for a, _ in args]
            cthm = '«%s».call' % name
            ib = re.sub(r'\(([^()]*)\)', r'{\1}', binders)
            hy = sp.get('hyps', [])
            hn_ = [re.match(r'\((\w+)', h).group(1) for h in hy]
            out += ['theorem %s (lib : Lib) {bat pay fr : Noun} {g : Gen (TreapMap Hoon.mugF)} %s {r : (%s) × Gen (TreapMap Hoon.mugF)} {x : Noun}' % (cthm, ib, rlean),
                    '    (hctx : den st %s_ctxK %s) (hrun : g.drop = false)%s' % (t, ctx, ''.join(' ' + h for h in hy)),
                    '    (he : %s = some r) (hx : x = %s) (gul : Noun) (tr : Trace) :' % (call, sample),
                    '    minkR lib gul tr (C fol%d (C x %s)) fol%d = some (Tone.zero (%s)) := by' % (j, ctx, j, renc),
                    '  subst hx; exact %s lib g hctx %s hrun %s r he gul tr' % (thm, ' '.join(an), ' '.join(hn_)), '']
            encs = []
            for ty in tys:
                encs += [x for x in ty[2] if x not in encs]
            use = '%s lib (by den_door) (by first | rfl | assumption) %s (by assumption) (by first | rfl | (simp [%s]; done))' % (
                cthm, ' '.join('(by first | assumption | (simp [nock_exec, *]; done))' for _ in hy), ', '.join(encs + ['genNoun_fold', 'blob_fold']))
            done.append((j, cthm, [], 'door', use))
            if sp.get('keeps'):
                # the arm keeps the mode of `gen` (for a caller that calls another arm after it)
                out += ['instance «%s».keeps %s : KeepsDrop (%s : CM (TreapMap Hoon.mugF) _) := by' % (name, binders, call0),
                        '  unfold %s; keeps_drop' % model, '']
        elif not sp.get('partial') and ('binders' in sp or not all(mo in DECS for (_, mo) in args)):
            # a pure arm called with encodings of typed values (a part of the caller's own argument): the fact as it
            # is, on the caller's context: its own (a pure caller), or the door with any `gen` that is not dropping
            hn = 'h_' + t
            an = [a for a, _ in args]
            if 'binders' in sp:
                an = [x for grp in re.findall(r'\(([^:()]*):', sp['binders']) for x in grp.split()]
            others = ['(by first | assumption | (simp [nock_exec, *]; done))' for _ in sp.get('hyps', [])]
            norm = ['(try simp only [%s] at %s)' % (', '.join(sp['extra']), hn)] if sp.get('extra') else []
            fl_ = ['have %s : ∀ %s (gul : Noun) (tr : Trace), minkR lib gul tr (C fol%d (C %s ctx)) fol%d' % (hn, binders, j, sample, j),
                   '        = some (Tone.zero %s) :=' % rty[1].format('(' + call + ')'),
                   '    fun %s gul tr => %s lib (ctx := ctx) (by den_fit) %s %s gul tr' % (' '.join(an), thm, ' '.join(an), ' '.join(others))] + norm
            dctx = "(C bat (C (genNoun g' fr) pay))"
            fd_ = ['have %s : ∀ (g\' : Gen (TreapMap Hoon.mugF)) %s, g\'.drop = false → ∀ (gul : Noun) (tr : Trace),' % (hn, binders),
                   '      minkR lib gul tr (C fol%d (C %s %s)) fol%d = some (Tone.zero %s) :=' % (j, sample, dctx, j, rty[1].format('(' + call + ')')),
                   '    fun g\' %s hd gul tr => %s lib (ctx := %s) (by den_door) %s %s gul tr' % (' '.join(an), thm, dctx, ' '.join(an), ' '.join(others))] + norm
            done.append((j, hn, (fl_, fd_), 'typed', len(args)))
        elif all(mo in DECS for (_, mo) in args) and not sp.get('partial') and not sp.get('hyps'):
            xs = ['x%d' % k for k in range(len(args))]
            ds = [DECS[mo] for (_, mo) in args]
            hn = 'h_' + t
            dsam = sample_noun(xs)
            fl_ = ['have %s : ∀ (%s : Noun), %s → ∀ (gul : Noun) (tr : Trace),' % (hn, ' '.join(xs), ' → '.join('%s %s' % (d[1], x) for d, x in zip(ds, xs))),
                   '      minkR lib gul tr (C fol%d (C %s ctx)) fol%d = some (Tone.zero %s) := by' % (j, dsam, j, rty[1].format('(%s %s)' % (model, ' '.join('(%s %s)' % (d[0], x) for d, x in zip(ds, xs))))),
                   '    intro %s %s gul tr' % (' '.join(xs), ' '.join('h%d' % k for k in range(len(args)))),
                   '    have h := %s lib (ctx := ctx) (by den_fit) %s gul tr' % (thm, ' '.join('(%s %s)' % (d[0], x) for d, x in zip(ds, xs))),
                   '    rw [%s] at h' % ', '.join('show %s = %s from h%d' % (tys[k][1].format('(%s %s)' % (ds[k][0], xs[k])), xs[k], k) for k in range(len(args))),
                   '    exact h']
            alld = []
            for d in ds:
                alld += [x for x in d[2] if x not in alld]
            done.append((j, hn, fl_, alld, len(args)))
    out += ['#print axioms %s' % t for t in thms]
    # one aggregate with a short name: a tool that reads the build log by lines sees ONE line for the file (the
    # list of a long name is wrapped by Lean)
    out += ['', '/-- Every layer two of this file, used: its axioms are the axioms of all of them. -/',
            'theorem l2_axioms : True := by'] + ['  have := @%s' % t for t in thms] + ['  trivial', '', '#print axioms l2_axioms']
    if assumed:
        out += ['', '-- ASSUMED: a callee with no link yet is a hypothesis of: ' + ' '.join(assumed)]
    out += ['', 'end Gen.%s' % table, 'end Link', 'end Formalization', '']
    p = os.path.join(FORM, 'lemmas', 'Link', 'Gen', table, 'L2.lean')
    open(p, 'w', encoding='utf8').write('\n'.join(out))
    print('%s: %d lines, %d arms' % (p, len(out), len(arms)))


if __name__ == '__main__':
    main()

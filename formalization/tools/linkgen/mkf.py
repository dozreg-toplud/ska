#!/usr/bin/env python3
# mkf.py (track PG, run seven; from formalization/, python3 -I):  THE FAMILY WRITER of the direct call of `%2` AT `mono` `&`
# (Hoon 3982 to 4106 at `mono` `&`), goals `%done` and `%pick` (goal `%next` is CAS B 2's, tools/linkgen/spec-casb.txt).
#
#   python3 -I tools/linkgen/mkf.py OUT [block] [only=TAG].. [rounds=N] [join [next]]
#
# With `block` the leaves replace the block between the lines `# BEGIN mkf.py` and `# END mkf.py` of OUT (appended where
# there is none): the generated block of tools/linkgen/spec-pg.txt.  Without it OUT is written whole (a scratch spec).
# With `join` the script entry `..$@Mn2d` is written behind the leaves: the whole case `%2` at a bell at `mono` `&`, by
# cases over THE LIST: the kind of the goal, at `%next` the drop test (where it holds: track RUM's `..$@Mn2p`), the kind
# of the key, at `~` the ring.  `next`: the four leaves of `%next` are there (track CAS B's `..$@Mn2dN..`); without it
# that branch is left open by `sorry` (A SCRATCH PROBE of the other two goals, refused with `block`).  `have=TAG,TAG..`:
# only these leaves are called, the others are left open by `sorry` (a scratch probe too).
# Writes the leaves `..$@Mn2d<goal><key>[ring]` of ONE LIST (CAS A 2's list of the `|` side, S/cas/a/mkn2.py): goal 'D'
# (`%done`), 'P' (`%pick`); key 'n' (`~`), 'a' (an atom), 'c' (a cell); ring 0 / 1 only at key 'n' (absent / present: at a
# key the ring stays a symbol, the call ops do not read it).
# A leaf is stated on `callDMSk` (lemmas/Link/RunSMCall.lean): under the read of the callee's need (`readM`, the piece of
# the leaf `hcn`) at keys `~` and atom, at the need `this` with no read at a cell key.  No leaf pins the need read, the
# soft test or `(safe-fol-fol q)`: the loop splits them inside the theorem.  The test `sof` (Hoon 4018, computed before
# `mono` is read and never used at `&`) is CUT to one variable (`l2_cutAt`, lemmas/Link/GrowSfPg.lean): its five ways run
# in a side goal that has no tie to the model.
import re, sys
import os
T = 's6/comp/$/run/$/^0/$'
SUP = 'lemmas.Link.GrowSfPg'        # the support file of the cut
# the leaf `hcn` (the link of `+callee-need` in the growing form): the trap's of tools/linkgen/spec.txt with the set `BS` of
# the bells of the nomm in front (track RUM's trap at `&`: `hin : ∀ bi ∈ infoB nomm, BS bi`)
src = open('tools/linkgen/spec.txt', encoding='utf-8').read(3_000_000)
m = re.search(r'^    assume=\["(\(hcn : .*\))"\],$', src, re.M)
if not m: sys.exit('no leaf hcn in the trap entry of spec.txt')
HCN = m.group(1)
if HCN.count('(nd : NeedOrd), g1.drop = false') != 1: sys.exit('the leaf hcn of spec.txt has another shape')
HCN = HCN.replace('(nd : NeedOrd), g1.drop = false', '(nd : NeedOrd), BS b → g1.drop = false')
# THE LIST OF LEAVES is CAS A 2's (the `|` side): its two lines `def tag` and `def leaves` are run from its writer, so
# no leaf can be at one flag and not at the other.  (Until tools/linkgen/mkn2.py is in the common head: the scratch copy.)
MKN2 = [f for f in ('tools/linkgen/mkn2.py', '/home/kirill/work/ska-scratch/formalization-keep/scratch-2026-12-10/track-rn1/cas/a/mkn2.py') if os.path.exists(f)]
if not MKN2: sys.exit('no mkn2.py (the list of leaves)')
ns = {}
for l in open(MKN2[0], encoding='utf-8').read(400_000).split('\n'):
    if l.startswith('def tag(g, k, r): return ') or l.startswith('def leaves(gs): return '): exec(l, ns)
if 'tag' not in ns or 'leaves' not in ns: sys.exit('mkn2.py: no `def tag` / `def leaves` line')
SK = 'Formalization.SkaModel.Total'
FL = 'Formalization.Link'
def RUN(e, x, snd='snd'): return '(%s.runSM (env %s) %s sup %s)' % (SK, e, snd, x)
BINDERS = """               binders=['(env : ε → CallEnv)', '(e0 : ε)', '(W : RunLawsM Le P E env e0)', '(snd : Nomm → NeedOrd → Bool)',
                        '(cod : CodeTab)', '(callm : FinMap Bell Noun)',
                        '(h_code : slot? 52 pay = some (codeTabNoun cod))', '(hcall : slot? 6846 pay = some (FinMap.toNoun (fun x => x) callm))',
                        '(hpure : (env e0).pure = fun b => (cod.pure b).getD false)', '(hcod : (env e0).cod = cod.pure)',
                        '(hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void)',
                        '(hring : (env e0).ring = fun b => Ana.Treap.get callm b)',
                        '(hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v)',
                        '(hsnd_eq : snd = sndOf cod.nomm)',
                        '(hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 nomm)',
                        '(hsup : ∀ s, sup = some s → Formalization.SkaModel.Total.SndD cod.nomm 3 s)',
                        '(hmk : ∀ bm ∈ Formalization.Link.meanB nomm, ∃ v, meanKonstC cod bm = some v)',
                        '(BS : Bell → Prop)'],"""
HYPS = "['(hl2 : slot? 262143 pay = some Pill.layer2)', '(hl1 : slot? 524287 pay = some Pill.layer1)', '(hjh : slot? 54 pay = some (A 0))', '(hlib : slot? 255 pay = some Pill.lib)']"
IMP = ['lemmas.Link.Mold.CodeTab', 'lemmas.Link.Mold.EvalFin', 'lemmas.Link.Drv.RunForm', 'lemmas.Total.ShapeRun', 'lemmas.Fin.FinEnvDef',
       'lemmas.Link.GrowSf', 'lemmas.RunS.RunKeepsDrop', 'lemmas.Total.RetRun', 'lemmas.Link.GrowSfM', 'lemmas.Link.GrowSfK', 'lemmas.Link.RunSMCall',
       'lemmas.Link.CacheForm', 'lemmas.Link.Mold.CoerceGate', 'lemmas.Link.GrowSfCasC', 'lemmas.Link.GrowSfCasA2', SUP]
def HS(x): return ("have hsnd_%s : Formalization.SkaModel.Total.SndD cod.nomm 3 %s := hsnd.sub (by intro h; simp_all [Formalization.SkaModel.Total.Axis10]) (by intro b hb; simp_all [Formalization.SkaModel.Total.infoB]); "
                   "have hmk_%s : ∀ b ∈ Formalization.Link.meanB %s, ∃ v, meanKonstC cod b = some v := fun b' hb => hmk b' (by simp [Formalization.Link.meanB, hb]); ") % (x, x, x, x)
# the callee's entry of the code table (the `got` of Hoon 3983 returns: (SOUND-COD) gives code for the callee)
CODE = ("obtain ⟨mb, hmb, hsb⟩ := hsnd.2 b (by simp [Formalization.SkaModel.Total.infoB]); "
        "have hlb : b.less ≠ Sock.void := hless b mb hmb; "
        "obtain ⟨⟨en, ep, et⟩, hgb⟩ : ∃ e, Ana.Treap.get cod b = some e := (by cases hx : Ana.Treap.get cod b with | none => simp [CodeTab.nomm, hx] at hmb | some e => exact ⟨e, rfl⟩); ")
# the facts that the ways of the dead test `sof` return, at the need `nd` (`soundFar_some`, `needSoft_some` at ANY sure need:
# the Nock reads it from the cache behind the read, RUM's `hinted_of_sndD`, CAS A 2's `sndD_made`)
def SOF(nd): return (
    "have hnsF : ∀ sur, ∃ r, needSoft %s sur b.less = some r := (fun sur => Formalization.SkaModel.Total.needSoft_some %s sur b.less hlb); "
    "obtain ⟨sf1, hs1⟩ := Formalization.SkaModel.Total.soundFar_some 3 (made p sup) (Formalization.Link.sndD_made hsnd_p hsup) %s; "
    "have hcp : ∀ b m, cod.nomm b = some m → ∃ v, cod.pure b = some v := (by intro b m h; cases hx : Ana.Treap.get cod b with | none => simp [CodeTab.nomm, hx] at h | some e => exact ⟨e.2.1, by simp [CodeTab.pure, hx]⟩); "
    "obtain ⟨sh1, hh1⟩ := Formalization.Link.hinted_of_sndD hcp hsnd_p; obtain ⟨sh2, hh2⟩ := Formalization.Link.hinted_of_sndD hcp hsnd_q; ") % (nd, nd, nd)
# the read of the callee's need by cases: where it says nothing the model's hypothesis is absurd
NEED = ("rcases hnd : (env e0).need b with _ | bNed <;> simp only [Formalization.Link.readM, hnd, Option.map_some, Option.map_none, bind, StateT.bind, "
        "Option.bind_some, Option.bind_none, reduceCtorEq] at he; ")
USE = ['s6/comp/$/need-ord-alloc-regs/$', 's6/comp/$/flatten-need/$',
       's6/comp/$/run/$/^0/simple-next/$', 's6/comp/$/run/$/^0/simple-next', 's6/comp/$/kerf/$',
       's6/comp/$/emit/$', 's6/comp/$/mono-try-call/$', 's6/comp/$/soft-bond/$', 's8/safe-fol-fol/$', 's6/comp/$/past/$', 's6/comp/$/copy/$']
PRE = ['have hhot : slot? 54 pay = some (FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) := by rw [← hot_empty]; exact hjh', 'clear hjh']
# (`some`: the ring is present, the gate of `biff` runs: no alternative may leave its goal half done)
def BIFF(rin, some=False): return ("((simp only [{row:s15/biff/$}]); l2_rw (biff_l2 lib (fun x => x) NeedOrd.toNoun (Ana.Treap.get (Ana.Treap.empty : FinMap Noun NeedOrd)) "
                       "(" + rin + " : Option Noun)) (first | rfl | assumption | " + ("" if some else "(intro x hx; cases hx) | ") + "(intro x hx gul tr; exact getByN_l2 lib _ _ _ gul tr)))")
CSALT = '(l2_rw («s6/comp/$/callee-sure».l2 lib (c := _)) (first | assumption | den_doorS! | den_fit! | rfl | (simp [nock_exec, *]; done)))'
GALT = '(l2_rw (gotCode_l2 lib) (first | assumption | (simp [nock_exec, *]; done)))'
ALLOC = '(have hw := Formalization.Link.alloc_this (by assumption); subst hw)'      # cell key: `sub-v` is one register (CAS A 2)
TAIL = ['l2_caseOpen', 'l2_dropFix',
        '(l2_openSt; (try l2_dropFix); (try l2_drops); (try l2_dropsS); (try l2_dropFix); (try l2_drops); (try l2_dropsS); (try l2_dropFix))']
EXTRA = ['Blob.toNoun', 'listNoun', 'Pole.toNoun', 'Termin.toNoun', 'Tag.hop', 'Jmp.toNoun', 'jmp0', 'Lazy.ofSure', 'lazyReg', 'Sure.bunt',
         'codeEntNoun_mk', 'jumpOpR', 'callOpR', 'Tag.jmp', 'Tag.jmf', 'Tag.jsp', 'Tag.jsf', 'getByB_l2', 'unitNoun_l2_none', 'unitNoun_l2_some',
         'gutNone_noun', 'bind_hot_empty', 'gutByB_l2', 'getByN_l2', '↓ Formalization.Link.madeRun_intro', 'Formalization.Link.madeRun_eval',
         'Formalization.Link.six_flag_same']
XKEY = {'n': ['Tag.cal', 'Tag.caf', 'Tag.csl', 'Tag.csf', 'Tag.mov'], 'a': ['Tag.cam', 'Tag.csm', 'Tag.mov'],
        'c': ['Tag.csm', 'Tag.mov', 'flattenNeed', 'List.headD']}
# THE CUT of `sof` and the links of its ways behind it (NOT in `use`: they would run before the cut)
D_ = "first | assumption | den_fit! | den_doorS! | rfl | l2_part"
THIS = "(rw [show (C (A 1936287860) (A 0) : Noun) = NeedOrd.toNoun NeedOrd.this from rfl]); "    # cell key: the need `[%this ~]` as the model's noun
def SOFALTS(c): return ["(l2_cutAt {row:s6/comp/$/sound/$})", "l2_cutEnd",
    "(" + (THIS if c else '') + "l2_rw («s6/comp/$/sound@c».l2 lib) (" + D_ + " | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done)))",
    "(l2_rw («s6/need-soft».l2 lib) (" + D_ + " | (exact (hnsF _).choose_spec) | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done)))",
    "(l2_rw («s6/hinted».l2 lib) (" + D_ + " | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, codeEntNoun_mk, nock_exec, *]; done)))"]

GOALS = {'D': ('CGoalL.done', ''), 'P': ('(CGoalL.pick zz oo)', '(zz : Jmp) (oo : Jmp) ')}
KEYS = {'n': ('(Option.none : Option Noun)', ''), 'a': ('(some (Noun.atom a))', '(a : Nat) '), 'c': ('(some (Noun.cell k1 k2))', '(k1 k2 : Noun) ')}
def tag(g, k, r):
    t = ns['tag'](g, k, r)
    if not t.startswith('Bn2d'): sys.exit('mkn2.py: another tag rule')
    return 'M' + t[1:]
LEAVES = ns['leaves']('DP')
ROUNDS = ([int(a[7:]) for a in sys.argv[2:] if a.startswith('rounds=')] or [120])[0]

def leaf(g, k, r):
    goal, gb = GOALS[g]; key, kb = KEYS[k]; c = k == 'c'
    def call(e, en, snd, gl, read):
        body = '%s.callDMSk %s %s %s p q b %s %s region %s' % (FL, en, RUN(e, 'p', snd), RUN(e, 'q', snd), key, gl, 'NeedOrd.this' if c else 'bNed')
        return body if c else ('readM (fun e => (env e).need b) %s >>= fun bNed => %s' % (read, body))
    CALL = '(' + call('e0', '(env e0)', 'snd', 'goal', 'e0') + ')'
    grow = '(fun e => ' + call('e', '(env e)', 'snd', 'goal', 'e') + ')'
    op = 'jumpOpR' if (g, k) == ('D', 'n') else 'callOpR'
    assume = ['(hg : goal = %s)' % goal]; rb = ''; fin = ''; ring = ''; rs = ''; gx = ''; xr = []
    if k == 'n':
        if r:
            rb = '(u : Noun) '; assume += ['(hrn : Ana.Treap.get callm b = some u)', '(hru : (ringOfNoun u).toNoun = u)']
            ring = "have hr0 : (env e0).ring b = some u := (by rw [hring]; exact hrn); "; rs = 'hr0, '
            fin = "; generalize hgr : ringOfNoun u = rg at hru he; subst hru"; gx = 'hgr, '
            ualt = ['(simp only [hrn, unitNoun_l2_some])', BIFF('(some rg.toNoun)', True)]
            xr = ['Ana.Treap.get_empty']     # (CAS A 2) else the loop splits the `get` of the empty `jets-hot` and walks the absurd case
        else:
            assume += ['(hrn : Ana.Treap.get callm b = Option.none)']
            ring = "have hr0 : (env e0).ring b = Option.none := (by rw [hring]; exact hrn); "; rs = 'hr0, '
            ualt = ['(simp only [hrn, unitNoun_l2_none])', BIFF('Option.none')]
    else:
        ualt = [BIFF('(Ana.Treap.get callm b)')]
    ms = SK + '.monoBlocksRS, ' + rs + op + ', hcod, Bool.false_eq_true, ↓reduceIte'
    head = "subst hsnd_eq; subst hg; " + HS('p') + HS('q') + CODE
    if c: opn = head + SOF('NeedOrd.this') + "simp only [" + ms + "] at he"
    else: opn = head + NEED + SOF('bNed') + ring + "simp only [" + ms + "] at he" + fin
    # (the script has substituted `snd` and the goal by the time a branch ends: their values in the composition's text)
    unfold = ("refine " + FL + ".armGrow_envM L W hP (fun en e => " + call('e', 'en', '(sndOf cod.nomm)', goal, 'e') + ") ?_; dsimp only; "
              "unfold " + FL + ".callDMSk; simp only [" + (ms.replace(rs, rs + gx) if gx else ms) + ", " + FL + ".ite_bindS, bind_assoc, pure_bind]")
    if c:
        # (CAS B 2's cure, put in by CAS A 2 on a ruling of "main") At a cell key the need is the constructor `NeedOrd.this`
        # and the model runs over the concrete map, so a unification that has to FAIL computes: the need is a variable while
        # the composition's `simp only` runs, and `monoTryCall` at that map is a variable in the goal and every hypothesis
        # while the growth tactic runs (its `assumption` tries every run hypothesis).  Without it the build dies at 8G.
        unfold = (unfold.replace("unfold " + FL + ".callDMSk; simp only [", "unfold " + FL + ".callDMSk; generalize hnt : NeedOrd.this = bn; simp only [")
                  + "; subst hnt; generalize (monoTryCall (Map := TreapMap Hoon.mugF)) = mtc at *")
        assert 'generalize hnt' in unfold
    alts = [GALT] + ualt + [CSALT] + ([ALLOC] if c else []) + SOFALTS(c) + TAIL
    note = "# leaf goal `%s`, key kind `%s`%s\n" % ({'D': '%done', 'P': '%pick'}[g], {'n': '~', 'a': 'atom', 'c': 'cell'}[k], (', ring ' + ('present' if r else 'absent')) if k == 'n' else '')
    return (note + "'" + T + "@" + tag(g, k, r) + "': dict(like='" + T + "@M', row='" + T + "', at=dict(nomm='(Nomm.n2 p q (some (b, " + key + ")))'),\n"
      "    model='" + FL + ".callDMSk', call=" + repr(CALL) + ",\n"
      "    binders='(p : Nomm) (q : Nomm) (b : Bell) " + kb + rb + gb + "(goal : CGoalL S) (region : List Nat) (sup : Option Nomm)', trap=dict(rec=False), rounds=%d,\n" % ROUNDS +
      "    cache=dict(grow=" + repr(grow) + ", growtac='l2_growC',\n"
      "               unfold=" + repr(unfold) + ",\n" + BINDERS + "\n"
      "               kont=['hcn']),\n"
      "    hyps=" + HYPS + ",\n"
      '    assume=["' + HCN + '", ' + "'(hbs : BS b)', " + ', '.join(repr(a) for a in assume) + "],\n"
      "    ih=dict(vars=['p', 'q'], binders='(goal : CGoalL S) (region : List Nat) (sup : Option Nomm)', hyps=['hsnd', 'hsup', 'hmk']),\n"
      "    inline=['re'], extra=" + repr(EXTRA + XKEY[k] + xr) + ",\n"
      "    imports=" + repr(IMP) + ",\n"
      "    alts=" + repr(alts) + ",\n"
      "    use=" + repr(USE) + ",\n"
      "    pre=" + repr(PRE) + ",\n"
      "    open=" + repr(opn) + "),\n")

# THE JOIN.  A leaf speaks of `callDMSk`; the trap of `runSM` at the nomm: the hypothesis is turned by `runSM_n2d` and
# `callDMS_read` (`callDMS_this` at a cell key), the conclusion by `Grow.stepSMn2` (`stepSMn2c`).  Both ask that the drop
# test says no (`NoDrop`): void at `%done` and `%pick`; at `%next` from `hd` at `e0`, and at the environments of the
# answer by `RunLawsM.pure_ans`.  Every statement is called with its binders BY NAME (`{byname:..}`, track PIL).
INTRO = "intro gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk"
REST = "gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q "
ND = "by unfold Formalization.Link.NoDrop; intro l t h; cases h"
NDS = {False: ('(' + ND + ')', '(' + ND + ')', '(fun _ _ => ' + ND + ')'),
       True: ('(' + ND + '; rw [hpure]; exact hd)', "(" + ND + "; rw [(W.pure_ans L hP hP' hR).1, hpure]; exact hd)",
              "(fun e2 h2 => " + ND + "; rw [(W.pure_ans L hP hP' hR).2 e2 h2, hpure]; exact hd)")}
JG = dict(GOALS); JG['N'] = ('(CGoalL.next laz th)', '')
def jcall(tg, own, hk):
    return ("exact «s6/comp/$/run/$/^0@" + tg + "».l2k lib {byname:" + T + "@" + tg + ''.join(' -' + n for n, v in own) + "} "
            + ''.join('(%s := %s) ' % nv for nv in own) + "ih_p ih_q " + REST + hk)
def jleaf(g, k, r, ind):
    goal = JG[g][0]; key = KEYS[k][0]; N = g == 'N'; h0, ht, hb = NDS[N]
    own = [('goal', goal), ('hg', 'rfl')] + ([('hd', 'hd')] if N else []) + ([('hrn', 'hrn')] if k == 'n' else [])
    if k == 'n' and r and not N: own.append(('hru', '(hcr b u hrn)'))      # (the leaves of `%next` take `hcr` whole)
    if k == 'c':
        rw = "rw [%s.runSM_n2d, %s.callDMS_this (env e0) _ _ p q b k1 k2 %s region %s] at he" % (SK, FL, goal, h0)
        step = "%s.Grow.stepSMn2c %s %s hG" % (FL, ht, hb)
    else:
        hkey = '(by intro x y h; cases h)'
        rw = "rw [%s.runSM_n2d, %s.callDMS_read env e0 _ _ p q b %s %s region %s %s] at he" % (SK, FL, key, goal, h0, hkey)
        step = "%s.Grow.stepSMn2 %s %s %s hG" % (FL, hkey, ht, hb)
    if HAVE and tag(g, k, r) not in HAVE: return [ind + '· sorry']
    return [ind + '· ' + rw, ind + '  ' + jcall(tag(g, k, r), own, "(fun c' asks hR hP' hG => hk c' asks hR hP' (" + step + "))")]
def jkeys(g, ind):
    own = {l for l in ns['leaves'](g)}
    assert own == {(g, 'n', 0), (g, 'n', 1), (g, 'a', 0), (g, 'c', 0)}, own
    L = [ind + '· rcases key with _ | (a | ⟨k1, k2⟩)', ind + '  · rcases hrn : Ana.Treap.get callm b with _ | u']
    return L + jleaf(g, 'n', 0, ind + '    ') + jleaf(g, 'n', 1, ind + '    ') + jleaf(g, 'a', 0, ind + '  ') + jleaf(g, 'c', 0, ind + '  ')
def join(nxt):
    L = [INTRO, 'rcases goal with ⟨zz, oo⟩ | _ | ⟨laz, th⟩'] + jkeys('P', '') + jkeys('D', '')
    if nxt:
        L += ['· by_cases hdt : ((cod.pure b).getD false && Lazy.noneEquivalentL laz) = true',
              '  · have hd2 : (cod.pure b).getD false = true ∧ Lazy.noneEquivalentL laz = true := (by simpa using hdt)',
              '    ' + jcall('Mn2p', [('goal', '(CGoalL.next laz th)'), ('hg', 'rfl'), ('hpc', 'hd2.1'), ('hne', 'hd2.2')], 'hk'),
              '  · have hd : ((cod.pure b).getD false && Lazy.noneEquivalentL laz) = false := Bool.eq_false_iff.mpr hdt']
        L += jkeys('N', '    ')
    else:
        L += ['· sorry']
    bj = BINDERS.replace("'(hring : (env e0).ring = fun b => Ana.Treap.get callm b)',",
                         "'(hring : (env e0).ring = fun b => Ana.Treap.get callm b)',\n                        "
                         "'(hcr : ∀ (bc : Bell) (u : Noun), Ana.Treap.get callm bc = some u → (ringOfNoun u).toNoun = u)',")
    assert bj != BINDERS
    return ("# THE CASE `%2` AT A BELL, mono `&`: the drop (`@Mn2p`, track RUM) and the leaves of the direct call, by cases; no\n"
      "# premise but the binders of the trap at `&` is left (`hcn` at `BS`, `hbs`: the trap pays it by `hin`; `hcr`)\n"
      "'" + T + "@Mn2d': dict(like='" + T + "@M', row='" + T + "', at=dict(nomm='(Nomm.n2 p q (some (b, key)))'),\n"
      "    binders='(p : Nomm) (q : Nomm) (b : Bell) (key : Option Noun) (goal : CGoalL S) (region : List Nat) (sup : Option Nomm)', trap=dict(rec=False), use=[],\n"
      "    cache=dict(\n" + bj + "\n               kont=['hcn']),\n"
      "    hyps=" + HYPS + ",\n"
      '    assume=["' + HCN + '", ' + "'(hbs : BS b)'],\n"
      "    ih=dict(vars=['p', 'q'], binders='(goal : CGoalL S) (region : List Nat) (sup : Option Nomm)', hyps=['hsnd', 'hsup', 'hmk']), script=[\n    "
      + ',\n    '.join(repr(l) for l in L) + "]),\n")

ONLY = [a[5:] for a in sys.argv[2:] if a.startswith('only=')]
L = [l for l in LEAVES if not ONLY or tag(*l) in ONLY]
e = ''.join(leaf(*l) for l in L)
JOIN = 'join' in sys.argv[2:]; NEXT = 'next' in sys.argv[2:]
HAVE = [t for a in sys.argv[2:] if a.startswith('have=') for t in a[5:].split(',')]
if HAVE and 'block' in sys.argv[2:]: sys.exit('a join over some of the leaves is a scratch probe: no `block`')
if JOIN and not NEXT and 'block' in sys.argv[2:]: sys.exit('a join with its `%next` branch open is a scratch probe: no `block`')
if JOIN: e += join(NEXT)
if 'block' in sys.argv[2:]:
    B0 = '# BEGIN mkf.py'; B1 = '# END mkf.py\n'
    old = open(sys.argv[1], encoding='utf-8').read(3_000_000)
    blk = (B0 + ' (GENERATED, do not edit: `python3 -I tools/linkgen/mkf.py tools/linkgen/spec-pg.txt block '
           + ' '.join('only=' + tag(*l) for l in L) + ('' if ROUNDS == 120 else ' rounds=%d' % ROUNDS) + (' join next' if JOIN else '') + '`, from formalization/)\n'
           '# THE DIRECT CALL OF `%2` AT `mono` `&`, goals `%done` and `%pick` (Hoon 3982 to 4106): the leaves by the kind of the\n'
           '# goal, the kind of the key and the ring at key `~`; stated on `callDMSk` (lemmas/Link/RunSMCall.lean); the dead test\n'
           '# `sof` is cut to one variable (lemmas/Link/GrowSfPg.lean).  Built as scratch tables over the callee chain.\n' + e + B1)
    if old.count(B0) > 1 or old.count(B1) != old.count(B0): sys.exit('the block markers of OUT are broken')
    if B0 in old: new = old[:old.index(B0)] + blk + old[old.index(B1) + len(B1):]
    else: new = old.rstrip('\n') + '\n' + blk
    open(sys.argv[1], 'w', encoding='utf-8').write(new)
else:
    open(sys.argv[1], 'w', encoding='utf-8').write(e)
print(len(L), 'leaves:', ' '.join(tag(*l) for l in L), '| chars', len(e))

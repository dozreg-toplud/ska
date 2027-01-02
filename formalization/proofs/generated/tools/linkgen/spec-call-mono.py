#!/usr/bin/env python3
# spec-call-mono.py (from formalization/, python3 -I):  THE FAMILY WRITER of the direct call of `%2` AT `mono` `&`
# (Hoon 3982 to 4106 at `mono` `&`), goals `%done` and `%pick` (goal `%next` is written by spec-call-mono-next.py into proofs/generated/tools/linkgen/spec-02.txt).
#
#   python3 -I proofs/generated/tools/linkgen/spec-call-mono.py OUT [block] [only=TAG].. [rounds=N] [join [next]]
#
# With `block` the leaves replace the block between the lines `# BEGIN spec-call-mono.py` and `# END spec-call-mono.py` of OUT (appended where
# there is none): the generated block of proofs/generated/tools/linkgen/spec-36.txt.  Without it OUT is written whole (a spec file for a trial).
# With `join` the script entry `..$@mono-call` is written behind the leaves: the whole case `%2` at a bell at `mono` `&`, by
# cases over THE LIST: the kind of the goal, at `%next` the drop test (where it holds: the entry `..$@mono-call-pure`), the kind
# of the key, at `~` the ring.  `next`: the four leaves of `%next` are there (the entries `..$@mono-call-next-..` of spec-call-mono-next.py); without it
# that branch is left open by `sorry` (A TRIAL of the other two goals, refused with `block`).  `have=TAG,TAG..`:
# only these leaves are called, the others are left open by `sorry` (a trial too).
# Writes the leaves `..$@mono-call-<goal>-<key>[-<ring>]` of ONE LIST (the list of the `|` side, `leaves` of spec-call-nary.py): goal 'D'
# (`%done`), 'P' (`%pick`); key 'n' (`~`), 'a' (an atom), 'c' (a cell); ring 0 / 1 only at key 'n' (absent / present: at a
# key the ring stays a symbol, the call ops do not read it).
# A leaf is stated on `callDMSk` (proofs/Link/Run/RunSMCall.lean): under the read of the callee's need (`readM`, the piece of
# the leaf `hcn`) at keys `~` and atom, at the need `this` with no read at a cell key.  No leaf pins the need read, the
# soft test or `(safe-fol-fol q)`: the loop splits them inside the theorem.  The test `sof` (Hoon 4018, computed before
# `mono` is read and never used at `&`) is CUT to one variable (`link_cut_at`, proofs/Link/Run/RunTrapCallMono.lean): its ways run
# in a side goal that has no tie to the model.
import re, sys
import os
T = 's6/comp/$/run/$/^0/$'
SUP = 'proofs.Link.Run.RunTrapCallMono'        # the support file of the cut
# the leaf `hcn` (the link of `+callee-need` in the growing form): the trap's of proofs/generated/tools/linkgen/spec.txt with the set `BS` of
# the bells of the nomm in front (the trap at `&`: `hin : ∀ bi ∈ infoB nomm, BS bi`)
src = open('proofs/generated/tools/linkgen/spec.txt', encoding='utf-8').read(3_000_000)
m = re.search(r'^    assume=\["(\(hcn : .*\))"\],$', src, re.M)
if not m: sys.exit('no leaf hcn in the trap entry of spec.txt')
HCN = m.group(1)
if HCN.count('(nd : NeedOrd), g1.drop = false') != 1: sys.exit('the leaf hcn of spec.txt has another shape')
HCN = HCN.replace('(nd : NeedOrd), g1.drop = false', '(nd : NeedOrd), BS b → g1.drop = false')
# THE LIST OF LEAVES is that of spec-call-nary.py (the `|` side): its two lines `def tag` and `def leaves` are run from its writer, so
# no leaf can be at one flag and not at the other.
MKN2 = [f for f in ('proofs/generated/tools/linkgen/spec-call-nary.py',) if os.path.exists(f)]
if not MKN2: sys.exit('no spec-call-nary.py (the list of leaves)')
ns = {}
for l in open(MKN2[0], encoding='utf-8').read(400_000).split('\n'):
    if l.startswith('def tag(g, k, r): return ') or l.startswith('def leaves(gs): return '): exec(l, ns)
if 'tag' not in ns or 'leaves' not in ns: sys.exit('spec-call-nary.py: no `def tag` / `def leaves` line')
SK = 'Formalization.SkaModel.Total'
FL = 'Formalization.Link'
def RUN(e, x, snd='snd'): return '(%s.runSM (env %s) %s %s)' % (SK, e, snd, x)
BINDERS = """               binders=['(mine : Rets)', '(hmine : slot? 3 sofs = some mine.toNoun)', '(env : ε → CallEnv)', '(e0 : ε)', '(W : RunLawsM Le P E env e0)', '(snd : Nomm → NeedOrd → Bool)',
                        '(cod : CodeTab)', '(callm : FinMap Bell Ring)',
                        '(h_code : slot? 52 pay = some (codeTabNoun cod))', '(hcall : slot? 6846 pay = some (FinMap.toNoun Ring.toNoun callm))',
                        '(hpure : (env e0).pure = fun b => (cod.pure b).getD false)', '(hcod : (env e0).cod = cod.pure)',
                        '(hless : ∀ b m, cod.nomm b = some m → b.less ≠ Sock.void)',
                        '(hring : (env e0).ring = fun b => Ana.Treap.get callm b)',
                        '(hkonst : ∀ b v, meanKonstC cod b = some v → (env e0).konst b = v)',
                        '(hsnd_eq : snd = sndOf cod.nomm)',
                        '(hsnd : Formalization.SkaModel.Total.SndD cod.nomm 3 nomm)',
                        '(hmk : ∀ bm ∈ Formalization.Link.meanB nomm, ∃ v, meanKonstC cod bm = some v)',
                        '(BR : List Bell)', '(hcrets : ∀ k ∈ BR, ∀ (c1 : CacheX), P c1 → ∀ rt, (env e0).rets k = some rt → Ana.Treap.get c1.rest.rets k = some rt)',
                        '(hinr : ∀ bi ∈ nommCallees nomm, bi ∈ BR)',
                        '(BS : Bell → Prop)'],"""
HYPS = "['(hl2 : slot? 262143 pay = some Pill.layer2)', '(hl1 : slot? 524287 pay = some Pill.layer1)', '(hjh : slot? 54 pay = some (A 0))', '(hlib : slot? 255 pay = some Pill.lib)']"
IMP = ['proofs.Link.Molds.CodeTab', 'proofs.Link.Analysis.EvalFin', 'proofs.Link.Compile.RunForm', 'proofs.Total.ShapeRun', 'proofs.Sound.Compile.FinEnvDef',
       'proofs.Link.Support.GrowFormSoft', 'proofs.Sound.Run.RunKeepsDrop', 'proofs.Total.RetRun', 'proofs.Link.Run.RunTrapBothMono', 'proofs.Link.Run.RunTrapHintsCons', 'proofs.Link.Run.RunSMCall',
       'proofs.Link.Support.CacheForm', 'proofs.Link.Compile.CoerceGate', 'proofs.Link.Run.RunTrapMeanAndCall', 'proofs.Link.Run.RunTrapCallNary', 'proofs.Link.Run.SpreadArm', 'proofs.Link.Run.RetsArm', SUP]
def HS(x): return ("have hsnd_%s : Formalization.SkaModel.Total.SndD cod.nomm 3 %s := hsnd.sub (by intro h; link_keep h; simp_all [Formalization.SkaModel.Total.Axis10]) (by intro b hb; link_keep hb; simp_all [Formalization.SkaModel.Total.infoB]); "
                   "have hmk_%s : ∀ b ∈ Formalization.Link.meanB %s, ∃ v, meanKonstC cod b = some v := fun b' hb => hmk b' (by simp [Formalization.Link.meanB, hb]); ") % (x, x, x, x)
# the callee's entry of the code table (the `got` of Hoon 3983 returns: (SOUND-COD) gives code for the callee)
CODE = ("obtain ⟨mb, hmb, hsb⟩ := hsnd.2 b (by simp [Formalization.SkaModel.Total.infoB]); "
        "have hlb : b.less ≠ Sock.void := hless b mb hmb; "
        "obtain ⟨⟨en, ep, et⟩, hgb⟩ : ∃ e, Ana.Treap.get cod b = some e := (by cases hx : Ana.Treap.get cod b with | none => simp [CodeTab.nomm, hx] at hmb | some e => exact ⟨e, rfl⟩); ")
# the facts that the ways of the dead test `sof` return, at the need `nd` (`needSoft_some` at ANY sure need: the Nock
# reads it from the cache behind the read; `hinted_of_sndD`; `+cell-sound` is total and needs none)
def SOF(nd): return (
    "have hnsF : ∀ sur, ∃ r, needSoft %s sur b.less = some r := (fun sur => Formalization.SkaModel.Total.needSoft_some %s sur b.less hlb); "
    "have hcp : ∀ b m, cod.nomm b = some m → ∃ v, cod.pure b = some v := (by intro b m h; cases hx : Ana.Treap.get cod b with | none => simp [CodeTab.nomm, hx] at h | some e => exact ⟨e.2.1, by simp [CodeTab.pure, hx]⟩); "
    "obtain ⟨sh1, hh1⟩ := Formalization.Link.hinted_of_sndD hcp hsnd_p; obtain ⟨sh2, hh2⟩ := Formalization.Link.hinted_of_sndD hcp hsnd_q; ") % (nd, nd)
# the read of the callee's need by cases: where it says nothing the model's hypothesis is absurd
NEED = ("rcases hnd : (env e0).need b with _ | bNed <;> simp only [Formalization.Link.readM, hnd, Option.map_some, Option.map_none, bind, StateT.bind, "
        "Option.bind_some, Option.bind_none, reduceCtorEq] at he; ")
USE = ['s6/comp/$/need-ord-alloc-regs/$', 's6/comp/$/flatten-need/$',
       's6/comp/$/run/$/^0/simple-next', 's6/comp/$/kerf/$', 's6/comp/$/rets-regs/$', 's6/comp/$/whole-of/$', 's6/comp/$/rtls/$',
       's6/comp/$/emit/$', 's6/comp/$/mono-try-call/$', 's6/comp/$/soft-bond/$', 's8/safe-fol-fol/$', 's6/comp/$/past/$', 's6/comp/$/copy/$']
PRE = ['have hhot : slot? 54 pay = some (FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) := by rw [← hot_empty]; exact hjh', 'clear hjh']
# (`some`: the ring is present, the gate of `biff` runs: no alternative may leave its goal half done)
# the two arms of the trap's core that read `mine.gen`, at the values of the leaf (`mine` or, where the script substituted it, `(env e0).mine`)
DM = "(first | assumption | rfl | exact hmine | prove_fits_door_soft! | prove_fits! | link_part | (simp [nock_exec, *]; done))"
def MINE(mono, M, me): return "((link_rw («s6/comp/$/run/$/^0/mine».link lib " + me + " " + mono + ") " + DM + ")%s)" % ''
def SNEXT(mono, M, me, goal): return "(link_rw («s6/comp/$/run/$/^0/simple-next».link lib " + M + " " + me + " " + mono + " (" + goal + ")) " + DM + ")"
ME = "(env e0).mine"
# `+callee-rets`: the shape of the callee, read from the cache of the piece by the tie `hcrets` (key `~`), `~` at a key
def CRETS(keylit, keym, rt): return ("((rw [show (C b.toNoun " + keylit + " : Noun) = C b.toNoun (unitNoun id (" + keym + " : Option Noun)) from rfl]); link_rw («s6/comp/$/callee-rets».link lib (c := _) (r := " + rt + ")) "
    "(first | assumption | (exact hcrets b hbr _ (by assumption) _ hrt) | rfl | prove_fits_door_soft! | prove_fits! | (simp [nock_exec, *]; done)))")
CRK = {'n': ('(A 0)', 'Option.none'), 'a': ('(C (A 0) (A a))', 'some (Noun.atom a)'), 'c': ('(C (A 0) (C k1 k2))', 'some (Noun.cell k1 k2)')}
def BIFF(rin, some=False): return ("((simp only [{row:s15/biff/$}]); link_rw (biff_link lib Ring.toNoun NeedOrd.toNoun (fun r => Ana.Treap.get (Ana.Treap.empty : FinMap Noun NeedOrd) r.toNoun) "
                       "(" + rin + " : Option Ring)) (first | rfl | assumption | " + ("" if some else "(intro x hx; cases hx) | ") + "(intro x hx gul tr; exact getByN_link lib _ _ _ gul tr)))")
CSALT = '(link_rw («s6/comp/$/callee-sure».link lib (c := _)) (first | assumption | prove_fits_door_soft! | prove_fits! | rfl | (simp [nock_exec, *]; done)))'
GALT = '(link_rw (gotCode_link lib) (first | assumption | (simp [nock_exec, *]; done)))'
ALLOC = '(have hw := Formalization.Link.alloc_this (by assumption); subst hw)'      # cell key: `sub-v` is one register
TAIL = ['link_case_open', 'link_drop_fix',
        '(link_open_state; (try link_drop_fix); (try link_drops); (try link_drops_soft); (try link_drop_fix); (try link_drops); (try link_drops_soft); (try link_drop_fix))']
EXTRA = ['Blob.toNoun', 'listNoun', 'Pole.toNoun', 'Termin.toNoun', 'Tag.hop', 'Jmp.toNoun', 'jmp0', 'Lazy.ofSure', 'lazyReg', 'Sure.bunt',
         'codeEntNoun_mk', 'jumpOpR', 'callOpR', 'Tag.jmp', 'Tag.jmf', 'Tag.jsp', 'Tag.jsf', 'getByB_link', 'unitNoun_link_none', 'unitNoun_link_some',
         'gutNone_noun', 'bind_hot_empty', 'gutByB_link', 'getByN_link',
         'Formalization.Link.six_flag_same']
XKEY = {'n': ['Tag.cal', 'Tag.caf', 'Tag.csl', 'Tag.csf', 'Tag.mov'], 'a': ['Tag.cam', 'Tag.csm', 'Tag.mov'],
        'c': ['Tag.csm', 'Tag.mov', 'flattenNeed', 'List.headD', 'Formalization.Link.cellSound_this']}
# THE CUT of `sof` and the links of its ways behind it (NOT in `use`: they would run before the cut)
D_ = "first | assumption | prove_fits! | prove_fits_door_soft! | rfl | link_part"
THIS = "(rw [show (C (A 1936287860) (A 0) : Noun) = NeedOrd.toNoun NeedOrd.this from rfl]); "    # cell key: the need `[%this ~]` as the model's noun
def SOFALTS(c): return ["(link_cut_at {row:s6/comp/$/cell-sound/$})", "link_cut_end",
    "(" + (THIS if c else '') + "link_rw («s6/comp/$/cell-sound».link lib) (" + D_ + " | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, nock_exec, *]; done)))",
    "(link_rw («s6/need-soft».link lib) (" + D_ + " | (exact (hnsF _).choose_spec) | (simp [NeedOrd.toNoun, Tag.none, Tag.this, Tag.both, Tag.lax, Sock.toNoun_void, Sock.toNoun_mk, Cape.toNoun, Tag.void, nock_exec, *]; done)))",
    "(link_rw («s6/hinted».link lib) (" + D_ + " | (simp [Nomm.toNoun, Tag.mean, Nomm.toNoun_wut, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, codeEntNoun_mk, nock_exec, *]; done)))"]

GOALS = {'D': ('CGoalL.done', ''), 'B': ('CGoalL.done', ''), 'P': ('(CGoalL.pick zz oo)', '(zz : Jmp) (oo : Jmp) ')}
KEYS = {'n': ('(Option.none : Option Noun)', ''), 'a': ('(some (Noun.atom a))', '(a : Nat) '), 'c': ('(some (Noun.cell k1 k2))', '(k1 k2 : Noun) ')}
def tag(g, k, r):
    t = ns['tag'](g, k, r)
    if not t.startswith('nary-call-'): sys.exit('spec-call-nary.py: another tag rule')
    return 'mono' + t[4:]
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
            rb = '(u : Ring) '; assume += ['(hrn : Ana.Treap.get callm b = some u)']
            ring = "have hr0 : (env e0).ring b = some u := (by rw [hring]; exact hrn); "; rs = 'hr0, '
            ualt = ['(simp only [hrn, unitNoun_link_some])', BIFF('(some u)', True)]
            xr = ['Ana.Treap.get_empty']     # else the loop splits the `get` of the empty `jets-hot` and walks the absurd case
        else:
            assume += ['(hrn : Ana.Treap.get callm b = Option.none)']
            ring = "have hr0 : (env e0).ring b = Option.none := (by rw [hring]; exact hrn); "; rs = 'hr0, '
            ualt = ['(simp only [hrn, unitNoun_link_none])', BIFF('Option.none')]
    else:
        ualt = [BIFF('(Ana.Treap.get callm b)')]
    ms = SK + '.monoBlocksRS, ' + rs + op + ', hcod, Bool.false_eq_true, ↓reduceIte'
    # the shape of the callee: `~` at the tail call and at a key; a pair under `%done` else; any one at `%pick`
    shn = ''; rt = 'Rets.one'; hrs = ''
    if g == 'B': shn = 'have hrn1 : ¬ ((Rets.pair rp rq).toNoun = Rets.one.toNoun) := (fun h => nomatch Formalization.Link.Rets.toNoun_inj h); have hrn2 : ¬ (Rets.one.toNoun = (Rets.pair rp rq).toNoun) := (fun h => hrn1 h.symm); '
    if k == 'n':
        if g == 'B': rb += '(rp rq : Rets) '; rt = '(Rets.pair rp rq)'
        elif g == 'P': rb += '(rt : Rets) '; rt = 'rt'
        assume.append('(hrt : (env e0).rets b = some %s)' % rt); hrs = 'hrt, '
    ms = 'calleeRets, ' + hrs + FL + '.liftO_bind, ' + ms
    head = "subst hsnd_eq; subst hg; " + HS('p') + HS('q') + CODE + "have hbr : b ∈ BR := hinr b (by simp [nommCallees]); " + shn + "(try unfold Formalization.Link.callDMSk at he); simp only [calleeRets, " + hrs + "Formalization.Link.liftO_bind] at he; "
    if c: opn = head + SOF('NeedOrd.this') + "simp only [" + ms + "] at he"
    else: opn = head + NEED + SOF('bNed') + ring + "simp only [" + ms + "] at he" + fin
    # (the script has substituted `snd` and the goal by the time a branch ends: their values in the composition's text)
    unfold = ("refine " + FL + ".armGrow_envR L W hP (fun en e => " + call('e', 'en', '(sndOf cod.nomm)', goal, 'e') + ") ?_; dsimp only; "
              "unfold " + FL + ".callDMSk; simp only [" + (ms.replace(rs, rs + gx) if gx else ms) + ", " + FL + ".ite_bindS, bind_assoc, pure_bind]")
    if c:
        # At a cell key the need is the constructor `NeedOrd.this`
        # and the model runs over the concrete map, so a unification that has to FAIL computes: the need is a variable while
        # the composition's `simp only` runs, and `monoTryCall` at that map is a variable in the goal and every hypothesis
        # while the growth tactic runs (its `assumption` tries every run hypothesis).  Without it the build dies at 8G.
        unfold = (unfold.replace("unfold " + FL + ".callDMSk; simp only [", "unfold " + FL + ".callDMSk; generalize hnt : NeedOrd.this = bn; simp only [")
                  + "; subst hnt; generalize (monoTryCall (Map := TreapMap Hoon.mugF)) = mtc at *")
        assert 'generalize hnt' in unfold
    alts = ([MINE('true', 'Rets.one', 'mine')] if g in 'DB' and k == 'n' else []) + ([] if (g, k) == ('D', 'n') else [SNEXT('true', 'Rets.one', 'mine', goal)]) + [GALT] + ualt + [CSALT, CRETS(*CRK[k], rt)] + ([] if (g, k) == ('D', 'n') else ['link_lest']) + ([ALLOC] if c else []) + SOFALTS(c) + TAIL
    note = "# leaf goal `%s`, key kind `%s`%s\n" % ({'D': '%done', 'B': '%done` (the product in parts) `', 'P': '%pick'}[g], {'n': '~', 'a': 'atom', 'c': 'cell'}[k], (', ring ' + ('present' if r else 'absent')) if k == 'n' else '')
    return (note + "'" + T + "@" + tag(g, k, r) + "': dict(like='" + T + "@mono', row='" + T + "', at=dict(nomm='(Nomm.n2 p q (some (b, " + key + ", sk)))'),\n"
      "    model='" + FL + ".callDMSk', call=" + repr(CALL) + ",\n"
      "    binders='(p : Nomm) (q : Nomm) (b : Bell) " + kb + "(sk : SiteK) " + rb + gb + "(goal : CGoalL S) (region : List Nat)', trap=dict(rec=False), rounds=%d,\n" % ROUNDS +
      "    cache=dict(grow=" + repr(grow) + ", growtac='link_grow_call',\n"
      "               unfold=" + repr(unfold) + ",\n" + BINDERS + "\n"
      "               kont=['hcn']),\n"
      "    hyps=" + HYPS + ",\n"
      '    assume=["' + HCN + '", ' + "'(hbs : BS b)', " + ', '.join(repr(a) for a in assume) + "],\n"
      "    ih=dict(vars=['p', 'q'], binders='(goal : CGoalL S) (region : List Nat)', hyps=['hsnd', 'hmk']),\n"
      "    inline=['re'], extra=" + repr((['mineOf'] if g in 'DB' and k == 'n' else []) + EXTRA + XKEY[k] + xr) + ",\n"
      "    imports=" + repr(IMP) + ",\n"
      "    alts=" + repr(alts) + ",\n"
      "    use=" + repr((["s6/comp/$/run/$/^0/mine"] if g in "DB" and k == "n" else []) + USE) + ",\n"
      "    pre=" + repr(PRE) + ",\n"
      "    open=" + repr(opn) + "),\n")

# THE JOIN.  A leaf speaks of `callDMSk`; the trap of `runSM` at the nomm: the hypothesis is turned by `runSM_n2d` and
# `callDMS_read` (`callDMS_this` at a cell key), the conclusion by `Grow.stepSMn2` (`stepSMn2c`).  Both ask that the drop
# test says no (`NoDrop`): void at `%done` and `%pick`; at `%next` from `hd` at `e0`, and at the environments of the
# answer by `RunLawsM.pure_ans`.  Every statement is called with its binders BY NAME (`{byname:..}`).
INTRO = "intro gg soft sofp c rs x_mono x_nomm x_goal x_region hctx hrun hP he hx_mono hx_nomm hx_goal hx_region gul tr Q hk"
REST = "gg soft sofp c rs x_mono x_nomm x_goal x_region hctx hrun hP he hx_mono hx_nomm hx_goal hx_region gul tr Q "
ND = "by unfold Formalization.Link.NoDrop; intro l t h; cases h"
NDS = {False: ('(' + ND + ')', '(' + ND + ')', '(fun _ _ => ' + ND + ')'),
       True: ('(' + ND + '; rw [hpure]; exact hd)', "(" + ND + "; rw [(W.pure_ans L hP hP' hR).1, hpure]; exact hd)",
              "(fun e2 h2 => " + ND + "; rw [(W.pure_ans L hP hP' hR).2 e2 h2, hpure]; exact hd)")}
JG = dict(GOALS); JG['N'] = ('(CGoalL.next laz th)', '')
def jcall(tg, own, hk):
    return ("exact «s6/comp/$/run/$/^0@" + tg + "».link_continuation lib {byname:" + T + "@" + tg + ''.join(' -' + n for n, v in own) + "} "
            + ''.join('(%s := %s) ' % nv for nv in own) + "ih_p ih_q " + REST + hk)
def jleaf(g, k, r, ind):
    goal = JG['D' if g == 'B' else g][0]; key = KEYS[k][0]; N = g == 'N'; h0, ht, hb = NDS[N]
    own = [('goal', goal), ('hg', 'rfl')] + ([('hd', 'hd')] if N else []) + ([('hrt', 'hrt'), ('hrn', 'hrn')] if k == 'n' else [])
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
    assert own == {(h, 'n', r) for h in ('DB' if g == 'D' else g) for r in (0, 1)} | {(g, 'a', 0), (g, 'c', 0)}, own
    RING = 'rcases hrn : Ana.Treap.get callm b with _ | u'; goal = JG[g][0]
    L = [ind + '· rcases key with _ | (a | ⟨k1, k2⟩)', ind + '  · rcases hrt : (env e0).rets b with _ | rt',
         ind + '    · exact absurd he (%s.runSM_norets (env e0) snd p q b sk %s region %s hrt _ _)' % (FL, goal, NDS[g == 'N'][0])]
    if g == 'D':
        L += [ind + '    · rcases rt with _ | ⟨rp, rq⟩', ind + '      · ' + RING] + jleaf('D', 'n', 0, ind + '        ') + jleaf('D', 'n', 1, ind + '        ')
        L += [ind + '      · ' + RING] + jleaf('B', 'n', 0, ind + '        ') + jleaf('B', 'n', 1, ind + '        ')
    else: L += [ind + '    · ' + RING] + jleaf(g, 'n', 0, ind + '      ') + jleaf(g, 'n', 1, ind + '      ')
    return L + jleaf(g, 'a', 0, ind + '  ') + jleaf(g, 'c', 0, ind + '  ')
def join(nxt):
    L = [INTRO, 'rcases goal with ⟨zz, oo⟩ | _ | ⟨laz, th⟩'] + jkeys('P', '') + jkeys('D', '')
    if nxt:
        L += ['· by_cases hdt : ((cod.pure b).getD false && Lazy.noneEquivalentL laz) = true',
              '  · have hd2 : (cod.pure b).getD false = true ∧ Lazy.noneEquivalentL laz = true := (by simpa using hdt)',
              '    ' + jcall('mono-call-pure', [('goal', '(CGoalL.next laz th)'), ('hg', 'rfl'), ('hpc', 'hd2.1'), ('hne', 'hd2.2')], 'hk'),
              '  · have hd : ((cod.pure b).getD false && Lazy.noneEquivalentL laz) = false := Bool.eq_false_iff.mpr hdt']
        L += jkeys('N', '    ')
    else:
        L += ['· sorry']
    bj = BINDERS
    return ("# THE CASE `%2` AT A BELL, mono `&`: the drop (`@mono-call-pure`) and the leaves of the direct call, by cases; no\n"
      "# premise but the binders of the trap at `&` is left (`hcn` at `BS`, `hbs`: the trap pays it by `hin`)\n"
      "'" + T + "@mono-call': dict(like='" + T + "@mono', row='" + T + "', at=dict(nomm='(Nomm.n2 p q (some (b, key, sk)))'),\n"
      "    binders='(p : Nomm) (q : Nomm) (b : Bell) (key : Option Noun) (sk : SiteK) (goal : CGoalL S) (region : List Nat)', trap=dict(rec=False), use=[],\n"
      "    cache=dict(\n" + bj + "\n               kont=['hcn']),\n"
      "    hyps=" + HYPS + ",\n"
      '    assume=["' + HCN + '", ' + "'(hbs : BS b)'],\n"
      "    ih=dict(vars=['p', 'q'], binders='(goal : CGoalL S) (region : List Nat)', hyps=['hsnd', 'hmk']), script=[\n    "
      + ',\n    '.join(repr(l) for l in L) + "]),\n")

ONLY = [a[5:] for a in sys.argv[2:] if a.startswith('only=')]
L = [l for l in LEAVES if not ONLY or tag(*l) in ONLY]
e = ''.join(leaf(*l) for l in L)
JOIN = 'join' in sys.argv[2:]; NEXT = 'next' in sys.argv[2:]
HAVE = [t for a in sys.argv[2:] if a.startswith('have=') for t in a[5:].split(',')]
if HAVE and 'block' in sys.argv[2:]: sys.exit('a join over some of the leaves is a trial: no `block`')
if JOIN and not NEXT and 'block' in sys.argv[2:]: sys.exit('a join with its `%next` branch open is a trial: no `block`')
if JOIN: e += join(NEXT)
if 'block' in sys.argv[2:]:
    B0 = '# BEGIN spec-call-mono.py'; B1 = '# END spec-call-mono.py\n'
    old = open(sys.argv[1], encoding='utf-8').read(3_000_000)
    blk = (B0 + ' (GENERATED, do not edit: `python3 -I proofs/generated/tools/linkgen/spec-call-mono.py proofs/generated/tools/linkgen/spec-36.txt block '
           + ' '.join('only=' + tag(*l) for l in L) + ('' if ROUNDS == 120 else ' rounds=%d' % ROUNDS) + (' join next' if JOIN else '') + '`, from formalization/)\n'
           '# THE DIRECT CALL OF `%2` AT `mono` `&`, goals `%done` and `%pick` (Hoon 3982 to 4106): the leaves by the kind of the\n'
           '# goal, the kind of the key and the ring at key `~`; stated on `callDMSk` (proofs/Link/Run/RunSMCall.lean); the dead test\n'
           '# `sof` is cut to one variable (proofs/Link/Run/RunTrapCallMono.lean).\n' + e + B1)
    if old.count(B0) > 1 or old.count(B1) != old.count(B0): sys.exit('the block markers of OUT are broken')
    if B0 in old: new = old[:old.index(B0)] + blk + old[old.index(B1) + len(B1):]
    else: new = old.rstrip('\n') + '\n' + blk
    open(sys.argv[1], 'w', encoding='utf-8').write(new)
else:
    open(sys.argv[1], 'w', encoding='utf-8').write(e)
print(len(L), 'leaves:', ' '.join(tag(*l) for l in L), '| chars', len(e))

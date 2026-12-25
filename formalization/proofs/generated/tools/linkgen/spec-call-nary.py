# proofs/generated/tools/linkgen/spec-call-nary.py (from formalization/; run with python3 -I): THE FAMILY WRITER of the rest of the direct call of
# `%2` in the trap of `+run` at `mono` `|` (Hoon 4000 to 4107).
#
#   python3 -I proofs/generated/tools/linkgen/spec-call-nary.py OUT [join] [goals=DPN] [only=TAG]..
#
# writes the entries `..$@nary-call-<goal>-<key>[-<ring>]` of ONE LIST OF LEAVES (`leaves` below; `goals`: default DP) and, with
# `join`, the script entry `..$@nary-n2`, whose case split is written from the same list (so no leaf can be in one and not in
# the other).  OUT is a file that gets this text, or `put:SPEC`: then the section of the spec file SPEC from the marker
# line `MARK` to the end of the file is replaced by a header and this text (the section of spec-01.txt is written so;
# the four `%next` leaves of spec-03.txt are the text of `goals=N`).
# A leaf is (goal, key, ring): goal 'D' (`%done`), 'P' (`%pick`), 'N' (`%next` behind the drop test); key 'n' (`~`), 'a'
# (an atom), 'c' (a cell); ring 0 / 1 only at key 'n' (absent / present; at a key the ring stays a symbol).
# No leaf pins the need read, the way of the test `sof` or `(safe-fol-fol q)`: the loop splits them inside the theorem
# (`link_ite_match`, `link_context_any`, `link_case_open`, `link_soft_put`, proofs/Link/Run/RunTrapMeanAndCall.lean).
#
# THE SIDE (`mono`): what is the model's text or the trap's name is in the table `SIDE`.  Another body over the same
# list (the `&` side) takes `leaves` and `tag` from here.
import re, sys
OUT = sys.argv[1]; JOIN = 'join' in sys.argv[2:]; GS = ''.join(a[6:] for a in sys.argv[2:] if a.startswith('goals=')) or 'DP'
sp = open('proofs/generated/tools/linkgen/spec.txt', encoding='utf8').read(600000)
m = re.search(r'^    assume=\[("\(hcn : .*?")\],$', sp, re.M)
if not m: sys.exit('no hcn in the trap entry of spec.txt')
HCN = m.group(1)

SIDE = {
  '|': dict(
    trap="s6/comp/$/run/$/^0/$",                   # the entry the leaves are `like`
    thm="«s6/comp/$/run/$/^0@%s».link_continuation",            # the name of a generated theorem, by tag
    # the composition: the lemma that puts the read of the callee's need in front, by key kind, and what its simp opens
    grow={'n': ('Formalization.Link.armGrow_callRead L W.toM hP', 'jumpOpR, callOpR'),
          'a': ('Formalization.Link.armGrow_callReadAtom L W.toM hP', 'callOp'),
          'c': ('Formalization.Link.armGrow_callCell L W hP', 'keyBlockS, callOp')},
    # what `open` unfolds in `he`, by key kind
    ops={'n': 'jumpOpR, callOpR', 'a': 'keyBlockS, callOp', 'c': 'keyBlockS, callOp'},
  ),
}
S = SIDE['|']
T = "'" + S['trap']

def HS(x): return ("have hsnd_%s : Formalization.SkaModel.Total.SndD cod.nomm 3 %s := hsnd.sub (by intro h; link_keep h; simp_all [Formalization.SkaModel.Total.Axis10]) (by intro b hb; link_keep hb; simp_all [Formalization.SkaModel.Total.infoB]); "
                   "have hmk_%s : ∀ b ∈ Formalization.Link.meanB %s, ∃ v, meanKonstC cod b = some v := fun b' hb => hmk b' (by simp [Formalization.Link.meanB, hb]); ") % (x, x, x, x)
HYPS = "['(hl2 : slot? 262143 pay = some Pill.layer2)', '(hl1 : slot? 524287 pay = some Pill.layer1)', '(hjh : slot? 54 pay = some (A 0))', '(hlib : slot? 255 pay = some Pill.lib)']"
IMP = ['proofs.Link.Molds.CodeTab', 'proofs.Link.Analysis.EvalFin', 'proofs.Link.Compile.RunForm', 'proofs.Total.ShapeRun', 'proofs.Sound.Compile.FinEnvDef', 'proofs.Link.Support.GrowFormSoft',
       'proofs.Sound.Run.RunKeepsDrop', 'proofs.Link.Run.RunTrapHintsCons', 'proofs.Link.Run.RunTrapCases345', 'proofs.Link.Run.RunTrapMeanAndCall', 'proofs.Link.Run.RunTrapCallNary', 'proofs.Link.Support.CacheForm']
IH = "ih=dict(vars=['p', 'q'], binders='(goal : CGoalL S) (region : List Nat) (sup : Option Nomm)', hyps=['hsnd', 'hsup', 'hmk'])"
BOOLS = "Bool.false_eq_true, ↓reduceIte"
# `extra`: the nouns of the blocks; the table reads; the inlined `+made` under a name (`madeRun`); the drop test at
# `%done` / `%pick` as one value (`six_flag_same`); the merge of `sof` (`ite_zero`, `sofV_eq`); the soft test behind
# `+soft-new` (`HoonMap.get_put`)
EXTRA = ['Blob.toNoun', 'listNoun', 'Pole.toNoun', 'Termin.toNoun', 'Tag.hop', 'Jmp.toNoun', 'jmp0', 'Lazy.ofSure', 'lazyReg', 'Sure.bunt',
         'Tag.jmp', 'Tag.jmf', 'jumpOpR', 'getByB_link', 'unitNoun_link_none', 'unitNoun_link_some', 'gutNone_noun', 'bind_hot_empty',
         'gutByB_link', 'getByN_link', 'codeEntNoun_mk', '↓ Formalization.Link.madeRun_intro', 'Formalization.Link.madeRun_eval',
         'Formalization.Link.six_flag_same', 'Formalization.Link.ite_zero', 'Formalization.Link.sofV_eq', 'HoonMap.get_put']
XKEY = {'n': ['callOpR', 'Tag.cal', 'Tag.caf'], 'a': ['callOp', 'Tag.cam'], 'c': ['callOp', 'Tag.csm', 'flattenNeed', 'List.headD']}
USE = ['s6/comp/$/need-ord-alloc-regs/$', 's6/comp/$/flatten-need/$', 's6/comp/$/sound/$@with-code', 's6/need-soft/$', 's6/hinted/$',
       's6/comp/$/run/$/^0/simple-next/$', 's6/comp/$/run/$/^0/simple-next', 's6/comp/$/kerf/$',
       's6/comp/$/emit/$', 's6/comp/$/soft-new/$', 's6/comp/$/soft-bond/$', 's8/safe-fol-fol/$', 's6/comp/$/past/$', 's6/comp/$/copy/$']
PRE = ['have hhot : slot? 54 pay = some (FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) := by rw [← hot_empty]; exact hjh', 'clear hjh']
TAIL = ["link_drop_fix", "(link_open_state; (try link_drop_fix); (try link_drops); (try link_drops_soft); (try link_drop_fix); (try link_drops); (try link_drops_soft); (try link_drop_fix))"]
# the loop steps, in the order of `alts`
GALT = "(link_rw (gotCode_link lib) (first | assumption | (simp [nock_exec, *]; done)))"                       # `+got:by` of the code table
def BIFF(rin): return ("((simp only [{row:s15/biff/$}]); link_rw (biff_link lib (fun x => x) NeedOrd.toNoun (Ana.Treap.get (Ana.Treap.empty : FinMap Noun NeedOrd)) "
                       "(" + rin + " : Option Noun)) (first | rfl | assumption | (intro x hx gul tr; exact getByN_link lib _ _ _ gul tr)))")  # `biff` over `jets-hot`
CSURE = "(link_rw («s6/comp/$/callee-sure».link lib (c := _)) (first | assumption | prove_fits_door_soft! | prove_fits! | rfl | (simp [nock_exec, *]; done)))"
PIECE = "(rw [Formalization.Link.sure_of_piece hsur (by assumption) (by assumption) (by assumption)])"   # the tie `hsur` at the piece of `hcn`
ALLOC = '(have hw := Formalization.Link.alloc_this (by assumption); subst hw)'                              # cell key: `sub-v` is one register
STHIS = ('((rw [show (C (A 1936287860) (A 0) : Noun) = NeedOrd.toNoun NeedOrd.this from rfl]); link_rw («s6/comp/$/sound@with-code».link lib) '
         '(first | assumption | prove_fits! | prove_fits_door_soft! | rfl | link_part | (simp [nock_exec, *]; done)))')   # cell key: `+sound` at `[%this ~]`
def SOFTNEW(kin, ki, rinlit, rinm, keylit, keym):
    # the sample of `+soft-new` folded to the nouns of the link, the link, the `softNew` piece and the soft test behind it
    return ("((rw [show ∀ (o : Nat) (bN nN sN : Noun) (pro out : Nat), C (A o) (C (A %d) (C bN (C %s (C nN (C sN (C (A pro) (C (A out) (C (A 0) %s)))))))) = "
            "C (A o) (C (kinNoun %d) (C bN (C (unitNoun id (%s : Option Noun)) (C nN (C sN (C (A pro) (C (A out) (C (auxNoun (Option.none : Option (Nat × Noun))) (unitNoun id (%s : Option Noun)))))))))) "
            "from fun _ _ _ _ _ _ => rfl]); (link_rw («s6/comp/$/soft-new».link lib (sf := ⟨_, _, _⟩)) (first | assumption | prove_fits! | prove_fits_door_soft! | rfl | (simp [nock_exec, *]; done))); link_soft_put)"
            ) % (kin, rinlit, keylit, ki, rinm, keym)
CASES = ['link_case_open', 'link_ite_match', 'link_context_any']
# the tail call only: the sample of `+soft-new` there is all constants (`*@uvre`, `*@uwoo`), its link fires INSIDE the
# undecided test `=?  gen  sof` and `ite_zero` then makes the two gens one noun that no read opens.
# So `sof` is split by cases as soon as its noun stands in the goal (the `rw` by `rfl` is the guard: it fails where the noun
# is not there, and after the split it is not there); `link_case_open` then opens the model's `if` by the case `link_case`.
SOFSPLIT = ('((rw [show (if Formalization.Link.sofB vs vn vx vy = true then (A 0 : Noun) else A 1) = (if Formalization.Link.sofB vs vn vx vy = true then (A 0 : Noun) else A 1) from rfl]); '
            '(by_cases link_case : Formalization.Link.sofB vs vn vx vy = true <;> simp only [link_case, ↓reduceIte, Bool.false_eq_true, if_true, if_false]))')

GOT = ("obtain ⟨⟨en, ep, et⟩, hgb⟩ : ∃ e, Ana.Treap.get cod b = some e := (by obtain ⟨m, hm, -⟩ := hsnd.2 b (by simp [Formalization.SkaModel.Total.infoB]); "
       "cases hx : Ana.Treap.get cod b with | none => simp [CodeTab.nomm, hx] at hm | some e => exact ⟨e, rfl⟩); ")
# the four answers of the test `sof` as variables and the model's `sof` as their one value
SOF = ("have hc : ∀ b m, cod.nomm b = some m → ∃ v, cod.pure b = some v := (by intro b m h; cases hx : Ana.Treap.get cod b with | none => simp [CodeTab.nomm, hx] at h | some e => exact ⟨e.2.1, by simp [CodeTab.pure, hx]⟩); "
       "obtain ⟨vs, hsm⟩ := Formalization.SkaModel.Total.soundFar_some 3 (made p sup) (Formalization.Link.sndD_made hsnd_p hsup) nd; "
       "obtain ⟨vn, hns⟩ := Formalization.SkaModel.Total.needSoft_some nd ((env e0).sure b) b.less (by obtain ⟨m, hm, -⟩ := hsnd.2 b (by simp [Formalization.SkaModel.Total.infoB]); exact hless b m hm); "
       "obtain ⟨vx, hhp⟩ := Formalization.Link.hinted_of_sndD hc hsnd_p; "
       "obtain ⟨vy, hhq⟩ := Formalization.Link.hinted_of_sndD hc hsnd_q; "
       "have hso : (env e0).sof (made p sup) p q b nd = Formalization.Link.sofB vs vn vx vy := (by rw [hsof, hcod]; cases vs <;> cases vn <;> cases vx <;> cases vy <;> simp [SkaModel.RunSpec.Drv.sofTestS, sndOf, hsm, hns, hhp, hhq, orB, Formalization.Link.sofB]); "
       "clear hc; ")
NEED = "rcases hnd : (env e0).need b with _ | nd <;> simp (config := { decide := true }) only [hnd, reduceCtorEq] at he; "

GOALS = {'D': ('CGoalL.done', '', '', 'by intro _ _ h; cases h'), 'P': ('CGoalL.pick zz oo', '(zz : Jmp) (oo : Jmp) ', 'zz oo', 'by intro _ _ h; cases h'),
         'N': ('CGoalL.next laz th', '(laz : Lazy S) (th : Jmp) ', 'laz th', 'hdd')}
# goal `%next`: the premise of the drop test (the join pays it by cases, the other side is the entry `@nary-call-pure`), its
# three forms (the model's, the composition lemma's, the Nock's as ONE value `andB`: `ite_andB`) and the model's test
HD = '(hd : ((cod.pure b).getD false && Lazy.noneEquivalentL laz) = false)'
DROP = ('have hdm : ((env e0).pure b && Lazy.noneEquivalentL laz) = false := (by rw [hpure]; exact hd); '
        "have hdd : ∀ laz' th', CGoalL.next laz th = CGoalL.next laz' th' → ((env e0).pure b && Lazy.noneEquivalentL laz') = false := (by intro l t h; cases h; exact hdm); "
        'have hdb : Formalization.Link.andB ep (Lazy.noneEquivalentL laz) = false := (by simpa [Formalization.Link.andB, CodeTab.pure, hgb] using hd); ')
KEYS = {'n': ('Option.none', '', ''), 'a': ('some (Noun.atom a)', '(a : Nat) ', 'a'), 'c': ('some (Noun.cell k1 k2)', '(k1 k2 : Noun) ', 'k1 k2')}
def tag(g, k, r): return 'nary-call-' + {'D': 'done', 'P': 'pick', 'N': 'next'}[g] + '-' + {'n': 'nil', 'a': 'atom', 'c': 'cell'}[k] + (('-ring' if int(r) else '-noring') if k == 'n' else '')
# THE ONE LIST OF LEAVES (the `%next` leaves are named in the join below)
def leaves(gs): return [(g, 'n', r) for g in gs for r in (0, 1)] + [(g, k, 0) for g in gs for k in 'ac']
ALL = leaves('DPN'); LEAVES = leaves(GS)      # ALL: what the join splits into; LEAVES: what this call writes
ONLY = [a[5:] for a in sys.argv[2:] if a.startswith('only=')]
if ONLY: LEAVES = [l for l in LEAVES if tag(*l) in ONLY]

def leaf(g, k, r):
    goal, gb, gv, hd = GOALS[g]; key, kb, kv = KEYS[k]
    grow, gops = S['grow'][k]; ops = S['ops'][k]
    N = g == 'N'; dm = ', hdm, ' + BOOLS if N else ''
    head = "subst hsnd_eq; subst hg; " + HS('p') + HS('q') + GOT + (DROP if N else '')
    assume = ['(hg : goal = %s)' % goal] + ([HD] if N else []); rb = ''
    # ring present: where the loop's `simp` reaches the `get` of `jets-hot` at the ring before the `biff` alt does, the loop
    # split its result by cases and ran the absurd case to the end: `get_empty` decides it
    xr = ['Ana.Treap.get_empty'] if (k == 'n' and r) else []
    kin = (1818845556, 1) if (g, k) == ('D', 'n') else (1819042147, 0)          # `%tail` at the tail call, else `%call`
    if k == 'n':
        if r:
            rb = '(u : Noun) '; assume.append('(hrn : Ana.Treap.get callm b = some u)')
            ring = "have hr0 : (env e0).ring b = some u := (by rw [hring]; exact hrn); have hru : (ringOfNoun u).toNoun = u := hcr b u hrn; "
            fin = "; generalize hgr : ringOfNoun u = rg at hru he; subst hru"
            ualt = ['(simp only [hrn, unitNoun_link_some])', BIFF('(some rg.toNoun)')]; rin = ('(C (A 0) rg.toNoun)', 'some rg.toNoun'); gx = ', hgr'
        else:
            assume.append('(hrn : Ana.Treap.get callm b = Option.none)')
            ring = "have hr0 : (env e0).ring b = Option.none := (by rw [hring]; exact hrn); "; fin = ''
            ualt = ['(simp only [hrn, unitNoun_link_none])', BIFF('Option.none')]; rin = ('(A 0)', 'Option.none'); gx = ''
        opn = (head + ring + "simp only [callLS" + dm + "] at he; " + NEED + SOF +
               "simp (config := { decide := true }) only [hso, hr0, " + ops + ", bind_assoc, pure_bind, " + BOOLS + "] at he; (try simp only [hcod] at he)" + fin)
        unfold = ("refine " + grow + " (" + hd + ") ?_; simp only [Formalization.Link.ite_bindS, bind_assoc, pure_bind, hring, hrn, hcod, " + gops + gx + ", " + BOOLS + "]")
        alts = [GALT] + ualt + [CSURE, PIECE] + ([SOFSPLIT] if g == 'D' else []) + CASES + [SOFTNEW(kin[0], kin[1], rin[0], rin[1], '(A 0)', 'Option.none')] + TAIL
    elif k == 'a':
        opn = (head + "simp only [callLS, memoNeed" + dm + "] at he; " + NEED + SOF +
               "simp (config := { decide := true }) only [hso, hring, " + ops + ", bind_assoc, pure_bind, " + BOOLS + "] at he; (try simp only [hcod] at he)")
        unfold = ("refine " + grow + " (" + hd + ") ?_; simp only [Formalization.Link.ite_bindS, bind_assoc, pure_bind, hring, hcod, " + gops + ", " + BOOLS + "]")
        rs = '(unitNoun (fun x => x) (Ana.Treap.get callm b))'
        alts = [GALT, BIFF('(Ana.Treap.get callm b)'), CSURE, PIECE] + CASES + [SOFTNEW(1819042147, 0, rs, 'Ana.Treap.get callm b', '(C (A 0) (A a))', 'some (Noun.atom a)')] + TAIL
    else:
        # the need is `this`: `+sound` says yes, `sof` is dead (no premise); no read of the callee's need, no leaf `hcn`
        opn = (head + "have hs1 : soundFar cod.nomm 3 (made p sup) NeedOrd.this = some true := Formalization.Link.soundFar_this _ _; "
               "have hso : (env e0).sof (made p sup) p q b NeedOrd.this = false := (by rw [hsof]; simp [SkaModel.RunSpec.Drv.sofTestS, sndOf, hs1]); "
               "simp only [callLS, memoNeed" + (", hdm" if N else "") + ", hso, " + ops + ", bind_assoc, pure_bind, " + BOOLS + "] at he; (try simp only [hcod] at he)")
        unfold = ("refine " + grow + " (" + hd + ") ?_; simp only [Formalization.Link.ite_bindS, bind_assoc, pure_bind, hcod, " + gops + ", " + BOOLS + "]")
        alts = [GALT, BIFF('(Ana.Treap.get callm b)'), CSURE, ALLOC, STHIS] + CASES + TAIL
    note = "# leaf goal `%s`, key kind `%s`%s\n" % ({'D': '%done', 'P': '%pick', 'N': '%next'}[g], {'n': '~', 'a': 'atom', 'c': 'cell'}[k], (', ring ' + ('present' if r else 'absent')) if k == 'n' else '')
    return (note + T + "@" + tag(g, k, r) + "': dict(like=" + T + "', row=" + T + "', at=dict(nomm='(Nomm.n2 p q (some (b, " + key + ")))'),\n"
      "    binders='(p : Nomm) (q : Nomm) (b : Bell) " + kb + rb + gb + "(goal : CGoalL S) (region : List Nat) (sup : Option Nomm)', trap=dict(rec=False), rounds=90,\n"
      "    hyps=" + HYPS + ",\n"
      "    assume=[" + HCN + ",\n            " + ', '.join(repr(a) for a in assume) + "],\n"
      "    cache=dict(growtac='link_grow_call', unfold=" + repr(unfold) + "),\n"
      "    " + IH + ",\n"
      "    extra=" + repr(EXTRA + XKEY[k] + xr + (['Formalization.Link.ite_andB'] if N else [])) + ",\n"
      "    imports=" + repr(IMP) + ",\n"
      "    alts=" + repr(alts) + ",\n"
      "    use=" + repr((['s6/none-equivalent/$'] if N else []) + USE) + ",\n"
      "    pre=" + repr(PRE) + ",\n"
      "    open=" + repr(opn) + "),\n")

# THE JOIN: every statement is called with its binders BY NAME (a binder that the trap gets later cannot shift the
# others); the two induction hypotheses and the names that the script introduces stay by position
INTRO = "intro gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk"
REST = "gg soft sofp c rs x_mono x_nomm x_goal x_region x_sup hctx hrun hP he hx_mono hx_nomm hx_goal hx_region hx_sup gul tr Q hk"
def call(tg, goal, prem):
    # `{byname:ENTRY -x ..}`: `(n := n)` for every explicit binder of ENTRY's statement but the ones the join gives itself
    own = ([('goal', goal)] if goal != 'goal' else []) + prem
    return ("exact " + (S['thm'] % tg) + " lib {byname:" + S['trap'] + "@" + tg + ''.join(' -' + n for n, v in own) + "} "
            + ''.join('(%s := %s) ' % (n, v) for n, v in own) + "ih_p ih_q " + REST)
def keys(g, ind, prem):
    # the leaves of one goal from THE LIST: by the kind of the key, at `~` by the ring
    goal, gb, gv, hd = GOALS[g]; own = {l for l in ALL if l[0] == g}
    assert own == {(g, 'n', 0), (g, 'n', 1), (g, 'a', 0), (g, 'c', 0)}, own
    L = [ind + '· rcases key with _ | (a | ⟨k1, k2⟩)', ind + '  · rcases hrn : Ana.Treap.get callm b with _ | u']
    for r in (0, 1):
        L.append(ind + '    · ' + call(tag(g, 'n', r), goal, [('hg', 'rfl'), ('hrn', 'hrn')] + prem))
    L.append(ind + '  · ' + call(tag(g, 'a', 0), goal, [('hg', 'rfl')] + prem))
    L.append(ind + '  · ' + call(tag(g, 'c', 0), goal, [('hg', 'rfl')] + prem))
    return L
def join():
    L = [INTRO, 'rcases info with _ | ⟨b, key⟩',
         '· ' + call('nary-call-indirect', 'goal', []),
         '· rcases goal with ⟨zz, oo⟩ | _ | ⟨laz, th⟩']
    L += keys('P', '  ', []) + keys('D', '  ', [])
    # `%next`: the drop test of Hoon 3984 by cases; where it holds the entry `@nary-call-pure` (any key; no leaf `hcn` there)
    L += ['  · by_cases hdt : ((cod.pure b).getD false && Lazy.noneEquivalentL laz) = true',
          '    · have hd2 : (cod.pure b).getD false = true ∧ Lazy.noneEquivalentL laz = true := (by simpa using hdt)',
          '      ' + call('nary-call-pure', 'CGoalL.next laz th', [('hg', 'rfl'), ('hpc', 'hd2.1'), ('hne', 'hd2.2')]),
          '    · have hd : ((cod.pure b).getD false && Lazy.noneEquivalentL laz) = false := Bool.eq_false_iff.mpr hdt']
    L += keys('N', '      ', [('hd', 'hd')])
    return ("# THE CASE `%2`: the indirect call (`@nary-call-indirect`), the drop (`@nary-call-pure`) and the leaves of the direct call, by cases; no premise\n# but the trap's binders is left\n"
      + T + "@nary-n2': dict(like=" + T + "', row=" + T + "', at=dict(nomm='(Nomm.n2 p q info)'),\n"
      "    binders='(p : Nomm) (q : Nomm) (info : Option (Bell × Option Noun)) (goal : CGoalL S) (region : List Nat) (sup : Option Nomm)', trap=dict(rec=False), use=[],\n"
      "    " + IH + ", script=[\n    " + ',\n    '.join(repr(l) for l in L) + "]),\n")

e = ''.join(leaf(*l) for l in LEAVES)
if JOIN: e += join()
MARK = "# THE REST OF THE DIRECT CALL OF `%2` AT MONO `|`"
HEADER = MARK + """ (Hoon 4000 to 4107; model `runLCS2` / `callLS`,
# proofs/Model/Ska/SccLoopSoft.lean 134), goals `%done` and `%pick` (goal `%next`: spec-03.txt).
# THIS SECTION IS WRITTEN BY A LINK SCRIPT, from formalization/:   python3 -I proofs/generated/tools/linkgen/spec-call-nary.py """ + ' '.join(sys.argv[1:]) + """
# from ONE LIST OF LEAVES (the same list writes the case split of the join `..$@nary-n2`): do not edit it by hand; change
# the writer and run it again.
# A LEAF `..$@nary-call-<goal>-<key>[-<ring>]` fixes the kind of the goal (`done`, `pick`), the kind of the key (`nil` for `~`,
# `atom`, `cell`) and, at key `~`, whether the callee has a ring (`noring`, `ring`: at a key the ring stays a
# symbol).  Its premises beyond the trap's binders are `hg` and, at key `~`, `hrn`: the join pays them by cases.
# NOTHING ELSE IS PINNED: the read of the callee's need (the leaf `hcn`; a callee with no need is no run: `rcases`),
# the test `sof` (its four answers as variables, the model's `sof` as their one value `sofB`: `link_ite_match`, `ite_zero`,
# `sofV_eq`), the soft test `(~(has by soft.gen) call-block)` and `(safe-fol-fol q)` are split by the loop inside the
# one theorem (`link_case_open`, `link_soft_put`, proofs/Link/Run/RunTrapMeanAndCall.lean).  Cell key: the need is `[%this ~]`, `+sound`
# says yes (`soundFar_this`), `sof` is `|`, `sub-v` is one register (`alloc_this`).
# What each step of `alts` cures is said in the writer.
"""
if OUT.startswith('put:'):
    f = OUT[4:]; t = open(f, encoding='utf8').read(2000000); i = t.find(MARK)
    if i < 0: i = len(t)
    open(f, 'w', encoding='utf8').write(t[:i] + HEADER + e)
else:
    open(OUT, 'w', encoding='utf8').write(e)
print(len(LEAVES), 'leaves:', ' '.join(tag(*l) for l in LEAVES), '| chars', len(e))

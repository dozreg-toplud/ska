#!/usr/bin/env python3
# spec-call-mono-next.py (from formalization/, run with python3 -I): THE WRITER OF THE LEAVES OF THE DIRECT CALL OF
# `%2` AT `mono` `&`, GOAL `%next` (Hoon 3982 to 4106), stated on `callDMSk` under the read of the callee's need
# (proofs/Link/Run/RunSMCall.lean).  It is the third of three writers: spec-call-nary.py writes the `|` side and spec-call-mono.py the
# goals `%done` and `%pick` at `&`.
#
#   python3 -I proofs/generated/tools/linkgen/spec-call-mono-next.py into=proofs/generated/tools/linkgen/spec-02.txt      the block of spec-02.txt between the marker
#                                                                         lines is written again (appended if absent)
#   python3 -I proofs/generated/tools/linkgen/spec-call-mono-next.py OUT [only=TAG]..                      the entries alone into the file OUT
#   python3 -I proofs/generated/tools/linkgen/spec-call-mono-next.py OUT open                              the leaves that are not built yet (`OPEN`)
#
# A leaf is (key, ring): key 'n' (`~`), 'a' (an atom), 'c' (a cell); ring 0 / 1 only at key 'n' (absent / present).
import re, sys
T = 's6/comp/$/run/$/^0/$'
# THE LEAF `hcn` OF THE `&` TRAP (the callee's need is asked only at a bell of the set `BS`): word for word the `assume`
# of the trap entry `..$@mono-trap` of spec-38.txt (this text must stay equal to that entry's: the join passes `hcn` on as
# it is)
HCN = """(hcn : ∀ (b : Bell) (g1 : Gen TMk) (soft1 : TMk SoftCall) (sofp1 : TMk SoftPart) (c1 : CacheX) (nd : NeedOrd), BS b → g1.drop = false → P c1 → (env e0).need b = some nd → ArmGrow R P E B (readM fun e => (env e).need b) (⟨g1, soft1, sofp1⟩ : GenSf (TreapMap Hoon.mugF)) c1 (nd, ⟨g1, soft1, sofp1⟩) (fun c' => ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C {row:s6/comp/$/callee-need/$} (C b.toNoun (C bat (C (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c1) sofs) pay)))) {row:s6/comp/$/callee-need/$} = some (Tone.zero (C nd.toNoun (genSfNoun ⟨g1, soft1, sofp1⟩ (Frame.cacheNoun c') sofs)))))"""
SK = 'Formalization.SkaModel.Total'
def RUN(e, x): return '(%s.runSM (env %s) snd %s)' % (SK, e, x)
def CALL(e, key): return ('(readM (fun e => (env e).need b) %s >>= fun bNed => Formalization.Link.callDMSk (env %s) %s %s p q b %s goal region bNed)'
                          % (e, e, RUN(e, 'p'), RUN(e, 'q'), key))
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
IMP = "['proofs.Link.Molds.CodeTab', 'proofs.Link.Analysis.EvalFin', 'proofs.Link.Compile.RunForm', 'proofs.Total.ShapeRun', 'proofs.Sound.Compile.FinEnvDef', 'proofs.Link.Support.GrowFormSoft', 'proofs.Sound.Run.RunKeepsDrop', 'proofs.Total.RetRun', 'proofs.Link.Run.RunTrapBothMono', 'proofs.Link.Run.RunTrapHintsCons', 'proofs.Link.Run.RunSMCall', 'proofs.Link.Support.CacheForm'IMPX]"
def HS(x): return ("have hsnd_%s : Formalization.SkaModel.Total.SndD cod.nomm 3 %s := hsnd.sub (by intro h; link_keep h; simp_all [Formalization.SkaModel.Total.Axis10]) (by intro b hb; link_keep hb; simp_all [Formalization.SkaModel.Total.infoB]); "
                   "have hmk_%s : ∀ b ∈ Formalization.Link.meanB %s, ∃ v, meanKonstC cod b = some v := fun b' hb => hmk b' (by simp [Formalization.Link.meanB, hb]); ") % (x, x, x, x)
# the callee's entry of the code table (the `got` of Hoon 3989 returns: (SOUND-COD) gives code for the callee)
CODE = ("obtain ⟨mb, hmb, hsb⟩ := hsnd.2 b (by simp [Formalization.SkaModel.Total.infoB]); "
        "have hlb : b.less ≠ Sock.void := hless b mb hmb; "
        "obtain ⟨⟨en, ep, et⟩, hgb⟩ : ∃ e, Ana.Treap.get cod b = some e := (by cases hx : Ana.Treap.get cod b with | none => simp [CodeTab.nomm, hx] at hmb | some e => exact ⟨e, rfl⟩); ")
# NOT in `use`: `+callee-sure` (the fact that secondfact.py would state for it is unprovable: its wrapper lets the cache noun vary; the
# alternative CSALT is used in its place).  At `&` the sure need feeds only the dead test `sof`: no tie to the model is needed.
USE = ['s6/comp/$/need-ord-alloc-regs/$', 's6/comp/$/flatten-need/$', 's6/comp/$/cell-sound/$', 's6/need-soft/$',
       's6/hinted/$', 's6/comp/$/emit/$', 's6/comp/$/mono-try-call/$', 's6/comp/$/soft-bond/$', 's8/safe-fol-fol/$', 's6/comp/$/past/$',
       's6/comp/$/copy/$']
PRE = ['have hhot : slot? 54 pay = some (FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd)) := by rw [← hot_empty]; exact hjh', 'clear hjh']
# the two arms of the trap's core that read `mine.gen`, at the values of the leaf (`mine` or, where the script substituted it, `(env e0).mine`)
DM = "(first | assumption | rfl | exact hmine | prove_fits_door_soft! | prove_fits! | link_part | (simp [nock_exec, *]; done))"
def MINE(mono, M, me): return "((link_rw («s6/comp/$/run/$/^0/mine».link lib " + me + " " + mono + ") " + DM + ")%s)" % ''
def SNEXT(mono, M, me, goal): return "(link_rw («s6/comp/$/run/$/^0/simple-next».link lib " + M + " " + me + " " + mono + " (" + goal + ")) " + DM + ")"
ME = "(env e0).mine"
# `+callee-rets`: the shape of the callee, read from the cache of the piece by the tie `hcrets` (key `~`), `~` at a key
def CRETS(keylit, keym, rt): return ("((rw [show (C b.toNoun " + keylit + " : Noun) = C b.toNoun (unitNoun id (" + keym + " : Option Noun)) from rfl]); link_rw («s6/comp/$/callee-rets».link lib (c := _) (r := " + rt + ")) "
    "(first | assumption | (exact hcrets b hbr _ (by assumption) _ hrt) | rfl | prove_fits_door_soft! | prove_fits! | (simp [nock_exec, *]; done)))")
CRK = {'n': ('(A 0)', 'Option.none'), 'a': ('(C (A 0) (A a))', 'some (Noun.atom a)'), 'c': ('(C (A 0) (C k1 k2))', 'some (Noun.cell k1 k2)')}
def BIFF(rin): return ("((simp only [{row:s15/biff/$}]); link_rw (biff_link lib Ring.toNoun NeedOrd.toNoun (fun r => Ana.Treap.get (Ana.Treap.empty : FinMap Noun NeedOrd) r.toNoun) "
                       "(" + rin + " : Option Ring)) (first | rfl | assumption | (intro x hx gul tr; exact getByN_link lib _ _ _ gul tr) | (intro x hx; cases hx)))")
CSALT = '(link_rw («s6/comp/$/callee-sure».link lib (c := _)) (first | assumption | prove_fits_door_soft! | prove_fits! | rfl | (simp [nock_exec, *]; done)))'
GALT = '(link_rw (gotCode_link lib) (first | assumption | (simp [nock_exec, *]; done)))'
ALTS = ['link_drop_fix',
        '(link_open_state; (try link_drop_fix); (try link_drops); (try link_drops_soft); (try link_drop_fix); (try link_drops); (try link_drops_soft); (try link_drop_fix))']
EXTRA = ['Blob.toNoun', 'listNoun', 'Pole.toNoun', 'Termin.toNoun', 'Tag.hop', 'Jmp.toNoun', 'jmp0', 'Lazy.ofSure', 'lazyReg', 'Sure.bunt',
         'codeEntNoun_mk', 'jumpOpR', 'callOpR', 'Tag.jmp', 'Tag.jmf', 'getByB_link', 'unitNoun_link_none', 'unitNoun_link_some', 'gutNone_noun', 'bind_hot_empty', 'gutByB_link', 'getByN_link']

# ---- THE LEAVES OF THE GOAL `%next` AT `&`, parallel to the writer spec-call-nary.py at `|`:
# a leaf is (key kind, ring): 'n' (`~`) with the ring absent (0) / present (1), 'a' (an atom key), 'c' (a cell key); at a key
# the ring stays a symbol.  No leaf pins the need read, the way of the dead test `sof` or `(safe-fol-fol q)`.
USEN = ['s6/none-equivalent/$'] + USE + ['s6/comp/$/run/$/^0/simple-next', 's6/comp/$/kerf/$', 's6/comp/$/rets-regs/$', 's6/comp/$/whole-of/$', 's6/comp/$/rtls/$']
# the mode instance of `+mono-try-call` (the chain has the loop's only)
MTC = 'haveI hmtc : ∀ (ned : Need) (opt sub pes : Nat), KeepsDrop (monoTryCall (Map := TreapMap Hoon.mugF) ned opt sub pes) := (fun _ _ _ _ => by unfold monoTryCall; infer_instance); '
# the read of the callee's need by cases (none: the model returns nothing)
NEEDR = ("rcases hnd : (env e0).need b with _ | bNed <;> simp (config := { decide := true }) only [Formalization.Link.readM, hnd, Option.map_some, Option.map_none, "
         "bind, StateT.bind, Option.bind_some, Option.bind_none, reduceCtorEq] at he; ")
# the answers of `+need-soft` and `+hinted` in the dead test `sof` as facts with variables (`+need-soft` at ANY sure
# need: the Nock reads it from the cache of the piece, and at `&` nothing ties it to the model; `+cell-sound` is
# total: its link needs no fact)
FACTS = ("have hc : ∀ b m, cod.nomm b = some m → ∃ v, cod.pure b = some v := (by intro b m h; cases hx : Ana.Treap.get cod b with | none => simp [CodeTab.nomm, hx] at h | some e => exact ⟨e.2.1, by simp [CodeTab.pure, hx]⟩); "
         "obtain ⟨vnF, hnsF⟩ : ∃ f : NeedOrd → Bool, ∀ sur : NeedOrd, needSoft bNed sur b.less = some (f sur) := (⟨fun sur => (needSoft bNed sur b.less).getD false, by intro sur; obtain ⟨r, h⟩ := Formalization.SkaModel.Total.needSoft_some bNed sur b.less hlb; simp only [h, Option.getD_some]⟩); "
         "obtain ⟨vx, hhp⟩ := Formalization.Link.hinted_of_sndD hc hsnd_p; "
         "obtain ⟨vy, hhq⟩ := Formalization.Link.hinted_of_sndD hc hsnd_q; clear hc; ")
HDN = "have hdn : (ep && Lazy.noneEquivalentL laz) = false := (by simpa [CodeTab.pure, hgb] using hd); "
# the loop steps
DROP = ('(rw [Formalization.Link.drop_noun_next ep (Lazy.noneEquivalentL laz) (by first | exact hdn | (rw [Bool.and_eq_false_imp]; exact hdn) | (simpa [CodeTab.pure, hgb] using hd))])')
NSALT = "(link_rw («s6/need-soft».link lib) (first | (exact hnsF _) | assumption | prove_fits! | prove_fits_door_soft! | rfl | link_part))"
ALLOC = '(have hw := Formalization.Link.alloc_this (by assumption); subst hw)'
STHIS = ('((rw [show (C (A 1936287860) (A 0) : Noun) = NeedOrd.toNoun NeedOrd.this from rfl]); link_rw («s6/comp/$/cell-sound».link lib) '
         '(first | assumption | prove_fits! | prove_fits_door_soft! | rfl | link_part | (simp [nock_exec, *]; done)))')
CASES = ['link_case_open', 'link_ite_match', 'link_context_any']
BOOLS = 'Bool.false_eq_true, ↓reduceIte'
GS = 'hcod, callOpR, ' + BOOLS + ', Formalization.Link.ite_bindS, bind_assoc, pure_bind'
KEYS = {'n': ('(Option.none : Option Noun)', ''), 'a': ('(some (Noun.atom a))', '(a : Nat) '), 'c': ('(some (Noun.cell k1 k2))', '(k1 k2 : Noun) ')}
XKEY = {'n': [], 'a': [], 'c': ['flattenNeed', 'List.headD', 'Formalization.Link.cellSound_this']}
HD = '(hd : ((cod.pure b).getD false && Lazy.noneEquivalentL laz) = false)'
def tag(k, r): return 'mono-call-next-' + {'n': 'nil', 'a': 'atom', 'c': 'cell'}[k] + (('-ring' if int(r) else '-noring') if k == 'n' else '')
LEAVES = [('n', 0), ('n', 1), ('a', 0), ('c', 0)]      # built: the block of spec-02.txt
OPEN = []                                            # not built yet: written only by `spec-call-mono-next.py OUT open`

def leaf(k, r):
    key, kb = KEYS[k]; rb = '(rt : Rets) ' if k == 'n' else ''; read = k != 'c'; hrs = 'hrt, ' if k == 'n' else ''
    assume = ['(hg : goal = CGoalL.next laz th)', HD] + (['(hrt : (env e0).rets b = some rt)'] if k == 'n' else [])
    head = MTC + "subst hg; " + HS('p') + HS('q') + CODE + HDN + "have hbr : b ∈ BR := hinr b (by simp [nommCallees]); " + "(try unfold Formalization.Link.callDMSk at he); simp only [calleeRets, " + hrs + "Formalization.Link.liftO_bind] at he; "
    opsimp = "unfold " + SK + ".monoBlocksRS at he; simp only [calleeRets, " + hrs + "Formalization.Link.liftO_bind, withSoft, %shcod, callOpR, " + BOOLS + "] at he"
    gs = GS
    if k == 'n' and r == 0:
        assume.append('(hrn : Ana.Treap.get callm b = Option.none)')
        opn = head + NEEDR + FACTS + "have hr0 : (env e0).ring b = Option.none := (by rw [hring]; exact hrn); " + (opsimp % 'hr0, ')
        gs = '(show (env e0).ring b = Option.none from by rw [hring]; exact hrn), ' + GS
        alts = [GALT, DROP, '(simp only [hrn, unitNoun_link_none])', BIFF('Option.none'), CSALT, NSALT]
    elif k == 'n':
        rb += '(u : Ring) '; assume += ['(hrn : Ana.Treap.get callm b = some u)']
        opn = (head + NEEDR + FACTS + "have hr0 : (env e0).ring b = some u := (by rw [hring]; exact hrn); " + (opsimp % 'hr0, '))
        gs = '(show (env e0).ring b = some u from by rw [hring]; exact hrn), ' + GS
        alts = [GALT, DROP, '(simp only [hrn, unitNoun_link_some])', BIFF('(some u)'), CSALT, NSALT]
    elif k == 'a':
        opn = head + NEEDR + FACTS + (opsimp % '')
        alts = [GALT, DROP, BIFF('(Ana.Treap.get callm b)'), CSALT, NSALT]
    else:
        # the need is `this`: `+cell-sound` says yes and the test `sof` stops there; no read of the callee's need
        opn = head + (opsimp % '')
        alts = [GALT, DROP, BIFF('(Ana.Treap.get callm b)'), CSALT, ALLOC, STHIS]
    alts = [SNEXT('true', 'Rets.one', 'mine', 'CGoalL.next laz th')] + alts + [CRETS(*CRK[k], 'rt' if k == 'n' else 'Rets.one'), 'link_lest'] + CASES + ALTS
    GX = 'calleeRets, ' + hrs + 'Formalization.Link.liftO_bind, '
    ned = 'bNed' if read else 'NeedOrd.this'
    def call(e):
        body = 'Formalization.Link.callDMSk (env %s) %s %s p q b %s goal region %s' % (e, RUN(e, 'p'), RUN(e, 'q'), key, ned)
        return ('(readM (fun e => (env e).need b) %s >>= fun bNed => %s)' % (e, body)) if read else ('(%s)' % body)
    rp, rq = RUN('e', 'p').replace(' snd ', ' _ '), RUN('e', 'q').replace(' snd ', ' _ ')
    unfold = ("refine Formalization.Link.armGrow_envR L W hP (fun en e => " + ("readM (fun e => (env e).need b) e >>= fun bNed => " if read else "") +
              "Formalization.Link.callDMSk en %s %s p q b %s _ region %s) ?_; dsimp only; " % (rp, rq, key, ned) +
              "unfold Formalization.Link.callDMSk; unfold " + SK + ".monoBlocksRS; " +
              ("simp only [" + GX + gs + "]" if read else "generalize hnt : NeedOrd.this = bn; simp only [" + GX + gs + "]; subst hnt; generalize (monoTryCall (Map := TreapMap Hoon.mugF)) = mtc at *"))
    note = "# `%2`, the direct call at `mono` `&`, goal `%next` behind the drop test, key " + {'n': '`~`', 'a': 'an atom', 'c': 'a cell'}[k] + \
           ((', ring ' + ('present' if r else 'absent')) if k == 'n' else '')
    imp = IMP.replace('IMPX', ", 'proofs.Link.Run.RunTrapCallNary', 'proofs.Link.Run.RunTrapMeanAndCall', 'proofs.Link.Run.RunTrapCases16', 'proofs.Link.Run.SpreadArm', 'proofs.Link.Run.RetsArm'")
    return (note + "\n'" + T + "@" + tag(k, r) + "': dict(like='" + T + "@mono', row='" + T + "', at=dict(nomm='(Nomm.n2 p q (some (b, " + key[1:-1].replace(' : Option Noun', '') + ", sk)))'),\n"
      "    model='Formalization.Link.callDMSk', call=" + repr(call('e0')) + ",\n"
      "    binders='(p : Nomm) (q : Nomm) (b : Bell) " + kb + "(sk : SiteK) " + rb + "(laz : Lazy S) (th : Jmp) (goal : CGoalL S) (region : List Nat)', trap=dict(rec=False), rounds=150,\n"
      "    cache=dict(grow=" + repr('(fun e => %s)' % call('e')) + ", growtac='link_grow_call',\n"
      "               unfold=" + repr(unfold) + ",\n" + BINDERS + "\n"
      "               kont=['hcn']),\n"
      "    hyps=" + HYPS + ",\n"
      '    assume=["' + HCN + '", ' + "'(hbs : BS b)', " + ', '.join(repr(a) for a in assume) + "],\n"
      "    ih=dict(vars=['p', 'q'], binders='(goal : CGoalL S) (region : List Nat)', hyps=['hsnd', 'hmk']),\n"
      "    inline=['re'], extra=" + repr(EXTRA + ['Formalization.Link.ite_zero'] + XKEY[k] + (['Ana.Treap.get_empty'] if (k == 'n' and r) else [])) + ",\n"
      "    imports=" + imp + ",\n"
      "    alts=" + repr(alts) + ",\n"
      "    use=" + repr(USEN) + ",\n"
      "    pre=" + repr(PRE) + ",\n"
      "    open=" + repr(opn) + "),\n")

HEAD = """# `%2`, THE DIRECT CALL AT `mono` `&`, GOAL `%next` BEHIND THE DROP TEST (Hoon 3981 to 4107; model `callDMSk`,
# proofs/Link/Run/RunSMCall.lean).  The goals `%done`, `%pick` and the join `..$@mono-call` are in spec-36.txt and spec-38.txt.  One entry per
# leaf: kind of the key, and at key `~` the ring absent or present.
# PREMISES of a leaf: `hbs : BS b` (the `&` trap's set of bells; the join pays it by the trap's `hin`), `hg` (the goal's
# tag), `hd` (the drop test of Hoon 3984 is false), and at key `~` `hrn` (the ring of the callee absent / present).
# Nothing else is pinned: the read of the callee's need (none: the model returns nothing), the test `sof` (computed by
# the Nock, dead at `&`), the soft test of Hoon 4095 (`withSoft`) and `(safe-fol-fol q)` are split inside each theorem.
# The cache binders are the `&` trap's without `hin`.
# WHAT THE LEAVES TOOK beside the support of the `|` side (proofs/Link/Run/RunTrapCallNary.lean, RunTrapMeanAndCall.lean):
#   * the drop test on the noun the Nock builds: `drop_noun_next` (RunTrapCases16.lean), one step in `alts` BEFORE
#     `link_ite_match` (without it the loop walks into the dead drop branch); `+none-equivalent` first in `use`;
#   * `+need-soft` at ANY sure need: the fact is a function `vnF` (an equation with `getD` on its right loops in the
#     loop's `simp [*]`);
#   * the mode fact of `+mono-try-call` as a local instance in `open` (no instance under the table's imports);
#   * the composition: `armGrow_envM` with the model's text written out, `callDMSk` and `monoBlocksRS` unfolded, the
#     ring fact stated in place, `ite_bindS, bind_assoc, pure_bind` in the simp set (else `split failed`);
#   * ring present: `Ana.Treap.get_empty` in `extra` (without it the loop splits the `get` of the empty `jets-hot`
#     and runs the absurd case out of heartbeats); `biff`'s side goal by `getByN_link` first;
#   * cell key: the need is `this` (`alloc_this`, `+cell-sound` at `[%this ~]` by `cellSound_this`), no read, `hcn` unused.
#     THE COMPOSITION at this key computes where the other keys are stuck (the model is over the concrete map `TM`; the
#     need and, after the loop's `alloc_this` step, the allocated need `Need.this g_re` are constructors), and a build
#     is killed by memory.  Two lines of `cache.unfold` stop it: (1) the `simp only` runs with the need as a variable
#     (`generalize hnt : NeedOrd.this = bn` before, `subst hnt` after); (2) before `link_grow_call` the function
#     `monoTryCall` at `TM` becomes a variable in the goal and in every hypothesis (`generalize .. = mtc at *`): the
#     growth tactic's `assumption` over the run hypotheses (first met at a front part `liftS re`, which has none) can
#     then no longer compute `monoTryCall (Need.this g_re) ..`.  No statement changes.
"""
B0 = '# ---- BEGIN: written by `python3 -I proofs/generated/tools/linkgen/spec-call-mono-next.py into=proofs/generated/tools/linkgen/spec-02.txt` (do not edit by hand) ----\n'
B1 = '# ---- END of the block written by proofs/generated/tools/linkgen/spec-call-mono-next.py ----\n'
ONLY = [a[5:] for a in sys.argv[1:] if a.startswith('only=')]
INTO = [a[5:] for a in sys.argv[1:] if a.startswith('into=')]
OUTS = [a for a in sys.argv[1:] if '=' not in a and a != 'open']
L = OPEN if 'open' in sys.argv[1:] else [l for l in LEAVES if not ONLY or tag(*l) in ONLY]
e = ''.join(leaf(*l) for l in L)
if INTO:
    assert not ONLY and not OUTS, 'into= writes the whole block'
    s = open(INTO[0], encoding='utf-8').read()
    blk = B0 + HEAD + e + B1
    if B0 in s:
        i = s.index(B0); j = s.index(B1, i) + len(B1)
        s = s[:i] + blk + s[j:]
    else:
        s = s + ('' if s.endswith('\n') else '\n') + '#\n' + blk
    open(INTO[0], 'w', encoding='utf-8').write(s)
else:
    open(OUTS[0], 'w', encoding='utf-8').write(e)
print(len(L), 'leaves:', ' '.join(tag(*l) for l in L), '| chars', len(e))
